// Stud / plastic pipe / copper pipe detector for the phone: a line-by-line port of
// ../analysis_free/stream_detector.py (method: ../analysis_free/detector.py, features.py), plus a decoder for the
// collection-mode 'G' stream (port of ../collect.py Stream / decode_record; layouts in ../../app.c "Data collection").
// Plain browser JS, no DOM, no modules: everything is in PIPEALGO.
//
//   var run = new PIPEALGO.Runner();          // or: {mmPerCount: 0.9817477042468102}
//   on every notification:  var evs = run.handle(u8);   // Uint8Array of a 'G' / 'C' / 'K' notification
//   run.live                                 // banner state of the current session (see Detector.live)
//   run.finish()                             // when the session is over and its last frames are in: flushes
//   run.reset()                              // forget everything (new connection)
// Lower level: PIPEALGO.Decoder (feed(u8) -> items), PIPEALGO.Detector (frame(iq Int16Array(200), enc2) -> events,
// end() -> events, reset()).
//
// An event: {cls: 'STUD'|'PLASTIC'|'COPPER'|'NONE', id, final, x: mm from the session's first frame,
//            enc2: encoder count at x, pass, dir (+1/-1), x_now: device position when decided,
//            smin, w6, shallow, pt, coh, rpk, recov (features; pt/coh/rpk/recov are NaN on provisional calls),
//            session (Runner only)}
// Two stages per object, linked by id (a later event with the same id replaces the earlier one):
//   final: false  provisional call from the shadow alone, as soon as the shadow ends (~20 mm after a pipe's
//                 centre, ~40 mm after a stud's): 'STUD' or 'PLASTIC'
//   final: true   the full decision with SAR focusing, ~75 mm after the centre: 'STUD' / 'PLASTIC' / 'COPPER',
//                 or 'NONE' = retract the provisional call with this id. Objects found only by focusing get a
//                 final event with a new id and no provisional one.

var PIPEALGO = (function () {
  'use strict';
  const NR = 100;
  const RANGE_MM = new Float64Array(NR);
  for (let k = 0; k < NR; k++) RANGE_MM[k] = 25.0 + 2.5 * k;
  const LAM = 299792458 / 60.5e9 * 1e3;
  const SIN_MAX = 0.55, SIGN = -1;
  const NB = 71;                         // range points kept for B
  const SH0 = 42, SH1 = 70, SL0 = 12, SL1 = 30;
  const R0_IDX = []; for (let i = 18; i < 57; i++) R0_IDX.push(i);
  const NJ = R0_IDX.length;
  const HYST = 25.0, PEND_MAX = 600, RING = 256;
  const MAP_CELL = 4.0, MAP_MAX = 500, MAP_ALPHA_N = 8, BG_EVERY = 16, PT_HIST = 301;
  // v12 (2026-12-13): STUD = wide deep shadow (w6 = cells below -6 dB), not the near-range rise: that rise was the
  // test rigs' drywall lip; real studs (house wall 1) show none. t_shallow -1e9 = off.
  const RULES = { t_shadow: -5.0, t_coh: 0.5, t_pt: 5.0, t_shallow: -1e9, t_stud_shadow: -9.0, t_stud_coh: 0.6, t_stud_w6: 32,
                  t_cu_pt: 8.5, t_cu_recov: 0.8 };
  const EDGE_MM = 25.0, SMOOTH_H = 4, PROV_LINK = 30.0;
  // latency / timing settings (stream_detector.CONFIG; CONFIG_OLD = the first version)
  const CONFIG = { hw_cap: 40, merge: 25, win: 20, peak_w: 10, stud_hold: false, pipe_look: 90, provisional: true,
                   prov_stud_w6: 32, stud_nms: 90.0, prov_shallow: -1e9 };
  const CONFIG_OLD = { hw_cap: 110, merge: 45, win: 30, peak_w: 15, stud_hold: true, pipe_look: 146, provisional: false,
                       prov_stud_w6: 0, stud_nms: 70.0, prov_shallow: 5.0 };

  // ---- focusing taps (stream_detector._taps), one table per aperture cap
  const TAPS = new Map();
  function taps(hw_cap) {
    if (!TAPS.has(hw_cap)) TAPS.set(hw_cap, makeTaps(hw_cap));
    return TAPS.get(hw_cap);
  }
  function makeTaps(hw_cap) {
    const J = [], O = [], I0 = [], FR = [], PR = [], PI = [];
    let hwmax = 0;
    for (let j = 0; j < NJ; j++) {
      const r0 = RANGE_MM[R0_IDX[j]];
      const hw = Math.min(Math.trunc(r0 * Math.tan(Math.asin(SIN_MAX)) / 1.0), hw_cap);
      hwmax = Math.max(hwmax, hw);
      for (let o = -hw; o <= hw; o++) {
        const r = Math.sqrt(r0 * r0 + o * o), rb = (r - 25.0) / 2.5;
        if (rb >= NR - 1) continue;
        const i0 = Math.floor(rb), ph = SIGN * 4 * Math.PI * (r - r0) / LAM;
        J.push(j); O.push(o); I0.push(i0); FR.push(rb - i0); PR.push(Math.cos(ph)); PI.push(Math.sin(ph));
      }
    }
    return { J: Int32Array.from(J), O: Int32Array.from(O), I0: Int32Array.from(I0), FR: Float64Array.from(FR),
             PR: Float64Array.from(PR), PI: Float64Array.from(PI), n: J.length, hwmax: hwmax };
  }

  function median(a) {                    // numpy-style median of an array-like
    const s = Float64Array.from(a).sort(), n = s.length;
    return n % 2 ? s[n >> 1] : 0.5 * (s[(n >> 1) - 1] + s[n >> 1]);
  }
  function minOf(a, lo, hi) { let m = Infinity; for (let i = lo; i < hi; i++) if (a[i] < m) m = a[i]; return m; }
  function maxOf(a, lo, hi) { let m = -Infinity; for (let i = lo; i < hi; i++) if (a[i] > m) m = a[i]; return m; }

  // ---- empty-wall background: wall map of 4 mm cells, complex median per range point
  function Background() {
    this.cells = new Map();   // cell -> {z: Float64Array(2 NB), psh, psl, n}
    this.bg = null; this.p_shadow = 1.0; this.p_shallow = 1.0; this.nframes = 0;
  }
  Background.prototype.add = function (z, x) {        // z: Float64Array(200) interleaved re, im
    let psh = 0, psl = 0;
    for (let k = SH0; k <= SH1; k++) psh += z[2 * k] * z[2 * k] + z[2 * k + 1] * z[2 * k + 1];
    psh /= (SH1 - SH0 + 1);
    for (let k = SL0; k <= SL1; k++) psl += z[2 * k] * z[2 * k] + z[2 * k + 1] * z[2 * k + 1];
    psl /= (SL1 - SL0 + 1);
    this.nframes++;
    const c = Math.floor(x / MAP_CELL);
    const e = this.cells.get(c);
    if (e === undefined) {
      if (this.cells.size >= MAP_MAX) {               // drop the cell farthest from here
        let far = null, fd = -1;
        for (const k of this.cells.keys()) {
          const d = Math.abs(k - c);
          if (d > fd || (d === fd && k > far)) { fd = d; far = k; }
        }
        this.cells.delete(far);
      }
      this.cells.set(c, { z: z.slice(0, 2 * NB), psh: psh, psl: psl, n: 1 });
    } else {
      e.n++;
      const a = 1.0 / Math.min(e.n, MAP_ALPHA_N);
      for (let i = 0; i < 2 * NB; i++) e.z[i] += a * (z[i] - e.z[i]);
      e.psh += a * (psh - e.psh);
      e.psl += a * (psl - e.psl);
    }
    if (this.bg === null || this.cells.size < 8 || this.nframes % BG_EVERY === 0) {
      const m = this.cells.size, col = new Float64Array(m), bg = new Float64Array(2 * NB);
      const vals = Array.from(this.cells.values());
      for (let i = 0; i < 2 * NB; i++) {
        for (let q = 0; q < m; q++) col[q] = vals[q].z[i];
        bg[i] = median(col);
      }
      this.bg = bg;
      this.p_shadow = median(vals.map(v => v.psh));
      this.p_shallow = median(vals.map(v => v.psl));
    }
  };

  // ---- one pass
  function Pass(idx, d, det) {
    this.idx = idx; this.dir = d; this.det = det;
    this.samp_x = null; this.samp_z = null; this.samp_n = 0;
    this.prev_x = null; this.prev_z = null; this.next_g = null;
    this.xs = [];
    this.ring = new Float64Array(RING * NB * 2);
    this.shr = []; this.slr = []; this.sh = []; this.sl = [];
    this.pt_raw = []; this.pt = []; this.coh = []; this.rpk = [];
    this.run_start = null; this.run_min = null;
    this.shadow_c = []; this.peak_c = []; this.peak_checked = 0;
    this.final = []; this.final_upto = 0;
    this.held = []; this.studs = []; this.emitted = []; this.prov = [];
    this.flushed = false;
    this.Ire = new Float64Array(NJ); this.Iim = new Float64Array(NJ); this.N = new Float64Array(NJ);
  }
  Pass.prototype.add_frame = function (z, x) {
    if (this.samp_x === null) { this.samp_x = x; this.samp_z = z.slice(); this.samp_n = 1; return; }
    if (x === this.samp_x) { for (let i = 0; i < 2 * NR; i++) this.samp_z[i] += z[i]; this.samp_n++; return; }
    if ((x - this.samp_x) * this.dir < 0) return;     // behind the front: dropped
    const m = new Float64Array(2 * NR);
    for (let i = 0; i < 2 * NR; i++) m[i] = this.samp_z[i] / this.samp_n;
    this._sample(this.samp_x, m);
    this.samp_x = x; this.samp_z = z.slice(); this.samp_n = 1;
  };
  Pass.prototype._sample = function (x, z) {
    if (this.prev_x === null) {
      this.next_g = this.dir > 0 ? Math.ceil(x) : Math.floor(x);
      if (this.next_g === x) { this._cell(this.next_g, z); this.next_g += this.dir; }
      this.prev_x = x; this.prev_z = z;
      return;
    }
    while ((this.next_g - x) * this.dir <= 0) {
      const t = (this.next_g - this.prev_x) / (x - this.prev_x), c = new Float64Array(2 * NR);
      for (let i = 0; i < 2 * NR; i++) c[i] = this.prev_z[i] + t * (z[i] - this.prev_z[i]);
      this._cell(this.next_g, c);
      this.next_g += this.dir;
    }
    this.prev_x = x; this.prev_z = z;
  };
  Pass.prototype._cell = function (g, Z) {
    const bgr = this.det.bgr, k = this.xs.length, base = (k % RING) * NB * 2;
    this.xs.push(g);
    let psl = 0;
    for (let i = 0; i < NB; i++) {
      const br = Z[2 * i] - bgr.bg[2 * i], bi = Z[2 * i + 1] - bgr.bg[2 * i + 1];
      this.ring[base + 2 * i] = br; this.ring[base + 2 * i + 1] = bi;
      if (i >= SL0 && i <= SL1) psl += br * br + bi * bi;
    }
    let psh = 0;
    for (let i = SH0; i <= SH1; i++) psh += Z[2 * i] * Z[2 * i] + Z[2 * i + 1] * Z[2 * i + 1];
    this.shr.push(10 * Math.log10(psh / (SH1 - SH0 + 1) / bgr.p_shadow + 1e-12));
    this.slr.push(10 * Math.log10(psl / (SL1 - SL0 + 1) / bgr.p_shallow + 1e-12));
    this._advance(false);
  };
  Pass.prototype._smooth_at = function (raw, k, n) {
    let s = 0.0;
    for (let i = k - SMOOTH_H; i <= k + SMOOTH_H; i++) s += raw[Math.min(Math.max(i, 0), n - 1)];
    return s / (2 * SMOOTH_H + 1);
  };
  Pass.prototype._focus = function (k, n) {
    const Ire = this.Ire, Iim = this.Iim, N = this.N, ring = this.ring;
    Ire.fill(0); Iim.fill(0); N.fill(0);
    const T = this.det.taps, J = T.J, O = T.O, I0 = T.I0, FR = T.FR, PR = T.PR, PI = T.PI;
    for (let t = 0; t < T.n; t++) {
      const idx = k + O[t];
      if (idx < 0 || idx >= n) continue;
      const b = ((idx % RING) * NB + I0[t]) * 2, fr = FR[t], f0 = 1 - fr;
      const vr = ring[b] * f0 + ring[b + 2] * fr, vi = ring[b + 1] * f0 + ring[b + 3] * fr;
      const j = J[t];
      Ire[j] += vr * PR[t] - vi * PI[t];
      Iim[j] += vr * PI[t] + vi * PR[t];
      N[j] += Math.sqrt(vr * vr + vi * vi);
    }
    let jb = 0, ab = -1;
    for (let j = 0; j < NJ; j++) {
      const a = Math.sqrt(Ire[j] * Ire[j] + Iim[j] * Iim[j]);
      if (a > ab) { ab = a; jb = j; }
    }
    return [ab, ab / (N[jb] + 1e-9), RANGE_MM[R0_IDX[jb]]];
  };
  Pass.prototype._advance = function (flush) {
    const det = this.det, n = this.xs.length;
    let lim = flush ? n : n - SMOOTH_H;
    while (this.sh.length < lim) {
      const k = this.sh.length;
      this.sh.push(this._smooth_at(this.shr, k, n));
      this.sl.push(this._smooth_at(this.slr, k, n));
      const v = this.sh[k];
      det.vsh.push([this.xs[k], v, this.idx]); if (det.vsh.length > 6000) det.vsh.splice(0, 1000);
      if (v < -4.0) {
        if (this.run_start === null) { this.run_start = k; this.run_min = k; }
        else if (v < this.sh[this.run_min]) this.run_min = k;
        if (k - this.run_start > 400) {
          this.shadow_c.push(this.run_min); this._provisional(this.run_start, k, this.run_min); this.run_start = null;
        }
      } else if (this.run_start !== null) {
        this.shadow_c.push(this.run_min); this._provisional(this.run_start, k, this.run_min); this.run_start = null;
      }
    }
    if (flush && this.run_start !== null) {
      this.shadow_c.push(this.run_min); this._provisional(this.run_start, this.sh.length, this.run_min);
      this.run_start = null;
    }
    const C = det.cfg;
    lim = flush ? n : n - det.taps.hwmax;
    while (this.pt_raw.length < lim) {
      const k = this.pt_raw.length;
      const f = this._focus(k, n);
      const pr = 20 * Math.log10(f[0] + 1e-9);
      det.pt_hist.push(pr);
      if (det.pt_hist.length > PT_HIST) det.pt_hist.shift();
      this.pt_raw.push(pr);
      this.pt.push(pr - median(det.pt_hist));
      this.coh.push(f[1]);
      this.rpk.push(f[2]);
      det.vpt.push([this.xs[k], this.pt[k], f[1], this.idx]); if (det.vpt.length > 6000) det.vpt.splice(0, 1000);
    }
    const ns = this.pt_raw.length;
    const PW = C.peak_w;
    lim = flush ? ns : ns - PW;
    while (this.peak_checked < lim) {
      const k = this.peak_checked;
      const sc = this.coh[k] * (this.pt[k] > 3.0 ? 1 : 0);
      if (sc > 0.4) {
        let m = 0.0;
        for (let i = Math.max(0, k - PW); i < Math.min(ns, k + PW + 1); i++)
          m = Math.max(m, this.coh[i] * (this.pt[i] > 3.0 ? 1 : 0));
        if (sc === m) this.peak_c.push(k);
      }
      this.peak_checked++;
    }
    let S = this.peak_checked;
    if (this.run_start !== null) S = Math.min(S, this.run_start);
    else S = Math.min(S, this.sh.length);
    if (flush) S = n;
    const fu = this.final_upto;
    const nw = Array.from(new Set(this.shadow_c.filter(k => fu <= k && k < S)
                                  .concat(this.peak_c.filter(k => fu <= k && k < S)))).sort((a, b) => a - b);
    this.final = this.final.concat(nw);
    this.final_upto = Math.max(this.final_upto, S);
    this.shadow_c = this.shadow_c.filter(k => k >= S);
    this.peak_c = this.peak_c.filter(k => k >= S);
    while (this.final.length) {
      const f = this.final[0];
      const grp = this.final.filter(k => k - f < C.merge);
      if (!flush && f + C.merge > S) break;
      const last = grp[grp.length - 1], hi = last + C.win + 1;
      if (!flush && ns < hi + 3) break;
      this.final = this.final.slice(grp.length);
      this._decide(grp, flush ? n : null);
    }
    if (this.held.length) {
      const nxt = Math.min(this.final.length ? this.final[0] : S, S);
      const ready = h => flush || nxt > h.k + C.stud_nms + C.win;
      const rel = this.held.filter(ready);
      if (rel.length) {
        this.held = this.held.filter(h => !ready(h));
        const st = rel.filter(h => h.cls === 'STUD').sort((a, b) => a.smin - b.smin);
        for (const h of st) {
          if (!this.studs.some(x => Math.abs(h.x - x) < C.stud_nms)) { this.studs.push(h.x); this._out(h); }
        }
        for (const h of rel) if (h.cls !== 'STUD' && !this._near_stud(h.x)) this._out(h);
      }
    }
    // provisional calls the final stage did not confirm: retract
    if (this.prov.length) {
      const nxt = Math.min(this.final.length ? this.final[0] : S, S);
      const keep = [];
      for (const p of this.prov) {
        if (flush || nxt > p.k + PROV_LINK + C.merge) {
          if (!this.held.some(h => Math.abs(p.x - h.x) < PROV_LINK)) {
            det._emit(Object.assign({}, p, { cls: 'NONE' }), true);
            continue;
          }
        }
        keep.push(p);
      }
      this.prov = keep;
    }
  };
  Pass.prototype._near_stud = function (x) {
    const D = this.det.cfg.stud_nms;
    return this.studs.some(s => Math.abs(x - s) < D) ||
      this.held.some(h => h.cls === 'STUD' && Math.abs(x - h.x) < D);
  };
  Pass.prototype._out = function (f) {
    if (this.emitted.some(x => Math.abs(f.x - x) < 20.0)) return;
    this.emitted.push(f.x);
    let best = null;                                  // the provisional call this confirms / revises
    for (const p of this.prov)
      if (Math.abs(p.x - f.x) < PROV_LINK && (best === null || Math.abs(p.x - f.x) < Math.abs(best.x - f.x))) best = p;
    if (best !== null) { this.prov.splice(this.prov.indexOf(best), 1); f.id = best.id; }
    else f.id = this.det._new_id();
    this.det._emit(f, true);
  };
  // shadow-only call as soon as a shadow run ends: STUD if deep + wood echo, else PLASTIC
  Pass.prototype._provisional = function (a, b, km) {
    const det = this.det, C = det.cfg;
    if (!C.provisional) return;
    const sm = this.sh[km];
    if (sm >= det.rules.t_shadow || Math.abs(this.xs[km] - this.xs[0]) < EDGE_MM) return;
    const shal = maxOf(this.sl, Math.max(0, a - 10), b);
    let w6 = 0;
    for (let i = a; i < b; i++) if (this.sh[i] < -6.0) w6++;
    const st = shal > C.prov_shallow && sm < det.rules.t_stud_shadow && w6 >= C.prov_stud_w6;
    const x = this.xs[km];
    if (this.prov.some(p => p.cls === 'STUD' && Math.abs(x - p.x) < C.stud_nms) ||
        this.studs.some(s => Math.abs(x - s) < C.stud_nms)) return;
    const f = { cls: st ? 'STUD' : 'PLASTIC', x: x, k: km, smin: sm, w6: w6, shallow: shal,
                pt: NaN, coh: NaN, rpk: NaN, recov: NaN, dir: this.dir, id: det._new_id(), pass: this.idx };
    this.prov.push(f);
    det._emit(f, false);
  };
  Pass.prototype._decide = function (grp, nfin) {
    const det = this.det, sh = this.sh, n = sh.length, WIN = det.cfg.win;
    const lo = Math.max(0, grp[0] - WIN), hi = Math.min(n, grp[grp.length - 1] + WIN + 1);
    const ns = this.pt.length;
    let ks = lo;
    for (let i = lo; i < hi; i++) if (sh[i] < sh[ks]) ks = i;
    let kc = lo, best = -Infinity;
    for (let i = lo; i < Math.min(hi, ns); i++) {
      const v = this.coh[i] * (this.pt[i] > 0 ? 1 : 0);
      if (v > best) { best = v; kc = i; }
    }
    const L = minOf(sh, Math.max(0, kc - 35), Math.max(1, kc - 6));
    const R = kc + 6 < n ? minOf(sh, Math.min(n - 1, kc + 6), Math.min(n, kc + 36)) : L;
    let cs = 0, cn = 0;
    for (let i = Math.max(0, kc - 3); i < Math.min(sh.length, kc + 4); i++) { cs += sh[i]; cn++; }
    const ctr = cs / cn;
    let w6 = 0;
    for (let i = Math.max(0, ks - 45); i < Math.min(n, ks + 46); i++) if (sh[i] < -6.0) w6++;
    const f = { smin: sh[ks], w6: w6, shallow: maxOf(this.sl, lo, hi),
                pt: maxOf(this.pt, Math.max(0, kc - 3), Math.min(ns, kc + 4)),
                coh: this.coh[kc], rpk: this.rpk[kc], recov: ctr - Math.min(L, R) };
    const usec = f.coh > 0.4 && f.pt > 3;
    f.x = usec ? this.xs[kc] : this.xs[ks];
    f.k = usec ? kc : ks;
    const e0 = Math.abs(f.x - this.xs[0]);
    const e1 = nfin !== null ? Math.abs(this.xs[this.xs.length - 1] - f.x) : 1e9;
    if (Math.min(e0, e1) < EDGE_MM) return;
    const c = classify(f, det.rules);
    if (c === 'NONE') return;
    f.cls = c; f.pass = this.idx; f.dir = this.dir;
    if (c === 'STUD') {
      if (det.cfg.stud_hold) this.held.push(f);       // decided once nothing deeper can follow
      else if (!this.studs.some(x => Math.abs(f.x - x) < det.cfg.stud_nms)) { this.studs.push(f.x); this._out(f); }
      return;
    }
    if (this._near_stud(f.x)) return;
    const a = f.k + 1, b = Math.min(n, f.k + det.cfg.pipe_look);
    if (b > a && minOf(sh, a, b) < det.rules.t_stud_shadow && maxOf(this.sl, a, b) > det.rules.t_shallow)
      this.held.push(f);
    else this._out(f);
  };
  Pass.prototype.flush = function () {
    if (this.flushed) return;
    this.flushed = true;
    if (this.samp_x !== null) {
      const m = new Float64Array(2 * NR);
      for (let i = 0; i < 2 * NR; i++) m[i] = this.samp_z[i] / this.samp_n;
      this._sample(this.samp_x, m);
    }
    if (this.xs.length) this._advance(true);
  };

  function classify(f, R) {
    if (!(f.smin < R.t_shadow || (f.coh > R.t_coh && f.pt > R.t_pt))) return 'NONE';
    if (f.shallow > R.t_shallow && f.smin < R.t_stud_shadow && f.coh < R.t_stud_coh && f.w6 >= R.t_stud_w6) return 'STUD';
    if (f.pt > R.t_cu_pt && f.recov < R.t_cu_recov) return 'COPPER';
    return 'PLASTIC';
  }

  // ---- detector (one session)
  function Detector(opts) {
    this.scale = (opts && opts.mmPerCount) || 0.9817477042468102;
    this.rules = Object.assign({}, RULES, (opts && opts.rules) || {});
    this.cfg = Object.assign({}, CONFIG, (opts && opts.config) || {});
    this.taps = taps(this.cfg.hw_cap);
    this.reset();
  }
  Detector.prototype.reset = function () {
    this.e0 = null;
    this.bgr = new Background();
    this.pt_hist = [];
    this.passes_info = [];
    this.cur = null; this.npass = 0; this.dir = 0;
    this.held0 = []; this.x0 = null; this.ext = null; this.pending = [];
    this.out = []; this.nid = 0; this.x_now = 0.0;
    // display traces (v12): vsh [x, shadow dB, pass], vpt [x, focused echo dB over its running median, coh, pass]
    this.vsh = []; this.vpt = [];
    // live: x mm now, dir, shadow / shallow dB at the device (~5 mm behind), stud_now (stud shadow under the
    // device now), target_now (something blocking the beam), bg_cells (4 mm wall cells seen; < ~40 = still learning)
    this.live = { x: 0.0, dir: 0, shadow: 0.0, shallow: 0.0, stud_now: false, target_now: false, bg_cells: 0 };
  };
  Detector.prototype._new_id = function () { return ++this.nid; };
  Detector.prototype._emit = function (f, final) {
    const e = { cls: f.cls, x: f.x, pass: f.pass, dir: f.dir, smin: f.smin, w6: f.w6, shallow: f.shallow,
                pt: f.pt, coh: f.coh, rpk: f.rpk, recov: f.recov, id: f.id, final: final };
    e.x_now = this.x_now;
    e.enc2 = this.e0 + Math.round(e.x / this.scale);
    this.out.push(e);
  };
  Detector.prototype._new_pass = function (d) {
    if (this.cur !== null) this._finish_pass();
    this.cur = new Pass(this.npass, d, this);
    this.npass++;
  };
  Detector.prototype._finish_pass = function () {
    const p = this.cur;
    p.flush();
    if (p.xs.length) this.passes_info.push([p.idx, p.dir, Math.min(p.xs[0], p.xs[p.xs.length - 1]),
                                            Math.max(p.xs[0], p.xs[p.xs.length - 1])]);
  };
  Detector.prototype._track = function (z, x) {
    if (this.dir === 0) {
      if (this.x0 === null) this.x0 = x;
      this.held0.push([z, x]);
      if (this.held0.length > PEND_MAX) this.held0.shift();
      if (Math.abs(x - this.x0) > HYST) {
        this.dir = x > this.x0 ? 1 : -1;
        this._new_pass(this.dir);
        for (const h of this.held0) this.cur.add_frame(h[0], h[1]);
        this.ext = [z, x];
        this.held0 = [];
      }
      return;
    }
    if ((x - this.ext[1]) * this.dir > 0) {
      for (const h of this.pending) this.cur.add_frame(h[0], h[1]);
      this.cur.add_frame(z, x);
      this.ext = [z, x]; this.pending = [];
    } else if ((this.ext[1] - x) * this.dir > HYST) {
      const replay = [this.ext].concat(this.pending, [[z, x]]);
      this.dir = -this.dir;
      this._new_pass(this.dir);
      this.ext = replay[0]; this.pending = [];
      this.cur.add_frame(replay[0][0], replay[0][1]);
      for (let i = 1; i < replay.length; i++) this._track(replay[i][0], replay[i][1]);
    } else {
      this.pending.push([z, x]);
      if (this.pending.length > PEND_MAX) this.pending.shift();
    }
  };
  // iq: Int16Array(200) (I0, Q0, I1, Q1, ...), enc2: raw ENC2 count. Returns the events decided by this frame.
  Detector.prototype.frame = function (iq, enc2) {
    const z = new Float64Array(2 * NR);
    for (let i = 0; i < 2 * NR; i++) z[i] = iq[i];
    if (this.e0 === null) this.e0 = enc2;
    const x = (enc2 - this.e0) * this.scale;
    this.x_now = x;
    this.bgr.add(z, x);
    this._track(z, x);
    this._live(x);
    const out = this.out; this.out = [];
    return out;
  };
  Detector.prototype._live = function (x) {
    const p = this.cur, L = this.live;
    L.x = x; L.dir = this.dir; L.bg_cells = this.bgr.cells.size;
    if (p !== null && p.sh.length) {
      const s = p.sh[p.sh.length - 1], l = p.sl[p.sl.length - 1];
      L.shadow = s; L.shallow = l;
      let w = 0; for (let i = p.sh.length - 1; i >= 0 && p.sh[i] < -6.0; i--) w++;   // v12: width of the shadow so far
      L.stud_now = s < this.rules.t_stud_shadow && l > this.rules.t_shallow && w >= (this.rules.t_stud_w6 || 0);
      L.target_now = s < this.rules.t_shadow;
    }
  };
  // session over: flushes the open pass, returns its remaining events
  Detector.prototype.end = function () {
    if (this.cur === null && this.held0.length) return [];
    if (this.cur !== null) {
      for (const h of this.pending) this.cur.add_frame(h[0], h[1]);
      this.pending = [];
      this._finish_pass();
      this.cur = null;
      // frames can still come after end() (the phone calls it when the board's ring reads 0 %, i.e. < 1 % left):
      // track them from scratch as a new pass instead of feeding the closed one (cur === null threw a TypeError
      // on every later frame of the session)
      this.dir = 0; this.x0 = null; this.ext = null; this.held0 = [];
    }
    const out = this.out; this.out = [];
    return out;
  };

  // ---- 'G' stream decoder (collect.Stream + decode_record)
  function Decoder() { this.reset(); }
  Decoder.prototype.reset = function () {
    this.buf = new Uint8Array(0); this.seq = null; this.synced = false; this.resyncs = 0;
  };
  function cat(a, b) { const c = new Uint8Array(a.length + b.length); c.set(a, 0); c.set(b, a.length); return c; }
  // u8: one notification. Returns [{type:'C', code, sid, enc2}] or [{type:'F', session, counter, enc2, iq}, ...]
  Decoder.prototype.feed = function (u8) {
    const out = [];
    if (!u8.length) return out;
    const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
    if (u8[0] === 0x43 && u8.length >= 30) {
      out.push({ type: 'C', code: u8[1], sid: dv.getUint16(2, true), enc2: dv.getInt32(10, true) });
      return out;
    }
    if (u8[0] !== 0x47 || u8.length < 4) return out;
    const seq = u8[1], first = dv.getUint16(2, true);
    let payload = u8.subarray(4);
    if (this.seq === null || seq !== ((this.seq + 1) & 0xFF)) {
      if (this.seq !== null) this.resyncs++;
      this.synced = false;
    }
    this.seq = seq;
    if (!this.synced) {
      this.buf = new Uint8Array(0);
      if (first === 0xFFFF) return out;
      payload = payload.subarray(first);
      this.synced = true;
    }
    this.buf = cat(this.buf, payload);
    let off = 0;
    while (this.buf.length - off >= 17) {
      if (this.buf[off] !== 0xC1) { this.synced = false; this.resyncs++; off = this.buf.length; this.buf = new Uint8Array(0); break; }
      const n = (317 + 3 * this.buf[off + 16] + 3) & ~3;
      if (this.buf.length - off < n) break;
      out.push(decodeRecord(this.buf.subarray(off, off + n)));
      off += n;
    }
    if (off) this.buf = this.buf.slice(off);
    return out;
  };
  function decodeRecord(r) {
    const dv = new DataView(r.buffer, r.byteOffset, r.byteLength);
    const iq = new Int16Array(200), n = r[16];
    for (let p = 0; p < 100; p++) {
      const b0 = r[17 + 3 * p], b1 = r[18 + 3 * p], b2 = r[19 + 3 * p];
      const u0 = b0 | ((b1 & 0x0F) << 8), u1 = (b1 >> 4) | (b2 << 4);
      iq[2 * p] = u0 >= 2048 ? u0 - 4096 : u0;
      iq[2 * p + 1] = u1 >= 2048 ? u1 - 4096 : u1;
    }
    for (let k = 0; k < n; k++) iq[r[317 + 3 * k]] = dv.getInt16(318 + 3 * k, true);
    return { type: 'F', session: r[1], counter: dv.getUint32(2, true), enc2: dv.getInt32(6, true), iq: iq };
  }

  // ---- decode + detect, a new detector per session (session number in the frame records)

  // ---- v13: the board's simple threshold detector (app.c det_frame / det_bin_value, firmware pipe-1), for display.
  // Per 2 mm bin: near = mean power of points 5-19, far = points 60-99 (stud channel), back = points 40-99 (pipe channel).
  // Each channel value is 10 log10(far or back / near); 30 mm box mean; baseline = 70th percentile of the last 300 mm;
  // score = baseline - value (dB, up = far dropped and/or near rose). STUD on > 11 off < 6; PIPE open > 3.5, close < 2.0,
  // dropped if STUD fires while open (reported at close, at the peak). Also near / back alone (dB vs their 300 mm median).
  function SChan() { this.box = []; this.hist = []; this.s = 0; this.base = 0; }
  SChan.prototype.push = function (v, pct) {
    this.box.push(v); if (this.box.length > 15) this.box.shift();
    let s = 0; for (const b of this.box) s += b; s /= this.box.length;
    this.hist.push(s); if (this.hist.length > 150) this.hist.shift();
    const a = this.hist.slice().sort((x, y) => x - y), pos = pct * (a.length - 1), lo = Math.floor(pos), fr = pos - lo;
    let base = a[lo]; if (lo + 1 < a.length) base += fr * (a[lo + 1] - a[lo]);
    this.s = s; this.base = base; return base - s;
  };
  function Simple(mpc) { this.um = Math.round((mpc || 0.9817477042468102) * 1000); this.reset(); }
  Simple.prototype.reset = function () {
    this.e0 = null; this.bin = 0; this.n = 0; this.af = 0; this.an = 0; this.ab = 0; this.dir = 1;
    this.ch = [new SChan(), new SChan(), new SChan(), new SChan()];   // stud, pipe, near alone, back alone
    this.on = false; this.popen = false; this.pveto = false; this.ppk = 0; this.pxk = 0;
    this.tr = []; this.ev = [];   // tr: [x mm, near rise dB, back drop dB, stud score, pipe score]; ev: [cls, x, final]
  };
  Simple.prototype.frame = function (iq, e2) {
    if (this.e0 === null) { this.e0 = e2; this.bin = 0; }
    const um = (e2 - this.e0) * this.um;
    const b = um >= 0 ? Math.floor(um / 2000) : -Math.floor((-um + 1999) / 2000);
    if (b !== this.bin) {
      if (this.n > 0 && this.an > 0 && this.af > 0 && this.ab > 0) {
        const v = 10 * Math.log10(this.af / this.an), vb = 10 * Math.log10(this.ab / this.an);
        const ln = 10 * Math.log10(this.an / this.n), lb = 10 * Math.log10(this.ab / this.n);
        let steps = Math.min(50, Math.abs(b - this.bin)); this.dir = b > this.bin ? 1 : -1;
        for (let k = 0; k < steps; k++) this._value(b * 2, v, vb, ln, lb);
      }
      this.bin = b; this.af = this.an = this.ab = 0; this.n = 0;
    }
    let far = 0, near = 0, mid = 0;
    for (let i = 40; i < 60; i++) mid += iq[2 * i] * iq[2 * i] + iq[2 * i + 1] * iq[2 * i + 1];
    for (let i = 60; i < 100; i++) far += iq[2 * i] * iq[2 * i] + iq[2 * i + 1] * iq[2 * i + 1];
    for (let i = 5; i < 20; i++) near += iq[2 * i] * iq[2 * i] + iq[2 * i + 1] * iq[2 * i + 1];
    this.af += far / 40; this.an += near / 15; this.ab += (far + mid) / 60; this.n++;
  };
  Simple.prototype._value = function (x, v, vb, ln, lb) {
    const sc = this.ch[0].push(v, 0.7), ps = this.ch[1].push(vb, 0.7);
    const nr = -this.ch[2].push(ln, 0.5), bd = this.ch[3].push(lb, 0.5);
    if (!this.on && sc > 11) { this.on = true; this.ev.push(['STUD', x, true]); }
    else if (this.on && sc < 6) this.on = false;
    const xc = x - this.dir * 2 * (this.ch[1].box.length - 1) / 2;
    if (!this.popen && ps > 3.5) { this.popen = true; this.pveto = false; this.ppk = ps; this.pxk = xc; }
    if (this.popen) {
      if (ps > this.ppk) { this.ppk = ps; this.pxk = xc; }
      this.pveto = this.pveto || this.on;
      if (ps < 2.0) { this.popen = false; if (!this.pveto) this.ev.push(['PIPE', this.pxk, true]); }
    }
    this.tr.push([x, nr, bd, sc, ps]); if (this.tr.length > 6000) this.tr.splice(0, 1000);
    if (this.ev.length > 300) this.ev.shift();
  };

  function Runner(opts) { this.opts = opts || {}; this.reset(); }
  Runner.prototype.reset = function () {
    this.dec = new Decoder(); this.det = new Detector(this.opts); this.session = null; this.frames = 0; this.skipped = 0;
    this.simple = new Simple((this.opts && this.opts.mmPerCount) || 0.9817477042468102);
    this.live = this.det.live;
  };
  Runner.prototype.handle = function (u8) {
    let evs = [];
    for (const it of this.dec.feed(u8)) {
      if (it.type !== 'F') continue;
      if (it.session !== this.session) {
        if (this.session !== null) evs = evs.concat(this._tag(this.det.end()));
        this.det.reset(); this.simple.reset();
        this.session = it.session;
      }
      // guard: a frame more than 20 m from the previous one cannot be real (a garbled encoder count); the pass
      // would interpolate one cell per mm up to it and freeze the page for minutes. Real gaps (frames lost while
      // the ring was full) are far shorter and still go through.
      if (this.det.e0 !== null && Math.abs((it.enc2 - this.det.e0) * this.det.scale - this.det.x_now) > 20000) {
        this.skipped++; continue;
      }
      this.frames++;
      evs = evs.concat(this._tag(this.det.frame(it.iq, it.enc2)));
      this.simple.frame(it.iq, it.enc2);
    }
    this.live = this.det.live;
    return evs;
  };
  Runner.prototype._tag = function (evs) { for (const e of evs) e.session = this.session; return evs; };
  Runner.prototype.finish = function () {
    return this.session === null ? [] : this._tag(this.det.end());
  };

  return { Runner: Runner, Decoder: Decoder, Detector: Detector, Simple: Simple, classify: classify, RULES: RULES,
           CONFIG: CONFIG, CONFIG_OLD: CONFIG_OLD };
})();
