// Studar live-mode decoder and plot state: a port of the --live path of ../collect.py
// (handle() for 'D' / 'W' / 'C' / 'K' packets and the /state snapshot it builds for phone_view.html).
// No DOM here, so it also runs headless for checks.
//
// Packets (notifications on the data characteristic, little-endian; layouts in ../../app.c):
//   'D' detector state per 2 mm ENC2 bin: x mm i16, far/near dB, baseline dB, score dB (i16 x100), tone u8,
//       [pipe-1+] pipe score dB i16 x100, state u8 (0 none, 1 pipe event open, 2 stud)
//   'W' log amplitude profile every 5th frame: 100 x u8 (dB x 2.5)
//   'C' event: code u8 (1 start, 2 press, 3 end, 4 stud on, 5 stud off, 6 pipe found: ENC2 = its peak), session u16, index u16,
//       counter u32, ENC2 i32, ENC1 i32, ms u32, queued u32, lost u32 (30 bytes)
//   'K' 1 Hz status: session active u8, session u16, queued u32, lost u32, ring fill u8, ENC2 i32, ...
// Other packet types are ignored.

var STUDAR = (function () {
  'use strict';
  const NUM_POINTS = 100;
  const WF_ROWS = 200;      // collect.py keeps 600 rows but only ever sends the last 200
  const TRACE_MAX = 4000;   // collect.py sends trace[-4000:]

  // numpy.percentile (linear interpolation) of an already sorted array
  function pctSorted(s, q) {
    const pos = q / 100 * (s.length - 1), lo = Math.floor(pos), fr = pos - lo;
    return lo + 1 < s.length ? s[lo] + fr * (s[lo + 1] - s[lo]) : s[lo];
  }

  // collect.pass_dirs: +1 / -1 per point, the rolling direction held through pauses
  // (kept exactly, including points at the very start that stay 0 until the first move)
  function passDirs(x) {
    const n = x.length, d = new Array(n);
    for (let i = 0; i < n; i++) d[i] = i ? Math.sign(x[i] - x[i - 1]) : 0;
    for (let i = 1; i < n; i++) if (d[i] === 0) d[i] = d[i - 1];
    if (n && d[0] === 0) { const nz = d.find(v => v !== 0); d[0] = nz !== undefined ? nz : 1; }
    return d;
  }

  function Live(opts) {
    this.ksync = !(opts && opts.ksync === false);   // follow the board's 'K' active flag (not in collect.py)
    this.reset();
  }
  Live.prototype.reset = function () {
    this.sessions = new Map();   // sid -> {sid, ended, startEnc2}
    this.cur = null;
    this.trace = [];             // [x mm, smoothed far/near dB, baseline dB, score dB]
    this.studs = [];             // [from mm, to mm] where the board beeped
    this.studOn = null;
    this.pipes = [];             // [x mm, peak dB, time ms] of confirmed pipes
    this.state = 0;
    this.wf = [];                // last WF_ROWS 'W' profiles (Uint8Array, value / 2.5 = dB)
    this.k = null;
  };
  Live.prototype.curSession = function () {
    return this.cur === null ? undefined : this.sessions.get(this.cur);
  };
  Live.prototype.newSession = function (sid) {
    const s = { sid: sid, ended: false, startEnc2: null };
    this.sessions.set(sid, s);
    this.cur = sid;
    return s;
  };

  // one notification (Uint8Array)
  Live.prototype.handle = function (u8) {
    if (!u8.length) return;
    const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength), typ = u8[0];
    if (typ === 0x44 && u8.length >= 10) {            // 'D'
      if (this.curSession() !== undefined) {
        const ps = u8.length >= 13 ? dv.getInt16(10, true) / 100 : NaN;
        this.state = u8.length >= 13 ? u8[12] : (u8[9] ? 2 : 0);
        this.trace.push([dv.getInt16(1, true), dv.getInt16(3, true) / 100, dv.getInt16(5, true) / 100,
                         dv.getInt16(7, true) / 100, ps]);
        if (this.trace.length > TRACE_MAX + 500) this.trace.splice(0, this.trace.length - TRACE_MAX);
      }
      return;
    }
    if (typ === 0x57 && u8.length >= 1 + NUM_POINTS) { // 'W'
      this.wf.push(u8.slice(1, 1 + NUM_POINTS));
      if (this.wf.length > WF_ROWS) this.wf.shift();
      return;
    }
    if (typ === 0x43 && u8.length >= 30) {            // 'C'
      const code = u8[1], sid = dv.getUint16(2, true), e2 = dv.getInt32(10, true);
      if (code === 1) {
        this.newSession(sid).startEnc2 = e2;
        this.trace = [];
        this.studs = []; this.studOn = null; this.pipes = [];
      }
      let s = this.sessions.get(sid);
      if (s === undefined) s = this.newSession(sid);   // joined mid-session
      if (code === 3) s.ended = true;
      if (sid === this.cur && s.startEnc2 !== null && (code === 4 || code === 5)) {
        const x = (e2 - s.startEnc2) * 0.982;
        if (code === 4) this.studOn = x;
        else if (this.studOn !== null) { this.studs.push([this.studOn, x]); this.studOn = null; }
      }
      if (sid === this.cur && s.startEnc2 !== null && code === 6) {
        this.pipes.push([(e2 - s.startEnc2) * 0.982, dv.getUint16(4, true) / 10, Date.now()]);
      }
      return;
    }
    if (typ === 0x4B && u8.length >= 17) {            // 'K'
      const active = u8[1] !== 0, sid = dv.getUint16(2, true);
      this.k = { active: active, sid: sid, fill: u8[12], enc2: dv.getInt32(13, true) };
      this.kt = Date.now();
      if (!this.ksync) return;
      // After a reconnect or reload the start / end events may have gone by: take the board's word
      // for whether a session runs, so START / STOP sends the right press.
      const s = this.curSession();
      if (active && !(s && s.sid === sid && !s.ended)) {
        const o = this.sessions.get(sid);
        if (o) { o.ended = false; this.cur = sid; } else this.newSession(sid);
      } else if (!active && s && s.sid === sid && !s.ended) {
        s.ended = true;
      }
    }
  };

  // the same content as collect.py's /state JSON (wf as bytes instead of base64)
  Live.prototype.snapshot = function () {
    const s = this.curSession(), tr = this.trace.length > TRACE_MAX ? this.trace.slice(-TRACE_MAX) : this.trace;
    const x = tr.map(t => t[0]);
    const snap = {
      stud: !!(s && this.studOn !== null && !s.ended),
      pipeOpen: !!(s && !s.ended && this.state === 1),
      pipeRecent: this.pipes.length > 0 && Date.now() - this.pipes[this.pipes.length - 1][2] < 2000,
      pipes: this.pipes.map(p => p[0]),
      active: !!(s && !s.ended),
      studs: this.studs.slice(),
      trace: { x: x, v: tr.map(t => t[1]), base: tr.map(t => t[2]), score: tr.map(t => t[3]), pscore: tr.map(t => t[4]),
               dir: tr.length ? passDirs(x) : [] },
      wf: null
    };
    if (this.studOn !== null && this.trace.length) snap.studs.push([this.studOn, this.trace[this.trace.length - 1][0]]);
    const n = this.wf.length;
    if (n) {
      // scale to 0-255 between the 2nd and 99.5th percentile of the window, as collect.py
      const all = new Uint8Array(n * NUM_POINTS);
      for (let i = 0; i < n; i++) all.set(this.wf[i], i * NUM_POINTS);
      const sorted = all.slice().sort();
      const lo = pctSorted(sorted, 2) / 2.5, hi = pctSorted(sorted, 99.5) / 2.5, sc = 255 / Math.max(hi - lo, 1e-6);
      const q = new Uint8Array(n * NUM_POINTS);
      for (let i = 0; i < q.length; i++) {
        const v = (all[i] / 2.5 - lo) * sc;
        q[i] = v <= 0 ? 0 : v >= 255 ? 255 : Math.floor(v);
      }
      snap.wf = { n: n, p: NUM_POINTS, q: q };
    }
    return snap;
  };

  return { Live: Live, passDirs: passDirs, NUM_POINTS: NUM_POINTS };
})();
