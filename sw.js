// Offline cache for the studar phone page. Network first (always the latest version when online,
// bypassing the browser's HTTP cache); the cached copy is used only when the network fails.
// Bump VERSION when the file list changes.
const VERSION = 'studar-ble-14';
const FILES = ['./', 'index.html', 'studar.js', 'pipe_algo.js', 'manifest.webmanifest', 'icon.svg'];

self.addEventListener('install', e => {
  e.waitUntil(caches.open(VERSION).then(c => c.addAll(FILES.map(f => new Request(f, { cache: 'no-store' }))))
    .then(() => self.skipWaiting()));
});

self.addEventListener('activate', e => {
  e.waitUntil(caches.keys()
    .then(keys => Promise.all(keys.filter(k => k !== VERSION).map(k => caches.delete(k))))
    .then(() => self.clients.claim()));
});

self.addEventListener('fetch', e => {
  if (e.request.method !== 'GET') return;
  e.respondWith(caches.open(VERSION).then(async c => {
    try {
      const r = await fetch(e.request, { cache: 'no-store' });
      // one cache entry per file: the key drops the query (version.txt?t=<time> and ?v=N would otherwise add
      // a new entry on every update check, without bound); lookups below ignore the query anyway
      if (r && r.ok) { const k = new URL(e.request.url); k.search = ''; c.put(k.href, r.clone()).catch(() => {}); }
      return r;
    } catch (_) {
      return (await c.match(e.request, { ignoreSearch: true }))
          || (e.request.mode === 'navigate' ? await c.match('index.html') : undefined)
          || new Response('offline', { status: 503 });
    }
  }));
});
