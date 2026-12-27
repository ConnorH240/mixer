// Keeps a copy of the mixer on the iPad so offline mode opens without internet.
const FILES = ["./mix.html", "./offline.js"];
self.addEventListener("install", e => e.waitUntil(caches.open("mixer").then(c => c.addAll(FILES))));
self.addEventListener("fetch", e => {
  if (e.request.method !== "GET") return;
  e.respondWith(fetch(e.request).then(r => {
    if (r.ok) { const copy = r.clone(); caches.open("mixer").then(c => c.put(e.request, copy)); }
    return r;
  }).catch(() => caches.match(e.request, { ignoreSearch: true })));
});
