/* 問題採択ビューア — アプリ本体を端末に保存して、通信なしで開けるようにする */
var BUILD = 'b080f4e629';                   // 版。tools\build.py が書き換える（このファイル自体が変わることで、端末が確実に新しい版に気づく）
importScripts('sw-manifest.js');            // self.PRECACHE = { version, files }

var PREFIX = 'saitaku-';
var CACHE = PREFIX + self.PRECACHE.version;

self.addEventListener('install', function (event) {
  event.waitUntil((async function () {
    var cache = await caches.open(CACHE);
    var files = self.PRECACHE.files;
    for (var i = 0; i < files.length; i += 12) {
      await Promise.all(files.slice(i, i + 12).map(async function (url) {
        var res = await fetch(new Request(url, { cache: 'reload' }));
        if (!res.ok) throw new Error('取得できません: ' + url + ' (' + res.status + ')');
        // 転送（リダイレクト）の印が付いた応答は、Safari がページの表示に使わせないので包み直す
        var body = await res.blob();
        await cache.put(url, new Response(body, { status: 200, headers: res.headers }));
      }));
    }
    await self.skipWaiting();
  })());
});

self.addEventListener('activate', function (event) {
  event.waitUntil((async function () {
    var keys = await caches.keys();
    await Promise.all(keys.map(function (k) {
      return (k.indexOf(PREFIX) === 0 && k !== CACHE) ? caches.delete(k) : null;
    }));
    await self.clients.claim();
  })());
});

self.addEventListener('fetch', function (event) {
  var req = event.request;
  if (req.method !== 'GET') return;
  var url = new URL(req.url);
  if (url.origin !== self.location.origin) return;
  if (url.pathname.indexOf('/pdfs/') !== -1) return;       // PDF の配信は保存しない（端末の中に別に保存する）
  event.respondWith((async function () {
    var cache = await caches.open(CACHE);
    var hit = await cache.match(req, { ignoreSearch: true });
    if (hit) return hit;
    if (req.mode === 'navigate') {
      hit = (await cache.match('./')) || (await cache.match('index.html'));
      if (hit) return hit;
    }
    try {
      return await fetch(req);
    } catch (e) {
      return new Response('オフラインのため取得できません', { status: 503, headers: { 'Content-Type': 'text/plain; charset=utf-8' } });
    }
  })());
});
