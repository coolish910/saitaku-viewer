/* 問題採択ビューア — 問題の PDF に「誤り・日本語・説明不足」の印を付け、問題ごとに採用・不採用を決めるオフライン用ビューア */
(function () {
'use strict';

var APP_VERSION = '1.0.0';
var DB_NAME = 'saitaku-viewer';
var CACHE_PREFIX = 'saitaku-';
var CATS = {
  err:  { label: '誤り',     badge: '誤', color: '#d92d20',
          phrases: ['正解が違う', '計算・数値', '数式・符号', '選択肢', '図・表', '用語', '誤字'] },
  jp:   { label: '日本語',   badge: '日', color: '#1667d9',
          phrases: ['言い回しが不自然', '誤字・脱字', '問いが曖昧', '用語が不統一', '長い・くどい', '係り受けが分かりにくい'] },
  more: { label: '説明不足', badge: '足', color: '#12833b',
          phrases: ['導出が飛んでいる', '記号の定義がない', '前提が分からない', '誤答の理由が足りない', '図・例がほしい', '用語の説明がない'] }
};
var CAT_KEYS = ['err', 'jp', 'more'];
var DEC = { adopt: '採用', reject: '不採用' };
var DEC_PHRASES = ['正解が誤り', '問題文が不明確', '解説を直せば採用', '難しすぎる', '易しすぎる', '他の問題と重複', '数値を変えたい'];
var SHAPE_LABEL = { rect: '四角', ink: '手書き', pin: '点', page: 'ページ全体' };
var PAD = 8;            // スライドのまわりの余白（px）
var MAXPX = 9e6;        // 1 枚のキャンバスの上限（iOS の制限より十分小さく）
var CACHE_MAX = 5;      // 描いたページを覚えておく枚数

function $(id) { return document.getElementById(id); }
function clamp(v, a, b) { return Math.min(b, Math.max(a, v)); }
function esc(s) {
  return String(s == null ? '' : s).replace(/[&<>"']/g, function (c) {
    return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c];
  });
}
function uid() { return Date.now().toString(36) + Math.random().toString(36).slice(2, 8); }
function clone(o) { return JSON.parse(JSON.stringify(o)); }
function r4(v) { return Math.round(v * 10000) / 10000; }
function pad2(n) { return (n < 10 ? '0' : '') + n; }
function pad4(n) { return ('000' + n).slice(-4); }

/* ---------- 設定 ---------- */
var settings = { fingerDraw: true, memoOnAdd: false, safeFont: false, shape: 'rect', panel: false, advance: true,
                 lastDoc: null, changed: 0, exported: 0, readyToast: '' };
try {
  var saved = JSON.parse(localStorage.getItem('sv.settings') || '{}');
  for (var k in saved) { if (Object.prototype.hasOwnProperty.call(settings, k)) settings[k] = saved[k]; }
} catch (e) { /* 既定値のまま */ }
function saveSettings() { try { localStorage.setItem('sv.settings', JSON.stringify(settings)); } catch (e) { /* 容量不足など */ } }

/* ---------- IndexedDB ---------- */
var DB = (function () {
  var p = null;
  function open() {
    if (!p) {
      p = new Promise(function (res, rej) {
        var r;
        try { r = indexedDB.open(DB_NAME, 1); } catch (e) { rej(e); return; }
        r.onupgradeneeded = function () {
          var d = r.result;
          if (!d.objectStoreNames.contains('docs')) d.createObjectStore('docs', { keyPath: 'id' });
          if (!d.objectStoreNames.contains('files')) d.createObjectStore('files');
          if (!d.objectStoreNames.contains('marks')) d.createObjectStore('marks', { keyPath: 'id' });
          if (!d.objectStoreNames.contains('decisions')) d.createObjectStore('decisions', { keyPath: 'pid' });
        };
        r.onsuccess = function () { res(r.result); };
        r.onerror = function () { rej(r.error || new Error('保存領域を開けません')); };
        r.onblocked = function () { rej(new Error('保存領域が別の画面で使用中です')); };
      });
    }
    return p;
  }
  function run(store, mode, fn) {
    return open().then(function (d) {
      return new Promise(function (res, rej) {
        var t = d.transaction(store, mode), s = t.objectStore(store), rq;
        try { rq = fn(s); } catch (e) { rej(e); return; }
        t.oncomplete = function () { res(rq ? rq.result : undefined); };
        t.onerror = function () { rej(t.error || new Error('保存に失敗しました')); };
        t.onabort = function () { rej(t.error || new Error('保存に失敗しました（容量不足の可能性）')); };
      });
    });
  }
  return {
    get: function (s, key) { return run(s, 'readonly', function (o) { return o.get(key); }); },
    all: function (s) { return run(s, 'readonly', function (o) { return o.getAll(); }); },
    keys: function (s) { return run(s, 'readonly', function (o) { return o.getAllKeys(); }); },
    put: function (s, v, key) { return run(s, 'readwrite', function (o) { return key === undefined ? o.put(v) : o.put(v, key); }); },
    del: function (s, key) { return run(s, 'readwrite', function (o) { return o.delete(key); }); }
  };
})();

/* ---------- 状態 ---------- */
var S = {
  docs: [], marks: [], doc: null, pdf: null, pages: new Map(), textCache: new Map(),
  pageNo: 1, pageCount: 0, vp: null, fit: 1, zoom: 1, panX: 0, panY: 0, cssW: 0, cssH: 0,
  mode: 'view', sel: null, undo: [], seq: 0, cache: new Map(), mounted: null, tasks: {},
  seen: new Set(), listScope: 'page', listCat: 'all', sheetBefore: null, serverFiles: null,
  probs: [], dec: new Map(), probFilter: 'all', psheetPid: null
};
var app = $('app'), stage = $('stage'), pageEl = $('page'), cvwrap = $('cvwrap'), overlay = $('overlay'),
    ink = $('ink'), pagetags = $('pagetags'), sheet = $('sheet'), psheet = $('psheet');
var SVGNS = 'http://www.w3.org/2000/svg';

/* ---------- 小さな部品：通知・確認・処理中 ---------- */
var toastTimer = 0;
function toast(text, actions, ms) {
  $('toastText').textContent = text;
  var box = $('toastBtns');
  box.innerHTML = '';
  (actions || []).forEach(function (a) {
    var b = document.createElement('button');
    b.type = 'button';
    b.textContent = a.label;
    b.addEventListener('click', function () { hideToast(); a.fn(); });
    box.appendChild(b);
  });
  $('toast').style.bottom = (bottomChrome() + 14) + 'px';
  $('toast').hidden = false;
  clearTimeout(toastTimer);
  toastTimer = setTimeout(hideToast, ms || (actions && actions.length ? 5000 : 2600));
}
function hideToast() { $('toast').hidden = true; clearTimeout(toastTimer); }
function bottomChrome() { return ($('toolbar').offsetHeight || 0) + ($('decBot').offsetHeight || 0); }

function ask(text, okLabel) {
  return new Promise(function (res) {
    $('askText').textContent = text;
    $('askOk').textContent = okLabel || '実行';
    $('ovAsk').hidden = false;
    function done(v) {
      $('ovAsk').hidden = true;
      $('askOk').removeEventListener('click', yes);
      $('askCancel').removeEventListener('click', no);
      res(v);
    }
    function yes() { done(true); }
    function no() { done(false); }
    $('askOk').addEventListener('click', yes);
    $('askCancel').addEventListener('click', no);
  });
}
function busy(text) {
  if (text === false) { $('busy').hidden = true; return; }
  $('busyText').textContent = text;
  $('busy').hidden = false;
}
var loadingTimer = 0;
function showLoadingSoon(text) {
  clearTimeout(loadingTimer);
  loadingTimer = setTimeout(function () { $('loadingText').textContent = text || '読み込み中…'; $('loading').hidden = false; }, 280);
}
function hideLoading() { clearTimeout(loadingTimer); $('loading').hidden = true; }
function openOv(id) { $(id).hidden = false; }
function closeOv(id) { $(id).hidden = true; }
function anyOverlayOpen() {
  var ids = ['ovLib', 'ovJump', 'ovExport', 'ovMenu', 'ovProbs', 'ovAsk', 'busy'];
  for (var i = 0; i < ids.length; i++) { if (!$(ids[i]).hidden) return true; }
  return false;
}

/* ---------- pdf.js ---------- */
function pdfReady() { return typeof window.pdfjsLib !== 'undefined'; }
/* 部品の場所は「このページから見た完全な URL」で渡す。cmaps と standard_fonts は描画係（worker）が自分で取りに行くので、
   'lib/cmaps/' のような相対の書き方だと worker の場所（lib/）から数えられて lib/lib/cmaps/ を探してしまう */
var LIB = new URL('lib/', document.baseURI).href;
if (pdfReady()) { pdfjsLib.GlobalWorkerOptions.workerSrc = LIB + 'pdf.worker.min.js'; }
function loadPdf(buf) {
  return pdfjsLib.getDocument({
    data: new Uint8Array(buf),
    cMapUrl: LIB + 'cmaps/', cMapPacked: true,
    standardFontDataUrl: LIB + 'standard_fonts/',
    isEvalSupported: false,
    disableFontFace: !!settings.safeFont
  }).promise;
}
function readFile(file) {
  if (file.arrayBuffer) return file.arrayBuffer();
  return new Promise(function (res, rej) {
    var fr = new FileReader();
    fr.onload = function () { res(fr.result); };
    fr.onerror = function () { rej(fr.error); };
    fr.readAsArrayBuffer(file);
  });
}
function getPage(n) {
  if (!S.pages.has(n)) S.pages.set(n, S.pdf.getPage(n));
  return S.pages.get(n);
}

/* ---------- 問題の区切り（PDF のしおり「0061 L3-01-T07-003 型の名前」から読む） ---------- */
var PROB_RE = /^(\d{3,5})\s+([A-Za-z0-9][A-Za-z0-9_-]*)\s*(.*)$/;
async function readProblems(pdf) {
  var out = [];
  try {
    var ol = await pdf.getOutline();
    for (var i = 0; ol && i < ol.length; i++) {
      var m = PROB_RE.exec(String(ol[i].title || '').trim());
      if (!m) continue;
      var dest = ol[i].dest;
      if (typeof dest === 'string') dest = await pdf.getDestination(dest);
      if (!dest || dest[0] == null) continue;
      var idx = typeof dest[0] === 'number' ? dest[0] : await pdf.getPageIndex(dest[0]);
      out.push({ serial: parseInt(m[1], 10), pid: m[2], title: m[3] || '', page: idx + 1 });
    }
  } catch (e) { console.warn('しおりを読めません', e); }
  if (!out.length) {
    // しおりが無い PDF：ページの文字「通し番号 0061 L3-01-…」から探す
    for (var n = 1; n <= pdf.numPages; n++) {
      try {
        var page = await pdf.getPage(n);
        var tc = await page.getTextContent();
        var s = tc.items.map(function (it) { return it.str; }).join(' ');
        var m2 = /通し番号\s*(\d{3,5})\s*([A-Z][A-Za-z0-9]*-[A-Za-z0-9-]+)/.exec(s);
        if (m2 && !out.some(function (p) { return p.pid === m2[2]; })) out.push({ serial: parseInt(m2[1], 10), pid: m2[2], title: '', page: n });
        page.cleanup();
      } catch (e) { /* 読めないページは飛ばす */ }
    }
  }
  out.sort(function (a, b) { return a.page - b.page; });
  return out;
}

/* ---------- 文書の取り込み・開く・消す ---------- */
async function importBuffer(name, buf) {
  var pdf = await loadPdf(buf.slice(0));
  var fp = (pdf.fingerprints && pdf.fingerprints[0]) || pdf.fingerprint || 'nofp';
  var pages = pdf.numPages;
  var probs = [];
  try { probs = await readProblems(pdf); } catch (e) { console.warn(e); }
  try { await pdf.destroy(); } catch (e) { /* 無視 */ }
  var id = fp + '-' + buf.byteLength.toString(36) + '-' + pages;
  var meta = S.docs.filter(function (d) { return d.id === id; })[0];
  var isNew = !meta;
  if (isNew) meta = { id: id, name: name, pages: pages, size: buf.byteLength, added: Date.now(), last: 1, seen: [] };
  meta.name = name; meta.pages = pages; meta.size = buf.byteLength; meta.probs = probs;
  await DB.put('files', buf, id);
  await DB.put('docs', meta);
  if (isNew) S.docs.push(meta);
  return meta;
}
async function importFiles(fileList) {
  var files = Array.prototype.slice.call(fileList || []);
  if (!files.length) return;
  if (!pdfReady()) { toast('PDF を読む部品を読み込めませんでした。通信できる場所で開き直してください'); return; }
  var ok = 0, ng = [], first = null;
  for (var i = 0; i < files.length; i++) {
    var f = files[i];
    busy('取り込み中 ' + (i + 1) + ' / ' + files.length + '\n' + f.name);
    try {
      var buf = await readFile(f);
      var meta = await importBuffer(f.name, buf);
      if (!first) first = meta;
      ok++;
    } catch (e) {
      console.error(e);
      ng.push(f.name + (e && e.name === 'PasswordException' ? '（パスワード付き）' : ''));
    }
  }
  busy(false);
  renderLibrary();
  updateOfflineChip();
  if (ng.length) toast('取り込めなかった PDF：' + ng.join('、'), null, 6000);
  else toast(ok + ' 本の PDF を取り込みました');
  if (first && !S.doc) { closeOv('ovLib'); await openDoc(first.id); }
}
async function openDoc(id) {
  var meta = S.docs.filter(function (d) { return d.id === id; })[0];
  if (!meta) return;
  flushSheet(true);
  saveDocNow();
  var buf;
  try { buf = await DB.get('files', id); } catch (e) { buf = null; }
  if (!buf) { toast('この文書の PDF が端末にありません。「PDF を追加」で入れ直してください', null, 5000); return; }
  showLoadingSoon('PDF を開いています…');
  cancelTask('main'); cancelTask('pre');
  if (S.pdf) { try { await S.pdf.destroy(); } catch (e) { /* 無視 */ } }
  clearCache();
  S.pdf = null; S.pages = new Map(); S.textCache = new Map();
  try {
    S.pdf = await loadPdf(buf);
  } catch (e) {
    hideLoading();
    console.error(e);
    toast('この PDF を開けませんでした', null, 5000);
    return;
  }
  S.doc = meta;
  S.pageCount = S.pdf.numPages;
  S.seen = new Set(meta.seen || []);
  S.undo = [];
  if (!meta.probs) {
    try { meta.probs = await readProblems(S.pdf); DB.put('docs', meta).catch(function () { /* 無視 */ }); } catch (e) { meta.probs = []; }
  }
  S.probs = meta.probs || [];
  settings.lastDoc = id; saveSettings();
  app.classList.remove('noDoc');
  $('docTitle').textContent = meta.name.replace(/\.pdf$/i, '');
  await showPage(clamp(meta.last || 1, 1, S.pageCount));
  if (!S.probs.length) toast('この PDF には問題の区切り（しおり）がありません。印は付けられますが、採用・不採用は使えません', null, 6000);
}
function closeDoc() {
  cancelTask('main'); cancelTask('pre');
  if (S.pdf) { try { S.pdf.destroy(); } catch (e) { /* 無視 */ } }
  clearCache();
  S.pdf = null; S.doc = null; S.vp = null; S.pageCount = 0; S.pages = new Map(); S.probs = [];
  app.classList.add('noDoc');
  $('docTitle').textContent = '問題採択ビューア';
  closeSheet(); closePsheet();
}
async function deleteDoc(id) {
  var meta = S.docs.filter(function (d) { return d.id === id; })[0];
  if (!meta) return;
  var n = S.marks.filter(function (m) { return m.doc === id; }).length;
  var yes = await ask('「' + meta.name + '」をこの端末から消しますか？\n付けた印（' + n + ' 件）と採用・不採用は残り、書き出しにも入ります。同じ PDF を入れ直すと元どおり表示されます。', '消す');
  if (!yes) return;
  if (S.doc && S.doc.id === id) closeDoc();
  try { await DB.del('files', id); await DB.del('docs', id); } catch (e) { console.error(e); }
  S.docs = S.docs.filter(function (d) { return d.id !== id; });
  renderLibrary(); updateOfflineChip();
}

/* ---------- 文書の状態を保存（最後に見たページ・見たページ） ---------- */
var docTimer = 0;
function saveDocSoon() { clearTimeout(docTimer); docTimer = setTimeout(saveDocNow, 900); }
function saveDocNow() {
  clearTimeout(docTimer);
  if (!S.doc) return;
  S.doc.seen = Array.from(S.seen).sort(function (a, b) { return a - b; });
  S.doc.last = S.pageNo;
  DB.put('docs', S.doc).catch(function (e) { console.error(e); });
}
var seenTimer = 0;
function scheduleSeen(n, seq) {
  clearTimeout(seenTimer);
  seenTimer = setTimeout(function () {
    if (seq !== S.seq || !S.doc) return;
    if (!S.seen.has(n)) { S.seen.add(n); saveDocSoon(); }
  }, 1200);
}

/* ---------- 配置と描画 ---------- */
function isPortrait() { return window.matchMedia('(orientation: portrait)').matches; }
function dpr() { return Math.min(window.devicePixelRatio || 1, 3); }
/* 基本の大きさ：ページ全体が入る大きさ。ただし横長の画面（iPad を横にしたとき）では幅に合わせ、上下に動かして読む */
function baseFit(w, h) {
  var fw = (stage.clientWidth - 2 * PAD) / w, fh = (stage.clientHeight - 2 * PAD) / h;
  var fit = fw > fh * 1.25 ? Math.min(fw, fh * 2.6) : Math.min(fw, fh);
  return fit > 0 ? fit : 0.1;
}
function tallPage() { return S.cssH > stage.clientHeight - 2 * PAD + 1; }
function scaleFor(w, h, zoom) {
  var fit = baseFit(w, h);
  var sc = fit * zoom * dpr();
  var px = w * sc * h * sc;
  if (px > MAXPX) sc *= Math.sqrt(MAXPX / px);
  return Math.max(sc, 0.05);
}
function layout() {
  if (!S.vp) return;
  var sw = stage.clientWidth, sh = stage.clientHeight;
  var fit = baseFit(S.vp.w, S.vp.h);
  S.fit = fit;
  var w = S.vp.w * fit * S.zoom, h = S.vp.h * fit * S.zoom;
  var x = w <= sw - 2 * PAD + 0.5 ? (sw - w) / 2 : clamp(S.panX, sw - w - PAD, PAD);
  var y = h <= sh - 2 * PAD + 0.5 ? (sh - h) / 2 : clamp(S.panY, sh - h - PAD, PAD);
  S.panX = x; S.panY = y; S.cssW = w; S.cssH = h;
  pageEl.style.width = w + 'px';
  pageEl.style.height = h + 'px';
  pageEl.style.transform = 'translate(' + x + 'px,' + y + 'px)';
  $('btnFit').hidden = !(S.zoom > 1.01);
}
function freeCanvas(c) { if (c) { c.width = 0; c.height = 0; } }
function clearCache() {
  S.cache.forEach(function (c) { freeCanvas(c); });
  S.cache = new Map();
  S.mounted = null;
  while (cvwrap.firstChild) cvwrap.removeChild(cvwrap.firstChild);
}
function cachePut(key, c) {
  S.cache.set(key, c);
  while (S.cache.size > CACHE_MAX) {
    var victim = null;
    S.cache.forEach(function (v, kk) { if (victim === null && v !== S.mounted && kk !== key) victim = kk; });
    if (victim === null) break;
    freeCanvas(S.cache.get(victim));
    S.cache.delete(victim);
  }
}
function cachedForPage(n) {
  var hit = null;
  S.cache.forEach(function (v, kk) { if (kk.split('@')[0] === String(n)) hit = v; });
  return hit;
}
function mount(c) {
  if (S.mounted === c && c.parentNode === cvwrap) return;
  while (cvwrap.firstChild) cvwrap.removeChild(cvwrap.firstChild);
  cvwrap.appendChild(c);
  S.mounted = c;
}
/* 拡大して描いた大きな絵は、いま表示している 1 枚だけ残す（iPad のメモリを使い切らないため） */
function dropZoomed() {
  var drop = [];
  S.cache.forEach(function (v, kk) { if (v.kvZoomed && v !== S.mounted) drop.push(kk); });
  drop.forEach(function (kk) { freeCanvas(S.cache.get(kk)); S.cache.delete(kk); });
}
function cancelTask(kind) {
  var t = S.tasks[kind];
  if (t) { try { t.cancel(); } catch (e) { /* 無視 */ } }
  S.tasks[kind] = null;
}
async function renderCanvas(n, sc, kind) {
  var page = await getPage(n);
  var vp = page.getViewport({ scale: sc });
  var c = document.createElement('canvas');
  c.width = Math.max(1, Math.round(vp.width));
  c.height = Math.max(1, Math.round(vp.height));
  c.kvZoomed = kind === 'main' && S.zoom > 1.01;
  var ctx = c.getContext('2d', { alpha: false });
  var task = page.render({ canvasContext: ctx, viewport: vp });
  S.tasks[kind] = task;
  try {
    await task.promise;
  } catch (e) {
    freeCanvas(c);
    if (e && e.name === 'RenderingCancelledException') return null;
    throw e;
  } finally {
    if (S.tasks[kind] === task) S.tasks[kind] = null;
  }
  cachePut(n + '@' + sc.toFixed(3), c);
  return c;
}
async function paint(seq) {
  var n = S.pageNo;
  var sc = scaleFor(S.vp.w, S.vp.h, S.zoom);
  var key = n + '@' + sc.toFixed(3);
  var c = S.cache.get(key);
  if (c) { S.cache.delete(key); S.cache.set(key, c); mount(c); dropZoomed(); hideLoading(); return; }
  var alt = cachedForPage(n);
  if (alt) mount(alt);
  else { while (cvwrap.firstChild) cvwrap.removeChild(cvwrap.firstChild); S.mounted = null; showLoadingSoon(); }
  cancelTask('main');
  try {
    c = await renderCanvas(n, sc, 'main');
  } catch (e) {
    console.error(e);
    hideLoading();
    if (seq === S.seq) toast('このページを描けませんでした。メニューの「文字が化けるときの描画」を試してください', null, 5000);
    return;
  }
  if (!c) return;
  if (S.pageNo === n && S.pdf) { mount(c); dropZoomed(); hideLoading(); }
}
async function prerender(seq) {
  var around = [S.pageNo + 1, S.pageNo - 1];
  for (var i = 0; i < around.length; i++) {
    var n = around[i];
    if (seq !== S.seq || !S.pdf) return;
    if (n < 1 || n > S.pageCount) continue;
    try {
      var page = await getPage(n);
      var v = page.getViewport({ scale: 1 });
      var sc = scaleFor(v.width, v.height, 1);
      if (S.cache.has(n + '@' + sc.toFixed(3))) continue;
      if (seq !== S.seq) return;
      await renderCanvas(n, sc, 'pre');
    } catch (e) { /* 先読みの失敗は無視 */ }
  }
}
var repaintTimer = 0;
function repaintSoon() {
  clearTimeout(repaintTimer);
  repaintTimer = setTimeout(function () { if (S.pdf && S.vp) paint(S.seq); }, 200);
}
async function showPage(n) {
  if (!S.pdf) return;
  n = clamp(Math.round(n) || 1, 1, S.pageCount);
  flushSheet(true);
  S.pageNo = n; S.sel = null; S.zoom = 1; S.panX = 0; S.panY = 0;
  var seq = ++S.seq;
  cancelTask('pre');
  var page;
  try { page = await getPage(n); } catch (e) { console.error(e); hideLoading(); toast('このページを開けませんでした'); return; }
  if (seq !== S.seq) return;
  var v = page.getViewport({ scale: 1 });
  S.vp = { w: v.width, h: v.height };
  layout();
  updateChrome();
  renderMarks();
  renderList();
  await paint(seq);
  if (seq !== S.seq) return;
  saveDocSoon();
  scheduleSeen(n, seq);
  releaseFarPages(n);
  setTimeout(function () { if (seq === S.seq) prerender(seq); }, 120);
}
/* 離れたページが抱えている図やフォントを手放す（長く読み進めてもメモリが増え続けないように） */
function releaseFarPages(n) {
  var far = [];
  S.pages.forEach(function (p, key) { if (Math.abs(key - n) > 2) far.push(key); });
  far.forEach(function (key) {
    var p = S.pages.get(key);
    S.pages.delete(key);
    S.textCache.delete(key);
    p.then(function (page) { try { page.cleanup(); } catch (e) { /* 描画中なら次の機会に */ } }).catch(function () { /* 無視 */ });
  });
}
function nextPage() { if (S.pdf && S.pageNo < S.pageCount) showPage(S.pageNo + 1); }
function prevPage() { if (S.pdf && S.pageNo > 1) showPage(S.pageNo - 1); }
function zoomAt(z, cx, cy) {
  if (!S.vp) return;
  var sr = stage.getBoundingClientRect();
  var fx = (cx - sr.left - S.panX) / S.cssW, fy = (cy - sr.top - S.panY) / S.cssH;
  S.zoom = clamp(z, 1, 6);
  var w = S.vp.w * S.fit * S.zoom, h = S.vp.h * S.fit * S.zoom;
  S.panX = (cx - sr.left) - fx * w;
  S.panY = (cy - sr.top) - fy * h;
  layout();
}

/* ---------- 上下の帯の表示 ---------- */
function docMarks() { return S.doc ? S.marks.filter(function (m) { return m.doc === S.doc.id; }) : []; }
function pageMarks(n) { return docMarks().filter(function (m) { return m.page === n; }); }
function updateChrome() {
  if (S.doc) $('btnPage').textContent = S.pageNo + ' / ' + S.pageCount;
  $('btnPrev').disabled = !S.pdf || S.pageNo <= 1;
  $('btnNext').disabled = !S.pdf || S.pageNo >= S.pageCount;
  $('cntAll').textContent = docMarks().length;
  $('expDot').hidden = !(S.marks.length && settings.changed > settings.exported);
  ['view', 'err', 'jp', 'more'].forEach(function (m) { app.classList.toggle('mode-' + m, S.mode === m); });
  var tools = document.querySelectorAll('#tools .tool');
  for (var i = 0; i < tools.length; i++) tools[i].classList.toggle('on', tools[i].getAttribute('data-mode') === S.mode);
  $('lblShape').textContent = SHAPE_LABEL[settings.shape];
  $('icShape').innerHTML = settings.shape === 'ink'
    ? '<path d="M3 16c3-9 5 5 8-3s4 4 9-4"/>'
    : '<rect x="4" y="6" width="16" height="12" rx="1.5"/>';
  $('btnWhole').disabled = S.mode === 'view';
  app.classList.toggle('panelOpen', !!settings.panel);
  updateDecBar();
}
function setMode(m) {
  S.mode = m;
  updateChrome();
}

/* ---------- 問題と採用・不採用 ---------- */
function probAt(n) {
  var cur = null;
  for (var i = 0; i < S.probs.length; i++) { if (S.probs[i].page <= n) cur = S.probs[i]; else break; }
  return cur;
}
function curProb() { return S.doc ? probAt(S.pageNo) : null; }
function probIndex(p) { return p ? S.probs.indexOf(p) : -1; }
function probEnd(p) {
  var i = probIndex(p);
  return i >= 0 && i + 1 < S.probs.length ? S.probs[i + 1].page - 1 : S.pageCount;
}
function probLabel(p) { return pad4(p.serial) + ' ' + p.pid; }
function markPid(m) { return m.pid || (S.doc && m.doc === S.doc.id ? (probAt(m.page) || {}).pid : null) || null; }
function decOf(pid) { var r = S.dec.get(pid); return r ? r.decision || '' : ''; }
function decCounts(probs) {
  var c = { adopt: 0, reject: 0, none: 0 };
  (probs || []).forEach(function (p) { c[decOf(p.pid) || 'none']++; });
  return c;
}
var decBackupTimer = 0;
function persistDec(rec) {
  if (rec.decision || rec.note) DB.put('decisions', rec).catch(function (e) { console.error(e); toast('採用・不採用を保存できませんでした。空き容量を確認してください', null, 6000); });
  else DB.del('decisions', rec.pid).catch(function (e) { console.error(e); });
  clearTimeout(decBackupTimer);
  decBackupTimer = setTimeout(function () {
    try { localStorage.setItem('sv.decBackup', JSON.stringify(Array.from(S.dec.values()))); } catch (e) { /* 容量不足は無視（本体は IndexedDB） */ }
  }, 600);
}
function setDec(p, patch, noUndo) {
  var before = S.dec.get(p.pid) || null;
  var rec = before ? clone(before) : { pid: p.pid, serial: p.serial, title: p.title, decision: '', note: '' };
  if (S.doc) { rec.doc = S.doc.id; rec.docName = S.doc.name; }
  for (var k in patch) rec[k] = patch[k];
  rec.updated = Date.now();
  if (rec.decision || rec.note) S.dec.set(p.pid, rec); else S.dec.delete(p.pid);
  persistDec(rec);
  if (!noUndo) pushUndo({ t: 'dec', pid: p.pid, before: before ? clone(before) : null, doc: S.doc ? S.doc.id : null, page: S.pageNo });
  touched();
  return rec;
}
function restoreDec(pid, before) {
  if (before) { before.updated = Date.now(); S.dec.set(pid, before); persistDec(before); }
  else { S.dec.delete(pid); persistDec({ pid: pid, decision: '', note: '' }); }
  touched();
}
function nextDoc() {
  if (!S.doc) return null;
  var ds = S.docs.slice().sort(natCmp);
  for (var i = 0; i < ds.length; i++) { if (ds[i].id === S.doc.id) return ds[i + 1] || null; }
  return null;
}
function lastProbToast(prefix, extra) {
  var nd = nextDoc();
  var acts = (extra || []).slice();
  if (nd) acts.push({ label: '次の PDF', fn: function () { openDoc(nd.id); } });
  toast(prefix + '（この PDF の最後の問題です）', acts, 6000);
}
function decide(kind) {
  var p = curProb();
  if (!p) { toast(S.probs.length ? 'このページは最初の問題より前のページです' : 'この PDF には問題の区切りがありません'); return; }
  flushSheet(true); flushPsheet();
  var now = decOf(p.pid) === kind ? '' : kind;
  setDec(p, { decision: now });
  updateChrome();
  if (!psheet.hidden) closePsheet();
  var undoBtn = { label: '取消', fn: undo };
  if (!now) { toast(pad4(p.serial) + ' を未判定に戻しました', [undoBtn], 4000); return; }
  var msg = pad4(p.serial) + ' を「' + DEC[now] + '」にしました';
  if (settings.advance) {
    var nx = S.probs[probIndex(p) + 1];
    if (nx) { showPage(nx.page); toast(msg + ' → 次の問題', [undoBtn], 4000); }
    else lastProbToast(msg, [undoBtn]);
    return;
  }
  toast(msg, [undoBtn], 3500);
}
function gotoProb(delta) {
  var p = curProb();
  var i = probIndex(p);
  if (i < 0) { if (S.probs.length && delta > 0) showPage(S.probs[0].page); return; }
  var q = S.probs[i + delta];
  if (q) { showPage(q.page); return; }
  if (delta > 0) lastProbToast('次の問題はありません');
  else toast('この PDF の最初の問題です');
}
function gotoUndecided() {
  var p = curProb(), start = Math.max(0, probIndex(p));
  for (var k = 0; k < S.probs.length; k++) {
    var q = S.probs[(start + k) % S.probs.length];
    if (!decOf(q.pid)) { closeOv('ovProbs'); showPage(q.page); return; }
  }
  toast('この PDF の問題はすべて判定済みです');
}
function updateDecBar() {
  var p = curProb();
  var d = p ? decOf(p.pid) : '';
  var rec = p ? S.dec.get(p.pid) : null;
  ['decTop', 'decBot'].forEach(function (id) {
    var bar = $(id);
    bar.classList.toggle('dec-adopt', d === 'adopt');
    bar.classList.toggle('dec-reject', d === 'reject');
    var bs = bar.querySelectorAll('[data-dec]');
    for (var i = 0; i < bs.length; i++) {
      bs[i].classList.toggle('on', bs[i].getAttribute('data-dec') === d);
      bs[i].disabled = !p;
    }
  });
  var c = decCounts(S.probs), idx = probIndex(p);
  if (p) {
    $('piNo').textContent = pad4(p.serial);
    $('piId').textContent = p.pid;
    $('piPg').textContent = (S.pageNo - p.page + 1) + ' / ' + (probEnd(p) - p.page + 1) + ' ページ';
    $('piProg').textContent = (idx + 1) + ' / ' + S.probs.length + ' 問目・判定済み ' + (c.adopt + c.reject);
    $('piTitle').textContent = p.title || '';
  } else {
    $('piNo').textContent = '—';
    $('piId').textContent = S.probs.length ? '最初の問題より前のページ' : '問題の区切りなし';
    $('piPg').textContent = '';
    $('piProg').textContent = '';
    $('piTitle').textContent = S.probs.length ? '' : 'しおり付きの iPad 用 PDF を開くと、問題ごとに採用・不採用を付けられます';
  }
  $('piState').textContent = d ? DEC[d] : '未判定';
  $('piState').className = 'pst ' + (d || 'none');
  $('piState').hidden = !p;
  $('btnMemoTop').classList.toggle('has', !!(rec && rec.note));
  $('btnMemoTop').disabled = !p;
  $('btnPrevProb').disabled = !p || idx <= 0;
  $('btnNextProb').disabled = !S.probs.length;
  if (S.psheetPid && (!p || p.pid !== S.psheetPid)) closePsheet();
}

/* 問題ごとのメモ（採用・不採用の理由） */
function openPsheet() {
  var p = curProb();
  if (!p) return;
  if (!psheet.hidden && S.psheetPid === p.pid) { closePsheet(); return; }
  closeSheet();
  hideToast();
  S.psheetPid = p.pid;
  var rec = S.dec.get(p.pid);
  $('psTitle').textContent = probLabel(p) + ' のメモ';
  $('psNote').value = (rec && rec.note) || '';
  $('psPhrases').innerHTML = DEC_PHRASES.map(function (t) { return '<button type="button">' + esc(t) + '</button>'; }).join('');
  psheet.hidden = false;
  placeSheet();
  try { $('psNote').focus(); } catch (e) { /* 無視 */ }
}
function flushPsheet() {
  if (psheet.hidden || !S.psheetPid) return;
  var p = S.probs.filter(function (x) { return x.pid === S.psheetPid; })[0];
  if (!p) return;
  var v = $('psNote').value.replace(/\s+$/, '');
  var rec = S.dec.get(p.pid);
  if (v !== ((rec && rec.note) || '')) setDec(p, { note: v }, true);
}
function closePsheet() {
  flushPsheet();
  if (!psheet.hidden) { psheet.hidden = true; try { $('psNote').blur(); } catch (e) { /* 無視 */ } }
  S.psheetPid = null;
  var p = curProb(), rec = p ? S.dec.get(p.pid) : null;
  $('btnMemoTop').classList.toggle('has', !!(rec && rec.note));
}

/* 問題の一覧 */
function markCountsByPid() {
  var out = {};
  docMarks().forEach(function (m) {
    var pid = markPid(m);
    if (!pid) return;
    if (!out[pid]) out[pid] = { err: 0, jp: 0, more: 0, all: 0 };
    out[pid][m.cat] = (out[pid][m.cat] || 0) + 1;
    out[pid].all++;
  });
  return out;
}
function renderProbList() {
  var c = decCounts(S.probs), mc = markCountsByPid();
  var nMarked = S.probs.filter(function (p) { return mc[p.pid]; }).length;
  var f = S.probFilter;
  var chips = [['all', 'すべて ' + S.probs.length], ['none', '未判定 ' + c.none], ['adopt', '採用 ' + c.adopt], ['reject', '不採用 ' + c.reject], ['marked', '印あり ' + nMarked]];
  $('probFilters').innerHTML = chips.map(function (x) {
    return '<button type="button" class="fchip pf-' + x[0] + (f === x[0] ? ' on' : '') + '" data-f="' + x[0] + '">' + x[1] + '</button>';
  }).join('');
  $('probSummary').textContent = S.doc ? S.doc.name.replace(/\.pdf$/i, '') + '：' + S.probs.length + ' 問（採用 ' + c.adopt + '・不採用 ' + c.reject + '・未判定 ' + c.none + '）' : '';
  var cur = curProb();
  var list = S.probs.filter(function (p) {
    var d = decOf(p.pid);
    return f === 'all' || (f === 'none' && !d) || f === d || (f === 'marked' && mc[p.pid]);
  });
  if (!list.length) { $('probList').innerHTML = '<div class="listEmpty">該当する問題はありません。</div>'; return; }
  var html = '';
  list.forEach(function (p) {
    var d = decOf(p.pid), rec = S.dec.get(p.pid), m = mc[p.pid];
    var cnt = '';
    if (m) CAT_KEYS.forEach(function (k) { if (m[k]) cnt += '<span class="cnt cat-' + k + '"><i></i>' + m[k] + '</span>'; });
    html += '<button type="button" class="pli' + (cur && cur.pid === p.pid ? ' sel' : '') + '" data-page="' + p.page + '">' +
      '<span class="pst ' + (d || 'none') + '">' + (d ? DEC[d] : '未判定') + '</span>' +
      '<span class="m"><span class="t"><b>' + pad4(p.serial) + '</b> ' + esc(p.pid) + (cnt ? ' <span class="cnts">' + cnt + '</span>' : '') + '</span>' +
      '<span class="s">' + esc(p.title) + (rec && rec.note ? ' ・ メモ：' + esc(rec.note) : '') + '</span></span></button>';
  });
  $('probList').innerHTML = html;
}
function openProbs() {
  if (!S.doc) return;
  flushSheet(true); closePsheet();
  renderProbList();
  openOv('ovProbs');
  var sel = $('probList').querySelector('.pli.sel');
  if (sel && sel.scrollIntoView) sel.scrollIntoView({ block: 'center' });
}

/* ---------- 印を描く ---------- */
function posWord(m) {
  if (m.shape === 'page') return 'ページ全体';
  var cx = m.x + (m.w || 0) / 2, cy = m.y + (m.h || 0) / 2;
  var col = cx < 1 / 3 ? '左' : (cx < 2 / 3 ? '' : '右');
  var row = cy < 1 / 3 ? '上' : (cy < 2 / 3 ? '' : '下');
  return (col + row) || '中央';
}
function inkPath(pts) {
  var d = '';
  for (var i = 0; i + 1 < pts.length; i += 2) d += (i ? 'L' : 'M') + pts[i] + ' ' + pts[i + 1];
  return d;
}
function el(tag, cls, text) {
  var e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text != null) e.textContent = text;
  return e;
}
function renderMarks() {
  var old = overlay.querySelectorAll('.mk');
  for (var i = 0; i < old.length; i++) old[i].parentNode.removeChild(old[i]);
  while (ink.firstChild) ink.removeChild(ink.firstChild);
  if (!S.doc) return;
  var ms = pageMarks(S.pageNo).slice().sort(function (a, b) { return (b.w || 0) * (b.h || 0) - (a.w || 0) * (a.h || 0); });
  ms.forEach(function (m) {
    var cat = CATS[m.cat] || CATS.err;
    var sel = m.id === S.sel ? ' sel' : '';
    var node;
    if (m.shape === 'rect') {
      node = el('div', 'mk mk-rect cat-' + m.cat + sel);
      node.style.left = (m.x * 100) + '%'; node.style.top = (m.y * 100) + '%';
      node.style.width = (m.w * 100) + '%'; node.style.height = (m.h * 100) + '%';
      node.appendChild(el('span', 'bd', cat.badge));
    } else if (m.shape === 'pin') {
      node = el('div', 'mk mk-pin cat-' + m.cat + sel);
      node.style.left = (m.x * 100) + '%'; node.style.top = (m.y * 100) + '%';
      node.appendChild(el('span', 'bd', cat.badge));
    } else if (m.shape === 'ink') {
      var d = inkPath(m.pts || []);
      var vis = document.createElementNS(SVGNS, 'path');
      vis.setAttribute('d', d); vis.setAttribute('class', 'vis' + sel); vis.setAttribute('stroke', cat.color);
      ink.appendChild(vis);
      var hit = document.createElementNS(SVGNS, 'path');
      hit.setAttribute('d', d); hit.setAttribute('class', 'hit'); hit.setAttribute('data-mark', m.id);
      ink.appendChild(hit);
      node = el('div', 'mk mk-badge cat-' + m.cat + sel, cat.badge);
      node.style.left = (m.x * 100) + '%'; node.style.top = (m.y * 100) + '%';
    } else {
      node = el('div', 'mk mk-page cat-' + m.cat + sel, cat.badge + ' 全体');
    }
    node.setAttribute('data-mark', m.id);
    if (m.note) node.appendChild(el('i', 'nt'));
    if (m.shape === 'page') pagetags.appendChild(node); else overlay.appendChild(node);
  });
}
var previewEl = null, previewPath = null;
function clearPreview() {
  if (previewEl && previewEl.parentNode) previewEl.parentNode.removeChild(previewEl);
  if (previewPath && previewPath.parentNode) previewPath.parentNode.removeChild(previewPath);
  previewEl = null; previewPath = null;
}
function drawPreview(g) {
  if (settings.shape === 'ink') {
    if (!previewPath) {
      previewPath = document.createElementNS(SVGNS, 'path');
      previewPath.setAttribute('class', 'vis');
      previewPath.setAttribute('stroke', CATS[S.mode].color);
      ink.appendChild(previewPath);
    }
    var flat = [];
    g.pts.forEach(function (p) { flat.push(r4(p.x), r4(p.y)); });
    previewPath.setAttribute('d', inkPath(flat));
  } else {
    if (!previewEl) { previewEl = el('div', 'mk mk-rect preview cat-' + S.mode); overlay.appendChild(previewEl); }
    var a = g.pts[0], b = g.cur;
    previewEl.style.left = (Math.min(a.x, b.x) * 100) + '%';
    previewEl.style.top = (Math.min(a.y, b.y) * 100) + '%';
    previewEl.style.width = (Math.abs(a.x - b.x) * 100) + '%';
    previewEl.style.height = (Math.abs(a.y - b.y) * 100) + '%';
  }
}

/* ---------- 印のデータ操作 ---------- */
var backupTimer = 0;
function touched() {
  settings.changed = Date.now(); saveSettings();
  clearTimeout(backupTimer);
  backupTimer = setTimeout(function () {
    try { localStorage.setItem('sv.marksBackup', JSON.stringify(S.marks)); } catch (e) { /* 容量不足は無視（本体は IndexedDB） */ }
  }, 600);
}
function refresh() { renderMarks(); renderList(); updateChrome(); }
function persist(m) { DB.put('marks', m).catch(function (e) { console.error(e); toast('印を保存できませんでした。空き容量を確認してください', null, 6000); }); }
function pushUndo(u) { S.undo.push(u); if (S.undo.length > 60) S.undo.shift(); }
function findMark(id) { return S.marks.filter(function (m) { return m.id === id; })[0] || null; }
function addMark(m, noUndo) {
  S.marks.push(m);
  persist(m);
  if (!noUndo) pushUndo({ t: 'add', m: clone(m) });
  touched();
}
function removeMark(id, noUndo) {
  var m = findMark(id);
  if (!m) return null;
  S.marks = S.marks.filter(function (x) { return x.id !== id; });
  DB.del('marks', id).catch(function (e) { console.error(e); });
  if (!noUndo) pushUndo({ t: 'del', m: clone(m) });
  if (S.sel === id) S.sel = null;
  touched();
  return m;
}
function replaceMark(m) {
  S.marks = S.marks.map(function (x) { return x.id === m.id ? m : x; });
  persist(m);
  touched();
}
function undo() {
  flushSheet(true); flushPsheet();
  var u = S.undo.pop();
  if (!u) { toast('取り消す操作はありません'); return; }
  if (u.t === 'dec') {
    restoreDec(u.pid, u.before);
    var b = u.before && u.before.decision;
    var word = '採用・不採用を元に戻しました（' + (b ? DEC[b] : '未判定') + '）';
    var here = curProb();
    if (S.doc && u.doc === S.doc.id && (!here || here.pid !== u.pid)) { showPage(u.page); toast(word); }
    else { updateChrome(); toast(word); }
    return;
  }
  var m = u.t === 'upd' ? u.before : u.m;
  if (u.t === 'add') removeMark(m.id, true);
  else if (u.t === 'del') addMark(m, true);
  else replaceMark(clone(m));
  var word = u.t === 'add' ? '印を取り消しました' : (u.t === 'del' ? '消した印を戻しました' : '変更を元に戻しました');
  if (S.doc && m.doc === S.doc.id && m.page !== S.pageNo) { showPage(m.page); toast('p.' + m.page + ' の' + word); }
  else { S.sel = null; refresh(); toast(word); }
}
function createMark(shape, geo) {
  if (!S.doc || S.mode === 'view') return null;
  var now = Date.now(), p = curProb();
  var m = { id: uid(), doc: S.doc.id, docName: S.doc.name, page: S.pageNo, cat: S.mode, shape: shape,
            x: r4(geo.x), y: r4(geo.y), w: r4(geo.w || 0), h: r4(geo.h || 0), note: '', text: '', title: '',
            created: now, updated: now };
  if (p) { m.pid = p.pid; m.serial = p.serial; m.title = probLabel(p) + (p.title ? ' ' + p.title : ''); m.ppage = S.pageNo - p.page + 1; }
  if (geo.pts) m.pts = geo.pts;
  addMark(m);
  S.sel = m.id;
  refresh();
  attachContext(m);
  if (settings.memoOnAdd) openMark(m.id, true);
  else toast('「' + CATS[m.cat].label + '」の印を付けました', [
    { label: 'メモを書く', fn: function () { openMark(m.id, true); } },
    { label: '取消', fn: undo }
  ], 4200);
  return m;
}

/* ---------- 印の下の文字とスライドの題（書き出しを読みやすくするため） ---------- */
async function pageItems(n) {
  if (S.textCache.has(n)) return S.textCache.get(n);
  var page = await getPage(n);
  var tc = await page.getTextContent();
  var v = page.getViewport({ scale: 1 });
  var out = [];
  tc.items.forEach(function (it) {
    if (!it.str || !it.str.trim()) return;
    // 数式用の文字（𝐸 など）は普通の文字に直し、PowerPoint が記号に割り当てた無関係の文字は捨てる
    var str = (it.str.normalize ? it.str.normalize('NFKC') : it.str).replace(/[඀-෿-]/g, '');
    if (!str.trim()) return;
    var tr = it.transform;
    var fh = Math.hypot(tr[2], tr[3]) || it.height || 0;
    var p0 = v.convertToViewportPoint(tr[4], tr[5]);
    var p1 = v.convertToViewportPoint(tr[4] + (it.width || 0), tr[5] + fh);
    out.push({ s: str,
               x0: Math.min(p0[0], p1[0]) / v.width, x1: Math.max(p0[0], p1[0]) / v.width,
               y0: Math.min(p0[1], p1[1]) / v.height, y1: Math.max(p0[1], p1[1]) / v.height });
  });
  S.textCache.set(n, out);
  return out;
}
function joinItems(items) {
  var its = items.slice().sort(function (a, b) { return (a.y0 + a.y1) - (b.y0 + b.y1); });
  var lines = [];
  its.forEach(function (it) {
    var yc = (it.y0 + it.y1) / 2, h = it.y1 - it.y0;
    var line = lines.length ? lines[lines.length - 1] : null;
    if (line && Math.abs(yc - line.yc) < Math.max(h, line.h) * 0.6) line.items.push(it);
    else lines.push({ yc: yc, h: h, items: [it] });
  });
  return lines.map(function (ln) {
    ln.items.sort(function (a, b) { return a.x0 - b.x0; });
    var s = '', prev = null;
    ln.items.forEach(function (it) {
      if (prev && it.x0 - prev.x1 > ln.h * 0.35) s += ' ';
      s += it.s;
      prev = it;
    });
    return s.replace(/\s+/g, ' ').trim();
  }).filter(function (s) { return s; }).join(' / ');
}
function pageTitle(items) {
  var top = items.filter(function (it) { return it.y0 < 0.3; });
  if (!top.length) top = items;                 // 扉のように上に文字が無いページは、全体でいちばん大きい文字を題にする
  if (!top.length) return '';
  var maxH = 0;
  top.forEach(function (it) { maxH = Math.max(maxH, it.y1 - it.y0); });
  var big = top.filter(function (it) { return it.y1 - it.y0 >= maxH * 0.88; });
  big.sort(function (a, b) { return a.y0 - b.y0; });
  var y = (big[0].y0 + big[0].y1) / 2;
  var line = top.filter(function (it) { return Math.abs((it.y0 + it.y1) / 2 - y) < maxH * 0.6; });
  return joinItems(line).slice(0, 80);
}
async function attachContext(m) {
  try {
    var items = await pageItems(m.page);
    var title = pageTitle(items), text = '';
    if (m.shape !== 'page') {
      var bx = m.shape === 'pin' ? { x: m.x - 0.02, y: m.y - 0.02, w: 0.04, h: 0.04 } : { x: m.x, y: m.y, w: m.w, h: m.h };
      var hit = items.filter(function (it) {
        var ov = Math.min(it.y1, bx.y + bx.h) - Math.max(it.y0, bx.y);
        var oh = Math.min(it.x1, bx.x + bx.w) - Math.max(it.x0, bx.x);
        return ov >= (it.y1 - it.y0) * 0.45 && oh > 0;
      });
      text = joinItems(hit).slice(0, 240);
    }
    var cur = findMark(m.id);
    if (!cur) return;
    cur.title = cur.title || title; cur.text = text;
    persist(cur);
    renderList();
    if (S.sel === cur.id && !sheet.hidden) fillSheetCtx(cur);
  } catch (e) { console.warn('文字の取り出しに失敗', e); }
}

/* ---------- 一覧 ---------- */
function renderFilters() {
  var ms = docMarks();
  var html = '<button type="button" class="fchip' + (S.listCat === 'all' ? ' on' : '') + '" data-cat="all">すべて ' + ms.length + '</button>';
  CAT_KEYS.forEach(function (key) {
    var n = ms.filter(function (m) { return m.cat === key; }).length;
    html += '<button type="button" class="fchip cat-' + key + (S.listCat === key ? ' on' : '') + '" data-cat="' + key + '"><i></i>' + CATS[key].label + ' ' + n + '</button>';
  });
  $('filters').innerHTML = html;
}
function renderList() {
  if (!S.doc) return;
  renderFilters();
  var cp = curProb();
  var ms = docMarks().filter(function (m) {
    var inScope = S.listScope === 'all' || (S.listScope === 'page' ? m.page === S.pageNo : (cp && markPid(m) === cp.pid));
    return inScope && (S.listCat === 'all' || m.cat === S.listCat);
  });
  ms.sort(function (a, b) { return a.page - b.page || a.y - b.y || a.x - b.x; });
  var box = $('list');
  if (!ms.length) {
    box.innerHTML = '<div class="listEmpty">' + (S.listScope === 'page'
      ? 'このページには、まだ印がありません。下で種類を選んで、ページの上をなぞるか軽く触れてください。'
      : (S.listScope === 'prob' ? 'この問題には、まだ印がありません。' : 'まだ印がありません。')) + '</div>';
    return;
  }
  var html = '', lastKey = null;
  ms.forEach(function (m) {
    var key = markPid(m) || ('p' + m.page);
    if (S.listScope === 'all' && key !== lastKey) {
      var pp = S.probs.filter(function (x) { return x.pid === key; })[0];
      html += '<div class="pgh">' + (pp ? esc(probLabel(pp) + (pp.title ? '　' + pp.title : '')) : 'p.' + m.page) + '</div>';
      lastKey = key;
    }
    var cat = CATS[m.cat] || CATS.err;
    var main = m.note ? esc(m.note) : (m.text ? '「' + esc(m.text) + '」' : '（メモなし）');
    var sub = (S.listScope === 'page' ? '' : 'p.' + m.page + ' ・ ') + posWord(m) + (m.shape === 'page' ? '' : ' ・ ' + SHAPE_LABEL[m.shape]) +
              (m.note && m.text ? ' ・ 「' + esc(m.text) + '」' : '');
    html += '<button type="button" class="li cat-' + m.cat + (m.id === S.sel ? ' sel' : '') + '" data-id="' + m.id + '">' +
            '<span class="b">' + cat.badge + '</span><span class="m"><span class="t' + (m.note ? '' : ' none') + '">' + main +
            '</span><span class="s">' + sub + '</span></span></button>';
  });
  box.innerHTML = html;
}

/* ---------- 印の編集 ---------- */
function fillSheetCtx(m) {
  $('sheetCtx').textContent = (m.serial ? pad4(m.serial) + ' の ' + (m.ppage || '?') + ' ページ目' : 'p.' + m.page) + ' ・ ' + posWord(m) + (m.text ? ' ・ 「' + m.text + '」' : '');
}
function fillSheet(m) {
  var html = '';
  CAT_KEYS.forEach(function (key) {
    html += '<button type="button" class="cat-' + key + (m.cat === key ? ' on' : '') + '" data-cat="' + key + '"><i></i>' + CATS[key].label + '</button>';
  });
  $('sheetCats').innerHTML = html;
  fillSheetCtx(m);
  var ph = '';
  (CATS[m.cat] || CATS.err).phrases.forEach(function (p) { ph += '<button type="button">' + esc(p) + '</button>'; });
  $('sheetPhrases').innerHTML = ph;
  var d = new Date(m.created);
  $('sheetInfo').textContent = (d.getMonth() + 1) + '/' + d.getDate() + ' ' + pad2(d.getHours()) + ':' + pad2(d.getMinutes());
}
function placeSheet() {
  var tb = bottomChrome();
  var bottom = tb + 12;
  var vv = window.visualViewport;
  if (vv) {
    var kb = window.innerHeight - vv.height - vv.offsetTop;
    if (kb > 80) bottom = kb + 8;
  }
  sheet.style.bottom = bottom + 'px';
  psheet.style.bottom = bottom + 'px';
  $('toast').style.bottom = (tb + 14) + 'px';
  var m = S.sel ? findMark(S.sel) : null;
  if (m && !isPortrait() && m.shape !== 'page' && (m.x + (m.w || 0) / 2) > 0.55) { sheet.style.left = '12px'; sheet.style.right = 'auto'; }
  else { sheet.style.left = ''; sheet.style.right = ''; }
}
function openMark(id, focus) {
  var m = findMark(id);
  if (!m) return;
  flushSheet(true);
  if (!psheet.hidden) closePsheet();
  hideToast();
  S.sel = id;
  S.sheetBefore = clone(m);
  fillSheet(m);
  $('sheetNote').value = m.note || '';
  sheet.hidden = false;
  placeSheet();
  renderMarks(); renderList();
  if (focus) { try { $('sheetNote').focus(); } catch (e) { /* 無視 */ } }
}
var noteTimer = 0;
function flushSheet(close) {
  clearTimeout(noteTimer);
  if (!sheet.hidden && S.sel) {
    var m = findMark(S.sel);
    if (m) {
      var v = $('sheetNote').value.replace(/\s+$/, '');
      if (v !== (m.note || '')) { m.note = v; m.updated = Date.now(); persist(m); touched(); }
      if (S.sheetBefore && (S.sheetBefore.note !== m.note || S.sheetBefore.cat !== m.cat)) pushUndo({ t: 'upd', before: S.sheetBefore });
      S.sheetBefore = clone(m);
    }
  }
  if (close && !sheet.hidden) {
    sheet.hidden = true;
    try { $('sheetNote').blur(); } catch (e) { /* 無視 */ }
  }
}
function closeSheet() {
  flushSheet(true);
  if (S.sel) { S.sel = null; renderMarks(); renderList(); }
  updateChrome();
}

/* ---------- 指・ペン・マウスの操作 ---------- */
var ptrs = new Map(), G = null, penActive = false, penUntil = 0, lastTap = { t: 0, x: 0, y: 0 }, lastWheel = 0;
function normPt(cx, cy) {
  var r = pageEl.getBoundingClientRect();
  return { x: (cx - r.left) / r.width, y: (cy - r.top) / r.height };
}
function inside(p) { return p.x >= 0 && p.x <= 1 && p.y >= 0 && p.y <= 1; }
function clamp01(p) { return { x: clamp(p.x, 0, 1), y: clamp(p.y, 0, 1) }; }
function twoPtrs() {
  var a = [];
  ptrs.forEach(function (v) { if (a.length < 2) a.push(v); });
  return a.length === 2 ? a : null;
}
function cancelGesture() { G = null; clearPreview(); }
function onDown(e) {
  if (!S.pdf || !S.vp) return;
  if (e.pointerType === 'mouse' && e.button !== 0) return;
  if (e.target.closest && e.target.closest('.nogesture')) return;
  var now = performance.now();
  if (e.pointerType === 'touch' && (penActive || now < penUntil)) return;
  if (e.pointerType === 'pen') {
    penActive = true;
    if (G && G.ptype === 'touch') { cancelGesture(); ptrs.clear(); }
  }
  e.preventDefault();
  var ae = document.activeElement;
  if (ae && (ae.tagName === 'TEXTAREA' || ae.tagName === 'INPUT')) { try { ae.blur(); } catch (er) { /* 無視 */ } }
  ptrs.set(e.pointerId, { x: e.clientX, y: e.clientY });
  try { stage.setPointerCapture(e.pointerId); } catch (er) { /* 合成イベントでは失敗する */ }
  if (ptrs.size === 2) {
    cancelGesture();
    var a = twoPtrs();
    G = { kind: 'pinch', d0: Math.max(10, Math.hypot(a[0].x - a[1].x, a[0].y - a[1].y)), z0: S.zoom };
    return;
  }
  if (ptrs.size > 2) return;
  var mk = e.target.closest ? e.target.closest('[data-mark]') : null;
  var canDraw = S.mode !== 'view' && (e.pointerType !== 'touch' || settings.fingerDraw);
  var p = normPt(e.clientX, e.clientY);
  G = { kind: canDraw ? 'draw' : (S.zoom > 1.01 ? 'pan' : 'swipe'), id: e.pointerId, ptype: e.pointerType,
        x0: e.clientX, y0: e.clientY, n0: p, pts: [clamp01(p)], cur: clamp01(p), lx: e.clientX, ly: e.clientY,
        mark: mk ? mk.getAttribute('data-mark') : null, moved: false, panX0: S.panX, panY0: S.panY };
}
function onMove(e) {
  var p = ptrs.get(e.pointerId);
  if (!p) return;
  var px = p.x, py = p.y;
  p.x = e.clientX; p.y = e.clientY;
  if (G && G.kind === 'pinch') {
    var a = twoPtrs();
    if (!a) return;
    var d = Math.hypot(a[0].x - a[1].x, a[0].y - a[1].y);
    var mx = (a[0].x + a[1].x) / 2, my = (a[0].y + a[1].y) / 2;
    S.panX += (e.clientX - px) / 2; S.panY += (e.clientY - py) / 2;   // 2 本指での移動
    zoomAt(G.z0 * d / G.d0, mx, my);
    return;
  }
  if (!G || G.id !== e.pointerId) return;
  var dx = e.clientX - G.x0, dy = e.clientY - G.y0;
  if (!G.moved) {
    if (Math.hypot(dx, dy) < (e.pointerType === 'mouse' ? 4 : 9)) return;
    G.moved = true;
    if (G.kind === 'draw') hideToast();
  }
  if (G.kind === 'draw') {
    var evs = (e.getCoalescedEvents && settings.shape === 'ink') ? e.getCoalescedEvents() : null;
    if (!evs || !evs.length) evs = [e];
    for (var i = 0; i < evs.length; i++) {
      var ev = evs[i];
      if (Math.hypot(ev.clientX - G.lx, ev.clientY - G.ly) >= 3) {
        G.pts.push(clamp01(normPt(ev.clientX, ev.clientY)));
        G.lx = ev.clientX; G.ly = ev.clientY;
      }
    }
    G.cur = clamp01(normPt(e.clientX, e.clientY));
    drawPreview(G);
  } else if (G.kind === 'pan') {
    S.panX = G.panX0 + dx; S.panY = G.panY0 + dy;
    layout();
  } else if (G.kind === 'swipe' && tallPage() && Math.abs(dy) > Math.abs(dx)) {
    S.panY = G.panY0 + dy;           // 幅に合わせて表示しているときは、上下になぞると上下に動く
    layout();
  }
}
function onUp(e) {
  var had = ptrs.delete(e.pointerId);
  if (e.pointerType === 'pen') { penActive = false; penUntil = performance.now() + 350; }
  try { stage.releasePointerCapture(e.pointerId); } catch (er) { /* 無視 */ }
  if (!had) return;
  if (G && (G.kind === 'pinch' || G.kind === 'idle')) {
    if (G.kind === 'pinch') repaintSoon();
    G = ptrs.size === 0 ? null : { kind: 'idle' };
    return;
  }
  if (!G || G.id !== e.pointerId) return;
  var g = G;
  G = null;
  clearPreview();
  if (e.type === 'pointercancel') return;
  var dx = e.clientX - g.x0, dy = e.clientY - g.y0;
  if (g.kind === 'draw') {
    if (!g.moved) {
      if (g.mark) openMark(g.mark);
      else if (!sheet.hidden || !psheet.hidden) { closeSheet(); closePsheet(); }   // メモ欄が開いているときの空タップは「閉じる」
      else if (inside(g.n0)) createMark('pin', { x: g.n0.x, y: g.n0.y });
      else closeSheet();
      return;
    }
    finishDraw(g, clamp01(normPt(e.clientX, e.clientY)));
  } else if (g.kind === 'swipe' && g.moved) {
    if (Math.abs(dx) > 50 && Math.abs(dx) > Math.abs(dy) * 1.3) { if (dx < 0) nextPage(); else prevPage(); }
  } else if (!g.moved) {
    if (g.mark) { openMark(g.mark); return; }
    var now = performance.now();
    if (now - lastTap.t < 320 && Math.hypot(e.clientX - lastTap.x, e.clientY - lastTap.y) < 40) {
      lastTap.t = 0;
      zoomAt(S.zoom > 1.01 ? 1 : 2.5, e.clientX, e.clientY);
      repaintSoon();
    } else {
      lastTap = { t: now, x: e.clientX, y: e.clientY };
      closeSheet(); closePsheet();
    }
  }
}
function finishDraw(g, end) {
  flushSheet(true);
  var minPx = 12;
  if (settings.shape === 'ink' && g.pts.length >= 3) {
    var pts = g.pts;
    if (pts.length > 400) {
      var step = pts.length / 400, thin = [];
      for (var i = 0; i < pts.length; i += step) thin.push(pts[Math.floor(i)]);
      thin.push(pts[pts.length - 1]);
      pts = thin;
    }
    var x0 = 1, y0 = 1, x1 = 0, y1 = 0, flat = [];
    pts.forEach(function (p) {
      x0 = Math.min(x0, p.x); y0 = Math.min(y0, p.y); x1 = Math.max(x1, p.x); y1 = Math.max(y1, p.y);
      flat.push(r4(p.x), r4(p.y));
    });
    if ((x1 - x0) * S.cssW < minPx && (y1 - y0) * S.cssH < minPx) { createMark('pin', { x: (x0 + x1) / 2, y: (y0 + y1) / 2 }); return; }
    createMark('ink', { x: x0, y: y0, w: x1 - x0, h: y1 - y0, pts: flat });
    return;
  }
  var a = g.pts[0];
  var x = Math.min(a.x, end.x), y = Math.min(a.y, end.y), w = Math.abs(a.x - end.x), h = Math.abs(a.y - end.y);
  if (w * S.cssW < minPx && h * S.cssH < minPx) { createMark('pin', { x: x + w / 2, y: y + h / 2 }); return; }
  createMark('rect', { x: x, y: y, w: w, h: h });
}
function onWheel(e) {
  if (!S.pdf || !S.vp || anyOverlayOpen()) return;
  e.preventDefault();
  if (e.ctrlKey || e.metaKey) {
    zoomAt(S.zoom * Math.exp(-e.deltaY * 0.0025), e.clientX, e.clientY);
    repaintSoon();
  } else if (S.zoom > 1.01) {
    S.panX -= e.deltaX; S.panY -= e.deltaY;
    layout();
  } else if (tallPage()) {
    S.panY -= e.deltaY;
    layout();
  } else {
    var now = performance.now();
    if (now - lastWheel > 260 && Math.abs(e.deltaY) > 8) {
      lastWheel = now;
      if (e.deltaY > 0) nextPage(); else prevPage();
    }
  }
}

/* ---------- 文書の一覧 ---------- */
function natCmp(a, b) { return a.name.localeCompare(b.name, 'ja', { numeric: true }); }
function renderLibrary() {
  var box = $('libList');
  if (!S.docs.length) { box.innerHTML = '<p class="muted">まだ PDF がありません。「PDF を追加」で選んでください。</p>'; return; }
  var html = '';
  S.docs.slice().sort(natCmp).forEach(function (d) {
    var ms = S.marks.filter(function (m) { return m.doc === d.id; });
    var seen = (S.doc && S.doc.id === d.id) ? S.seen.size : (d.seen || []).length;
    var cnt = '';
    CAT_KEYS.forEach(function (key) {
      var n = ms.filter(function (m) { return m.cat === key; }).length;
      cnt += '<span class="cnt cat-' + key + '"><i></i>' + n + '</span>';
    });
    var pr = d.probs || [], dc = decCounts(pr), done = dc.adopt + dc.reject;
    var decTxt = pr.length ? '<span>' + pr.length + ' 問：<b class="c-adopt">採用 ' + dc.adopt + '</b>・<b class="c-reject">不採用 ' + dc.reject + '</b>・未判定 ' + dc.none + '</span>' : '<span>問題の区切りなし</span>';
    html += '<div class="doc' + (S.doc && S.doc.id === d.id ? ' cur' : '') + '">' +
      '<button type="button" class="open" data-id="' + esc(d.id) + '"><span class="nm">' + esc(d.name.replace(/\.pdf$/i, '')) + '</span>' +
      '<span class="meta">' + decTxt + '<span>' + d.pages + ' ページ（確認 ' + seen + '）</span>' + cnt + '</span>' +
      '<span class="bar"><i style="width:' + Math.round(100 * (pr.length ? done / pr.length : seen / Math.max(1, d.pages))) + '%"></i></span></button>' +
      '<button type="button" class="del" data-del="' + esc(d.id) + '" aria-label="この文書を消す">×</button></div>';
  });
  box.innerHTML = html;
}

/* ---------- この PC（配信元）に置いた PDF の取り込み ---------- */
async function checkServerPdfs() {
  // パソコン用の配信（tools\serve.py）のときだけ。公開の置き場所には PDF を置かないので、問い合わせもしない
  if (!/^https?:$/.test(location.protocol) || !/^(localhost|127\.0\.0\.1|\[::1\])$/.test(location.hostname)) return;
  try {
    var r = await fetch('pdfs/index.json', { cache: 'no-store' });
    if (!r.ok) return;
    var j = await r.json();
    if (j && j.files && j.files.length) {
      S.serverFiles = j.files;
      var label = 'この PC の PDF を取り込む（' + j.files.length + ' 本）';
      $('btnServer').textContent = label; $('btnServer').hidden = false;
      $('btnServerEmpty').textContent = label; $('btnServerEmpty').hidden = false;
    }
  } catch (e) { /* 置いていなければ何もしない */ }
}
async function importServerPdfs() {
  var list = S.serverFiles || [];
  var ok = 0, skip = 0, ng = [], first = null;
  for (var i = 0; i < list.length; i++) {
    var f = list[i];
    if (S.docs.some(function (d) { return d.name === f.name && d.size === f.size; })) { skip++; continue; }
    busy('取り込み中 ' + (i + 1) + ' / ' + list.length + '\n' + f.name);
    try {
      var r = await fetch('pdfs/' + encodeURIComponent(f.name), { cache: 'no-store' });
      if (!r.ok) throw new Error('HTTP ' + r.status);
      var meta = await importBuffer(f.name, await r.arrayBuffer());
      if (!first) first = meta;
      ok++;
    } catch (e) { console.error(e); ng.push(f.name); }
  }
  busy(false);
  renderLibrary(); updateOfflineChip();
  toast(ng.length ? '取り込めなかった PDF：' + ng.join('、') : ok + ' 本を取り込みました' + (skip ? '（' + skip + ' 本は取り込み済み）' : ''), null, 4500);
  if (!S.doc) {
    var d = first || S.docs.slice().sort(natCmp)[0];
    if (d) { closeOv('ovLib'); await openDoc(d.id); }
  }
}

/* ---------- 書き出し・読み込み ---------- */
function stamp(d) {
  return d.getFullYear() + pad2(d.getMonth() + 1) + pad2(d.getDate()) + '-' + pad2(d.getHours()) + pad2(d.getMinutes());
}
function buildExport() {
  flushSheet(false); flushPsheet();
  saveDocNow();
  var now = new Date();
  var docs = {};
  S.docs.forEach(function (d) {
    docs[d.id] = { id: d.id, name: d.name, pages: d.pages, seen: (d.seen || []).slice().sort(function (a, b) { return a - b; }),
                   problems: (d.probs || []).map(function (p) { return { serial: p.serial, pid: p.pid, title: p.title, page: p.page }; }) };
  });
  S.marks.forEach(function (m) { if (!docs[m.doc]) docs[m.doc] = { id: m.doc, name: m.docName || '（不明）', pages: null, seen: [], problems: [] }; });
  var docList = Object.keys(docs).map(function (key) { return docs[key]; }).sort(natCmp);
  var marks = S.marks.slice().sort(function (a, b) {
    return (docs[a.doc].name).localeCompare(docs[b.doc].name, 'ja', { numeric: true }) || a.page - b.page || a.y - b.y || a.x - b.x;
  });
  var decisions = Array.from(S.dec.values()).sort(function (a, b) { return (a.serial || 0) - (b.serial || 0); });
  var nAdopt = decisions.filter(function (r) { return r.decision === 'adopt'; }).length;
  var nReject = decisions.filter(function (r) { return r.decision === 'reject'; }).length;
  var data = { app: '問題採択ビューア', format: 1, version: APP_VERSION, exported: now.toISOString(),
               categories: { err: '誤り', jp: '日本語', more: '説明不足' }, decisionLabels: DEC,
               docs: docList, decisions: decisions, marks: marks };
  var L = [];
  L.push('採択メモ（' + now.getFullYear() + '-' + pad2(now.getMonth() + 1) + '-' + pad2(now.getDate()) + ' ' + pad2(now.getHours()) + ':' + pad2(now.getMinutes()) + ' 書き出し）');
  L.push('採用 ' + nAdopt + ' 問・不採用 ' + nReject + ' 問・印 ' + marks.length + ' 件');
  var shown = {};
  docList.forEach(function (d) {
    var ms = marks.filter(function (m) { return m.doc === d.id; });
    var probs = d.problems || [];
    var dc = decCounts(probs);
    var c = CAT_KEYS.map(function (key) { return CATS[key].label + ' ' + ms.filter(function (m) { return m.cat === key; }).length; }).join('・');
    L.push('');
    L.push('■ ' + d.name);
    L.push('　' + (probs.length ? probs.length + ' 問：採用 ' + dc.adopt + '・不採用 ' + dc.reject + '・未判定 ' + dc.none + '、' : '') +
           '印 ' + ms.length + ' 件（' + c + '）');
    function pidOf(m) {
      if (m.pid) return m.pid;
      var cur = null;
      probs.forEach(function (p) { if (p.page <= m.page) cur = p; });
      return cur ? cur.pid : '';
    }
    var blocks = probs.map(function (p) { return { p: p, ms: ms.filter(function (m) { return pidOf(m) === p.pid; }) }; });
    var loose = ms.filter(function (m) { return !pidOf(m); });
    if (loose.length) blocks.unshift({ p: null, ms: loose });
    var undecided = [];
    blocks.forEach(function (b) {
      var rec = b.p ? S.dec.get(b.p.pid) : null;
      if (b.p) shown[b.p.pid] = 1;
      if (b.p && !b.ms.length && !(rec && (rec.decision || rec.note))) { undecided.push(pad4(b.p.serial)); return; }
      L.push('');
      if (b.p) {
        if (!(rec && rec.decision)) undecided.push(pad4(b.p.serial));
        L.push('　' + probLabel(b.p) + (b.p.title ? '　' + b.p.title : '') + '　【' + (rec && rec.decision ? DEC[rec.decision] : '未判定') + '】');
        if (rec && rec.note) L.push('　　メモ：' + rec.note.replace(/\n/g, ' ／ '));
      } else L.push('　（問題の区切りの外）');
      b.ms.forEach(function (m) {
        var where = (m.ppage ? m.ppage + 'ページ目' : 'p.' + m.page) + '・' + posWord(m);
        L.push('　　［' + (CATS[m.cat] ? CATS[m.cat].label : m.cat) + '］' + where + (m.note ? '　' + m.note.replace(/\n/g, ' ／ ') : '　（メモなし）'));
        if (m.text) L.push('　　　　対象：「' + m.text + '」');
      });
    });
    if (undecided.length) { L.push(''); L.push('　未判定：' + undecided.join('、')); }
  });
  var orphan = decisions.filter(function (r) { return !shown[r.pid]; });
  if (orphan.length) {
    L.push(''); L.push('■ 端末にない PDF の問題');
    orphan.forEach(function (r) {
      L.push('　' + pad4(r.serial || 0) + ' ' + r.pid + (r.title ? '　' + r.title : '') + '　【' + (r.decision ? DEC[r.decision] : '未判定') + '】' + (r.note ? '　メモ：' + r.note.replace(/\n/g, ' ／ ') : ''));
    });
  }
  return { data: data, json: JSON.stringify(data, null, 1), text: L.join('\n'), base: '採択メモ_' + stamp(now),
           count: marks.length, nAdopt: nAdopt, nReject: nReject };
}
var lastExport = null;
function openExport() {
  lastExport = buildExport();
  var docsWith = {};
  S.marks.forEach(function (m) { docsWith[m.doc] = 1; });
  $('expSummary').textContent = '採用 ' + lastExport.nAdopt + ' 問・不採用 ' + lastExport.nReject + ' 問と、印 ' + lastExport.count + ' 件（' + Object.keys(docsWith).length + ' 文書）を書き出します。';
  $('expText').value = lastExport.text;
  var canShare = !!(navigator.share && window.File);
  $('expShare').hidden = !canShare;
  $('expHint').innerHTML = (canShare ? '「共有・ファイルに保存」' : '「ダウンロード」') +
    'で、<b>採択メモ_日時.json</b>（採択の表に書き戻すデータ）と <b>.txt</b>（読むための一覧）を保存できます。OneDrive やメールでパソコンへ渡してください。';
  openOv('ovExport');
}
function exported() { settings.exported = Date.now(); saveSettings(); updateChrome(); }
async function shareExport() {
  var x = lastExport || buildExport();
  var fj, ft;
  try {
    fj = new File([x.json], x.base + '.json', { type: 'application/json' });
    ft = new File([x.text], x.base + '.txt', { type: 'text/plain' });
  } catch (e) { downloadExport(); return; }
  var sets = [[fj, ft], [fj]];
  for (var i = 0; i < sets.length; i++) {
    var payload = { files: sets[i], title: x.base };
    if (navigator.canShare && !navigator.canShare(payload)) continue;
    try {
      await navigator.share(payload);
      exported();
      toast('書き出しました');
      return;
    } catch (e) {
      if (e && e.name === 'AbortError') return;      // 利用者が閉じた
      console.warn(e);
    }
  }
  downloadExport();
}
function downloadOne(name, text, type) {
  var url = URL.createObjectURL(new Blob([text], { type: type }));
  var a = document.createElement('a');
  a.href = url; a.download = name;
  document.body.appendChild(a);
  a.click();
  setTimeout(function () { document.body.removeChild(a); URL.revokeObjectURL(url); }, 2000);
}
function downloadExport() {
  var x = lastExport || buildExport();
  downloadOne(x.base + '.json', x.json, 'application/json');
  setTimeout(function () { downloadOne(x.base + '.txt', x.text, 'text/plain'); }, 400);
  exported();
  toast('ダウンロードしました（.json と .txt）');
}
async function copyExport() {
  var x = lastExport || buildExport();
  try {
    await navigator.clipboard.writeText(x.text);
    toast('一覧をコピーしました');
  } catch (e) {
    var t = $('expText');
    t.focus(); t.select();
    try { document.execCommand('copy'); toast('一覧をコピーしました'); } catch (er) { toast('コピーできませんでした。下の欄を選んでコピーしてください'); }
  }
}
async function importMarksFile(file) {
  try {
    var text = new TextDecoder('utf-8').decode(await readFile(file));
    var j = JSON.parse(text);
    if (!j || !Array.isArray(j.marks)) throw new Error('形式が違います');
    var add = 0, upd = 0, dn = 0;
    (j.decisions || []).forEach(function (r) {
      if (!r || !r.pid || (r.decision && !DEC[r.decision])) return;
      var cur = S.dec.get(r.pid);
      if (!cur || (r.updated || 0) > (cur.updated || 0)) { S.dec.set(r.pid, r); persistDec(r); dn++; }
    });
    for (var i = 0; i < j.marks.length; i++) {
      var m = j.marks[i];
      if (!m || !m.id || !m.doc || !m.page || !CATS[m.cat]) continue;
      var cur = findMark(m.id);
      if (!cur) { S.marks.push(m); await DB.put('marks', m); add++; }
      else if ((m.updated || 0) > (cur.updated || 0)) { S.marks = S.marks.map(function (x) { return x.id === m.id ? m : x; }); await DB.put('marks', m); upd++; }
    }
    touched(); refresh(); renderLibrary();
    toast('読み込みました（印：追加 ' + add + ' 件・更新 ' + upd + ' 件、採用・不採用 ' + dn + ' 問）', null, 4500);
  } catch (e) {
    console.error(e);
    toast('このファイルは読み込めませんでした（採択メモ_….json を選んでください）', null, 5000);
  }
}

/* ---------- オフラインの準備 ---------- */
var hadController = false;
function isIOS() {
  return /iPad|iPhone|iPod/.test(navigator.userAgent) || (navigator.platform === 'MacIntel' && navigator.maxTouchPoints > 1);
}
function isStandalone() {
  return navigator.standalone === true || window.matchMedia('(display-mode: standalone)').matches;
}
async function checkOffline() {
  var http = /^https?:$/.test(location.protocol);
  var total = (window.PRECACHE && PRECACHE.files) ? PRECACHE.files.length : 0;
  var swOK = false, cached = 0, nFiles = 0, persisted = null, usage = null;
  if (http && 'serviceWorker' in navigator) {
    try { var reg = await navigator.serviceWorker.getRegistration(); swOK = !!(reg && reg.active); } catch (e) { /* 無視 */ }
  }
  if (http && window.caches && window.PRECACHE) {
    try {
      var cname = CACHE_PREFIX + PRECACHE.version;
      if (await caches.has(cname)) { var c = await caches.open(cname); cached = (await c.keys()).length; }
    } catch (e) { /* 無視 */ }
  }
  var shellOK = swOK && total > 0 && cached >= total;
  try { nFiles = (await DB.keys('files')).length; } catch (e) { /* 無視 */ }
  if (navigator.storage && navigator.storage.persisted) { try { persisted = await navigator.storage.persisted(); } catch (e) { /* 無視 */ } }
  if (navigator.storage && navigator.storage.estimate) { try { usage = await navigator.storage.estimate(); } catch (e) { /* 無視 */ } }
  var items = [];
  items.push({ st: shellOK ? 'ok' : 'ng', text: 'アプリ本体をこの端末に保存',
    sub: !http ? 'いまは保存できない開き方です（https の置き場所から開いてください）'
      : (shellOK ? total + ' 個のファイルを保存済み' : '保存中… ' + Math.min(cached, total) + ' / ' + total + '（通信できる場所で少し待ってから「もう一度確認」）') });
  items.push({ st: nFiles > 0 ? 'ok' : 'ng', text: 'PDF をこの端末に保存', sub: nFiles > 0 ? nFiles + ' 本を保存済み' : 'まだ PDF がありません' });
  if (isIOS()) {
    items.push({ st: isStandalone() ? 'ok' : 'wa', text: 'ホーム画面のアイコンから起動',
      sub: isStandalone() ? '' : 'Safari の共有ボタン →「ホーム画面に追加」。Safari のままだと、しばらく使わないとデータが消えることがあります。PDF と印はホーム画面のアイコン側に入れてください' });
  }
  items.push({ st: persisted ? 'ok' : 'wa', text: '保存領域の保護',
    sub: persisted ? '自動では消されません' : '保護の指定は付いていません（ホーム画面から起動していれば通常は消えません）' });
  if (usage && usage.usage != null) {
    items.push({ st: 'ok', text: '使用中の容量', sub: (usage.usage / 1048576).toFixed(1) + ' MB' + (usage.quota ? ' ／ 上限 約 ' + Math.round(usage.quota / 1048576) + ' MB' : '') });
  }
  return { items: items, ready: shellOK && nFiles > 0, shellOK: shellOK };
}
var chipTimer = 0, chipTries = 0;
async function updateOfflineChip() {
  var r = await checkOffline();
  var chip = $('offlineChip');
  if (r.shellOK) { chip.textContent = 'アプリ本体は保存済み。PDF を入れれば機内モードでも使えます'; chip.className = 'chip ok'; }
  else if (!/^https?:$/.test(location.protocol)) { chip.textContent = 'この開き方ではオフライン用に保存できません'; chip.className = 'chip ng'; }
  else { chip.textContent = 'アプリ本体を保存中…（通信が必要）'; chip.className = 'chip'; }
  if (!$('ovMenu').hidden) renderOffline(r);
  if (r.ready && settings.readyToast !== (window.PRECACHE ? PRECACHE.version : 'x')) {
    settings.readyToast = window.PRECACHE ? PRECACHE.version : 'x'; saveSettings();
    toast('オフラインで使える準備ができました', null, 3500);
  }
  clearTimeout(chipTimer);
  if (!r.shellOK && /^https?:$/.test(location.protocol) && chipTries < 60) { chipTries++; chipTimer = setTimeout(updateOfflineChip, 1500); }
  return r;
}
function renderOffline(r) {
  var html = '';
  r.items.forEach(function (it) {
    html += '<li><span class="st ' + it.st + '">' + (it.st === 'ok' ? '✓' : (it.st === 'ng' ? '×' : '!')) + '</span><span>' + esc(it.text) +
            (it.sub ? '<small>' + esc(it.sub) + '</small>' : '') + '</span></li>';
  });
  if (r.ready) html += '<li><span class="st ok">✓</span><span><b>機内モードでも使えます</b><small>出発前に、機内モードにして一度開いてみてください</small></span></li>';
  $('offList').innerHTML = html;
}
function registerSW() {
  if (!('serviceWorker' in navigator) || !/^https?:$/.test(location.protocol)) return;
  hadController = !!navigator.serviceWorker.controller;
  // updateViaCache:'none' … 版の確認のとき、sw-manifest.js もブラウザーの一時保存を使わずに取り直す
  navigator.serviceWorker.register('sw.js', { updateViaCache: 'none' }).catch(function (e) { console.warn('service worker を登録できません', e); });
  navigator.serviceWorker.addEventListener('controllerchange', function () {
    if (hadController) toast('アプリを新しい版に更新しました（開き直すと反映されます）', null, 4000);
    hadController = true;
    updateOfflineChip();
  });
}

/* ---------- 画面の操作をつなぐ ---------- */
function bind() {
  stage.addEventListener('pointerdown', onDown);
  stage.addEventListener('pointermove', onMove);
  stage.addEventListener('pointerup', onUp);
  stage.addEventListener('pointercancel', onUp);
  stage.addEventListener('wheel', onWheel, { passive: false });
  stage.addEventListener('contextmenu', function (e) { e.preventDefault(); });
  document.addEventListener('gesturestart', function (e) { e.preventDefault(); });
  document.addEventListener('dblclick', function (e) { e.preventDefault(); });

  $('btnPrev').addEventListener('click', prevPage);
  $('btnNext').addEventListener('click', nextPage);
  $('tools').addEventListener('click', function (e) {
    var b = e.target.closest('.tool');
    if (b) setMode(b.getAttribute('data-mode'));
  });
  $('btnShape').addEventListener('click', function () {
    settings.shape = settings.shape === 'rect' ? 'ink' : 'rect'; saveSettings(); updateChrome();
    toast(settings.shape === 'ink' ? 'なぞった線がそのまま印になります' : 'なぞった範囲が四角の印になります');
  });
  $('btnWhole').addEventListener('click', function () {
    if (S.mode === 'view') { toast('先に「誤り・日本語・説明不足」のどれかを選んでください'); return; }
    createMark('page', { x: 0, y: 0, w: 1, h: 1 });
  });
  $('btnUndo').addEventListener('click', undo);
  $('btnFit').addEventListener('click', function () { S.zoom = 1; layout(); repaintSoon(); });

  $('btnLib').addEventListener('click', function () { flushSheet(true); closePsheet(); saveDocNow(); renderLibrary(); openOv('ovLib'); });
  $('libList').addEventListener('click', function (e) {
    var del = e.target.closest('[data-del]');
    if (del) { deleteDoc(del.getAttribute('data-del')); return; }
    var op = e.target.closest('.open');
    if (op) { closeOv('ovLib'); openDoc(op.getAttribute('data-id')); }
  });
  function pickPdf() { $('filePdf').value = ''; $('filePdf').click(); }
  $('btnAdd').addEventListener('click', pickPdf);
  $('btnAddEmpty').addEventListener('click', pickPdf);
  $('filePdf').addEventListener('change', function (e) { importFiles(e.target.files); });
  $('btnServer').addEventListener('click', importServerPdfs);
  $('btnServerEmpty').addEventListener('click', importServerPdfs);

  $('btnList').addEventListener('click', function () {
    settings.panel = !settings.panel; saveSettings(); updateChrome(); layout(); repaintSoon(); placeSheet();
  });
  $('btnPanelClose').addEventListener('click', function () {
    settings.panel = false; saveSettings(); updateChrome(); layout(); repaintSoon();
  });
  $('segScope').addEventListener('click', function (e) {
    var b = e.target.closest('button');
    if (!b) return;
    S.listScope = b.getAttribute('data-scope');
    var bs = $('segScope').querySelectorAll('button');
    for (var i = 0; i < bs.length; i++) bs[i].classList.toggle('on', bs[i] === b);
    renderList();
  });
  $('filters').addEventListener('click', function (e) {
    var b = e.target.closest('.fchip');
    if (b) { S.listCat = b.getAttribute('data-cat'); renderList(); }
  });
  $('list').addEventListener('click', function (e) {
    var b = e.target.closest('.li');
    if (!b) return;
    var m = findMark(b.getAttribute('data-id'));
    if (!m) return;
    if (m.page !== S.pageNo) showPage(m.page).then(function () { openMark(m.id); });
    else openMark(m.id);
  });

  /* 採用・不採用（上と下の帯）・問題の移動・問題のメモ・問題の一覧 */
  ['decTop', 'decBot'].forEach(function (id) {
    $(id).addEventListener('click', function (e) {
      var b = e.target.closest('[data-dec]');
      if (b && !b.disabled) decide(b.getAttribute('data-dec'));
    });
  });
  $('btnPrevProb').addEventListener('click', function () { gotoProb(-1); });
  $('btnNextProb').addEventListener('click', function () { gotoProb(1); });
  $('btnMemoTop').addEventListener('click', openPsheet);
  $('probInfo').addEventListener('click', openProbs);
  $('psClose').addEventListener('click', closePsheet);
  $('psNote').addEventListener('input', function () {
    clearTimeout(noteTimer);
    noteTimer = setTimeout(flushPsheet, 400);
  });
  $('psPhrases').addEventListener('click', function (e) {
    var b = e.target.closest('button');
    if (!b) return;
    var t = $('psNote');
    t.value = (t.value && !/[、。\s：:]$/.test(t.value) ? t.value + '、' : t.value) + b.textContent;
    flushPsheet();
  });
  $('probFilters').addEventListener('click', function (e) {
    var b = e.target.closest('.fchip');
    if (b) { S.probFilter = b.getAttribute('data-f'); renderProbList(); }
  });
  $('probList').addEventListener('click', function (e) {
    var b = e.target.closest('.pli');
    if (!b) return;
    closeOv('ovProbs');
    showPage(parseInt(b.getAttribute('data-page'), 10));
  });
  $('probUndecided').addEventListener('click', gotoUndecided);

  $('sheetClose').addEventListener('click', closeSheet);
  $('sheetCats').addEventListener('click', function (e) {
    var b = e.target.closest('button');
    var m = S.sel ? findMark(S.sel) : null;
    if (!b || !m) return;
    m.cat = b.getAttribute('data-cat'); m.updated = Date.now();
    persist(m); touched(); fillSheet(m); refresh();
  });
  $('sheetNote').addEventListener('input', function () {
    clearTimeout(noteTimer);
    noteTimer = setTimeout(function () {
      var m = S.sel ? findMark(S.sel) : null;
      if (!m || sheet.hidden) return;
      m.note = $('sheetNote').value.replace(/\s+$/, ''); m.updated = Date.now();
      persist(m); touched(); renderMarks(); renderList(); updateChrome();
    }, 350);
  });
  $('sheetPhrases').addEventListener('click', function (e) {
    var b = e.target.closest('button');
    if (!b) return;
    var t = $('sheetNote');
    t.value = (t.value && !/[、。\s：:]$/.test(t.value) ? t.value + '、' : t.value) + b.textContent;
    t.dispatchEvent(new Event('input'));
  });
  $('sheetDelete').addEventListener('click', function () {
    var id = S.sel;
    if (!id) return;
    clearTimeout(noteTimer);
    sheet.hidden = true;
    removeMark(id);
    refresh();
    toast('印を消しました', [{ label: '元に戻す', fn: undo }], 4500);
  });

  $('btnPage').addEventListener('click', function () {
    if (!S.pdf) return;
    $('jumpNum').value = S.pageNo; $('jumpNum').max = S.pageCount;
    $('jumpRange').max = S.pageCount; $('jumpRange').value = S.pageNo;
    $('jumpOf').textContent = '/ ' + S.pageCount;
    $('jumpSeen').textContent = '確認済み ' + S.seen.size + ' / ' + S.pageCount + ' ページ（1 秒以上表示したページを数えています）';
    openOv('ovJump');
  });
  $('jumpRange').addEventListener('input', function () { $('jumpNum').value = $('jumpRange').value; });
  $('jumpNum').addEventListener('input', function () { $('jumpRange').value = $('jumpNum').value; });
  function go() { closeOv('ovJump'); showPage(parseInt($('jumpNum').value, 10) || S.pageNo); }
  $('jumpGo').addEventListener('click', go);
  $('jumpNum').addEventListener('keydown', function (e) { if (e.key === 'Enter') go(); });
  $('jumpUnseen').addEventListener('click', function () {
    for (var n = 1; n <= S.pageCount; n++) { if (!S.seen.has(n)) { closeOv('ovJump'); showPage(n); return; } }
    toast('すべてのページを確認済みです');
  });

  $('btnExport').addEventListener('click', openExport);
  $('expShare').addEventListener('click', shareExport);
  $('expDownload').addEventListener('click', downloadExport);
  $('expCopy').addEventListener('click', copyExport);

  $('btnMenu').addEventListener('click', function () {
    flushSheet(true); closePsheet();
    $('optFinger').checked = !!settings.fingerDraw;
    $('optMemo').checked = !!settings.memoOnAdd;
    $('optSafeFont').checked = !!settings.safeFont;
    $('optAdvance').checked = !!settings.advance;
    $('verInfo').textContent = '問題採択ビューア ' + APP_VERSION + (window.PRECACHE ? '（' + PRECACHE.version + '）' : '') + ' ／ PDF の描画：pdf.js（Mozilla, Apache-2.0）';
    $('btnClearMarks').disabled = !S.doc;
    openOv('ovMenu');
    $('offList').innerHTML = '<li><span class="muted">確認中…</span></li>';
    updateOfflineChip();
  });
  $('btnRecheck').addEventListener('click', function () { chipTries = 0; updateOfflineChip(); });
  $('optFinger').addEventListener('change', function (e) { settings.fingerDraw = e.target.checked; saveSettings(); });
  $('optMemo').addEventListener('change', function (e) { settings.memoOnAdd = e.target.checked; saveSettings(); });
  $('optAdvance').addEventListener('change', function (e) { settings.advance = e.target.checked; saveSettings(); });
  $('optSafeFont').addEventListener('change', function (e) {
    settings.safeFont = e.target.checked; saveSettings();
    if (S.doc) { closeOv('ovMenu'); openDoc(S.doc.id); }
  });
  $('btnImportMarks').addEventListener('click', function () { $('fileJson').value = ''; $('fileJson').click(); });
  $('fileJson').addEventListener('change', function (e) { if (e.target.files && e.target.files[0]) importMarksFile(e.target.files[0]); });
  $('btnClearMarks').addEventListener('click', async function () {
    if (!S.doc) return;
    var ms = docMarks();
    if (!ms.length) { toast('この文書に印はありません'); return; }
    var yes = await ask('「' + S.doc.name + '」の印 ' + ms.length + ' 件をすべて消しますか？\nこの操作は元に戻せません。先に「書き出し」で保存しておくと安心です。', 'すべて消す');
    if (!yes) return;
    for (var i = 0; i < ms.length; i++) { try { await DB.del('marks', ms[i].id); } catch (e) { console.error(e); } }
    var id = S.doc.id;
    S.marks = S.marks.filter(function (m) { return m.doc !== id; });
    S.undo = []; S.sel = null;
    touched(); refresh();
    toast('印を消しました');
  });

  var ovs = document.querySelectorAll('.ov');
  for (var i = 0; i < ovs.length; i++) {
    (function (ov) {
      ov.addEventListener('click', function (e) {
        if (e.target.closest('[data-close]') || (e.target === ov && ov.id !== 'ovAsk' && ov.id !== 'busy')) ov.hidden = true;
      });
    })(ovs[i]);
  }

  document.addEventListener('keydown', function (e) {
    var tag = e.target && e.target.tagName;
    if (tag === 'TEXTAREA' || tag === 'INPUT') { if (e.key === 'Escape') { closeSheet(); closePsheet(); } return; }
    if (anyOverlayOpen()) { if (e.key === 'Escape') { ['ovLib', 'ovJump', 'ovExport', 'ovMenu', 'ovProbs'].forEach(closeOv); } return; }
    if ((e.ctrlKey || e.metaKey) && (e.key === 'z' || e.key === 'Z')) { e.preventDefault(); undo(); return; }
    if (e.ctrlKey || e.metaKey || e.altKey) return;
    if (e.key === 'ArrowRight' || e.key === 'PageDown' || e.key === ' ') { e.preventDefault(); nextPage(); }
    else if (e.key === 'ArrowLeft' || e.key === 'PageUp') { e.preventDefault(); prevPage(); }
    else if (e.key === 'ArrowDown') { e.preventDefault(); gotoProb(1); }
    else if (e.key === 'ArrowUp') { e.preventDefault(); gotoProb(-1); }
    else if (e.key === 'a' || e.key === 'A') decide('adopt');
    else if (e.key === 'x' || e.key === 'X') decide('reject');
    else if (e.key === 'm' || e.key === 'M') openPsheet();
    else if (e.key === 'l' || e.key === 'L') openProbs();
    else if (e.key === 'Home') showPage(1);
    else if (e.key === 'End') showPage(S.pageCount);
    else if (e.key === '1') setMode('err');
    else if (e.key === '2') setMode('jp');
    else if (e.key === '3') setMode('more');
    else if (e.key === '0' || e.key === 'Escape') { if (!sheet.hidden) closeSheet(); else if (!psheet.hidden) closePsheet(); else setMode('view'); }
    else if (e.key === 'Delete' || e.key === 'Backspace') { if (S.sel) $('sheetDelete').click(); }
  });

  var resizeTimer = 0;
  function onResize() {
    clearTimeout(resizeTimer);
    resizeTimer = setTimeout(function () { if (S.vp) { layout(); repaintSoon(); } placeSheet(); }, 60);
  }
  window.addEventListener('resize', onResize);
  window.addEventListener('orientationchange', onResize);
  if (window.visualViewport) {
    window.visualViewport.addEventListener('resize', placeSheet);
    window.visualViewport.addEventListener('scroll', placeSheet);
  }
  document.addEventListener('visibilitychange', function () { if (document.hidden) { flushSheet(false); flushPsheet(); saveDocNow(); } });
  window.addEventListener('pagehide', function () { flushSheet(false); flushPsheet(); saveDocNow(); });
}

/* ---------- 起動 ---------- */
async function init() {
  bind();
  updateChrome();
  placeSheet();
  try {
    S.docs = (await DB.all('docs')) || [];
    S.marks = (await DB.all('marks')) || [];
    ((await DB.all('decisions')) || []).forEach(function (r) { if (r && r.pid) S.dec.set(r.pid, r); });
  } catch (e) {
    console.error(e);
    toast('この端末の保存領域を使えません（プライベートブラウズでは使えません）', null, 8000);
  }
  if (!S.marks.length) {
    try {
      var bk = JSON.parse(localStorage.getItem('sv.marksBackup') || '[]');
      if (Array.isArray(bk) && bk.length) {
        for (var i = 0; i < bk.length; i++) { if (bk[i] && bk[i].id) { S.marks.push(bk[i]); await DB.put('marks', bk[i]); } }
        toast('控えから印 ' + S.marks.length + ' 件を復元しました', null, 5000);
      }
    } catch (e) { /* 控えが無い・壊れている */ }
  }
  if (!S.dec.size) {
    try {
      var db2 = JSON.parse(localStorage.getItem('sv.decBackup') || '[]');
      if (Array.isArray(db2) && db2.length) {
        for (var j2 = 0; j2 < db2.length; j2++) { var r2 = db2[j2]; if (r2 && r2.pid) { S.dec.set(r2.pid, r2); await DB.put('decisions', r2); } }
        if (S.dec.size) toast('控えから採用・不採用 ' + S.dec.size + ' 問を復元しました', null, 5000);
      }
    } catch (e) { /* 控えが無い・壊れている */ }
  }
  registerSW();
  if (navigator.storage && navigator.storage.persist) { try { navigator.storage.persist(); } catch (e) { /* 無視 */ } }
  renderLibrary();
  updateOfflineChip();
  checkServerPdfs();
  if (!pdfReady()) { toast('PDF を読む部品を読み込めませんでした。通信できる場所で開き直してください', null, 8000); return; }
  var d = S.docs.filter(function (x) { return x.id === settings.lastDoc; })[0] || S.docs.slice().sort(natCmp)[0];
  if (d) await openDoc(d.id);
}

window.SV = { S: S, settings: settings, showPage: showPage, openDoc: openDoc, buildExport: buildExport, checkOffline: checkOffline, importBuffer: importBuffer, decide: decide };
init();

})();
