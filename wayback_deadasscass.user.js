// ==UserScript==
// @name         Wayback archiver - @deadasscass
// @namespace    wayback-archiver
// @version      1.2
// @description  Saves every archived tweet, picture and video of @deadasscass from the Wayback Machine into a zip. Adds a pink Archive button on web.archive.org and picks the job back up if the browser kills the page.
// @match        https://web.archive.org/*
// @noframes
// @run-at       document-idle
// @grant        none
// ==/UserScript==

/* Wayback archiver for @deadasscass - userscript version: open web.archive.org (home page or any page that is not an archived copy) and tap the pink "Archive" button in the corner. Once tapped it starts (the "Start from first/last page" buttons choose where it begins, any time).
   It reads Wayback's index of twitter.com/deadasscass*, opens every archived page, and builds a zip with:
     txt/all_tweets.txt  EVERY tweet in one single text file (oldest first)
     images/             the pictures
     videos/             the videos + gifs (anything bigger than MAX_VIDEO_MB is skipped so your phone doesn't crash)
                         (tweet pages rarely contain the video link, so videos are looked up in Wayback's index of video.twimg.com)
     log.txt             what worked / what the archive didn't have
   A pink box appears at the top of the page: "Stop & save zip" saves whatever it has so far.
   CONTINUING LATER: progress AND the files not zipped yet are remembered in this browser every ~45 seconds and every time a zip is saved, so if the browser kills the page (phone asleep etc.) nothing is lost. If you stop early, just open
   web.archive.org and tap the Archive button again and it carries on where the last saved zip left off. Unzip all the zips into the
   same folder - the newest zip has the complete all_tweets.txt and log.txt (older copies get replaced). */
(() => {
if (window.top !== window.self || /^\/web\/\d{4,14}[a-z_]*\//.test(location.pathname)) return;
/* ===================== settings (safe to edit) ===================== */
const USER = 'deadasscass';
const HOSTS = ['twitter.com', 'mobile.twitter.com', 'x.com'];
const CONCURRENCY = 2;
const DELAY_MS = 800;
const BACKOFF_MS = 45000;
const PART_MB = 100;
const GET_IMAGES = true;
const GET_VIDEOS = true;
const MAX_VIDEO_MB = 150;
const TRIES_PER_TWEET = 3;

/* ===================== helpers ===================== */
const enc = new TextEncoder();
const sleep = (ms) => new Promise((r) => setTimeout(r, ms));
const mb = (n) => (n / 1048576).toFixed(1);
const reEsc = (s) => s.replace(/[^\w]/g, '\\$&');
const OWN = new RegExp('^https?://(?:www\\.|mobile\\.)?(?:twitter|x)\\.com(?::\\d+)?/' + reEsc(USER) + '(?=[/?#]|$)', 'i');
const SKIP = new RegExp('^https?://[^/]+/' + reEsc(USER) + '/(?:followers|following|followers_you_follow|lists|moments|likes|favorites|account|settings)(?:[/?#]|$)', 'i');
const STATUS = /\/status(?:es)?\/(\d+)/i;
const MEDIA_RE = /pbs\.twimg\.com\/(?:media|tweet_video_thumb|ext_tw_video_thumb|amplify_video_thumb)\//i;
const IMAGE_TYPE = /^(?:image\/|binary\/|application\/octet)/i;
const VIDEO_TYPE = /^(?:video\/|binary\/|application\/octet|application\/mp4)/i;
const JUNK = /javascript is (?:not available|disabled)|first to know|something went wrong|don.t miss what.s happening|^(?:twitter|x)$/i;

const fmtTs = (ts) => ts.replace(/^(\d{4})(\d\d)(\d\d)(\d\d)(\d\d)(\d\d)$/, '$1-$2-$3 $4:$5:$6');
const fmtMs = (ms) => new Date(ms).toISOString().replace('T', ' ').slice(0, 19) + ' UTC';
const idToMs = (id) => {
  try {
    const n = BigInt(id);
    if (n < BigInt('29700859247')) return 0;
    return Number((n >> BigInt(22)) + BigInt('1288834974657'));
  } catch (e) {
    return 0;
  }
};
const cmpId = (a, b) => {
  try {
    const x = BigInt(a), y = BigInt(b);
    return x < y ? -1 : x > y ? 1 : 0;
  } catch (e) {
    return a < b ? -1 : 1;
  }
};

/* ---------- tiny zip writer (no compression, no libraries) ---------- */
const CRC = (() => {
  const t = new Uint32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c >>> 0;
  }
  return t;
})();
const crc32 = (u8) => {
  let c = 0xffffffff;
  for (let i = 0; i < u8.length; i++) c = CRC[(c ^ u8[i]) & 255] ^ (c >>> 8);
  return (c ^ 0xffffffff) >>> 0;
};
class Zip {
  constructor() { this.parts = []; this.central = []; this.offset = 0; this.count = 0; this.bytes = 0; }
  add(name, data) {
    const body = typeof data === 'string' ? enc.encode(data) : data;
    const blob = new Blob([body]);
    const crc = crc32(body);
    this.addRaw(name, blob, body.length, crc);
    return { blob: blob, size: body.length, crc: crc };
  }
  addRaw(name, part, size, crc) {
    const nb = enc.encode(name);
    const d = new Date();
    const tm = (d.getHours() << 11) | (d.getMinutes() << 5) | (d.getSeconds() >> 1);
    const dt = ((d.getFullYear() - 1980) << 9) | ((d.getMonth() + 1) << 5) | d.getDate();
    const lh = new DataView(new ArrayBuffer(30));
    lh.setUint32(0, 0x04034b50, true); lh.setUint16(4, 20, true); lh.setUint16(6, 0x0800, true); lh.setUint16(8, 0, true);
    lh.setUint16(10, tm, true); lh.setUint16(12, dt, true); lh.setUint32(14, crc, true);
    lh.setUint32(18, size, true); lh.setUint32(22, size, true);
    lh.setUint16(26, nb.length, true); lh.setUint16(28, 0, true);
    const ch = new DataView(new ArrayBuffer(46));
    ch.setUint32(0, 0x02014b50, true); ch.setUint16(4, 20, true); ch.setUint16(6, 20, true); ch.setUint16(8, 0x0800, true); ch.setUint16(10, 0, true);
    ch.setUint16(12, tm, true); ch.setUint16(14, dt, true); ch.setUint32(16, crc, true);
    ch.setUint32(20, size, true); ch.setUint32(24, size, true);
    ch.setUint16(28, nb.length, true); ch.setUint16(30, 0, true); ch.setUint16(32, 0, true);
    ch.setUint16(34, 0, true); ch.setUint16(36, 0, true); ch.setUint32(38, 0, true); ch.setUint32(42, this.offset, true);
    this.parts.push(lh.buffer, nb, part);
    this.central.push(ch.buffer, nb);
    this.offset += 30 + nb.length + size;
    this.count++;
    this.bytes += size;
  }
  blob() {
    let cd = 0;
    this.central.forEach((p) => { cd += p.byteLength; });
    const end = new DataView(new ArrayBuffer(22));
    end.setUint32(0, 0x06054b50, true); end.setUint16(4, 0, true); end.setUint16(6, 0, true);
    end.setUint16(8, this.count, true); end.setUint16(10, this.count, true);
    end.setUint32(12, cd, true); end.setUint32(16, this.offset, true); end.setUint16(20, 0, true);
    return new Blob(this.parts.concat(this.central, [end.buffer]), { type: 'application/zip' });
  }
}
const save = (blob, name) => {
  const a = document.createElement('a');
  a.href = URL.createObjectURL(blob);
  a.download = name;
  a.style.display = 'none';
  document.body.appendChild(a);
  a.click();
  setTimeout(() => a.remove(), 1000);
};

/* ---------- remembering progress between runs (kept in this browser's storage) ---------- */
const STORE_KEY = 'wayback:' + USER.toLowerCase();
const withStore = (mode, fn, names, ms, raw) => Promise.race([
  new Promise((resolve, reject) => {
    const open = indexedDB.open('wayback_archiver', 2);
    open.onupgradeneeded = () => {
      ['progress', 'files'].forEach((n) => { if (!open.result.objectStoreNames.contains(n)) open.result.createObjectStore(n); });
    };
    open.onerror = () => reject(open.error || new Error('storage unavailable'));
    open.onsuccess = () => {
      const db = open.result;
      try {
        const tx = db.transaction(names || 'progress', mode);
        const req = fn(raw ? tx : tx.objectStore(names || 'progress'));
        tx.oncomplete = () => { db.close(); resolve(req ? req.result : undefined); };
        tx.onabort = tx.onerror = () => { db.close(); reject(tx.error || new Error('storage error')); };
      } catch (e) { db.close(); reject(e); }
    };
  }),
  sleep(ms || 8000).then(() => { throw new Error('storage did not answer'); })
]);
const RUN_KEY = 'running:' + USER.toLowerCase();
const FILE_RANGE = () => IDBKeyRange.bound(USER + ':', USER + ':\uffff');
const stashGet = () => withStore('readonly', (s) => s.get(STORE_KEY));
const stashPut = (v) => withStore('readwrite', (s) => s.put(v, STORE_KEY));
const beatGet = () => withStore('readonly', (s) => s.get(RUN_KEY));
const beatPut = () => withStore('readwrite', (s) => s.put(Date.now(), RUN_KEY));
const beatDel = () => withStore('readwrite', (s) => s.delete(RUN_KEY));
const filesGet = () => withStore('readonly', (s) => s.getAll(FILE_RANGE()), 'files', 30000);
const filesClear = () => withStore('readwrite', (s) => s.delete(FILE_RANGE()), 'files', 15000);
/* forget everything saved for this user (used by "Start over") */
const wipeAll = () => withStore('readwrite', (tx) => {
  tx.objectStore('files').delete(FILE_RANGE());
  tx.objectStore('progress').delete(RUN_KEY);
  return tx.objectStore('progress').delete(STORE_KEY);
}, ['files', 'progress'], 15000, true);
/* checkpoint: the files not in a zip yet + the progress list, written together in ONE step so they always match */
const ckptWrite = (recs, snap) => withStore('readwrite', (tx) => {
  recs.forEach((x) => tx.objectStore('files').put(x, USER + ':' + x.n));
  tx.objectStore('progress').put(snap, STORE_KEY);
  return tx.objectStore('progress').put(Date.now(), RUN_KEY);
}, ['files', 'progress'], 60000, true);
/* a zip was handed over: its files no longer need keeping, and the progress list moves on with it */
const flushWrite = (snap, final) => withStore('readwrite', (tx) => {
  tx.objectStore('files').delete(FILE_RANGE());
  const p = tx.objectStore('progress');
  if (snap) p.put(snap, STORE_KEY); else p.delete(STORE_KEY);
  return final || !snap ? p.delete(RUN_KEY) : p.put(Date.now(), RUN_KEY);
}, ['files', 'progress'], 20000, true);

/* ---------- reading tweets out of archived pages ---------- */
const clean = (s) => s.replace(/\u00a0/g, ' ').replace(/[ \t]+\n/g, '\n').replace(/\n{3,}/g, '\n\n').trim();
const textOf = (el) => {
  const c = el.cloneNode(true);
  c.querySelectorAll('a[data-expanded-url]').forEach((a) => a.replaceWith(a.getAttribute('data-expanded-url')));
  c.querySelectorAll('img[alt]').forEach((i) => i.replaceWith(i.getAttribute('alt')));
  c.querySelectorAll('br').forEach((b) => b.replaceWith('\n'));
  return clean(c.textContent || '');
};
const fixUrl = (u) => u.trim().replace(/^\/\//, 'https://');
const imgsIn = (el) => {
  const set = new Set();
  el.querySelectorAll('[data-image-url], img[src]').forEach((n) => {
    set.add(n.getAttribute('data-image-url') || n.getAttribute('src') || '');
  });
  return Array.from(set).filter((u) => MEDIA_RE.test(u)).map(fixUrl);
};
const baseOf = (u) => u.replace(/\?.*$/, '').replace(/:(?:large|medium|small|thumb|orig|\d+x\d+)$/i, '');
const variants = (u) => {
  const q = /[?&]format=(\w+)/.exec(u);
  const base = baseOf(u);
  const fmt = q ? q[1] : 'jpg';
  const hasExt = /\.\w+$/.test(base.replace(/^https?:\/\/[^/]+/, ''));
  const list = hasExt
    ? [u, base, base + ':orig', base + ':large']
    : [u, base + '.' + fmt, base + '?format=' + fmt + '&name=orig', base + '?format=' + fmt + '&name=large', base];
  return list.filter((v, i) => list.indexOf(v) === i);
};
const extFrom = (type, u) => {
  const f = /image\/(jpe?g|png|gif|webp)/i.exec(type || '') || /\.(jpe?g|png|gif|webp)(?=[:?]|$)/i.exec(u);
  return f ? f[1].toLowerCase().replace('jpeg', 'jpg') : 'jpg';
};
const stemOf = (base) => base.replace(/^https?:\/\/[^/]+/, '').split('/').pop().replace(/\.\w+$/, '').replace(/[^\w.-]+/g, '_');
const VIDEO_RE = /https?:\/\/(?:(?:video|pbs)\.twimg\.com|v\.cdn\.vine\.co)\/[^\s"'<>)\\]+?\.mp4(?:\?[^\s"'<>)\\]*)?/gi;
const vidsIn = (el) => {
  const seen = new Set(), out = [];
  (el.outerHTML.match(VIDEO_RE) || []).forEach((m) => {
    const u = m.replace(/&amp;/g, '&');
    const b = baseOf(u);
    if (!seen.has(b)) { seen.add(b); out.push(u); }
  });
  return out;
};
const addUniq = (arr, list) => { list.forEach((u) => { if (!arr.some((x) => baseOf(x) === baseOf(u))) arr.push(u); }); };
const vidExt = (type, u) => {
  const f = /video\/(mp4|webm|quicktime)/i.exec(type || '') || /\.(mp4|webm|mov)(?=[?]|$)/i.exec(u);
  return f ? f[1].toLowerCase().replace('quicktime', 'mov') : 'mp4';
};
/* video tweets only show a thumbnail in the page; the thumbnail's id tells us where the mp4 lives on video.twimg.com */
const isVideoThumb = (u) => /pbs\.twimg\.com\/(?:ext_tw_video_thumb|amplify_video_thumb|tweet_video_thumb)\//i.test(u);
const videoPlans = (thumbs) => {
  const plans = [], seen = new Set();
  thumbs.forEach((u) => {
    let m, key = '', prefixes = [];
    if ((m = /pbs\.twimg\.com\/ext_tw_video_thumb\/(\d+)\//i.exec(u))) { key = 'e' + m[1]; prefixes = ['video.twimg.com/ext_tw_video/' + m[1] + '/', 'pbs.twimg.com/ext_tw_video/' + m[1] + '/']; }
    else if ((m = /pbs\.twimg\.com\/amplify_video_thumb\/(\d+)\//i.exec(u))) { key = 'a' + m[1]; prefixes = ['video.twimg.com/amplify_video/' + m[1] + '/']; }
    else if ((m = /pbs\.twimg\.com\/tweet_video_thumb\/([\w-]+)/i.exec(u))) { key = 'g' + m[1]; prefixes = ['video.twimg.com/tweet_video/' + m[1] + '.mp4', 'pbs.twimg.com/tweet_video/' + m[1] + '.mp4']; }
    if (key && !seen.has(key)) { seen.add(key); plans.push({ key: key, prefixes: prefixes }); }
  });
  return plans;
};
const looksMp4 = (u8) => u8.length > 12 && /^(?:ftyp|moov|mdat|free|skip|wide)$/.test(String.fromCharCode(u8[4], u8[5], u8[6], u8[7]));
/* a cut-off / partial copy (Wayback often only kept the first few KB of a video) fails this: its last box claims to be longer than the file */
const mp4Complete = (u8) => {
  const dv = new DataView(u8.buffer, u8.byteOffset, u8.byteLength);
  let off = 0, moov = false, data = false;
  while (off + 8 <= u8.length) {
    let size = dv.getUint32(off), hdr = 8;
    const type = String.fromCharCode(u8[off + 4], u8[off + 5], u8[off + 6], u8[off + 7]);
    if (size === 1) { if (off + 16 > u8.length) return false; size = dv.getUint32(off + 8) * 4294967296 + dv.getUint32(off + 12); hdr = 16; }
    else if (size === 0) size = u8.length - off;
    if (size < hdr) return false;
    if (type === 'moov') moov = true;
    if (type === 'mdat' || type === 'moof') data = true;
    off += size;
  }
  return off <= u8.length && moov && data;
};

const extract = (html, hint) => {
  const doc = new DOMParser().parseFromString(html, 'text/html');
  const me = USER.toLowerCase();
  const out = [];
  const push = (t) => { t.vids = t.vids || []; if (/^\d+$/.test(t.id) && (t.text || t.imgs.length || t.vids.length)) out.push(t); };
  const meta = (n) => {
    const e = doc.querySelector('meta[property="' + n + '"], meta[name="' + n + '"]');
    return e ? (e.getAttribute('content') || '').trim() : '';
  };
  const metaVids = () => ['og:video:url', 'og:video:secure_url', 'og:video', 'twitter:player:stream'].map(meta).filter((u) => /\.mp4(?:\?|$)/i.test(u) && /^(?:https?:)?\/\//.test(u)).map(fixUrl);

  /* old desktop Twitter markup */
  doc.querySelectorAll('.tweet[data-tweet-id], [data-tweet-id][data-screen-name]').forEach((el) => {
    const name = el.getAttribute('data-screen-name') || '';
    const rter = (el.getAttribute('data-retweeter') || '').toLowerCase();
    if (name.toLowerCase() !== me && rter !== me) return;
    const tx = el.querySelector('.js-tweet-text, .tweet-text, .TweetTextSize');
    const qt = el.querySelector('.QuoteTweet-text');
    const tm = el.querySelector('[data-time-ms]');
    let text = tx ? textOf(tx) : '';
    if (qt) text += (text ? '\n' : '') + '[quoted] ' + textOf(qt);
    push({ id: el.getAttribute('data-tweet-id') || '', user: name || USER, rt: name.toLowerCase() !== me, text: text, ms: tm ? Number(tm.getAttribute('data-time-ms')) || 0 : 0, imgs: imgsIn(el), vids: vidsIn(el) });
  });

  /* old mobile Twitter markup */
  if (!out.length) {
    doc.querySelectorAll('.tweet-text[data-id]').forEach((el) => {
      const row = el.closest('table') || el.parentElement;
      const un = row && row.querySelector('.username');
      const who = un ? (un.textContent || '').replace(/[@\s]/g, '') : '';
      const id = el.getAttribute('data-id') || '';
      if (who ? who.toLowerCase() !== me : !(hint && hint.id === id)) return;
      push({ id: id, user: who || USER, rt: false, text: textOf(el.querySelector('.dir-ltr, .dir-rtl') || el), ms: 0, imgs: row ? imgsIn(row) : [], vids: row ? vidsIn(row) : [] });
    });
  }

  /* a video tweet's own page lists the mp4 in its meta tags */
  if (hint && out.length) {
    const mine = out.find((t) => t.id === hint.id);
    if (mine) addUniq(mine.vids, metaVids());
  }

  /* last resort for a single-tweet page: the meta tags / title */
  if (!out.length && hint) {
    let text = (meta('og:description') || meta('twitter:description')).replace(/^[\u201c"]+|[\u201d"]+$/g, '').trim();
    if (!text || JUNK.test(text)) {
      const m = /^[\s\S]*? on (?:Twitter|X): ["\u201c]([\s\S]*?)["\u201d](?: \/ (?:Twitter|X))?$/.exec((doc.title || '').trim());
      text = m ? m[1].trim() : '';
    }
    if (JUNK.test(text)) text = '';
    const imgs = [meta('og:image'), meta('twitter:image')].filter((u) => u && MEDIA_RE.test(u)).map(fixUrl);
    push({ id: hint.id, user: USER, rt: false, text: text, ms: 0, imgs: imgs, vids: metaVids() });
  }
  return out;
};

const block = (t) => {
  const ms = t.ms || idToMs(t.id);
  const lines = ['[' + (ms ? fmtMs(ms) : 'date unknown') + '] ' + (t.rt ? 'RT ' : '') + '@' + t.user + '  https://twitter.com/' + t.user + '/status/' + t.id, t.text || '(no text found)'];
  t.imgs.forEach((i) => lines.push('  image: ' + (i.file ? 'images/' + i.file : (i.pending ? '(not saved yet) ' : '(not in archive) ') + i.url)));
  (t.vids || []).forEach((v) => lines.push('  video: ' + (v.file ? 'videos/' + v.file : (v.pending ? '(not saved yet) ' : v.skip ? '(too big to save, skipped) ' : '(not in archive) ') + v.url)));
  if ((t.vt || []).length && !(t.vids || []).length) lines.push('  video: (video tweet - mp4 not saved) ' + t.vt[0]);
  return lines.join('\n') + '\n';
};

/* ===================== the main job ===================== */
const run = async (fresh) => {
  if (window.__wbRunning) { console.log('[wayback] already running'); return; }
  window.__wbRunning = true;
  const old = document.getElementById('wb-panel');
  if (old) old.remove();

  let stopped = false, pausedUntil = 0, nextSlot = 0, delay = DELAY_MS, streak = 0;
  let done = 0, ran = 0, part = 1, zip = new Zip(), tasks = [], banner = '', bannerUntil = 0, lock = null;
  let discard = false, indexBad = false, storageBad = false, resumed = false, legacy = false, startBtn = null, newestFirst = !!window.__wbNewest, remembering = Promise.resolve();
  let fileSeq = 0, fileQueue = [], lastCkpt = Date.now(), sinceCkpt = 0, hiddenAt = 0, onVis = null, recovered = 0, redone = 0;
  const active = new Set(), tweets = new Map(), images = new Map(), used = new Set(), doneKeys = new Set();
  const logLines = [], stats = { img: 0, vid: 0, miss: 0, bytes: 0 };

  /* ---- little status panel at the top of the page ---- */
  const mk = (tag, css, txt) => {
    const e = document.createElement(tag);
    e.style.cssText = css || '';
    if (txt) e.textContent = txt;
    return e;
  };
  const FONT = 'ui-rounded,"SF Pro Rounded","Arial Rounded MT Bold","Hiragino Maru Gothic ProN",Nunito,Quicksand,system-ui,sans-serif';
  const BTN = 'font:700 13px/1 ' + FONT + ';padding:10px 16px;border:0;border-radius:999px;color:#fff;letter-spacing:.2px;background:linear-gradient(135deg,#ff9ccc,#ff5fa2);box-shadow:0 4px 12px rgba(255,95,162,.38)';
  const ROSE = ';background:linear-gradient(135deg,#ffa6b9,#ff6b8f);box-shadow:0 4px 12px rgba(255,107,143,.4)';
  const LILAC = ';background:linear-gradient(135deg,#cdb0ff,#9f82f7);box-shadow:0 4px 12px rgba(159,130,247,.4)';
  const SOFT = ';color:#6b2d5c;background:linear-gradient(135deg,#f0e4fb,#d9c8f0);box-shadow:0 3px 10px rgba(180,150,220,.35)';
  const panel = mk('div', 'position:fixed;top:8px;left:8px;right:8px;z-index:2147483647;box-sizing:border-box;max-height:calc(100vh - 16px);overflow-y:auto;padding:14px 16px;border-radius:24px;border:2px solid #ffc6e0;color:#6b2d5c;font:600 13px/1.5 ' + FONT + ';background:linear-gradient(135deg,#fff6fb 0%,#ffeaf5 45%,#f1e8ff 100%);box-shadow:0 12px 34px rgba(236,110,173,.38),0 0 0 5px rgba(255,255,255,.65)');
  panel.id = 'wb-panel';
  const head = mk('div', 'display:flex;align-items:center;justify-content:space-between;gap:8px');
  const title = mk('div', 'font:800 16px/1.2 ' + FONT + ';color:#d6336c;letter-spacing:.2px', '\ud83c\udf80 Wayback \u2192 @' + USER);
  const spark = mk('div', 'font-size:18px;line-height:1', '\u2728');
  const bar = mk('div', 'height:12px;margin:10px 0;border-radius:999px;background:#ffdcec;overflow:hidden;box-shadow:inset 0 1px 3px rgba(214,51,108,.25)');
  const fill = mk('div', 'height:100%;width:4%;border-radius:999px;background:linear-gradient(90deg,#ffa0cf,#ff6fae 55%,#c79bff);transition:width .6s ease');
  const msg = mk('div', 'word-break:break-word;color:#7a3d6b', 'Starting\u2026');
  const row = mk('div', 'margin-top:12px;display:flex;flex-wrap:wrap;gap:8px');
  const stopBtn = mk('button', BTN + ROSE, '\ud83d\udcbe Stop & save zip');
  stopBtn.onclick = () => { stopped = true; active.forEach((a) => a.abort()); if (goNow) goNow(); };
  row.appendChild(stopBtn);
  /* two buttons: pick where the remaining pages start. Works any time; tapping one during the short start countdown starts right away */
  let goNow = null;
  const firstBtn = mk('button', '', ''), lastBtn = mk('button', '', '');
  const paintOrder = () => {
    firstBtn.style.cssText = BTN + (newestFirst ? SOFT : '');
    lastBtn.style.cssText = BTN + (newestFirst ? '' : SOFT);
    firstBtn.textContent = (newestFirst ? '' : '\u2714 ') + '\u23ee\ufe0f Start from first page';
    lastBtn.textContent = (newestFirst ? '\u2714 ' : '') + '\u23ed\ufe0f Start from last page';
  };
  const pickOrder = (newest) => {
    newestFirst = newest;
    window.__wbNewest = newest;
    paintOrder();
    say(newest ? 'Going from the LAST (newest) page backwards.' : 'Going from the FIRST (oldest) page forwards.', 6000);
    if (goNow) goNow();
  };
  firstBtn.onclick = () => pickOrder(false);
  lastBtn.onclick = () => pickOrder(true);
  paintOrder();
  row.appendChild(firstBtn);
  row.appendChild(lastBtn);
  head.appendChild(title);
  head.appendChild(spark);
  bar.appendChild(fill);
  panel.appendChild(head);
  panel.appendChild(bar);
  panel.appendChild(msg);
  panel.appendChild(row);
  document.body.appendChild(panel);

  const status = () => '\ud83d\udc8c pages ' + done + '/' + tasks.length + ' \u00b7 \ud83c\udf38 tweets ' + tweets.size + ' \u00b7 \ud83d\udcf7 images ' + stats.img + (stats.miss ? ' (+' + stats.miss + ' not in archive)' : '') + ' \u00b7 \ud83c\udfac videos ' + stats.vid + ' \u00b7 ' + mb(stats.bytes) + ' MB';
  const say = (s, hold) => { banner = s; bannerUntil = Date.now() + (hold || 6000); msg.textContent = s; console.log('[wayback] ' + s); };
  const sparks = ['\u2728', '\ud83d\udc96', '\ud83c\udf38', '\ud83e\udd8b', '\ud83d\udcab'];
  let sparkAt = 0;
  const timer = setInterval(() => {
    msg.textContent = Date.now() < bannerUntil ? banner : status();
    spark.textContent = sparks[++sparkAt % sparks.length];
    fill.style.width = Math.max(4, tasks.length ? Math.min(100, Math.round(100 * done / tasks.length)) : 4) + '%';
  }, 700);
  const end = (text) => {
    clearInterval(timer);
    stopBtn.remove();
    firstBtn.remove();
    lastBtn.remove();
    if (startBtn) startBtn.remove();
    const x = mk('button', BTN + SOFT, 'Close \u2715');
    x.onclick = () => panel.remove();
    row.appendChild(x);
    spark.textContent = '\ud83d\udc96';
    if (tasks.length && tasks.every((t) => doneKeys.has(t.key))) fill.style.width = '100%';
    msg.textContent = '\u2728 ' + text;
    console.log('[wayback] ' + text);
  };
  /* shown only when continuing from saved progress; needs two taps so it can't be hit by accident */
  const offerStartOver = () => {
    const label = '\ud83d\udd04 Start over (delete saved progress)';
    let armedUntil = 0;
    startBtn = mk('button', BTN + SOFT, label);
    startBtn.onclick = () => {
      if (Date.now() > armedUntil) {
        armedUntil = Date.now() + 6000;
        startBtn.textContent = 'Tap again to delete progress & restart';
        setTimeout(() => { if (startBtn) startBtn.textContent = label; }, 6000);
        return;
      }
      discard = true;
      stopped = true;
      active.forEach((a) => a.abort());
      say('Deleting saved progress and starting over\u2026', 60000);
      if (goNow) goNow();
    };
    row.appendChild(startBtn);
  };

  /* ---- polite, retrying downloader ---- */
  const pace = async () => {
    for (;;) {
      if (stopped) return;
      const now = Date.now();
      const t = Math.max(now, nextSlot, pausedUntil);
      if (t <= now) { nextSlot = now + delay; return; }
      await sleep(Math.min(t - now, 500));
    }
  };
  const get = async (url, as, max) => {
    for (let i = 0; i < 5 && !stopped; i++) {
      await pace();
      if (stopped) break;
      const ac = new AbortController();
      active.add(ac);
      const timeout = setTimeout(() => ac.abort(), max ? 300000 : 90000);
      let code = 0, retryAfter = 0;
      try {
        const res = await fetch(url, { signal: ac.signal });
        code = res.status;
        if (res.ok) {
          if (max && Number(res.headers.get('content-length')) > max) { ac.abort(); return { status: 413 }; }
          const type = res.headers.get('content-type') || '';
          const data = as === 'text' ? await res.text() : new Uint8Array(await res.arrayBuffer());
          streak = 0;
          return { status: code, data: data, type: type, len: Number(res.headers.get('content-length')) || 0, total: Number((/\/(\d+)\s*$/.exec(res.headers.get('content-range') || '') || [0, 0])[1]) || 0 };
        }
        retryAfter = Number(res.headers.get('retry-after')) || 0;
      } catch (e) {
        code = 0;
      } finally {
        clearTimeout(timeout);
        active.delete(ac);
      }
      if (stopped) break;
      if (code && code !== 429 && code < 500) return { status: code };
      streak++;
      const wait = code === 429 ? Math.max(retryAfter * 1000, BACKOFF_MS * (i + 1)) : 5000 * (i + 1);
      pausedUntil = Math.max(pausedUntil, Date.now() + wait);
      if (code === 429) delay = Math.min(Math.round(delay * 1.5), 4000);
      say('Wayback said ' + (code || 'network error') + ' - pausing ' + Math.round(wait / 1000) + 's, then retrying\u2026', wait);
      if (streak >= 20) { stopped = true; say('Too many failures in a row - saving what I have so far.', 30000); }
    }
    return { status: stopped ? -1 : 0 };
  };

  /* ---- bookkeeping ---- */
  const uniq = (path) => {
    const dot = path.lastIndexOf('.');
    const hasExt = dot > path.lastIndexOf('/');
    const stem = hasExt ? path.slice(0, dot) : path;
    const ext = hasExt ? path.slice(dot) : '';
    let p = path, n = 1;
    while (used.has(p.toLowerCase())) p = stem + '_' + (++n) + ext;
    used.add(p.toLowerCase());
    return p;
  };
  const slug = (u) => {
    const m = STATUS.exec(u);
    if (m) return 'status_' + m[1];
    return ('profile' + u.replace(OWN, '')).replace(/\W+/g, '_').replace(/_+$/, '').slice(0, 60);
  };
  const note = (tag, cap, more) => { logLines.push((tag + '         ').slice(0, 9) + fmtTs(cap.ts) + '  ' + cap.url + (more ? '  ' + more : '')); };
  /* ---- progress that survives between runs ---- */
  const videosLeft = () => GET_VIDEOS && Array.from(tweets.values()).some((t) => t.vt && t.vt.length && !doneKeys.has('v' + t.id));
  const complete = () => !stopped && !indexBad && tasks.length > 0 && tasks.every((t) => doneKeys.has(t.key)) && !videosLeft();
  const snapshot = () => ({
    v: 4, user: USER, saved: new Date().toISOString(), part: part,
    stats: { img: stats.img, vid: stats.vid, miss: stats.miss, bytes: stats.bytes },
    done: Array.from(doneKeys), used: Array.from(used), log: logLines.slice(),
    /* images/videos still being fetched (or cut off) are left out so they get fetched again next time */
    images: Array.from(images.values()).filter((i) => !i.pending).map((i) => ({ url: i.url, file: i.file, skip: !!i.skip })),
    tweets: Array.from(tweets.values()).map((t) => ({ id: t.id, user: t.user, rt: t.rt, text: t.text, ms: t.ms, vt: t.vt || [], imgs: t.imgs.filter((i) => !i.pending).map((i) => i.url), vids: t.vids.filter((i) => !i.pending).map((i) => i.url) }))
  });
  const restore = (s) => {
    (s.images || []).forEach((i) => images.set(i.url, { url: i.url, file: i.file || '', skip: !!i.skip }));
    (s.tweets || []).forEach((t) => tweets.set(t.id, { id: t.id, user: t.user, rt: !!t.rt, text: t.text || '', ms: t.ms || 0, vt: Array.from(new Set((t.vt || []).concat((t.imgs || []).filter(isVideoThumb)))), imgs: (t.imgs || []).map((u) => images.get(u)).filter(Boolean), vids: (t.vids || []).map((u) => images.get(u)).filter(Boolean) }));
    /* finished pages are never fetched again, whatever version saved them (videos are looked up separately, from the saved tweets) */
    (s.done || []).forEach((k) => doneKeys.add(k));
    legacy = !Array.isArray(s.done);
    (s.used || []).forEach((u) => used.add(u));
    (s.log || []).forEach((l) => logLines.push(l));
    const st = s.stats || {};
    stats.img = st.img || 0; stats.vid = st.vid || 0; stats.miss = st.miss || 0; stats.bytes = st.bytes || 0;
    part = s.part || 1;
    /* saves from before the video check counted tiny cut-off video files as done: forget those videos so they get looked up and checked again
       (a good copy gets the same file name, so it replaces the broken one when you unzip over it) */
    if ((s.v || 1) < 4) {
      tweets.forEach((t) => {
        if (!t.vt || !t.vt.length) return;
        const keep = [];
        t.vids.forEach((v) => {
          if (v.file) {
            images.delete(v.url); used.delete('videos/' + v.file); stats.vid = Math.max(0, stats.vid - 1); redone++;
            logLines.push('REDO      videos/' + v.file + '  (earlier copy may be broken; replaced if a good copy exists)');
          } else keep.push(v);
        });
        t.vids = keep;
        doneKeys.delete('v' + t.id);
      });
    }
  };
  const wipe = () => {
    tweets.clear(); images.clear(); doneKeys.clear(); used.clear(); logLines.length = 0;
    stats.img = 0; stats.vid = 0; stats.miss = 0; stats.bytes = 0; part = 1;
  };
  /* called whenever a zip is handed over: what is in that zip counts as safely saved. A fully finished run clears it. */
  const remember = (final) => {
    const snap = complete() ? null : snapshot();
    return chain(() => (discard ? null : flushWrite(snap, !!final)));
  };
  const chain = (fn) => { remembering = remembering.then(fn).catch(() => { storageBad = true; }); return remembering; };
  /* every ~45 seconds (not only when a zip is saved): keep the not-yet-zipped files + progress, so a page the browser kills while the phone sleeps loses nothing */
  const checkpoint = () => {
    lastCkpt = Date.now(); sinceCkpt = 0;
    if (storageBad || discard) return;
    const recs = fileQueue.splice(0), snap = snapshot();
    chain(() => ckptWrite(recs, snap));
  };
  const flush = (final) => {
    const name = USER + '_wayback' + (final && part === 1 ? '' : '_part' + part) + '.zip';
    const blob = zip.blob();
    zip = new Zip();
    part++;
    fileQueue.length = 0; /* everything queued so far is inside this zip */
    save(blob, name);
    const b = mk('button', BTN + LILAC, '\ud83c\udf81 Save ' + name + ' (' + mb(blob.size) + ' MB)');
    b.onclick = () => save(blob, name);
    row.appendChild(b);
    remember(final);
  };
  const addFile = (path, data) => {
    const len = data.length;
    if (zip.count && (zip.bytes + len > PART_MB * 1e6 || zip.count >= 60000)) flush(false);
    const r = zip.add(path, data);
    stats.bytes += len;
    if (!storageBad) fileQueue.push({ n: fileSeq++, name: path, blob: r.blob, size: r.size, crc: r.crc });
  };
  const addTweet = (t) => {
    let r = tweets.get(t.id);
    if (!r) {
      r = { id: t.id, user: t.user, rt: t.rt, text: t.text, ms: t.ms, imgs: [], vids: [], vt: [] };
      tweets.set(t.id, r);
    } else {
      if (!r.text && t.text) r.text = t.text;
      if (!r.ms && t.ms) r.ms = t.ms;
    }
    (t.imgs || []).filter(isVideoThumb).map(baseOf).forEach((u) => { if (r.vt.indexOf(u) < 0) r.vt.push(u); });
    return r;
  };

  /* ---- Wayback index (CDX) ---- */
  const listCaptures = async (prefix) => {
    const out = [];
    let key = '';
    for (let page = 0; page < 100 && !stopped; page++) {
      const url = 'https://web.archive.org/cdx/search/cdx?url=' + encodeURIComponent(prefix) +
        '&matchType=prefix&output=json&fl=timestamp,original,mimetype,statuscode&filter=statuscode:200&collapse=digest&limit=20000&showResumeKey=true' +
        (key ? '&resumeKey=' + key : '');
      const r = await get(url, 'text');
      if (typeof r.data !== 'string') {
        indexBad = true;
        logLines.push('Index request failed for ' + prefix + ' (HTTP ' + r.status + ')');
        say('Could not read the Wayback index for ' + prefix + ' (HTTP ' + r.status + ')', 4000);
        break;
      }
      let rows = [];
      try { rows = JSON.parse(r.data); } catch (e) { rows = []; }
      let next = '';
      const gap = rows.findIndex((x) => Array.isArray(x) && x.length === 0);
      if (gap >= 0) { next = (rows[gap + 1] && rows[gap + 1][0]) || ''; rows = rows.slice(0, gap); }
      rows.forEach((x) => { if (x[0] !== 'timestamp') out.push({ ts: x[0], url: x[1], mime: String(x[2] || '').toLowerCase() }); });
      if (!next) break;
      key = next;
    }
    return out;
  };

  /* ---- images + videos ---- (each of these returns true once the job is settled, false if it should be retried when you continue) */
  const grabMedia = async (rec, u, cap, vid) => {
    const base = baseOf(u);
    let img = images.get(base);
    if (!img) {
      img = { url: base, file: '', pending: true };
      images.set(base, img);
      let flaky = false;
      const tries = vid ? [u, base].filter((v, i, a) => a.indexOf(v) === i) : variants(u);
      for (const v of tries) {
        const r = await get('https://web.archive.org/web/' + cap.ts + (vid ? 'id_/' : 'im_/') + v, 'buf', vid ? MAX_VIDEO_MB * 1048576 : 0);
        if (stopped) break;
        if (vid && r.status === 413) { img.skip = true; break; }
        if (r.data && r.data.length > 32 && (vid ? VIDEO_TYPE : IMAGE_TYPE).test(r.type)) {
          if (vid && looksMp4(r.data) && !mp4Complete(r.data)) { note('PARTIAL', cap, 'cut-off video skipped: ' + v); continue; }
          const name = uniq((vid ? 'videos/' : 'images/') + rec.id + '_' + stemOf(base) + '.' + (vid ? vidExt(r.type, v) : extFrom(r.type, v)));
          addFile(name, r.data);
          img.file = name.slice(7);
          if (vid) stats.vid++; else stats.img++;
          break;
        }
        if (!r.status) flaky = true;
      }
      /* settled = saved, or the archive clearly doesn't have it. Anything else is tried again when you continue. */
      if (img.file || img.skip || (!stopped && !flaky)) {
        delete img.pending;
        if (!img.file && !img.skip) stats.miss++;
      }
    }
    const list = vid ? rec.vids : rec.imgs;
    if (list.indexOf(img) < 0) list.push(img);
    return !img.pending;
  };
  const saveDirectImage = async (cap) => {
    const vid = cap.mime.indexOf('video/') === 0;
    if (vid && !GET_VIDEOS) return true;
    const r = await get('https://web.archive.org/web/' + cap.ts + (vid ? 'id_/' : 'im_/') + cap.url, 'buf', vid ? MAX_VIDEO_MB * 1048576 : 0);
    if (!r.data || r.data.length < 32) {
      if (r.status === -1) return false;
      note(r.status === 404 ? '404' : r.status === 413 ? 'TOOBIG' : 'FAIL', cap, 'HTTP ' + r.status);
      if (!r.status) return false;
      if (r.status !== 413) stats.miss++;
      return true;
    }
    if (vid && looksMp4(r.data) && !mp4Complete(r.data)) { note('PARTIAL', cap, 'cut-off video skipped'); stats.miss++; return true; }
    addFile(uniq((vid ? 'videos/' : 'images/') + cap.ts + '_' + slug(cap.url) + '.' + (vid ? vidExt(r.type, cap.url) : extFrom(r.type, cap.url))), r.data);
    if (vid) stats.vid++; else stats.img++;
    note(vid ? 'VIDEO' : 'IMAGE', cap);
    return true;
  };

  /* ---- videos: ask Wayback's index which mp4 files it has for this video id, then download the best one ---- */
  const tsNow = () => new Date().toISOString().replace(/\D/g, '').slice(0, 14);
  const findMp4s = async (prefix) => {
    for (const filtered of [true, false]) {
      const url = 'https://web.archive.org/cdx/search/cdx?url=' + encodeURIComponent(prefix) +
        '&matchType=prefix&output=json&fl=timestamp,original,mimetype,statuscode&limit=3000' +
        (filtered ? '&filter=' + encodeURIComponent('original:.*\\.mp4.*') : '');
      const r = await get(url, 'text');
      if (typeof r.data !== 'string') {
        if (r.status === 400 && filtered) continue;
        return { fail: true, list: [] };
      }
      let rows = [];
      try { rows = JSON.parse(r.data); } catch (e) { rows = []; }
      const byBase = new Map();
      (Array.isArray(rows) ? rows : []).forEach((x) => {
        if (!Array.isArray(x) || x[0] === 'timestamp') return;
        const ts = x[0], orig = x[1] || '', code = String(x[3] || '');
        if (!/\.mp4(?:[?#]|$)/i.test(orig) || (code !== '200' && code !== '206' && code !== '-')) return;
        const dim = /(\d{2,5})x(\d{2,5})/.exec(orig);
        const b = baseOf(orig);
        if (!byBase.has(b)) byBase.set(b, { area: dim ? Number(dim[1]) * Number(dim[2]) : 0, caps: [] });
        byBase.get(b).caps.push({ ts: ts, url: orig, bonus: code === '200' ? 2 : code === '206' ? 1 : 0 });
      });
      /* biggest picture first; for each file a few captures are kept, because one capture can be a cut-off partial copy */
      const list = [];
      Array.from(byBase.values()).sort((a, b) => b.area - a.area).forEach((f) => {
        f.caps.sort((a, b) => b.bonus - a.bonus || (a.ts < b.ts ? 1 : -1));
        f.caps.slice(0, 3).forEach((c) => list.push({ ts: c.ts, url: c.url }));
      });
      return { list: list.slice(0, 10) };
    }
    return { fail: true, list: [] };
  };
  const saveVideo = async (rec, cand) => {
    const base = baseOf(cand.url);
    const have = images.get(base);
    if (have && (have.file || have.skip)) { if (rec.vids.indexOf(have) < 0) rec.vids.push(have); return have.file ? 'ok' : 'big'; }
    const r = await get('https://web.archive.org/web/' + cand.ts + 'id_/' + cand.url, 'buf', MAX_VIDEO_MB * 1048576);
    if (stopped || r.status === -1) return 'stop';
    if (r.status === 413) {
      const sk = { url: base, file: '', skip: true };
      images.set(base, sk); rec.vids.push(sk);
      note('TOOBIG', cand, 'over ' + MAX_VIDEO_MB + ' MB');
      return 'big';
    }
    const partial = !!(r.data && ((r.len && r.data.length < r.len) || (r.total && r.data.length < r.total)));
    const mp4 = !!(r.data && looksMp4(r.data));
    if (r.data && r.data.length > 32 && (mp4 || /^video\//i.test(r.type)) && (partial || (mp4 && !mp4Complete(r.data)))) {
      note('PARTIAL', cand, 'only ' + r.data.length + ' bytes of this video were archived (cut off) - skipped');
      return 'partial';
    }
    if (r.data && r.data.length > 1024 && (mp4 || /^video\//i.test(r.type))) {
      const name = uniq('videos/' + rec.id + '_' + stemOf(base) + '.mp4');
      addFile(name, r.data);
      const v = { url: base, file: name.slice(7), skip: false };
      images.set(base, v); rec.vids.push(v);
      stats.vid++;
      note('VIDEO', cand);
      return 'ok';
    }
    return r.status ? 'miss' : 'flaky';
  };
  /* true = settled (saved, or the archive truly doesn't have it); false = try again when you continue */
  const videoFor = async (rec) => {
    if (!GET_VIDEOS || !rec.vt || !rec.vt.length) return true;
    const plans = videoPlans(rec.vt);
    if (!plans.length || rec.vids.filter((v) => v.file || v.skip).length >= plans.length) return true;
    let flaky = false;
    for (const plan of plans) {
      let got = false, big = false, planFlaky = false, sawPartial = false;
      for (const prefix of plan.prefixes) {
        if (stopped) return false;
        const found = await findMp4s(prefix);
        if (found.fail) { planFlaky = true; continue; }
        for (const cand of found.list) {
          const res = await saveVideo(rec, cand);
          if (res === 'stop') return false;
          if (res === 'ok') { got = true; break; }
          if (res === 'big') { big = true; break; }
          if (res === 'flaky') planFlaky = true;
          if (res === 'partial') sawPartial = true;
        }
        if (got || big) break;
      }
      if (!got && !big) {
        if (planFlaky) flaky = true;
        else { note('NOVIDEO', { ts: tsNow(), url: 'https://twitter.com/' + rec.user + '/status/' + rec.id }, (sawPartial ? 'only cut-off copies of this video exist in the archive' : 'no mp4 for this video in the archive')); stats.miss++; }
      }
    }
    return !flaky;
  };

  /* ---- one archived page (tweets go into the one big list; nothing is written per page) ---- */
  const processCapture = async (cap, hint) => {
    const r = await get('https://web.archive.org/web/' + cap.ts + 'id_/' + cap.url, 'text');
    if (typeof r.data !== 'string') {
      if (r.status !== -1) note(r.status === 404 ? '404' : 'FAIL', cap, 'HTTP ' + r.status);
      return r.status > 0;
    }
    let found = [];
    try { found = extract(r.data, hint); } catch (e) { note('PARSEERR', cap, e.message); }
    if (!found.length) { note('NOTEXT', cap); return true; }
    let fresh = 0, settled = true;
    for (const t of found) {
      if (!tweets.has(t.id)) fresh++;
      const rec = addTweet(t);
      if (GET_IMAGES) for (const u of t.imgs) { if (!(await grabMedia(rec, u, cap, false))) settled = false; }
      if (GET_VIDEOS) for (const u of t.vids) { if (!(await grabMedia(rec, u, cap, true))) settled = false; }
      if (GET_VIDEOS && rec.vt.length && !doneKeys.has('v' + rec.id)) { if (await videoFor(rec)) doneKeys.add('v' + rec.id); }
    }
    note(fresh ? 'OK' : 'DUP', cap, found.length + ' found, ' + fresh + ' new');
    return settled;
  };

  /* ---- wrap up: combined text file + log + zip ---- */
  const finalize = async (why) => {
    if (discard) return;
    const all = Array.from(tweets.values()).sort((a, b) => cmpId(a.id, b.id));
    addFile('txt/all_tweets.txt', 'Tweets from @' + USER + ' recovered from the Wayback Machine\nSaved: ' + new Date().toISOString() + '\nTweets found: ' + all.length + ' (oldest first)\n\n' + all.map(block).join('\n' + '-'.repeat(50) + '\n'));
    addFile('log.txt', 'Tweets: ' + all.length + '  Images saved: ' + stats.img + '  Videos saved: ' + stats.vid + '  Not in archive: ' + stats.miss + '\n' +
      'OK = new tweets found, DUP = nothing new, NOTEXT = no readable tweet on that page (newer X/Twitter pages often are empty shells), 404 = Wayback does not have it, FAIL = Wayback errored out (retried when you continue), NOVIDEO = a video tweet whose mp4 Wayback never saved (often only the thumbnail survives), PARTIAL = Wayback only kept a cut-off piece of that video so it was skipped instead of saving a broken file\n\n' + logLines.join('\n') + '\n');
    flush(true);
    await remembering;
    const more = complete() ? '' : storageBad ? ' (This browser would not keep my progress, so I cannot continue this later.)' : ' Progress is saved - paste this script again later to continue where you left off.';
    end(why + ' ' + all.length + ' tweets, ' + stats.img + ' images, ' + stats.vid + ' videos' + (stats.miss ? ' (' + stats.miss + ' more were not in the archive)' : '') + ', ' + mb(stats.bytes) + ' MB. If no download started, tap a Save button.' + more);
  };

  try {
    if (location.hostname !== 'web.archive.org') {
      end('Open web.archive.org first (any page on it), then run this again.');
      return;
    }
    try { if (navigator.wakeLock) lock = await navigator.wakeLock.request('screen'); } catch (e) { lock = null; }
    onVis = async () => {
      if (document.hidden) { hiddenAt = Date.now(); return; }
      if (hiddenAt && Date.now() - hiddenAt > 60000) logLines.push('NOTE      the page was in the background for ' + Math.round((Date.now() - hiddenAt) / 60000) + ' min - downloads may have paused or failed meanwhile');
      hiddenAt = 0;
      try { if (navigator.wakeLock && !stopped && (!lock || lock.released)) lock = await navigator.wakeLock.request('screen'); } catch (e) { /* ignore */ }
    };
    document.addEventListener('visibilitychange', onVis);
    let savedAt = '';
    if (!fresh) {
      try {
        const saved = await stashGet();
        if (saved && (saved.v >= 1 && saved.v <= 4) && saved.user === USER) {
          try { restore(saved); resumed = true; savedAt = String(saved.saved || '').slice(0, 16).replace('T', ' ') + ' UTC'; } catch (e) { wipe(); }
        }
      } catch (e) { storageBad = true; }
    }
    if (resumed) {
      try {
        const recs = (await filesGet()).sort((a, b) => a.n - b.n);
        recs.forEach((r) => { zip.addRaw(r.name, r.blob, r.size, r.crc); fileSeq = Math.max(fileSeq, r.n + 1); });
        recovered = recs.length;
      } catch (e) { storageBad = true; }
    } else {
      try { await clearFiles(); } catch (e) { /* ignore */ }
    }
    chain(() => beatPut());
    if (resumed) {
      logLines.push('--- continued ' + new Date().toISOString() + (recovered ? ' (recovered ' + recovered + ' files from a run that was cut off)' : '') + ' ---');
      offerStartOver();
      say('Continuing where you left off (progress saved ' + savedAt + '): ' + tweets.size + ' tweets so far.' + (recovered ? ' Recovered ' + recovered + ' files from the run that was cut off.' : '') + (redone ? ' Re-checking ' + redone + ' saved videos (some were cut off).' : '') + ' Pages that are already done will be skipped. Reading the Wayback index again\u2026', 15000);
    } else {
      say('Reading the Wayback index for @' + USER + '\u2026 keep this tab open with the screen on.' + (storageBad ? ' (This browser would not let me read or keep saved progress, so continuing later may not work.)' : ''), 15000);
    }

    const caps = [];
    for (const h of HOSTS) {
      if (stopped) break;
      const list = await listCaptures(h + '/' + USER);
      list.forEach((c) => { if (OWN.test(c.url)) caps.push(c); });
    }
    caps.sort((a, b) => (a.ts < b.ts ? -1 : a.ts > b.ts ? 1 : 0));
    if (!caps.length) {
      end((stopped ? 'Stopped.' : 'No archived pages came back. Wayback may be rate-limiting you - wait a few minutes and run it again.') + (resumed ? ' Your saved progress is still kept.' : ''));
      return;
    }

    const groups = new Map(), pages = [], pics = [];
    caps.forEach((c) => {
      if (c.mime.indexOf('image/') === 0 || c.mime.indexOf('video/') === 0) { pics.push(c); return; }
      if (!/^(?:text\/html|application\/xhtml\+xml|unk|)$/.test(c.mime) || SKIP.test(c.url)) { note('SKIP', c, c.mime); return; }
      const m = STATUS.exec(c.url);
      if (m) { if (!groups.has(m[1])) groups.set(m[1], []); groups.get(m[1]).push(c); } else pages.push(c);
    });
    const spread = (a, n) => Array.from({ length: n }, (_, i) => a[Math.round((i * (a.length - 1)) / Math.max(1, n - 1))]);
    /* every job has a key so a finished one is never repeated when you continue later */
    groups.forEach((list, id) => tasks.push({ key: 't' + id, ts: list[0].ts, run: async () => {
      const pick = list.length <= TRIES_PER_TWEET ? list : spread(list, TRIES_PER_TWEET);
      let flaky = false;
      for (const cap of pick) {
        if (stopped) return false;
        const ok = await processCapture(cap, { id: id });
        if (tweets.has(id)) return ok;
        if (!ok) flaky = true;
      }
      return !flaky;
    } }));
    pages.forEach((cap) => tasks.push({ key: 'p' + cap.ts + ' ' + cap.url, ts: cap.ts, run: () => processCapture(cap, null) }));
    pics.forEach((cap) => tasks.push({ key: 'i' + cap.ts + ' ' + cap.url, ts: cap.ts, run: () => saveDirectImage(cap) }));
    /* tweets restored from a saved run that have a video thumbnail but no video yet: look those up first, no page re-fetching needed */
    const vtasks = [];
    if (GET_VIDEOS) tweets.forEach((rec) => { if (rec.vt && rec.vt.length && !doneKeys.has('v' + rec.id)) vtasks.push({ key: 'v' + rec.id, id: rec.id, run: () => videoFor(rec) }); });
    tasks = vtasks.concat(tasks);
    /* very old saves with no finished-list: treat every tweet we already have as finished */
    if (legacy) tasks.forEach((t) => { if (t.key.charAt(0) === 't' && tweets.has(t.key.slice(1))) doneKeys.add(t.key); });
    const todo = tasks.filter((t) => !doneKeys.has(t.key));
    done = tasks.length - todo.length;
    say('Found ' + caps.length + ' archived pages/files (' + groups.size + ' single tweets).' + (resumed ? ' ' + done + ' of ' + tasks.length + ' were finished last time - starting right after them' + (vtasks.length ? ', after looking up videos for ' + vtasks.length + ' saved tweets' : '') + '\u2026' : ' Downloading\u2026'), 10000);

    /* short window to pick first/last page before anything is fetched; tapping a button (or Stop) skips the wait */
    if (!stopped && todo.length) {
      say('Pick where to start: first page or last page. Starting in 8 seconds (or tap a button to go now).', 8500);
      await new Promise((res) => { goNow = res; setTimeout(res, 8000); });
      goNow = null;
    }
    /* two queues: saved-tweet video lookups first, then everything else in capture-time order; the button decides which end we take from */
    const vq = todo.filter((t) => t.key.charAt(0) === 'v').sort((a, b) => cmpId(a.id, b.id));
    const rq = todo.filter((t) => t.key.charAt(0) !== 'v').sort((a, b) => (a.ts < b.ts ? -1 : a.ts > b.ts ? 1 : 0));
    const qv = { a: vq, lo: 0, hi: vq.length - 1 }, qr = { a: rq, lo: 0, hi: rq.length - 1 };
    const take = (q) => (q.lo > q.hi ? null : newestFirst ? q.a[q.hi--] : q.a[q.lo++]);
    const worker = async () => {
      for (;;) {
        if (stopped) break;
        const job = take(qv) || take(qr);
        if (!job) break;
        let ok = false;
        try { ok = await job.run(); } catch (e) { if (!stopped) { logLines.push('ERROR    ' + (e && e.message ? e.message : e)); ok = true; } }
        if (ok) { doneKeys.add(job.key); done++; }
        if (++ran % 25 === 0) console.log('[wayback] ' + status());
        if (++sinceCkpt >= 15 || Date.now() - lastCkpt > 45000) checkpoint();
      }
    };
    await Promise.all(Array.from({ length: CONCURRENCY }, worker));
    await finalize(stopped ? 'Stopped early.' : 'Finished.');
  } catch (e) {
    console.error(e);
    try { await finalize('Hit an error (' + (e && e.message ? e.message : e) + '), saved what I had.'); } catch (e2) { end('Error: ' + (e2 && e2.message ? e2.message : e2)); }
  } finally {
    clearInterval(timer);
    try { if (lock) lock.release(); } catch (e) { lock = null; }
    window.__wbRunning = false;
    if (onVis) document.removeEventListener('visibilitychange', onVis);
    /* ending normally (finished, stopped, error) clears the "was running" flag; if the page is killed instead, the flag stays so a userscript can pick up again */
    try { await remembering; if (!discard) await beatDel(); } catch (e) { /* ignore */ }
    /* "Start over" was tapped: forget the saved progress and begin again from scratch */
    if (discard) {
      try { await remembering; await wipeAll(); } catch (e) { /* ignore */ }
      run(true);
    }
  }
};
/* ===================== userscript launcher (tap to start) ===================== */
const launch = document.createElement('button');
launch.id = 'wb-launch';
launch.textContent = '\ud83c\udf80 Archive @' + USER;
launch.style.cssText = 'position:fixed;right:12px;bottom:12px;z-index:2147483646;font:700 14px/1 system-ui,sans-serif;padding:12px 18px;border:0;border-radius:999px;color:#fff;background:linear-gradient(135deg,#ff9ccc,#ff5fa2);box-shadow:0 4px 14px rgba(255,95,162,.5)';
launch.onclick = () => { if (window.__wbRunning) return; launch.style.display = 'none'; run(); };
(document.body || document.documentElement).appendChild(launch);
setInterval(() => { launch.style.display = window.__wbRunning ? 'none' : 'block'; }, 1000);
/* if the browser killed the page while a run was going (the "was running" flag is still set), pick the job back up on its own */
(async () => {
  try {
    const beat = await beatGet();
    if (beat && Date.now() - beat < 6 * 3600 * 1000 && !window.__wbRunning) { launch.style.display = 'none'; run(); }
  } catch (e) { /* storage not available - just tap the button */ }
})();
})();
