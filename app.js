/* YUMI MUSIC — My Life, My Music
 * Private, on-device music player PWA.
 * All songs, lyrics, stories and artwork are stored in IndexedDB on this device only.
 * Nothing is uploaded anywhere. Original files are only read, never changed.
 */
'use strict';

const APP_VERSION = '0.3.0';

/* ---------- IndexedDB ---------- */
const DB_NAME = 'yumi-music';
const DB_VER = 1;
let dbp = null;
function db() {
  if (!dbp) {
    dbp = new Promise((res, rej) => {
      const r = indexedDB.open(DB_NAME, DB_VER);
      r.onupgradeneeded = () => {
        const d = r.result;
        if (!d.objectStoreNames.contains('songs')) d.createObjectStore('songs', { keyPath: 'id' });
        if (!d.objectStoreNames.contains('audio')) d.createObjectStore('audio', { keyPath: 'id' });
        if (!d.objectStoreNames.contains('playlists')) d.createObjectStore('playlists', { keyPath: 'id' });
        if (!d.objectStoreNames.contains('pending')) d.createObjectStore('pending', { keyPath: 'key' });
        if (!d.objectStoreNames.contains('settings')) d.createObjectStore('settings', { keyPath: 'k' });
      };
      r.onsuccess = () => res(r.result);
      r.onerror = () => rej(r.error);
    });
  }
  return dbp;
}
async function tx(store, mode, fn) {
  const d = await db();
  return new Promise((res, rej) => {
    const t = d.transaction(store, mode);
    const s = t.objectStore(store);
    let out;
    const r = fn(s);
    if (r && 'onsuccess' in r) r.onsuccess = () => { out = r.result; };
    t.oncomplete = () => res(out);
    t.onerror = () => rej(t.error);
    t.onabort = () => rej(t.error);
  });
}
const idb = {
  all: (s) => tx(s, 'readonly', (st) => st.getAll()),
  get: (s, k) => tx(s, 'readonly', (st) => st.get(k)),
  put: (s, v) => tx(s, 'readwrite', (st) => st.put(v)),
  del: (s, k) => tx(s, 'readwrite', (st) => st.delete(k)),
};

/* ---------- State ---------- */
const state = {
  songs: [],          // metadata (no audio)
  playlists: [],
  tab: 'all',
  queue: [],          // array of song ids
  baseQueue: [],      // unshuffled order
  idx: -1,
  shuffle: false,
  repeat: 'off',      // off | all | one
  context: '',
  currentPlaylist: null,
  editingId: null,
  editArt: undefined, // undefined = unchanged, null = removed, Blob = new
  npTab: 'now',
  viewStack: ['library'],
  mtab: 'left',          // iPhone: 'left' (lists) or 'player'
  returnToPlayer: false,
};
const urlCache = new Map(); // song id -> object URL (audio)
const artCache = new Map(); // song id -> object URL (artwork)

const $ = (s) => document.querySelector(s);
const audio = $('#audio');
const esc = (s) => String(s ?? '').replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c]));
const uid = () => Date.now().toString(36) + Math.random().toString(36).slice(2, 8);
const fmt = (t) => { if (!isFinite(t) || t < 0) t = 0; const m = Math.floor(t / 60); const s = Math.floor(t % 60); return `${m}:${String(s).padStart(2, '0')}`; };
const songKey = (s) => `${s.fileName}|${s.fileSize}`;
const byId = (id) => state.songs.find((s) => s.id === id);

function toast(msg, ms = 2400) {
  const t = $('#toast');
  t.textContent = msg; t.hidden = false;
  clearTimeout(toast._t); toast._t = setTimeout(() => { t.hidden = true; }, ms);
}

/* ---------- ID3 (title / artwork) ---------- */
function decodeText(bytes, enc) {
  try {
    if (enc === 0) return new TextDecoder('latin1').decode(bytes);
    if (enc === 1) return new TextDecoder('utf-16').decode(bytes);
    if (enc === 2) return new TextDecoder('utf-16be').decode(bytes);
    return new TextDecoder('utf-8').decode(bytes);
  } catch { return ''; }
}
const clean = (s) => s.replace(/\u0000/g, '').trim();
function synchsafe(b, o) { return (b[o] << 21) | (b[o + 1] << 14) | (b[o + 2] << 7) | b[o + 3]; }
async function readID3(file) {
  const out = {};
  try {
    const head = new Uint8Array(await file.slice(0, 10).arrayBuffer());
    if (head[0] !== 0x49 || head[1] !== 0x44 || head[2] !== 0x33) return out; // "ID3"
    const ver = head[3];
    const size = synchsafe(head, 6);
    const tag = new Uint8Array(await file.slice(10, 10 + size).arrayBuffer());
    let p = 0;
    if (head[5] & 0x40) { // extended header
      const ext = ver === 4 ? synchsafe(tag, 0) : ((tag[0] << 24) | (tag[1] << 16) | (tag[2] << 8) | tag[3]) + 4;
      p = ext;
    }
    while (p + 10 <= tag.length) {
      const id = String.fromCharCode(tag[p], tag[p + 1], tag[p + 2], tag[p + 3]);
      if (!/^[A-Z0-9]{4}$/.test(id)) break;
      const fs = ver === 4 ? synchsafe(tag, p + 4) : ((tag[p + 4] << 24) | (tag[p + 5] << 16) | (tag[p + 6] << 8) | tag[p + 7]) >>> 0;
      const body = tag.subarray(p + 10, p + 10 + fs);
      if (id === 'TIT2' && body.length > 1) out.title = clean(decodeText(body.subarray(1), body[0]));
      if (id === 'USLT' && body.length > 5 && !out.lyrics) {
        const enc = body[0]; let q = 4;
        const wide = enc === 1 || enc === 2;
        if (wide) { while (q + 1 < body.length && !(body[q] === 0 && body[q + 1] === 0)) q += 2; q += 2; }
        else { while (q < body.length && body[q] !== 0) q++; q++; }
        out.lyrics = clean(decodeText(body.subarray(q), enc));
      }
      if (id === 'APIC' && body.length > 10 && !out.art) {
        const enc = body[0]; let q = 1;
        while (q < body.length && body[q] !== 0) q++;
        const mime = new TextDecoder('latin1').decode(body.subarray(1, q)) || 'image/jpeg';
        q += 2; // null + picture type
        const wide = enc === 1 || enc === 2;
        if (wide) { while (q + 1 < body.length && !(body[q] === 0 && body[q + 1] === 0)) q += 2; q += 2; }
        else { while (q < body.length && body[q] !== 0) q++; q++; }
        out.art = new Blob([body.slice(q)], { type: mime.includes('/') ? mime : 'image/' + mime.toLowerCase() });
      }
      p += 10 + fs;
    }
  } catch (e) { console.warn('ID3 read failed', e); }
  return out;
}
function titleFromName(name) {
  return name.replace(/\.[^.]+$/, '').replace(/[_]+/g, ' ').replace(/\s+/g, ' ').trim();
}

/* ---------- Load / save ---------- */
async function loadAll() {
  state.songs = (await idb.all('songs')).sort((a, b) => (a.order ?? 0) - (b.order ?? 0));
  state.playlists = (await idb.all('playlists')).sort((a, b) => a.createdAt - b.createdAt);
  const s = await idb.get('settings', 'player');
  if (s) { state.shuffle = !!s.shuffle; state.repeat = s.repeat || 'off'; }
}
function saveSettings() { idb.put('settings', { k: 'player', shuffle: state.shuffle, repeat: state.repeat }); }

async function addFiles(files) {
  const list = [...files].filter((f) => /\.(mp3|wav)$/i.test(f.name) || /^audio\//.test(f.type));
  if (!list.length) { toast('MP3・WAVのファイルを選んでください'); return; }
  const existing = new Set(state.songs.map(songKey));
  let added = 0, skipped = 0;
  let order = state.songs.reduce((m, s) => Math.max(m, s.order ?? 0), 0);
  for (const f of list) {
    const key = `${f.name}|${f.size}`;
    if (existing.has(key)) { skipped++; continue; }
    toast(`追加中… ${added + 1} / ${list.length}`, 60000);
    const tag = /\.mp3$/i.test(f.name) || f.type === 'audio/mpeg' ? await readID3(f) : {};
    const id = uid();
    const song = {
      id, fileName: f.name, fileSize: f.size, mime: f.type || (/\.wav$/i.test(f.name) ? 'audio/wav' : 'audio/mpeg'),
      title: tag.title || titleFromName(f.name), date: '', lyrics: tag.lyrics || '', story: '',
      fav: false, art: tag.art || null, duration: 0, addedAt: Date.now(), order: ++order,
    };
    const pend = await idb.get('pending', key);
    if (pend) { applyMeta(song, pend.meta); await idb.del('pending', key); }
    // Copy the audio into the app's private storage (the original file is untouched).
    const blob = new Blob([await f.arrayBuffer()], { type: song.mime });
    await idb.put('audio', { id, blob });
    await idb.put('songs', song);
    state.songs.push(song);
    existing.add(key);
    added++;
  }
  await applyPendingPlaylists();
  render();
  toast(`${added}曲を追加しました${skipped ? `（${skipped}曲は登録済み）` : ''}`);
}

function applyMeta(song, m) {
  if (!m) return;
  for (const k of ['title', 'date', 'lyrics', 'story', 'fav']) if (m[k] !== undefined && m[k] !== '') song[k] = m[k];
  if (m.art) song.art = dataURLToBlob(m.art);
}

async function updateSong(song) { await idb.put('songs', song); }

async function deleteSong(id) {
  await idb.del('songs', id);
  await idb.del('audio', id);
  state.songs = state.songs.filter((s) => s.id !== id);
  for (const pl of state.playlists) {
    if (pl.songIds.includes(id)) { pl.songIds = pl.songIds.filter((x) => x !== id); await idb.put('playlists', pl); }
  }
  const cur = state.queue[state.idx];
  state.queue = state.queue.filter((x) => x !== id);
  state.baseQueue = state.baseQueue.filter((x) => x !== id);
  if (cur === id) { audio.pause(); audio.removeAttribute('src'); state.idx = -1; updateNowPlaying(); }
  else state.idx = state.queue.indexOf(cur);
  revoke(id);
}

/* ---------- Artwork ---------- */
function artURL(song) {
  if (!song?.art) return '';
  if (!artCache.has(song.id)) artCache.set(song.id, URL.createObjectURL(song.art));
  return artCache.get(song.id);
}
function dropArt(id) { const u = artCache.get(id); if (u) { URL.revokeObjectURL(u); artCache.delete(id); } }
function setArt(el, song, blobOverride) {
  let url = '';
  if (blobOverride) url = URL.createObjectURL(blobOverride);
  else if (blobOverride === undefined) url = artURL(song);
  el.style.backgroundImage = url ? `url("${url}")` : '';
  el.textContent = '';
  if (!url) el.innerHTML = '';
}
async function resizeImage(file, max = 1000) {
  const img = await createImageBitmap(file);
  const s = Math.min(1, max / Math.max(img.width, img.height));
  const c = document.createElement('canvas');
  c.width = Math.round(img.width * s); c.height = Math.round(img.height * s);
  c.getContext('2d').drawImage(img, 0, 0, c.width, c.height);
  return new Promise((r) => c.toBlob(r, 'image/jpeg', 0.88));
}
function blobToDataURL(b) { return new Promise((r) => { const fr = new FileReader(); fr.onload = () => r(fr.result); fr.readAsDataURL(b); }); }
function dataURLToBlob(u) {
  const [h, d] = u.split(','); const mime = (h.match(/:(.*?);/) || [])[1] || 'image/jpeg';
  const bin = atob(d); const a = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) a[i] = bin.charCodeAt(i);
  return new Blob([a], { type: mime });
}

/* ---------- Playback ---------- */
async function audioURL(id) {
  if (urlCache.has(id)) return urlCache.get(id);
  const rec = await idb.get('audio', id);
  if (!rec) return null;
  const u = URL.createObjectURL(rec.blob);
  urlCache.set(id, u);
  return u;
}
function revoke(id) { const u = urlCache.get(id); if (u) { URL.revokeObjectURL(u); urlCache.delete(id); } }
function trimCache() {
  const keep = new Set([state.queue[state.idx], nextId(), prevId()].filter(Boolean));
  for (const id of [...urlCache.keys()]) if (!keep.has(id)) revoke(id);
}
function nextIndex() {
  if (!state.queue.length) return -1;
  if (state.idx + 1 < state.queue.length) return state.idx + 1;
  return state.repeat === 'all' ? 0 : -1;
}
const nextId = () => state.queue[nextIndex()];
const prevId = () => state.queue[state.idx - 1];

// Prepare the next track's audio ahead of time so the switch can happen
// instantly from the "ended" event — this is what keeps playback going on a locked iPhone.
async function preloadNext() {
  const id = nextId();
  if (id) await audioURL(id);
  trimCache();
}

function shuffled(arr, firstId) {
  const a = arr.filter((x) => x !== firstId);
  for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(Math.random() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; }
  return firstId ? [firstId, ...a] : a;
}

async function playList(ids, startId, { shuffle = state.shuffle, context = '' } = {}) {
  if (!ids.length) { toast('曲がありません'); return; }
  state.baseQueue = [...ids];
  state.shuffle = shuffle; saveSettings();
  const first = startId ?? (shuffle ? ids[Math.floor(Math.random() * ids.length)] : ids[0]);
  state.queue = shuffle ? shuffled(ids, first) : [...ids];
  state.context = context;
  await playIndex(state.queue.indexOf(first));
}

function playIndexSync(i) {
  // Fast path: URL already prepared → set src and play without awaiting anything.
  const id = state.queue[i];
  const u = urlCache.get(id);
  if (!u) return false;
  state.idx = i;
  audio.src = u;
  audio.play().catch((e) => console.warn(e));
  afterTrackChange();
  return true;
}
async function playIndex(i) {
  if (i < 0 || i >= state.queue.length) return;
  if (playIndexSync(i)) return;
  const u = await audioURL(state.queue[i]);
  if (!u) { toast('音声データが見つかりません'); return; }
  playIndexSync(i);
}
function afterTrackChange() {
  updateNowPlaying();
  renderListHighlights();
  preloadNext();
}

function next(auto = false) {
  const n = nextIndex();
  if (n < 0) {
    if (auto) { audio.pause(); audio.currentTime = 0; updatePlayButtons(); }
    return;
  }
  playIndex(n);
}
function prev() {
  if (audio.currentTime > 3 || state.idx <= 0) { audio.currentTime = 0; return; }
  playIndex(state.idx - 1);
}
function togglePlay() {
  if (state.idx < 0) { if (state.songs.length) playList(state.songs.map((s) => s.id), null, { context: '全曲' }); return; }
  if (audio.paused) audio.play().catch(() => {}); else audio.pause();
}
function toggleShuffle() {
  state.shuffle = !state.shuffle; saveSettings();
  const cur = state.queue[state.idx];
  if (state.baseQueue.length) {
    state.queue = state.shuffle ? shuffled(state.baseQueue, cur) : [...state.baseQueue];
    state.idx = cur ? state.queue.indexOf(cur) : -1;
    preloadNext();
  }
  updateModeButtons();
  toast(state.shuffle ? 'シャッフル：オン' : 'シャッフル：オフ', 1400);
}
function cycleRepeat() {
  state.repeat = state.repeat === 'off' ? 'all' : state.repeat === 'all' ? 'one' : 'off';
  saveSettings(); updateModeButtons(); preloadNext();
  toast({ off: 'リピート：オフ', all: 'リピート：全曲', one: 'リピート：1曲' }[state.repeat], 1400);
}

audio.addEventListener('ended', () => {
  if (state.repeat === 'one') { audio.currentTime = 0; audio.play().catch(() => {}); return; }
  next(true);
});
audio.addEventListener('play', updatePlayButtons);
audio.addEventListener('pause', updatePlayButtons);
audio.addEventListener('loadedmetadata', async () => {
  const s = byId(state.queue[state.idx]);
  if (s && isFinite(audio.duration) && Math.abs((s.duration || 0) - audio.duration) > 1) {
    s.duration = audio.duration; await updateSong(s);
  }
  updateProgress(); updatePositionState();
});
audio.addEventListener('timeupdate', updateProgress);
audio.addEventListener('error', () => { if (state.idx >= 0) toast('この曲を再生できませんでした'); });

/* ---------- Media Session (lock screen) ---------- */
function setupMediaSession() {
  if (!('mediaSession' in navigator)) return;
  const ms = navigator.mediaSession;
  const h = (a, f) => { try { ms.setActionHandler(a, f); } catch {} };
  h('play', () => audio.play());
  h('pause', () => audio.pause());
  h('previoustrack', prev);
  h('nexttrack', () => next());
  h('seekto', (d) => { if (d.seekTime != null) audio.currentTime = d.seekTime; updatePositionState(); });
  h('seekbackward', null);
  h('seekforward', null);
}
async function updateMediaMetadata(song) {
  if (!('mediaSession' in navigator) || !song) return;
  const artwork = [];
  if (song.art) artwork.push({ src: artURL(song), sizes: '512x512', type: song.art.type || 'image/jpeg' });
  else artwork.push({ src: new URL('icon-512.png', location.href).href, sizes: '512x512', type: 'image/png' });
  navigator.mediaSession.metadata = new MediaMetadata({ title: song.title, artist: 'YUMI MURAEDA', album: 'YUMI MUSIC — My Life, My Music', artwork });
}
function updatePositionState() {
  if (!('mediaSession' in navigator) || !navigator.mediaSession.setPositionState) return;
  if (!isFinite(audio.duration) || audio.duration <= 0) return;
  try { navigator.mediaSession.setPositionState({ duration: audio.duration, playbackRate: audio.playbackRate, position: Math.min(audio.currentTime, audio.duration) }); } catch {}
}

/* ---------- Rendering ---------- */
function rowHTML(s, { playlist = false } = {}) {
  const cur = state.queue[state.idx] === s.id;
  const sub = [s.date ? s.date.replace(/-/g, '.') : '', s.duration ? fmt(s.duration) : ''].filter(Boolean).join('　');
  return `<div class="row${cur ? ' playing' : ''}" data-id="${s.id}">
    <div class="art" data-art="${s.id}"></div>
    <div><div class="row-title">${esc(s.title)}</div><div class="row-sub">${esc(sub)}</div></div>
    <button class="heart${s.fav ? ' on' : ''}" data-fav="${s.id}" aria-label="お気に入り">${s.fav ? '♥' : '♡'}</button>
    <button class="more" data-more="${s.id}" data-pl="${playlist ? 1 : ''}" aria-label="その他">⋯</button>
  </div>`;
}
function paintArts(root) {
  root.querySelectorAll('[data-art]').forEach((el) => { const s = byId(el.dataset.art); if (s) setArt(el, s); });
}

function render() {
  const area = $('#list-area');
  const empty = $('#empty-state');
  const heads = { all: 'My Collection', fav: 'Favorites', lists: 'Playlists' };
  $('#lib-heading').textContent = heads[state.tab];
  $('#lib-actions').hidden = state.tab === 'lists';
  $('#btn-add').hidden = state.tab !== 'all';
  empty.hidden = state.songs.length > 0 || state.tab !== 'all';
  if (state.tab === 'all') {
    $('#lib-count').textContent = state.songs.length ? `${state.songs.length}曲` : '';
    area.innerHTML = state.songs.map((s) => rowHTML(s)).join('');
  } else if (state.tab === 'fav') {
    const favs = state.songs.filter((s) => s.fav);
    $('#lib-count').textContent = favs.length ? `${favs.length}曲` : '';
    area.innerHTML = favs.length ? favs.map((s) => rowHTML(s)).join('') : '<p class="empty sub-text">♡ を押した曲が、ここに集まります</p>';
  } else {
    $('#lib-count').textContent = '';
    area.innerHTML = state.playlists.map((p) => `<div class="pl-row" data-pl-open="${p.id}">${esc(p.name)}<span>${p.songIds.length}曲 ›</span></div>`).join('')
      + '<button class="btn outline wide" id="btn-new-pl">＋ 新しいプレイリスト</button>';
  }
  paintArts(area);
  if (state.currentPlaylist) renderPlaylist();
  updateNav();
}
function renderListHighlights() {
  const cur = state.queue[state.idx];
  document.querySelectorAll('.row').forEach((r) => r.classList.toggle('playing', r.dataset.id === cur));
}
function renderPlaylist() {
  const pl = state.playlists.find((p) => p.id === state.currentPlaylist);
  if (!pl) return;
  $('#pl-title').textContent = pl.name;
  const songs = pl.songIds.map(byId).filter(Boolean);
  $('#pl-list').innerHTML = songs.length ? songs.map((s) => rowHTML(s, { playlist: true })).join('') : '<p class="empty muted">「＋ 曲を入れる」から追加できます</p>';
  paintArts($('#pl-list'));
}

function updateNowPlaying() {
  const s = byId(state.queue[state.idx]);
  const mini = $('#mini');
  if (!s) { mini.hidden = true; $('#np-title').textContent = '曲を選んでください'; return; }
  mini.hidden = state.mtab === 'player';
  $('#mini-title').textContent = s.title;
  setArt($('#mini-art'), s);
  $('#np-title').textContent = s.title;
  $('#np-context').textContent = state.context;
  setArt($('#np-art'), s);
  const f = $('#np-fav'); f.classList.toggle('on', !!s.fav); f.textContent = s.fav ? '♥' : '♡';
  renderNpText();
  updatePlayButtons(); updateModeButtons();
  updateMediaMetadata(s);
  document.title = `${s.title} — YUMI MUSIC`;
}
function renderNpText() {
  const s = byId(state.queue[state.idx]);
  document.querySelectorAll('.np-tab').forEach((t) => t.classList.toggle('active', t.dataset.np === state.npTab));
  const showText = state.npTab !== 'now';
  $('#np-art').hidden = showText;
  const box = $('#np-text');
  box.hidden = !showText;
  if (!showText) return;
  if (!s) { box.innerHTML = '<span class="placeholder">曲を再生すると、ここに表示されます。</span>'; return; }
  const field = state.npTab === 'lyrics' ? 'lyrics' : 'story';
  const label = field === 'lyrics' ? '歌詞' : '制作秘話';
  const txt = s[field];
  const date = field === 'story' && s.date ? `<span class="np-date">制作日 ${esc(s.date.replace(/-/g, '.'))}</span>` : '';
  box.innerHTML = date + (txt ? esc(txt) : `<span class="placeholder">${label}はまだ入っていません。</span>`)
    + `<button class="text-edit" data-edit-field="${field}">✎ ${label}を${txt ? '編集・追記' : '入力'}する</button>`;
  box.scrollTop = 0;
}
function updatePlayButtons() {
  const playing = !audio.paused && state.idx >= 0;
  $('#np-play').textContent = playing ? '❚❚' : '▶︎';
  $('#mini-play').textContent = playing ? '❚❚' : '▶︎';
  if ('mediaSession' in navigator) navigator.mediaSession.playbackState = playing ? 'playing' : 'paused';
}
function updateModeButtons() {
  $('#np-shuffle').classList.toggle('on', state.shuffle);
  const r = $('#np-repeat');
  r.classList.toggle('on', state.repeat !== 'off');
  r.innerHTML = state.repeat === 'one' ? '↻<span class="one">1</span>' : '↻';
}
let seeking = false;
function updateProgress() {
  if (seeking) return;
  const d = audio.duration, c = audio.currentTime;
  const seek = $('#np-seek');
  const v = isFinite(d) && d > 0 ? (c / d) * 1000 : 0;
  seek.value = v; seek.style.setProperty('--p', v / 10 + '%');
  $('#np-cur').textContent = fmt(c);
  $('#np-dur').textContent = fmt(d);
}

/* ---------- Views ---------- */
const currentView = () => state.viewStack[state.viewStack.length - 1];
function applyView() {
  const v = currentView();
  document.querySelectorAll('#left .view').forEach((el) => el.classList.toggle('active', el.id === 'view-' + v));
  $('#app').dataset.mtab = state.mtab;
  $('#mini').hidden = state.mtab === 'player' || state.idx < 0 || !byId(state.queue[state.idx]);
  updateNav();
}
function updateNav() {
  const v = currentView();
  const active = state.mtab === 'player' && !isWide() ? 'player'
    : (v === 'library' || v === 'playlist') ? (v === 'playlist' ? 'lists' : state.tab) : '';
  document.querySelectorAll('.nav-btn').forEach((b) => b.classList.toggle('active', b.dataset.nav === active));
}
const isWide = () => matchMedia('(min-width: 900px)').matches;
function show(name, push = true) {
  if (name === 'player') { state.mtab = 'player'; applyView(); window.scrollTo(0, 0); return; }
  if (push && currentView() !== name) state.viewStack.push(name);
  state.mtab = 'left';
  applyView();
  window.scrollTo(0, 0);
  $('#left').scrollTop = 0;
}
function back() {
  const leaving = currentView();
  if (state.viewStack.length > 1) state.viewStack.pop();
  if (currentView() === 'library') state.currentPlaylist = null;
  if (leaving === 'edit' && state.returnToPlayer) { state.returnToPlayer = false; show('player'); applyView(); return; }
  show(currentView(), false);
}
function goTab(tab) {
  if (tab === 'player') { show('player'); return; }
  state.tab = tab; state.viewStack = ['library']; state.currentPlaylist = null; state.returnToPlayer = false;
  render(); show('library', false);
}

/* ---------- Sheets ---------- */
function openSheet(title, html, onReady) {
  $('#sheet-title').textContent = title;
  $('#sheet-content').innerHTML = html;
  $('#sheet').hidden = false;
  onReady && onReady($('#sheet-content'));
}
function closeSheet() { $('#sheet').hidden = true; $('#sheet-content').innerHTML = ''; }

function songMenu(id, inPlaylist) {
  const s = byId(id); if (!s) return;
  const plBtns = `<button class="btn outline" data-act="addpl">プレイリストに入れる</button>`
    + (inPlaylist ? `<button class="btn outline" data-act="rmpl">このプレイリストから外す</button>` : '');
  openSheet(s.title, `<button class="btn outline" data-act="info">曲の情報・編集</button>${plBtns}`, (root) => {
    root.onclick = async (e) => {
      const a = e.target.closest('[data-act]')?.dataset.act; if (!a) return;
      if (a === 'info') { closeSheet(); openEdit(id); }
      if (a === 'addpl') choosePlaylist([id]);
      if (a === 'rmpl') {
        const pl = state.playlists.find((p) => p.id === state.currentPlaylist);
        pl.songIds = pl.songIds.filter((x) => x !== id); await idb.put('playlists', pl);
        closeSheet(); render();
      }
    };
  });
}
function choosePlaylist(ids) {
  const rows = state.playlists.map((p) => `<button class="btn outline" data-pl="${p.id}">${esc(p.name)}</button>`).join('');
  openSheet('どのプレイリストに入れますか', rows + '<button class="btn gold" data-pl="__new">＋ 新しいプレイリスト</button>', (root) => {
    root.onclick = async (e) => {
      const pid = e.target.closest('[data-pl]')?.dataset.pl; if (!pid) return;
      let pl;
      if (pid === '__new') { pl = await createPlaylist(); if (!pl) return; }
      else pl = state.playlists.find((p) => p.id === pid);
      for (const id of ids) if (!pl.songIds.includes(id)) pl.songIds.push(id);
      await idb.put('playlists', pl);
      closeSheet(); render(); toast(`「${pl.name}」に入れました`);
    };
  });
}
async function createPlaylist() {
  const name = (prompt('プレイリストの名前', '') || '').trim();
  if (!name) return null;
  const pl = { id: uid(), name, songIds: [], createdAt: Date.now() };
  await idb.put('playlists', pl); state.playlists.push(pl);
  return pl;
}
function playlistSongPicker() {
  const pl = state.playlists.find((p) => p.id === state.currentPlaylist); if (!pl) return;
  const rows = state.songs.map((s) => `<label class="check-row"><input type="checkbox" value="${s.id}" ${pl.songIds.includes(s.id) ? 'checked' : ''}>${esc(s.title)}</label>`).join('');
  openSheet('曲を選ぶ', (rows || '<p class="muted">まだ曲がありません</p>') + '<button class="btn gold" id="pick-done">決定</button>', (root) => {
    root.querySelector('#pick-done').onclick = async () => {
      const checked = [...root.querySelectorAll('input:checked')].map((i) => i.value);
      pl.songIds = [...pl.songIds.filter((id) => checked.includes(id)), ...checked.filter((id) => !pl.songIds.includes(id))];
      await idb.put('playlists', pl); closeSheet(); render();
    };
  });
}
function playlistMenu() {
  const pl = state.playlists.find((p) => p.id === state.currentPlaylist); if (!pl) return;
  openSheet(pl.name, '<button class="btn outline" data-act="rename">名前を変える</button><button class="btn danger" data-act="delete">このプレイリストを削除</button>', (root) => {
    root.onclick = async (e) => {
      const a = e.target.closest('[data-act]')?.dataset.act; if (!a) return;
      if (a === 'rename') {
        const n = (prompt('新しい名前', pl.name) || '').trim();
        if (n) { pl.name = n; await idb.put('playlists', pl); }
        closeSheet(); render();
      }
      if (a === 'delete' && confirm(`「${pl.name}」を削除しますか？（曲は消えません）`)) {
        await idb.del('playlists', pl.id);
        state.playlists = state.playlists.filter((p) => p.id !== pl.id);
        closeSheet(); back(); render();
      }
    };
  });
}

/* ---------- Edit ---------- */
function openEdit(id, focusField, fromPlayer = false) {
  const s = byId(id); if (!s) return;
  state.returnToPlayer = fromPlayer;
  state.editingId = id; state.editArt = undefined;
  $('#edit-title').value = s.title || '';
  $('#edit-date').value = s.date || '';
  $('#edit-lyrics').value = s.lyrics || '';
  $('#edit-story').value = s.story || '';
  $('#edit-file').textContent = `元のファイル：${s.fileName}`;
  setArt($('#edit-art'), s);
  show('edit');
  if (focusField) {
    const ta = $(focusField === 'lyrics' ? '#edit-lyrics' : '#edit-story');
    setTimeout(() => { ta.scrollIntoView({ block: 'center' }); ta.focus(); ta.setSelectionRange(ta.value.length, ta.value.length); }, 120);
  }
}
async function saveEdit() {
  const s = byId(state.editingId); if (!s) { toast('曲が見つかりませんでした'); return; }
  const before = { ...s };
  s.title = $('#edit-title').value.trim() || titleFromName(s.fileName);
  s.date = $('#edit-date').value;
  s.lyrics = $('#edit-lyrics').value;
  s.story = $('#edit-story').value;
  if (state.editArt !== undefined) { dropArt(s.id); s.art = state.editArt; }
  try { await updateSong(s); }
  catch (e) { Object.assign(s, before); toast('保存できませんでした：' + (e?.message || e), 5000); return; }
  render();
  if (state.queue[state.idx] === s.id) updateNowPlaying();
  toast('保存しました');
  back();
}

/* ---------- Backup (manual sync) ---------- */
async function exportMeta() {
  const songs = [];
  for (const s of state.songs) {
    songs.push({ key: songKey(s), title: s.title, date: s.date, lyrics: s.lyrics, story: s.story, fav: s.fav, art: s.art ? await blobToDataURL(s.art) : null });
  }
  const data = {
    app: 'YUMI MUSIC', format: 1, exportedAt: new Date().toISOString(), songs,
    playlists: state.playlists.map((p) => ({ name: p.name, songKeys: p.songIds.map(byId).filter(Boolean).map(songKey) })),
  };
  const blob = new Blob([JSON.stringify(data)], { type: 'application/json' });
  const d = new Date();
  const name = `YUMI-MUSIC-backup-${d.getFullYear()}${String(d.getMonth() + 1).padStart(2, '0')}${String(d.getDate()).padStart(2, '0')}.json`;
  const file = new File([blob], name, { type: 'application/json' });
  if (navigator.canShare && navigator.canShare({ files: [file] })) {
    try { await navigator.share({ files: [file], title: name }); return; } catch (e) { if (e.name === 'AbortError') return; }
  }
  const a = document.createElement('a');
  a.href = URL.createObjectURL(blob); a.download = name; a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 5000);
  toast('書き出しました。iCloud Driveに保存してください');
}
async function importMeta(file) {
  let data;
  try { data = JSON.parse(await file.text()); } catch { toast('ファイルを読み込めませんでした'); return; }
  if (data.app !== 'YUMI MUSIC') { toast('YUMI MUSICのファイルではありません'); return; }
  const byKey = new Map(state.songs.map((s) => [songKey(s), s]));
  let applied = 0, pending = 0;
  for (const m of data.songs || []) {
    const s = byKey.get(m.key);
    if (s) { dropArt(s.id); applyMeta(s, m); await updateSong(s); applied++; }
    else { await idb.put('pending', { key: m.key, meta: m }); pending++; }
  }
  await idb.put('settings', { k: 'pendingPlaylists', list: data.playlists || [] });
  await applyPendingPlaylists();
  render(); updateNowPlaying();
  toast(`${applied}曲の情報を反映しました${pending ? `（${pending}曲は、曲を追加したときに反映）` : ''}`, 4000);
}
async function applyPendingPlaylists() {
  const rec = await idb.get('settings', 'pendingPlaylists');
  if (!rec?.list?.length) return;
  const byKey = new Map(state.songs.map((s) => [songKey(s), s.id]));
  for (const p of rec.list) {
    let pl = state.playlists.find((x) => x.name === p.name);
    if (!pl) { pl = { id: uid(), name: p.name, songIds: [], createdAt: Date.now() }; state.playlists.push(pl); }
    for (const k of p.songKeys) { const id = byKey.get(k); if (id && !pl.songIds.includes(id)) pl.songIds.push(id); }
    await idb.put('playlists', pl);
  }
  const remaining = rec.list.filter((p) => p.songKeys.some((k) => !byKey.has(k)));
  await idb.put('settings', { k: 'pendingPlaylists', list: remaining });
}

async function showStorage() {
  const el = $('#storage-info');
  let txt = `${state.songs.length}曲`;
  try {
    if (navigator.storage?.estimate) {
      const e = await navigator.storage.estimate();
      txt += `　使用 ${(e.usage / 1048576).toFixed(0)}MB`;
    }
    if (navigator.storage?.persisted) {
      const p = await navigator.storage.persisted();
      txt += p ? '　／ 端末に固定保存中' : '　／ 固定保存：未許可（しばらく開かないと消える場合あり）';
    }
  } catch {}
  el.textContent = txt;
  $('#version-info').textContent = `バージョン ${APP_VERSION}`;
}

/* ---------- Events ---------- */
function bind() {
  document.addEventListener('click', (e) => {
    if (e.target.closest('[data-back]')) { back(); return; }
    const fav = e.target.closest('[data-fav]');
    if (fav) { e.stopPropagation(); toggleFav(fav.dataset.fav); return; }
    const more = e.target.closest('[data-more]');
    if (more) { e.stopPropagation(); songMenu(more.dataset.more, !!more.dataset.pl); return; }
    const plOpen = e.target.closest('[data-pl-open]');
    if (plOpen) { state.currentPlaylist = plOpen.dataset.plOpen; renderPlaylist(); show('playlist'); return; }
    if (e.target.id === 'btn-new-pl') { createPlaylist().then((p) => { if (p) render(); }); return; }
    const row = e.target.closest('.row');
    if (row) {
      const inPl = !!row.closest('#pl-list');
      if (inPl) {
        const pl = state.playlists.find((p) => p.id === state.currentPlaylist);
        playList(pl.songIds.filter(byId), row.dataset.id, { context: pl.name });
      } else {
        const ids = (state.tab === 'fav' ? state.songs.filter((s) => s.fav) : state.songs).map((s) => s.id);
        playList(ids, row.dataset.id, { context: state.tab === 'fav' ? 'お気に入り' : '全曲' });
      }
      show('player');
    }
  });

  document.querySelectorAll('.nav-btn').forEach((b) => b.onclick = () => goTab(b.dataset.nav));
  $('#btn-play-all').onclick = () => { playList(state.songs.map((s) => s.id), null, { shuffle: false, context: '全曲' }); if (state.songs.length) show('player'); };
  $('#btn-shuffle-all').onclick = () => { playList(state.songs.map((s) => s.id), null, { shuffle: true, context: '全曲' }); if (state.songs.length) show('player'); };
  $('#btn-add').onclick = () => $('#file-input').click();
  $('#file-input').onchange = (e) => { addFiles(e.target.files); e.target.value = ''; };
  $('#btn-settings').onclick = () => { showStorage(); show('settings'); };

  $('#pl-play').onclick = () => { const pl = state.playlists.find((p) => p.id === state.currentPlaylist); playList(pl.songIds.filter(byId), null, { shuffle: false, context: pl.name }); if (pl.songIds.length) show('player'); };
  $('#pl-shuffle').onclick = () => { const pl = state.playlists.find((p) => p.id === state.currentPlaylist); playList(pl.songIds.filter(byId), null, { shuffle: true, context: pl.name }); if (pl.songIds.length) show('player'); };
  $('#pl-add-songs').onclick = playlistSongPicker;
  $('#pl-menu').onclick = playlistMenu;

  $('#edit-save').onclick = saveEdit;
  $('#edit-save-2').onclick = saveEdit;
  $('#edit-art-pick').onclick = () => $('#art-input').click();
  $('#art-input').onchange = async (e) => {
    const f = e.target.files[0]; e.target.value = '';
    if (!f) return;
    state.editArt = await resizeImage(f);
    setArt($('#edit-art'), null, state.editArt);
  };
  $('#edit-art-clear').onclick = () => { state.editArt = null; setArt($('#edit-art'), null, null); };
  $('#edit-delete').onclick = async () => {
    const s = byId(state.editingId);
    if (s && confirm(`「${s.title}」をアプリから削除しますか？\n（元の音楽ファイルは消えません）`)) {
      await deleteSong(s.id); render(); back(); toast('削除しました');
    }
  };

  $('#btn-export').onclick = exportMeta;
  $('#btn-import').onclick = () => $('#import-input').click();
  $('#import-input').onchange = (e) => { const f = e.target.files[0]; e.target.value = ''; if (f) importMeta(f); };

  $('#mini').onclick = (e) => {
    if (e.target.closest('#mini-play')) { e.stopPropagation(); togglePlay(); return; }
    if (e.target.closest('#mini-next')) { e.stopPropagation(); next(); return; }
    show('player');
  };
  $('#np-play').onclick = togglePlay;
  $('#np-next').onclick = () => next();
  $('#np-prev').onclick = prev;
  $('#np-shuffle').onclick = toggleShuffle;
  $('#np-repeat').onclick = cycleRepeat;
  $('#np-fav').onclick = () => { const id = state.queue[state.idx]; if (id) toggleFav(id); };
  $('#np-edit').onclick = () => { const id = state.queue[state.idx]; if (id) openEdit(id, null, true); };
  document.querySelectorAll('.np-tab').forEach((t) => t.onclick = () => { state.npTab = t.dataset.np; renderNpText(); });
  $('#np-text').addEventListener('click', (e) => {
    const b = e.target.closest('[data-edit-field]'); const id = state.queue[state.idx];
    if (b && id) openEdit(id, b.dataset.editField, true);
  });
  matchMedia('(min-width: 900px)').addEventListener('change', applyView);

  const seek = $('#np-seek');
  seek.addEventListener('input', () => {
    seeking = true;
    seek.style.setProperty('--p', seek.value / 10 + '%');
    if (isFinite(audio.duration)) $('#np-cur').textContent = fmt((seek.value / 1000) * audio.duration);
  });
  seek.addEventListener('change', () => {
    if (isFinite(audio.duration)) audio.currentTime = (seek.value / 1000) * audio.duration;
    seeking = false; updatePositionState();
  });

  $('#sheet-close').onclick = closeSheet;
  $('#sheet').onclick = (e) => { if (e.target.id === 'sheet') closeSheet(); };

  // Keyboard shortcuts on Mac
  document.addEventListener('keydown', (e) => {
    if (/INPUT|TEXTAREA/.test(document.activeElement?.tagName)) return;
    if (e.code === 'Space') { e.preventDefault(); togglePlay(); }
    if (e.code === 'ArrowRight' && e.metaKey) next();
    if (e.code === 'ArrowLeft' && e.metaKey) prev();
  });

  // Drag & drop files onto the window (Mac)
  document.addEventListener('dragover', (e) => e.preventDefault());
  document.addEventListener('drop', (e) => { e.preventDefault(); if (e.dataTransfer?.files?.length) addFiles(e.dataTransfer.files); });
}

async function toggleFav(id) {
  const s = byId(id); if (!s) return;
  s.fav = !s.fav; await updateSong(s);
  render();
  if (state.queue[state.idx] === id) updateNowPlaying();
}

/* ---------- Start ---------- */
(async function start() {
  bind();
  setupMediaSession();
  await loadAll();
  render();
  applyView();
  renderNpText();
  updateModeButtons();
  if (navigator.storage?.persist) navigator.storage.persist().catch(() => {});
  if ('serviceWorker' in navigator && location.protocol !== 'file:') {
    navigator.serviceWorker.register('sw.js', { updateViaCache: 'none' }).then((r) => r.update()).catch((e) => console.warn('SW', e));
    // When a new version is installed, reload once — but never interrupt music.
    let reloaded = false;
    navigator.serviceWorker.addEventListener('controllerchange', () => {
      if (reloaded || (!audio.paused && state.idx >= 0)) return;
      reloaded = true; location.reload();
    });
  }
})();
