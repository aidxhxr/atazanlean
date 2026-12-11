'use strict';
const B = JSON.parse(document.getElementById('boot').textContent);
const main = document.getElementById('main');
const RM = matchMedia('(prefers-reduced-motion: reduce)').matches;
const ORDER = ['1995', '1998', '2007', '2011', '2017', '2019', '2022a', '2022b', '2026'];
const SLOT = [0, 1, 2, 7, 3, 7, 4, 5, 6];
const KEYS = [[0, '1995 original'], [1, '1998 law'], [2, '2007 law'], [3, '2017 law'], [4, '2022 referendum'], [5, 'Sept 2022 law'], [6, 'new in 2026'], [7, '2011 and 2019 laws']];
const WROTE = ['Written in 1995', 'Inserted by the 1998 law', 'Inserted by the 2007 law', 'Inserted by the 2011 law', 'Inserted by the 2017 law', 'Inserted by the 2019 law', 'Inserted by the June 2022 referendum', 'Inserted by the September 2022 law', 'New in 2026'];
const EVENT = {
  19950830: t => `Adopted by referendum on 30 August 1995, with ${t[3] - 1} articles and a preamble.`,
  19981007: () => 'The President’s term goes from five years to seven, and the upper age limit of 65 is dropped.',
  20070521: () => 'The term returns to five years. The two-term limit stops applying to the First President, and the text names Astana as the capital.',
  20110202: t => `${t[1]} new words let the President call an early presidential election.`,
  20170310: t => `The 2017 law changes ${t[3]} articles and adds the First President’s status to the things that may never change.`,
  20190323: () => 'The capital is renamed. “Астана” becomes “Нур-Султан”.',
  20220608: () => 'After the referendum of 5 June 2022 the First President leaves the text. The death penalty is forbidden, and land belongs to the people.',
  20220917: () => 'One seven-year term with no re-election, and the capital is “Астана” again.',
  20230101: () => 'The deferred part of the referendum takes effect. The Constitutional Council becomes the Constitutional Court.',
  20260701: (t, f) => f ? `A new Constitution replaces the old one. ${num(f.total[6])} of its ${num(f.len.length)} words are new, and the rest are carried over from the 1995 text.` : 'A new Constitution replaces the old one.',
};
const LABEL = { 1995: '1995 original', 1998: '1998 law', 2007: '2007 law', 2011: '2011 law', 2017: '2017 law', 2019: '2019 law', '2022a': '2022 referendum', '2022b': 'September 2022 law' };
const ACT = Object.fromEntries(B.acts.map(a => [a.id, a]));
const LANGS = { ru: 'Русский', kk: 'Қазақша', en: 'English' };
const LANGNAME = { ru: 'Russian', kk: 'Kazakh', en: 'English' };
const DOC = { k95: '1995 Constitution', k26: '2026 Constitution' };
const MON = ['Jan', 'Feb', 'Mar', 'Apr', 'May', 'Jun', 'Jul', 'Aug', 'Sep', 'Oct', 'Nov', 'Dec'];
const MONTH = ['January', 'February', 'March', 'April', 'May', 'June', 'July', 'August', 'September', 'October', 'November', 'December'];
const LAST = B.days[B.days.length - 1];
const S = { lang: 'ru', day: LAST, hl: null, hlang: 'ru', clang: 'ru', kind: null, holder: null, warticle: null };

const fmt = d => { const s = String(d); return `${+s.slice(6)} ${MON[+s.slice(4, 6) - 1]} ${s.slice(0, 4)}`; };
const longDate = d => { const s = String(d); return `${+s.slice(6)} ${MONTH[+s.slice(4, 6) - 1]} ${s.slice(0, 4)}`; };
const yr = d => { const s = String(d); return +s.slice(0, 4) + (+s.slice(4, 6) - 1) / 12 + (+s.slice(6) - 1) / 365; };
const num = n => Number(n).toLocaleString('en-US');
const pct = (a, b) => b ? Math.round(100 * a / b) + '%' : '0%';
const adilet = ngr => `https://adilet.zan.kz/rus/docs/${ngr}`;
const artName = id => id === 'preamble' ? 'Preamble' : `Article ${id}`;
const leanId = id => id === 'preamble' ? 'preamble' : 'a' + id.replace(/-/g, '_');
const leanName = (doc, id) => (doc === 'k95' ? 'AtaZan.K95.' : 'AtaZan.') + leanId(id);
const leanStr = s => '"' + s.replace(/\\/g, '\\\\').replace(/"/g, '\\"').replace(/\n/g, '\\n').replace(/\t/g, '\\t') + '"';
const redLabel = d => d === B.days[0] ? 'original text' : d === 20230101 ? '2022 referendum, deferred part' : LABEL[B.red[d]];
const isPresident = s => /президент|president/i.test(s) && !/вице|vice/i.test(s);
const WORD = /[\p{L}\p{N}_]+/gu;
const TOK = /[\p{L}\p{N}_]+|[^\p{L}\p{N}_\s]|\s+/gu;
const wordCount = s => (s.match(WORD) || []).length;

function h(tag, a, ...kids) {
  const el = document.createElement(tag);
  if (a) for (const [k, v] of Object.entries(a)) {
    if (v == null || v === false) continue;
    if (k === 'class') el.className = v;
    else if (k.startsWith('on')) el.addEventListener(k.slice(2), v);
    else el.setAttribute(k, v === true ? '' : v);
  }
  for (const k of kids.flat(Infinity)) if (k != null && k !== false) el.append(k instanceof Node ? k : String(k));
  return el;
}
const put = (el, ...xs) => el.replaceChildren(...xs.flat(Infinity).filter(x => x != null && x !== false));
const svg = (tag, a) => { const el = document.createElementNS('http://www.w3.org/2000/svg', tag); for (const k in a) el.setAttribute(k, a[k]); return el; };
const cache = {};
const load = n => cache[n] || (cache[n] = fetch(`d/${n}.json`).then(r => { if (!r.ok) throw new Error(`d/${n}.json ${r.status}`); return r.json(); }));
const cssv = n => getComputedStyle(document.documentElement).getPropertyValue(n).trim();

function seg(opts, cur, on) {
  return h('div', { class: 'seg', role: 'group' }, opts.map(([v, label, dis]) =>
    h('button', { type: 'button', class: v === cur ? 'on' : null, disabled: dis || null, 'aria-pressed': String(v === cur), onclick: () => on(v) }, label)));
}

function copyBtn(get, label = 'Copy') {
  const b = h('button', { type: 'button', class: 'btn' }, label);
  b.onclick = async () => {
    const t = get();
    try { await navigator.clipboard.writeText(t); }
    catch (e) {
      const ta = h('textarea', { style: 'position:fixed;opacity:0' }); ta.value = t; document.body.append(ta); ta.select();
      try { document.execCommand('copy'); } catch (e2) { }
      ta.remove();
    }
    b.textContent = 'Copied'; b.classList.add('ok');
    setTimeout(() => { b.textContent = label; b.classList.remove('ok'); }, 1400);
  };
  return b;
}

const tip = h('div', { class: 'tip', role: 'status' });
document.body.append(tip);
function showTip(x, y, ...kids) {
  put(tip, kids); tip.style.display = 'block';
  const r = tip.getBoundingClientRect();
  let left = x + 14, top = y + 14;
  if (left + r.width > innerWidth - 8) left = x - r.width - 14;
  if (left < 8) left = 8;
  if (top + r.height > innerHeight - 8) top = y - r.height - 14;
  tip.style.left = left + 'px'; tip.style.top = top + 'px';
}
const hideTip = () => { tip.style.display = 'none'; };

function statusText(e) {
  if (e.op === 'x') return ['typo', 'Article removed'];
  if (e.s === 'own') return ['own', 'Found word for word in this act'];
  if (e.s === 'other') return ['other', e.ca ? `Found in the ${LABEL[e.ca]}` : 'Found in another act'];
  if (e.s === 'ref') return ['ref', e.q ? `Deleted by reference: “${e.q}”` : 'Deleted by reference'];
  return e.t ? ['typo', 'Not in any act; punctuation, case or spacing only'] : ['none', 'Not found in any act'];
}
const badge = e => { const [c, t] = statusText(e); return h('span', { class: 'badge' }, h('i', { class: `dot ${c}` }), t); };

function diffText(e) {
  if (e.op === 'c') return h('div', { class: 'txt' }, h('span', { class: 'muted' }, 'New article: '), h('ins', null, e.n));
  if (e.op === 'x') return h('div', { class: 'txt muted' }, `The article was removed (${num(e.rem || 0)} words).`);
  return h('div', { class: 'txt' }, e.cb || '', e.o ? h('del', null, e.o) : null, e.o && e.n ? ' ' : null, e.n ? h('ins', null, e.n) : null, e.cn || '');
}

function route() {
  const id = decodeURIComponent(location.hash.slice(1)) || 'home';
  let v = id, arg = null, m;
  if ((m = id.match(/^article-(k95|k26)-(.+)$/))) { v = 'article'; arg = [m[1], m[2]]; }
  else if ((m = id.match(/^history-(.+)$/))) { v = 'history'; arg = m[1]; }
  else if (id === 'findings' || id.startsWith('finding-')) { v = 'home'; arg = id; }
  if (!VIEWS[v] || (v === 'powers' && !B.has.powers)) v = 'home';
  const navv = v === 'article' ? 'articles' : v;
  for (const a of document.querySelectorAll('#nav a')) a.classList.toggle('on', a.dataset.v === navv);
  const same = route.last === v;
  route.last = v;
  hideTip();
  if (route.cleanup) { route.cleanup(); route.cleanup = null; }
  main.replaceChildren(h('p', { class: 'empty' }, 'Loading…'));
  Promise.resolve().then(() => VIEWS[v](arg)).then(nodes => {
    put(main, nodes);
    if (arg && typeof arg === 'string' && v === 'home') requestAnimationFrame(() => requestAnimationFrame(() => document.getElementById(arg)?.scrollIntoView()));
    else if (!(same && v === 'history')) scrollTo(0, 0);
    if (v === 'history' && arg && same) document.getElementById('act')?.scrollIntoView();
  }).catch(err => { main.replaceChildren(h('p', { class: 'empty' }, 'This view could not load its data. ', String(err.message || err))); });
}

document.addEventListener('click', e => {
  const a = e.target.closest('a[data-day], a[data-lang], a[data-hl]');
  if (!a) return;
  if (a.dataset.day) S.day = +a.dataset.day;
  if (a.dataset.lang) S.lang = a.dataset.lang;
  S.hl = a.dataset.hl || null;
});

function viewHome() {
  const s = B.stats;
  const figs = [
    [num(s.arts95 + s.arts26), `articles: ${s.arts95} in the 1995 text, ${s.arts26} in 2026`],
    [s.redactions, 'redactions of the 1995 text, 1995 to 2023'],
    [num(s.edits), `edits replayed in Russian, ${num(s.editsKk)} in Kazakh`],
    [pct(s.own, s.edits), 'of those edits found word for word in their own act'],
    s.proved && [num(s.proved), 'theorems checked by Lean, with no gaps'],
    s.rules && [num(s.rules), 'rules read and checked against the text'],
  ].filter(Boolean);
  const out = [cloth(), h('section', { class: 'intro' },
    h('p', null, 'Both of Kazakhstan’s constitutions as code a computer can check: the 1995 text with every law that amended it, and the 2026 text that replaced it, in Russian and Kazakh. Replaying every change letter by letter showed that ',
      h('a', { href: '#finding-four-words' }, 'four words in the 2026 text restart the count of presidential terms'), ', that ',
      h('a', { href: '#finding-unchangeable-not-self' }, 'the clause that makes a rule unchangeable does not protect itself'), ', and that ',
      h('a', { href: '#history' }, `${s.unexplained} changes to the official text have no law behind them`), '.'),
    h('div', { class: 'go' }, h('a', { class: 'btn solid big', href: '#write' }, 'Write an amendment'), h('a', { class: 'btn big', href: '#method' }, 'How it works'), h('a', { class: 'btn big', href: '#articles' }, 'Read the articles')),
    h('div', { class: 'figs' }, figs.map(([v, l]) => h('div', { class: 'fig' }, h('b', null, v), h('span', null, l)))))];
  if (B.findings.length) out.push(findings());
  return out;
}

function cloth() {
  const N = B.tl.length, T0 = 1995, T1 = 2027.3, DIM = .3;
  const when = B.tl.map(t => yr(t[0]));
  const q0 = B.tl.findIndex(t => String(t[0]) === new URLSearchParams(location.search).get('day'));
  let C = null, F = null, L = null, idx = q0 < 0 ? N - 1 : q0, pos = when[idx], hover = -1, flashAt = 0, raf = 0, timer = 0, playing = false, dragging = false, tapped = -1;
  const canvas = h('canvas', { role: 'img', 'aria-label': 'Every word of the Constitution as one mark, in reading order, coloured by the law that wrote it' });
  const box = h('div', { class: 'pic' }, canvas);
  const strip = svg('svg', { 'aria-hidden': 'true' });
  const range = h('input', { type: 'range', min: 0, max: N - 1, step: 1, value: idx, 'aria-label': 'Redaction of the Constitution', style: 'pointer-events:none' });
  const handLabel = h('b');
  const hand = h('div', { class: 'hand' }, handLabel);
  const tl = h('div', { class: 'tl' }, strip, range, hand);
  const ICON = { play: 'M6 3.5v13l11-6.5z', pause: 'M5 3.5h3.6v13H5zM11.4 3.5H15v13h-3.6z' };
  const icon = svg('path', { d: ICON.play });
  const playSvg = svg('svg', { viewBox: '0 0 20 20', 'aria-hidden': 'true' });
  playSvg.append(icon);
  const play = h('button', { type: 'button', class: 'play', 'aria-label': 'Play from 1995 to 2026', title: 'Play from 1995 to 2026' }, playSvg);
  const dayEl = h('b'), countEl = h('span'), evEl = h('p', { class: 'ev', 'aria-live': 'polite' }), keys = h('div', { class: 'keys' });
  const slotOf = d => d >= 20260701 ? 6 : SLOT[ORDER.indexOf(B.red[d])];

  function prepare() {
    const k95 = Object.fromEntries(C.k95.map(a => [a.id, a]));
    F = C.frames.map((f, fi) => {
      const k26 = f.day >= 20260701, own = k26 ? 8 : ORDER.indexOf(B.red[f.day]);
      const arts = [], len = [], rank = [], art = [], st = [], en = [], fresh = [], line = [];
      f.arts.forEach(([id, sec, rle, src], ai) => {
        const r = k26 ? { text: C.k26[id], ins: [] } : textAt(k95[id], f.day);
        const text = r.text || '', ms = [...text.matchAll(WORD)], who = [], from = [];
        for (let i = 0; i < rle.length; i += 2) for (let k = 0; k < rle[i + 1]; k++) who.push(rle[i]);
        for (let i = 0; src && i < src.length; i += 2) for (let k = 0; k < src[i + 1]; k++) from.push(src[i]);
        if (who.length !== ms.length) console.warn('word count differs', f.day, id, who.length, ms.length);
        arts.push({ id, sec, text, at: len.length, from });
        ms.forEach((m, k) => {
          const a = m.index, b = a + m[0].length, w = who[k] ?? 0;
          line.push(k > 0 && text.slice(en[en.length - 1], a).includes('\n') ? 1 : 0);
          len.push(Math.min(m[0].length, 24)); rank.push(w); art.push(ai); st.push(a); en.push(b);
          fresh.push(fi > 0 && w === own && (k26 || (r.ins || []).some(([p, q]) => a < q && b > p)) ? 1 : 0);
        });
      });
      const total = new Array(8).fill(0), by = Array.from({ length: 8 }, () => []);
      rank.forEach((w, i) => { total[SLOT[w]]++; by[SLOT[w]].push(i); });
      return { day: f.day, k26, arts, len, rank, art, st, en, fresh, line, total, by, letters: len.reduce((a, b) => a + b, 0) };
    });
  }

  function flow(fr, u, W, P, out) {
    let x = 0, row = 0, start = 0;
    const n = fr.len.length;
    for (let i = 0; i < n; i++) {
      const w = Math.max(P.min, fr.len[i] * u);
      let gap = i === 0 ? 0 : fr.art[i] !== fr.art[i - 1] ? P.G : fr.line[i] ? P.p : P.g;
      if (x > 0 && x + gap + w > W) { if (out) out.rows.push([start, i, x]); row++; x = 0; gap = 0; start = i; }
      x += gap;
      if (out) { out.x[i] = x; out.w[i] = w; out.row[i] = row; }
      x += w;
    }
    if (out) out.rows.push([start, n, 0]);
    return row + 1;
  }
  function place(fr) {
    const n = fr.len.length, out = { x: new Float32Array(n), w: new Float32Array(n), row: new Uint16Array(n), rows: [] };
    flow(fr, L.u, L.W, L.P, out);
    for (const [a, b, used] of out.rows) {
      if (!used || used < L.W * .8) continue;
      const k = L.W / used;
      for (let i = a; i < b; i++) { out.x[i] *= k; out.w[i] *= k; }
    }
    out.runs = Array.from({ length: 8 }, () => []);
    for (let i = 0, j; i < n; i = j) {
      for (j = i + 1; j < n && fr.rank[j] === fr.rank[i] && out.row[j] === out.row[i] && fr.art[j] === fr.art[i] && !fr.line[j]; j++);
      out.runs[SLOT[fr.rank[i]]].push([out.x[i], out.x[j - 1] + out.w[j - 1], out.row[i], fr.art[i]]);
    }
    return out;
  }
  function measure(W) {
    const P = W >= 900 ? { bar: 6, pitch: 10, g: 1.5, p: 3, G: 9, min: 1.5 } : W >= 560 ? { bar: 5, pitch: 8, g: 1, p: 2, G: 6, min: 1 } : { bar: 4, pitch: 6, g: 0, p: 1.5, G: 4, min: .5 };
    const want = document.documentElement.dataset.card ? 400 : W >= 560 ? Math.max(260, Math.min(600, innerHeight - 480)) : 384;
    const rows = Math.round(want / P.pitch), big = F.reduce((a, b) => b.letters > a.letters ? b : a);
    let lo = .05, hi = 8;
    for (let i = 0; i < 24; i++) { const mid = (lo + hi) / 2; if (flow(big, mid, W, P) <= rows) lo = mid; else hi = mid; }
    return { W, P, u: lo, rows, height: rows * P.pitch - (P.pitch - P.bar), frames: [], col: KEYS.map(k => cssv(`--k${k[0]}`)), ink: cssv('--ink') };
  }

  function draw() {
    const W = box.clientWidth;
    if (!W || !F) return;
    if (!L || L.W !== W) L = measure(W);
    const fr = F[idx], lay = L.frames[idx] || (L.frames[idx] = place(fr)), P = L.P, dpr = devicePixelRatio || 1, ctx = canvas.getContext('2d');
    const cw = Math.round(W * dpr), ch = Math.round(L.height * dpr);
    if (canvas.width !== cw || canvas.height !== ch) { canvas.width = cw; canvas.height = ch; canvas.style.height = L.height + 'px'; }
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0); ctx.clearRect(0, 0, W, L.height);
    for (let s = 0; s < 8; s++) {
      if (!lay.runs[s].length) continue;
      ctx.fillStyle = L.col[s];
      for (const lit of hover < 0 ? [0] : [0, 1]) {
        ctx.globalAlpha = hover < 0 || lit ? 1 : DIM; ctx.beginPath();
        for (const r of lay.runs[s]) if (hover < 0 || (r[3] === hover) === !!lit) ctx.rect(r[0], r[2] * P.pitch, r[1] - r[0], P.bar);
        ctx.fill();
      }
    }
    ctx.globalAlpha = 1;
    const k = flashAt ? (performance.now() - flashAt) / 1100 : 1;
    if (k < 1) {
      ctx.fillStyle = L.ink; ctx.globalAlpha = .9 * (1 - k) ** 2; ctx.beginPath();
      for (let i = 0; i < fr.fresh.length; i++) if (fr.fresh[i]) ctx.rect(lay.x[i] - 1, lay.row[i] * P.pitch - 1, lay.w[i] + 2, P.bar + 2);
      ctx.fill(); ctx.globalAlpha = 1;
      cancelAnimationFrame(raf); raf = requestAnimationFrame(draw);
    } else flashAt = 0;
    canvas.classList.add('in');
  }

  function caption() {
    const t = B.tl[idx], fr = F && F[idx], d = t[0];
    dayEl.textContent = longDate(d);
    const arts = fr ? fr.arts.filter(a => a.id !== 'preamble').length : t[3], words = fr ? fr.len.length : null;
    countEl.textContent = `${d >= 20260701 ? '2026' : '1995'} Constitution · ${arts} articles${words ? ` · ${num(words)} words` : ''}`;
    evEl.textContent = EVENT[d] ? EVENT[d](t, fr) : '';
    put(keys, KEYS.map(([s, label]) => h('span', { class: fr && !fr.total[s] ? 'off' : null }, h('i', { style: `background:var(--k${s})` }), label, fr ? h('b', null, num(fr.total[s])) : null)));
    range.value = idx;
    range.setAttribute('aria-valuetext', longDate(d));
  }
  const tx = t => 8 + (t - T0) / (T1 - T0) * (tl.clientWidth - 16);
  function placeHand() { hand.style.left = tx(pos) + 'px'; handLabel.textContent = Math.floor(pos + 1e-6); }
  function drawStrip() {
    const W = tl.clientWidth, H = 84, base = H - 26;
    if (!W) return;
    strip.setAttribute('viewBox', `0 0 ${W} ${H}`); strip.replaceChildren();
    strip.append(svg('line', { x1: 0, x2: W, y1: base + .5, y2: base + .5, stroke: cssv('--hair'), 'stroke-width': 1 }));
    for (let y = 1995; y <= 2025; y += 5) {
      const x = tx(y), t = svg('text', { x, y: H - 4, 'text-anchor': y === 1995 ? 'start' : 'middle', class: y % 10 ? 'mid' : '' });
      t.textContent = y;
      strip.append(svg('line', { x1: x, x2: x, y1: base, y2: base + 5, stroke: cssv('--line'), 'stroke-width': 1 }), t);
    }
    const max = Math.max(...B.tl.map(t => t[1] + t[2]));
    B.tl.forEach((t, i) => {
      const hgt = 7 + 45 * Math.sqrt((t[1] + t[2]) / max), x = tx(when[i]);
      strip.append(svg('rect', { x: x - 2, y: base - hgt, width: 4, height: hgt, fill: cssv(`--k${slotOf(t[0])}`) }));
    });
    placeHand();
  }
  function setFrame(i, lit) {
    idx = i; hover = -1; tapped = -1; hideTip();
    flashAt = lit && !RM && F && F[i].fresh.some(Boolean) ? performance.now() : 0;
    caption(); draw();
  }
  const frameAt = t => { let i = 0; while (i < N - 1 && when[i + 1] <= t + 1e-9) i++; return i; };
  function stop() { playing = false; clearTimeout(timer); cancelAnimationFrame(raf); icon.setAttribute('d', ICON.play); play.setAttribute('aria-label', 'Play from 1995 to 2026'); if (flashAt) draw(); }
  function step() {
    if (idx >= N - 1) return stop();
    const from = pos, to = when[idx + 1], t0 = performance.now(), dur = RM ? 1 : 700;
    const tick = now => {
      const k = Math.min(1, (now - t0) / dur);
      pos = from + (to - from) * (k < .5 ? 2 * k * k : 1 - (-2 * k + 2) ** 2 / 2); placeHand();
      if (k < 1) { raf = requestAnimationFrame(tick); return; }
      setFrame(idx + 1, true);
      timer = setTimeout(step, 1700);
    };
    raf = requestAnimationFrame(tick);
  }
  play.onclick = () => {
    if (playing) return stop();
    playing = true; icon.setAttribute('d', ICON.pause); play.setAttribute('aria-label', 'Pause');
    if (idx >= N - 1) { pos = when[0]; placeHand(); setFrame(0); timer = setTimeout(step, 1100); } else step();
  };
  function drag(ev) {
    const r = tl.getBoundingClientRect(), x = ev.clientX - r.left;
    let t = Math.max(when[0], Math.min(T1 - .3, T0 + (x - 8) / (r.width - 16) * (T1 - T0)));
    const near = when.reduce((a, b) => Math.abs(tx(b) - x) < Math.abs(tx(a) - x) ? b : a);
    if (Math.abs(tx(near) - x) < 7) t = near;
    pos = t; placeHand();
    const i = frameAt(t);
    if (i !== idx) setFrame(i, i === idx + 1);
  }
  tl.addEventListener('pointerdown', ev => { stop(); dragging = true; tl.setPointerCapture(ev.pointerId); drag(ev); });
  tl.addEventListener('pointermove', ev => { if (dragging) drag(ev); });
  tl.addEventListener('pointerup', () => { dragging = false; });
  tl.addEventListener('pointercancel', () => { dragging = false; });
  range.addEventListener('input', () => { stop(); pos = when[+range.value]; placeHand(); setFrame(+range.value, +range.value === idx + 1); });

  function hit(ev) {
    if (!L || !L.frames[idx]) return -1;
    const lay = L.frames[idx], r = canvas.getBoundingClientRect(), x = ev.clientX - r.left, y = ev.clientY - r.top;
    const row = lay.rows[Math.floor(y / L.P.pitch)];
    if (!row) return -1;
    let best = -1, d = 6;
    for (let i = row[0]; i < row[1]; i++) {
      const dx = x < lay.x[i] ? lay.x[i] - x : x > lay.x[i] + lay.w[i] ? x - lay.x[i] - lay.w[i] : 0;
      if (dx < d) { d = dx; best = i; }
    }
    return best;
  }
  function phrase(fr, i, back, fwd) {
    const a = fr.arts[fr.art[i]], t = a.text, end = a.at + (fr.arts[fr.art[i] + 1] ? fr.arts[fr.art[i] + 1].at - a.at : fr.len.length - a.at);
    const l0 = t.lastIndexOf('\n', fr.st[i] - 1) + 1, l1 = t.indexOf('\n', fr.en[i]) < 0 ? t.length : t.indexOf('\n', fr.en[i]);
    let p = i, q = i;
    while (p > a.at && i - p < back && fr.st[p - 1] >= l0) p--;
    while (q < end - 1 && q - i < fwd && fr.en[q + 1] <= l1) q++;
    return { a, before: t.slice(fr.st[p], fr.st[i]), word: t.slice(fr.st[i], fr.en[i]), after: t.slice(fr.en[i], fr.en[q]), more0: fr.st[p] > l0, more1: fr.en[q] < l1 - 1 };
  }
  function tipFor(ev, i) {
    const fr = F[idx], ph = phrase(fr, i, 5, 6), a = ph.a, w = fr.rank[i], doc = fr.k26 ? 'k26' : 'k95';
    const sec = (B.toc[doc].find(t => t[2].includes(a.id)) || [])[1], src = a.from[i - a.at];
    const wrote = fr.k26 && w < 8 ? `Carried over from ${src === 'preamble' ? 'the preamble' : 'article ' + src} of the 1995 text. ${WROTE[w]}.` : WROTE[w];
    showTip(ev.clientX, ev.clientY,
      h('div', { class: 'h' }, artName(a.id), sec && a.id !== 'preamble' ? ` · ${sec}` : ''),
      h('div', { class: 'q', lang: 'ru' }, ph.more0 ? '… ' : '', ph.before, h('b', { style: `text-decoration-color:var(--k${SLOT[w]})` }, ph.word), ph.after, ph.more1 ? ' …' : ''),
      h('div', { class: 'f' }, h('i', { style: `background:var(--k${SLOT[w]})` }), wrote));
  }
  function open(i) {
    const fr = F[idx], ph = phrase(fr, i, 2, 2);
    S.day = fr.k26 ? S.day : fr.day; S.lang = 'ru'; S.hl = (ph.before + ph.word + ph.after).trim();
    location.hash = `article-${fr.k26 ? 'k26' : 'k95'}-${ph.a.id}`;
  }
  canvas.addEventListener('pointermove', ev => {
    if (ev.pointerType === 'touch' || !F) return;
    const i = hit(ev), a = i < 0 ? -1 : F[idx].art[i];
    if (a !== hover) { hover = a; draw(); }
    if (i < 0) hideTip(); else tipFor(ev, i);
  });
  canvas.addEventListener('pointerleave', () => { if (hover >= 0) { hover = -1; draw(); } hideTip(); });
  canvas.addEventListener('click', ev => {
    const i = hit(ev);
    if (i < 0 || !F) { hover = tapped = -1; hideTip(); draw(); return; }
    if (matchMedia('(hover: none)').matches && tapped !== F[idx].art[i]) { tapped = hover = F[idx].art[i]; draw(); tipFor(ev, i); return; }
    stop(); open(i);
  });

  let lastW = 0, rz = 0;
  const ro = new ResizeObserver(es => { const w = Math.round(es[0].contentRect.width); if (w === lastW) return; lastW = w; cancelAnimationFrame(rz); rz = requestAnimationFrame(() => { L = null; draw(); drawStrip(); }); });
  ro.observe(box);
  const mo = new MutationObserver(() => { L = null; draw(); drawStrip(); });
  mo.observe(document.documentElement, { attributes: true, attributeFilter: ['data-theme'] });
  route.cleanup = () => { stop(); ro.disconnect(); mo.disconnect(); };
  caption();
  if (document.fonts && document.fonts.ready) document.fonts.ready.then(() => { L = null; draw(); drawStrip(); });
  load('cloth').then(d => { C = d; prepare(); caption(); draw(); drawStrip(); }).catch(e => { box.replaceChildren(h('p', { class: 'empty' }, 'The picture could not load its data. ', String(e.message || e))); });
  return h('section', { class: 'hero' },
    h('h1', null, 'Kazakhstan’s Constitution, written in Lean'),
    h('p', { class: 'sub' }, 'Every word of it from 1995 to 2026, and the law that wrote it.'),
    box, tl, h('div', { class: 'now' }, play, h('div', { class: 'd' }, dayEl, countEl), evEl), keys);
}

function findings() {
  return h('section', { id: 'findings' },
    h('div', { class: 'head' }, h('div', null, h('h2', null, 'What the checks found'),
      h('p', null, 'Each quotation below is a Lean theorem. The file compiles only if those words stand in that article on that day.'))),
    h('div', { class: 'finds' }, B.findings.map((f, i) => h('article', { id: `finding-${f.id}` },
      h('div', null, h('div', { class: 'no' }, String(i + 1).padStart(2, '0')), h('h3', null, f.title), f.summary ? h('p', { class: 'sum' }, f.summary) : null),
      h('div', null, (f.quotes || []).map(q => h('div', { class: 'quote' }, h('div', { class: 't', lang: q.lang }, q.lang === 'en' ? '“' + q.text + '”' : q.text),
        h('div', { class: 'm' }, h('a', { href: `#article-${q.doc}-${q.article}`, 'data-day': q.day && q.doc === 'k95' ? nearestDay(q.day) : null, 'data-lang': q.lang, 'data-hl': q.text },
          `${DOC[q.doc]}, ${artName(q.article).toLowerCase()}`), `, ${LANGNAME[q.lang]}${q.day ? ', ' + fmt(q.day) : ''}${q.lang === 'en' ? ', unofficial translation' : ''}`))),
        f.lean && f.lean.length ? h('details', { class: 'lean' }, h('summary', null, `${f.lean.length} theorem${f.lean.length > 1 ? 's' : ''}${f.file ? ` in ${f.file}` : ''}`),
          h('div', { class: 'chips' }, f.lean.map(t => h('span', { class: 'chip' }, t.replace(/^AtaZan\.Model\./, ''))))) : null)))));
}
const tickLabel = d => { const y = String(d).slice(0, 4); return B.days.filter(x => String(x).startsWith(y)).length > 1 ? `${MON[+String(d).slice(4, 6) - 1]} ${y}` : y; };
const nearestDay = d => B.days.filter(x => x <= d).pop() || B.days[0];

async function viewHistory(sel) {
  const acts = await load('acts');
  const lang = S.hlang, act = acts.find(a => a.id === sel) || null;
  const rows = acts.map(a => {
    const L = a[lang], own = L.edits.filter(e => e.s === 'own').length;
    return h('tr', { class: 'pick' + (act && a.id === act.id ? ' on' : ''), onclick: () => { location.hash = `history-${a.id}`; } },
      h('td', { style: 'min-width:200px' }, h('i', { class: 'sw', style: `background:var(--k${SLOT[ORDER.indexOf(a.id)]})` }), h('a', { href: `#history-${a.id}` }, LABEL[a.id]), h('div', { class: 'small muted' }, a.name)),
      h('td', { class: 'num' }, a.days.map(fmt).join(', ')),
      h('td', { class: 'num' }, L.arts.length), h('td', { class: 'num' }, num(L.add)), h('td', { class: 'num' }, num(L.rem)),
      h('td', { class: 'num' }, L.edits.length), h('td', { class: 'num' }, pct(own, L.edits.length)));
  });
  const out = [h('section', null,
    h('h1', null, 'How the 1995 Constitution changed'),
    h('p', { class: 'lede' }, 'Seven acts amended the 1995 Constitution between 1998 and 2022. For every pair of redactions on adilet we compute the word-level edits between them, then look each edit up in the text of the act that made it.'),
    h('div', { class: 'row', style: 'margin:20px 0 14px' }, seg([['ru', 'Russian'], ['kk', 'Kazakh']], lang, v => { S.hlang = v; route(); }),
      h('span', { class: 'note' }, lang === 'kk' ? 'The Kazakh text on adilet starts with the 1998 redaction.' : 'Pick an act to see each of its edits.')),
    h('div', { class: 'tbl' }, h('table', null, h('thead', null, h('tr', null, h('th', null, 'Act'), h('th', { class: 'num' }, 'In force from'), h('th', { class: 'num' }, 'Articles'),
      h('th', { class: 'num' }, 'Words added'), h('th', { class: 'num' }, 'Words removed'), h('th', { class: 'num' }, 'Edits'), h('th', { class: 'num' }, 'In its act'))), h('tbody', null, rows))))];
  if (act) {
    const es = act[lang].edits, counts = {};
    for (const e of es) { const c = statusText(e)[0]; counts[c] = (counts[c] || 0) + 1; }
    out.push(h('section', { id: 'act' },
      h('div', { class: 'head' }, h('div', null, h('h2', null, act.name),
        h('p', null, `${es.length} edits in ${act[lang].arts.length} articles, in force from ${act.days.map(fmt).join(' and ')}. `, h('a', { href: adilet(act.ngr) }, 'Read the act on adilet')))),
      h('div', { class: 'row', style: 'margin-bottom:14px' }, [['own', 'Found word for word in this act'], ['other', 'Found in another act'], ['ref', 'Deleted by reference'], ['none', 'Not found'], ['typo', 'Punctuation only or article removed']]
        .filter(([k]) => counts[k]).map(([k, t]) => h('span', { class: 'badge' }, h('i', { class: `dot ${k}` }), `${t}: ${counts[k]}`))),
      h('div', { class: 'edits' }, es.map(e => h('div', { class: 'edit' },
        h('div', { class: 'meta' }, h('a', { href: `#article-k95-${e.id}`, 'data-day': e.d, 'data-lang': lang }, artName(e.id)), h('span', null, fmt(e.d)), badge(e)), diffText(e))))));
  }
  const all = acts.flatMap(a => a[lang].edits).filter(e => e.s === 'none' && e.op !== 'x').sort((a, b) => a.d - b.d);
  const words = all.filter(e => !e.t), marks = all.filter(e => e.t);
  const list = es => h('div', { class: 'edits' }, es.map(e => h('div', { class: 'edit' },
    h('div', { class: 'meta' }, h('a', { href: `#article-k95-${e.id}`, 'data-day': e.d, 'data-lang': lang }, artName(e.id)), h('span', null, `${fmt(e.d)}, ${LABEL[e.a]} redaction`)), diffText(e))));
  out.push(h('section', null,
    h('div', { class: 'head' }, h('div', null, h('h2', null, 'Changes no act explains'),
      h('p', null, `These ${all.length} edits appear between two redactions on adilet, but their words are not in any amending act. ${words.length} change wording; ${marks.length} change only punctuation, case or spacing.`))),
    words.length ? h('h3', { style: 'margin:18px 0 10px' }, 'Wording') : null, words.length ? list(words) : null,
    marks.length ? h('h3', { style: 'margin:24px 0 10px' }, 'Punctuation, case or spacing only') : null, marks.length ? list(marks) : null));
  return out;
}

function viewArticles() {
  const block = doc => h('div', null, h('h2', { style: 'margin-bottom:6px' }, DOC[doc]),
    h('p', { class: 'muted small' }, doc === 'k95' ? 'In force 30 August 1995 to 30 June 2026. Nine redactions.' : 'In force from 1 July 2026. Not amended since.'),
    h('div', { class: 'idx', style: 'margin-top:14px' }, B.toc[doc].map(([sec, title, ids]) => h('div', { class: 'card' },
      h('div', { class: 'st' }, sec ? `Section ${sec}` : ''), h('h3', null, title),
      h('div', { class: 'list' }, ids.map(id => h('a', { href: `#article-${doc}-${id}` }, id === 'preamble' ? 'Preamble' : id)))))));
  return [h('section', null, h('h1', null, 'Articles'), h('p', { class: 'lede' }, 'Read any article of either constitution in Russian or Kazakh, the official languages, or in adilet’s unofficial English translation. For the 1995 text, pick any redaction day and see what changed.')),
    h('section', null, block('k95')), h('section', null, block('k26'))];
}

function textAt(L, day) {
  if (!L) return { text: null };
  let t = L.f, ins = [], dels = [], made = null;
  for (const e of L.e) {
    if (e.d > day) break;
    const now = e.d === day;
    if (e.op === 'c') { t = e.n; ins = now ? [[0, t.length]] : []; made = e.d; }
    else if (e.op === 'x') { t = null; made = e.d; }
    else {
      t = t.slice(0, e.p) + e.n + t.slice(e.p + e.o.length);
      if (now) { if (e.n) ins.push([e.p, e.p + e.n.length]); if (e.o) dels.push([e.p, e.o]); }
    }
  }
  return { text: t, ins, dels, made };
}

function tokDiff(a, b) {
  let s = 0;
  while (s < a.length && s < b.length && a[s] === b[s]) s++;
  let e = 0;
  while (e < a.length - s && e < b.length - s && a[a.length - 1 - e] === b[b.length - 1 - e]) e++;
  const A = a.slice(s, a.length - e), Bt = b.slice(s, b.length - e), n = A.length, m = Bt.length;
  if (!n && !m) return [];
  if (!n || !m || n * m > 4e6) return [[s, s + n, s, s + m]];
  const T = new Uint16Array((n + 1) * (m + 1));
  for (let i = n - 1; i >= 0; i--) for (let j = m - 1; j >= 0; j--)
    T[i * (m + 1) + j] = A[i] === Bt[j] ? T[(i + 1) * (m + 1) + j + 1] + 1 : Math.max(T[(i + 1) * (m + 1) + j], T[i * (m + 1) + j + 1]);
  const hunks = [];
  let i = 0, j = 0, cur = null;
  while (i < n || j < m) {
    if (i < n && j < m && A[i] === Bt[j]) { if (cur) { hunks.push(cur); cur = null; } i++; j++; continue; }
    if (!cur) cur = [i, i, j, j];
    if (j < m && (i >= n || T[i * (m + 1) + j + 1] >= T[(i + 1) * (m + 1) + j])) { j++; cur[3] = j; }
    else { i++; cur[1] = i; }
  }
  if (cur) hunks.push(cur);
  const merged = [];
  for (const x of hunks) {
    const p = merged[merged.length - 1];
    if (p && x[0] - p[1] <= 1 && A.slice(p[1], x[0]).join('').length <= 3 && !A.slice(p[1], x[0]).join('').includes('\n')) { p[1] = x[1]; p[3] = x[3]; }
    else merged.push([...x]);
  }
  return merged.map(([a1, a2, b1, b2]) => [a1 + s, a2 + s, b1 + s, b2 + s]);
}

function wordMarks(prev, next) {
  const a = prev.match(TOK) || [], b = next.match(TOK) || [], ins = [], dels = [];
  const offA = [0], offB = [0];
  for (const t of a) offA.push(offA[offA.length - 1] + t.length);
  for (const t of b) offB.push(offB[offB.length - 1] + t.length);
  for (const [a1, a2, b1, b2] of tokDiff(a, b)) {
    if (b2 > b1) ins.push([offB[b1], offB[b2]]);
    if (a2 > a1) dels.push([offB[b1], a.slice(a1, a2).join('')]);
  }
  return { ins, dels };
}

function lawEl(text, o = {}) {
  const n = text.length, fl = new Uint8Array(n), src = new Array(n);
  for (const [s, e] of o.ins || []) for (let i = s; i < e && i < n; i++) fl[i] |= 1;
  if (o.hl) { let i = text.indexOf(o.hl); while (o.hl && i >= 0) { for (let k = i; k < i + o.hl.length; k++) fl[k] |= 2; i = text.indexOf(o.hl, i + o.hl.length); } }
  for (const [s, e, f] of o.kept || []) for (let i = s; i < e && i < n; i++) { fl[i] |= 4; src[i] = f; }
  const delAt = new Map();
  for (const [p, t] of o.dels || []) { if (!delAt.has(p)) delAt.set(p, []); delAt.get(p).push(t); }
  const root = h('div', { class: 'law' + (o.kept ? ' kept' : '') });
  let para = h('p'); root.append(para);
  let i = 0;
  while (i <= n) {
    if (delAt.has(i)) {
      for (const t of delAt.get(i)) {
        const d = h('del', null, t.replace(/\s*\n\s*/g, ' ').trim() || t);
        if (t.endsWith('\n') && (i === 0 || text[i - 1] === '\n')) root.insertBefore(h('p', null, d), para); else para.append(d, ' ');
      }
      delAt.delete(i);
    }
    if (i === n) break;
    if (text[i] === '\n') { if (i < n - 1) { para = h('p'); root.append(para); } i++; continue; }
    let j = i + 1;
    while (j < n && fl[j] === fl[i] && src[j] === src[i] && text[j] !== '\n' && !delAt.has(j)) j++;
    let node = text.slice(i, j);
    if (fl[i] & 4) node = h('span', { class: 'k', title: src[i] ? `Also in the 1995 text, article ${src[i]}` : null }, node);
    if (fl[i] & 1) node = h('ins', null, node);
    if (fl[i] & 2) node = h('mark', { class: 'hl' }, node);
    para.append(node);
    i = j;
  }
  return root;
}

function tocEl(doc, id) {
  return h('aside', { class: 'toc', 'aria-label': 'Articles' }, B.toc[doc].map(([sec, title, ids]) => [
    h('div', { class: 's' }, sec ? `${sec}. ${title}` : title),
    h('div', { class: 'list' }, ids.map(x => h('a', { href: `#article-${doc}-${x}`, class: x === id ? 'on' : null }, x === 'preamble' ? 'Preamble' : x)))]));
}

async function viewArticle([doc, id]) {
  const D = await load(doc);
  const ids = B.toc[doc].flatMap(t => t[2]), at = ids.indexOf(id), art = D.arts.find(a => a.id === id);
  if (!art) return h('p', { class: 'empty' }, `There is no ${artName(id).toLowerCase()} in the ${DOC[doc]}. `, h('a', { href: '#articles' }, 'See all articles'));
  const hl = S.hl; S.hl = null;
  const body = h('div');
  const k95 = doc === 'k95';
  const secTitle = (B.toc[doc].find(t => t[2].includes(id)) || [])[1];
  const pick = h('select', { 'aria-label': 'Article', onchange: e => { location.hash = `article-${doc}-${e.target.value}`; } },
    ids.map(x => h('option', { value: x, selected: x === id || null }, artName(x))));
  const nav = h('div', { class: 'row' }, pick,
    at > 0 ? h('a', { class: 'btn', href: `#article-${doc}-${ids[at - 1]}` }, 'Previous') : null,
    at < ids.length - 1 ? h('a', { class: 'btn', href: `#article-${doc}-${ids[at + 1]}` }, 'Next') : null,
    h('a', { class: 'btn', href: `#article-${doc === 'k95' ? 'k26' : 'k95'}-${(doc === 'k95' ? B.toc.k26 : B.toc.k95).flatMap(t => t[2]).includes(id) ? id : '1'}` }, k95 ? 'Same number in 2026' : 'Same number in 1995'));

  function render() {
    const lang = S.lang;
    let day = k95 ? S.day : 20260701;
    if (k95 && lang === 'kk' && day < 19981007) day = 19981007;
    if (k95 && lang === 'en' && day < B.enDays[0]) day = B.enDays[0];
    if (k95 && lang === 'en' && !B.enDays.includes(day)) day = B.enDays.filter(d => d <= day).pop() || B.enDays[0];
    if (k95) S.day = day;
    let r = { text: null, ins: [], dels: [] };
    if (!k95) r = { text: art[lang], ins: [], dels: [] };
    else if (lang === 'en') {
      const at2 = d => (art.en.filter(x => x[0] <= d).pop() || [])[1] || null;
      r.text = at2(day);
      const prev = B.enDays.filter(d => d < day).pop();
      if (r.text && prev && at2(prev) && at2(prev) !== r.text) Object.assign(r, wordMarks(at2(prev), r.text));
    } else r = textAt(art[lang], day);
    const changedDays = k95 && lang !== 'en' && art[lang] ? new Set(art[lang].e.map(e => e.d)) : new Set();
    const avail = d => lang === 'ru' || (lang === 'kk' ? d >= 19981007 : B.enDays.includes(d));
    let quote = null;
    const firstLine = t => { const l = t.split('\n')[0]; return l.length <= 90 ? l : l.slice(0, 90).replace(/\s+\S*$/, ''); };
    const citePre = h('pre', { class: 'code' });
    const setCite = q => { quote = q; citePre.textContent = `${lang === 'kk' ? 'citeKk' : 'cite'} ${doc}_${leanId(id)}_${day} : ${leanName(doc, id)} at ${day} says ${leanStr(q)}`; };
    const textBox = r.text ? lawEl(r.text, { ins: r.ins, dels: r.dels, hl }) : h('p', { class: 'empty' },
      lang === 'en' ? 'adilet has no English text of this article for this day.' : (r.made && r.made <= day ? `This article was removed on ${fmt(r.made)}.` : 'This article was not yet in the Constitution on this day.'));
    if (r.text && lang !== 'en') {
      setCite(hl && r.text.includes(hl) ? hl : firstLine(r.text));
      textBox.addEventListener('mouseup', () => {
        const sel = String(getSelection() || '').replace(/\n+/g, '\n').trim();
        if (sel && r.text.includes(sel)) setCite(sel);
      });
    }
    const edits = k95 && lang !== 'en' && art[lang] ? art[lang].e : [];
    put(body,
      h('div', { class: 'note' }, `${DOC[doc]}${secTitle && art.sec ? ` · Section ${art.sec}. ${secTitle}` : ''}`),
      h('h1', { style: 'margin:6px 0 16px' }, artName(id)),
      h('div', { class: 'row' }, seg(Object.entries(LANGS).map(([v, l]) => [v, l, k95 && v === 'en' && !art.en.length]), lang, v => { S.lang = v; render(); }),
        lang === 'en' ? h('span', { class: 'note' }, 'Unofficial translation, from adilet') : null),
      k95 ? h('div', { class: 'row' }, h('div', { class: 'days', role: 'group', 'aria-label': 'Redaction day' }, B.days.map(d => h('button', {
        type: 'button', class: [d === day ? 'on' : '', changedDays.has(d) ? 'ch' : ''].join(' ').trim() || null, disabled: !avail(d) || null,
        title: `${fmt(d)}, ${redLabel(d)}${changedDays.has(d) ? '; this article changed' : ''}`, onclick: () => { S.day = d; render(); }
      }, tickLabel(d))))) : null,
      k95 ? h('p', { class: 'note', style: 'margin:10px 0 18px' }, `${fmt(day)}, ${redLabel(day)}. `, r.ins.length || r.dels.length ? 'Marked words changed in this redaction; struck words were removed.' : (day === B.days[0] ? 'The text as adopted.' : 'No change to this article in this redaction.')) : h('p', { class: 'note', style: 'margin:10px 0 18px' }, 'In force from 1 July 2026.'),
      textBox,
      h('div', { class: 'leanbox' },
        h('div', { class: 'row' }, h('div', null, h('span', { class: 'note' }, 'Lean name '), h('code', null, leanName(doc, id)))),
        r.text && lang !== 'en' ? [citePre, h('div', { class: 'row' }, h('span', { class: 'note' }, 'Select words in the text to cite them. The line compiles only if they stand there on that day.'), copyBtn(() => citePre.textContent, 'Copy cite'))]
          : h('div', { class: 'note' }, lang === 'en' ? 'Cites work on the Russian and Kazakh texts; the English translation is not in Lean.' : 'No text to cite on this day.')),
      edits.length ? h('div', null, h('h2', { style: 'margin:30px 0 12px' }, 'Changes to this article'), h('div', { class: 'edits' }, edits.map(e => h('div', { class: 'edit' },
        h('div', { class: 'meta' }, h('a', { href: `#history-${e.a}` }, LABEL[e.a]), h('button', { type: 'button', class: 'btn sm', onclick: () => { S.day = e.d; render(); scrollTo(0, 0); } }, fmt(e.d)), badge(e)),
        diffText(e.op === 'c' ? { op: 'c', n: e.n.length > 300 ? e.n.slice(0, 300) + ' …' : e.n } : e.op === 'x' ? { op: 'x', rem: 0 } : { o: e.o, n: e.n }))))) : null,
      h('div', { class: 'row', style: 'margin-top:28px' }, nav));
  }
  render();
  if (hl) requestAnimationFrame(() => requestAnimationFrame(() => body.querySelector('mark.hl')?.scrollIntoView({ block: 'center' })));
  return h('div', { class: 'reader' }, tocEl(doc, id), h('div', null, h('div', { style: 'margin-bottom:18px' }, nav.cloneNode(true)), body));
}

async function viewCompare() {
  const [C, D] = await Promise.all([load('compare'), load('k26')]);
  const lang = S.clang || 'ru', spans = C[lang] || {};
  const stat = D.arts.map(a => {
    const sp = spans[a.id] || [], t = a[lang] || '', ms = [...t.matchAll(WORD)];
    const n = C.n && C.n[lang] && C.n[lang][a.id];
    if (n) return { a, t, total: n[0], kept: n[1] };
    let kept = 0;
    for (const m of ms) if (sp.some(([s, e]) => m.index >= s && m.index < e)) kept++;
    return { a, t, total: ms.length, kept };
  });
  const tot = stat.reduce((x, s) => x + s.total, 0), kept = stat.reduce((x, s) => x + s.kept, 0);
  const secs = B.toc.k26.map(([sec, title, ids]) => {
    const ss = stat.filter(s => ids.includes(s.a.id));
    return { sec, title, total: ss.reduce((x, s) => x + s.total, 0), kept: ss.reduce((x, s) => x + s.kept, 0) };
  });
  if (S.csec === undefined || !secs.find(s => s.sec === S.csec)) S.csec = secs[1] ? secs[1].sec : secs[0].sec;
  const textBox = h('div');
  const showSec = () => {
    const ids = B.toc.k26.find(t => t[0] === S.csec)[2];
    textBox.replaceChildren(...ids.map(id => {
      const s = stat.find(x => x.a.id === id);
      return h('div', { style: 'margin-bottom:26px' }, h('div', { class: 'row', style: 'justify-content:space-between;margin-bottom:6px' },
        h('h3', null, h('a', { href: `#article-k26-${id}`, 'data-lang': lang }, artName(id))), h('span', { class: 'note' }, `${pct(s.kept, s.total)} of ${num(s.total)} words carried over`)),
        lawEl(s.t, { kept: spans[id] || [] }));
    }));
  };
  const secSel = h('select', { 'aria-label': 'Section', onchange: e => { S.csec = e.target.value || null; showSec(); } },
    secs.map(s => h('option', { value: s.sec || '', selected: s.sec === S.csec || null }, s.sec ? `Section ${s.sec}. ${s.title}` : s.title)));
  showSec();
  const span = sp => (sp || []).map(x => `${fmt(x.from)} to ${x.to ? fmt(x.to) : 'now'}`).join(', ');
  const docName = c => /26/.test(String(c)) ? '2026' : '1995';
  const extra = [];
  if (C.langs) extra.push(h('div', { class: 'gen' }, h('h3', null, 'Russian against Kazakh'), C.langs.summary ? h('p', { class: 'muted', style: 'margin:6px 0 0' }, C.langs.summary) : null,
    C.langs.items.length ? h('ul', null, C.langs.items.map(m => h('li', null, h('a', { href: `#article-${docName(m.constitution) === '2026' ? 'k26' : 'k95'}-${m.article}` }, `${docName(m.constitution)} art ${m.article}${m.paragraph ? `(${m.paragraph})` : ''}`),
      `: ${m.kind}, ${m.rus} in Russian and ${m.kaz} in Kazakh, ${span(m.spans)}.`, m.proof ? [' ', h('code', null, m.proof)] : null))) : null));
  if (C.refs) extra.push(h('div', { class: 'gen' }, h('h3', null, 'Cross-references'), C.refs.summary ? h('p', { class: 'muted', style: 'margin:6px 0 0' }, C.refs.summary) : null,
    C.refs.items.length ? h('ul', null, C.refs.items.map(r => h('li', null, h('a', { href: `#article-${docName(r.constitution) === '2026' ? 'k26' : 'k95'}-${r.article}`, 'data-hl': r.words, 'data-lang': 'ru', 'data-day': r.spans && r.spans[0] ? nearestDay(r.spans[0].from) : null }, `${docName(r.constitution)} art ${r.article}`),
      ` cites “${r.words}”`, r.after ? `; from ${fmt(r.after.day)} that point read “${r.after.text}”` : '', r.act ? ` after the ${LABEL[r.act]}` : '', r.spans ? ` (${span(r.spans)})` : '', '.'))) : null));
  return [h('section', null, h('h1', null, 'From 1995 to 2026'),
    h('p', { class: 'lede' }, 'The 2026 Constitution replaced the 1995 one on 1 July 2026. Marked words in the 2026 text stand in runs of at least five words found letter for letter in the 1995 text as it read on 30 June 2026.'),
    h('div', { class: 'row', style: 'margin-top:18px' }, seg([['ru', 'Russian'], ['kk', 'Kazakh']], lang, v => { S.clang = v; route(); })),
    h('div', { class: 'stats' }, h('div', { class: 'stat' }, h('div', { class: 'l' }, 'Words of 2026 carried over from 1995'), h('div', { class: 'v' }, pct(kept, tot)), h('div', { class: 'n' }, `${num(kept)} of ${num(tot)} ${LANGNAME[lang]} words`)),
      h('div', { class: 'stat' }, h('div', { class: 'l' }, 'Articles in 2026'), h('div', { class: 'v' }, B.stats.arts26), h('div', { class: 'n' }, `against ${B.stats.arts95} in the 1995 text`)),
      h('div', { class: 'stat' }, h('div', { class: 'l' }, 'Articles with no run from 1995'), h('div', { class: 'v' }, stat.filter(s => s.total && !s.kept).length), h('div', { class: 'n' }, 'no five words in a row from 1995'))),
    C.summary ? h('p', { class: 'muted', style: 'max-width:46em' }, C.summary) : null,
    C.method === 'shingles' ? h('p', { class: 'note' }, 'Computed in the site build; shares are approximate.') : null),
  h('section', null, h('h2', { style: 'margin-bottom:14px' }, 'Share carried over, by section'),
    h('div', { class: 'bars' }, secs.map(s => h('div', { class: 'b', title: `${num(s.kept)} of ${num(s.total)} words` }, h('span', { class: 'nm' }, s.sec ? `${s.sec}. ${s.title}` : s.title),
      h('span', { class: 'track' }, h('span', { class: 'fill', style: `width:${s.total ? 100 * s.kept / s.total : 0}%` })), h('span', { class: 'v' }, pct(s.kept, s.total)))))),
  extra.length ? h('section', null, h('h2', { style: 'margin-bottom:14px' }, 'Other checks across the texts'), extra) : null,
  h('section', null, h('div', { class: 'head' }, h('h2', null, `The 2026 text in ${LANGNAME[lang]}`), secSel), textBox)];
}

async function viewPowers() {
  const P = await load('powers');
  const kinds = P.kinds;
  if (!S.kind || !(S.kind === 'all' || kinds.includes(S.kind))) S.kind = kinds.includes('power') ? 'power' : 'all';
  const holders = P.holders, pres = holders.find(x => isPresident(x.h));
  if (S.holder === null && pres) S.holder = pres.h;
  const val = (H, i) => S.kind === 'all' ? Object.values(H.c).reduce((s, v) => s + (v[i] || 0), 0) : (H.c[S.kind] || [])[i] || 0;
  const chartBox = h('div', { class: 'chart' });
  const yearOf = yr;
  const lineColor = ho => ho === pres ? cssv('--k6') : ho.h === S.holder ? cssv('--ink') : cssv('--k7');
  function drawChart() {
    const W = Math.max(280, chartBox.clientWidth), H = W < 560 ? 260 : 340, m = { l: 36, r: 30, t: 22, b: 26 };
    const x0 = 1995, x1 = 2027, x = y => m.l + (y - x0) / (x1 - x0) * (W - m.l - m.r);
    let max = 1;
    for (const ho of holders) P.days.forEach((d, i) => { max = Math.max(max, val(ho, i)); });
    const step = max > 100 ? 50 : max > 40 ? 20 : max > 16 ? 10 : max > 8 ? 4 : 2, top = Math.ceil(max / step) * step;
    const y = v => m.t + (1 - v / top) * (H - m.t - m.b);
    const s = svg('svg', { viewBox: `0 0 ${W} ${H}`, width: W, height: H, role: 'img', 'aria-label': 'Rules per holder on each redaction day, 1995 to 2026' });
    for (let v = 0; v <= top; v += step) { s.append(svg('line', { x1: m.l, x2: W - m.r, y1: y(v), y2: y(v), stroke: cssv('--hair'), 'stroke-width': 1 })); const t = svg('text', { x: m.l - 6, y: y(v) + 4, 'text-anchor': 'end' }); t.textContent = v; s.append(t); }
    for (const yr of W < 560 ? [1995, 2005, 2015, 2026] : [1995, 2000, 2005, 2010, 2015, 2020, 2026]) { const t = svg('text', { x: x(yr), y: H - 6, 'text-anchor': 'middle' }); t.textContent = yr; s.append(t); }
    const ch = x(yearOf(20260701));
    s.append(svg('line', { x1: ch, x2: ch, y1: m.t - 10, y2: H - m.b, stroke: cssv('--faint'), 'stroke-width': 1.5, 'stroke-dasharray': '6 4' }));
    const lab = svg('text', { x: ch - 6, y: m.t - 12, 'text-anchor': 'end' }); lab.textContent = '2026 Constitution'; s.append(lab);
    const end = yearOf(20261210);
    const path = ho => P.days.map((d, i) => `${i ? 'H' : 'M'}${x(yearOf(d)).toFixed(1)}${i ? 'V' : ','}${y(val(ho, i)).toFixed(1)}`).join('') + `H${x(end).toFixed(1)}`;
    const order = [...holders].sort((a, b) => (a === pres) - (b === pres) || (a.h === S.holder) - (b.h === S.holder));
    for (const ho of order) s.append(svg('path', { d: path(ho), fill: 'none', stroke: lineColor(ho), 'stroke-width': ho === pres || ho.h === S.holder ? 2.5 : 1.5, 'stroke-linejoin': 'round', 'stroke-linecap': 'round' }));
    const li = P.days.length - 1;
    for (const ho of [pres, holders.find(x2 => x2.h === S.holder && x2 !== pres)].filter(Boolean)) {
      const t = svg('text', { x: x(yearOf(P.days[li - 1])) - 6, y: y(val(ho, li - 1)) - 7, 'text-anchor': 'end', style: `fill:${cssv('--ink')};font-weight:600` });
      t.textContent = `${ho.h} ${val(ho, li - 1)}`; s.append(t);
      const e = svg('text', { x: x(end) + 4, y: y(val(ho, li)) + 4, style: `fill:${cssv('--ink')};font-weight:600` });
      e.textContent = val(ho, li); s.append(e);
    }
    const cross = svg('line', { y1: m.t, y2: H - m.b, stroke: cssv('--faint'), 'stroke-width': 1, visibility: 'hidden' });
    s.append(cross);
    s.addEventListener('pointermove', ev => {
      const r = s.getBoundingClientRect(), px = (ev.clientX - r.left) * W / r.width;
      let bi = 0;
      P.days.forEach((d, i) => { if (Math.abs(x(yearOf(d)) - px) < Math.abs(x(yearOf(P.days[bi])) - px)) bi = i; });
      const cx = x(yearOf(P.days[bi]));
      cross.setAttribute('x1', cx); cross.setAttribute('x2', cx); cross.setAttribute('visibility', 'visible');
      const rows = holders.map(ho => [ho, val(ho, bi)]).filter(r2 => r2[1]).sort((a, b) => b[1] - a[1]).slice(0, 10);
      showTip(ev.clientX, ev.clientY, h('div', null, h('b', null, fmt(P.days[bi])), ` · ${P.days[bi] >= 20260701 ? '2026 Constitution' : redLabel(P.days[bi])}`),
        rows.map(([ho, v]) => h('div', { class: 'r' }, h('span', null, h('i', { style: `background:${lineColor(ho)}` }), ho.h), h('b', null, v))));
    });
    s.addEventListener('pointerleave', () => { cross.setAttribute('visibility', 'hidden'); hideTip(); });
    chartBox.replaceChildren(s);
  }
  let lastW = 0, raf = 0;
  const ro = new ResizeObserver(es => { const w = Math.round(es[0].contentRect.width); if (w === lastW) return; lastW = w; cancelAnimationFrame(raf); raf = requestAnimationFrame(drawChart); });
  ro.observe(chartBox);
  route.cleanup = () => ro.disconnect();
  const li = P.days.length - 1;
  const total = ho => P.days.reduce((s2, d, i) => Math.max(s2, val(ho, i)), 0);
  const holderSel = h('select', { 'aria-label': 'Holder', onchange: e => { S.holder = e.target.value; route(); } }, h('option', { value: '' }, 'All holders'),
    holders.filter(ho => total(ho)).map(ho => h('option', { value: ho.h, selected: ho.h === S.holder || null }, `${ho.h} (${val(ho, li - 1)} in 2023, ${val(ho, li)} in 2026)`)));
  const rules = (P.rules || []).filter(r => (!S.holder || r.h === S.holder) && (S.kind === 'all' || r.k === S.kind));
  const dayBefore = d => { const s = String(d), t = new Date(Date.UTC(+s.slice(0, 4), +s.slice(4, 6) - 1, +s.slice(6) - 1)); return t.getUTCFullYear() * 10000 + (t.getUTCMonth() + 1) * 100 + t.getUTCDate(); };
  const dayRange = r => {
    const out = [];
    P.days.forEach((d, i) => {
      if (!(r.d & (1 << i)) || (i && r.d & (1 << (i - 1)))) return;
      let j = i;
      while (j + 1 < P.days.length && r.d & (1 << (j + 1))) j++;
      out.push(j + 1 < P.days.length ? `${fmt(d)} to ${fmt(dayBefore(P.days[j + 1]))}` : d >= 20260701 ? `from ${fmt(d)}` : `${fmt(d)} to 30 Jun 2026`);
    });
    return out.join('; ');
  };
  const word = { power: 'powers', duty: 'duties', right: 'rights', limit: 'limits', all: 'rules' }[S.kind] || 'rules';
  return [h('section', null, h('h1', null, 'Who holds which powers'),
    h('p', { class: 'lede' }, `Each rule of both constitutions was read and filed under the office it binds or empowers, as a power, a duty, a right or a limit. The chart counts ${word} on each redaction day; the President is the blue line. The dashed line is the 2026 Constitution.`),
    P.summary ? h('p', { class: 'muted' }, String(P.summary)) : null,
    h('div', { class: 'row', style: 'margin:18px 0 6px' }, seg([['all', 'All'], ...kinds.map(k => [k, ({ power: 'Powers', duty: 'Duties', right: 'Rights', limit: 'Limits' })[k] || k])], S.kind, v => { S.kind = v; route(); }), holderSel),
    chartBox,
    h('p', { class: 'note' }, 'Which office a rule belongs to, and its kind, is a reading of the text, not a proof. Lean checks that the quoted words of each rule stand in its article on every day the rule is counted. The 1995 and 2026 texts were split into rules in separate passes, so compare counts within one constitution: part of the drop at 1 July 2026 is a difference in how finely rules were split.')),
  h('section', null, h('div', { class: 'head' }, h('div', null, h('h2', null, `The ${word}`), h('p', null, `${num(rules.length)} ${word}${S.holder ? ` of the ${S.holder}` : ''} across both constitutions.`))),
    h('div', { class: 'tbl' }, h('table', null, h('thead', null, h('tr', null, h('th', null, 'Holder'), h('th', null, 'Kind'), h('th', null, 'Article'), h('th', null, 'Rule'), h('th', null, 'In force'))),
      h('tbody', null, rules.map(r => h('tr', null, h('td', null, r.h), h('td', null, r.k, r.m ? h('div', { class: 'small muted' }, r.m) : null),
        h('td', { class: 'num' }, h('a', { href: `#article-${r.doc}-${r.a}`, 'data-hl': r.q, 'data-lang': 'ru', 'data-day': r.doc === 'k95' ? P.days.filter((d, i) => r.d & (1 << i)).pop() : null }, `${r.doc === 'k95' ? '1995' : '2026'} art ${r.a}`)),
        h('td', { style: 'min-width:260px' }, r.t, r.q ? h('div', { class: 'small muted' }, `“${r.q}”`) : null), h('td', { class: 'small', style: 'white-space:nowrap' }, dayRange(r))))))))];
}

function evalTest(t, text) {
  const q = t.quote || '';
  const between = (s, a, b) => { const i = s.indexOf(a); if (i < 0) return ''; const r = s.slice(i + a.length), j = r.indexOf(b); return j < 0 ? r : r.slice(0, j); };
  switch (t.kind) {
    case 'says': return text.includes(q);
    case 'not_says': return !text.includes(q);
    case 'between_says': return text.includes(t.from || '') && between(text, t.from || '', t.to || '').includes(q);
    case 'between_not_says': return text.includes(t.from || '') && !between(text, t.from || '', t.to || '').includes(q);
  }
  return null;
}
const testDoc = t => /95/.test(String(t.constitution || '')) ? 'k95' : 'k26';
const testArt = t => String(t.article ?? '').replace(/^a/, '').replace(/_/g, '-');
const testLang = t => /^k/i.test(String(t.lang || 'ru')) ? 'kk' : 'ru';

function billFor(id, orig, edited, title) {
  const a = orig.match(TOK) || [], b = edited.match(TOK) || [];
  const count = (s, q) => { let c = 0, i = s.indexOf(q); while (i >= 0) { c++; i = s.indexOf(q, i + 1); } return c; };
  const ws = t => /^\s+$/.test(t);
  const hunks = tokDiff(a, b).map(([a1, a2, b1, b2]) => ({ L: a1, R: a2, Lb: b1, Rb: b2 }));
  const merged = [];
  for (const c of hunks) {
    const p = merged[merged.length - 1];
    if (p && c.L <= p.R + 1) { p.R = c.R; p.Rb = c.Rb; } else merged.push(c);
  }
  const lines = [];
  let cur = orig, prevR = 0;
  for (let k = 0; k < merged.length; k++) {
    const c = merged[k], next = merged[k + 1];
    const old = () => a.slice(c.L, c.R).join('');
    let side = 0;
    while ((!old().trim() || count(cur, old()) !== 1) && (c.L > prevR || c.R < (next ? next.L : a.length))) {
      const canL = c.L > prevR, canR = c.R < (next ? next.L : a.length);
      if ((side++ % 2 === 0 && canL) || !canR) { c.L--; c.Lb--; } else { c.R++; c.Rb++; }
    }
    while (c.L > prevR && ws(a[c.L])) { c.L--; c.Lb--; }
    while (c.R < (next ? next.L : a.length) && ws(a[c.R - 1])) { c.R++; c.Rb++; }
    if (count(cur, old()) !== 1 && next) { next.L = c.L; next.Lb = c.Lb; continue; }
    const o = old(), n = b.slice(c.Lb, c.Rb).join('');
    cur = cur.replace(o, () => n);
    prevR = c.R;
    lines.push(`  in ${leanId(id)} replace ${leanStr(o)} with ${leanStr(n)}`);
  }
  return lines.length ? `bill MyBill ${leanStr(title)} where\n${lines.join('\n')}` : '';
}

async function viewWrite() {
  const [D, T] = await Promise.all([load('k26'), B.has.charter ? load('charter') : Promise.resolve([])]);
  const tests = T.filter(t => testDoc(t) === 'k26');
  const per = {};
  for (const t of tests) per[testArt(t)] = (per[testArt(t)] || 0) + 1;
  if (!S.warticle) S.warticle = Object.keys(per).sort((x, y) => per[y] - per[x])[0] || '43';
  const art = D.arts.find(a => a.id === S.warticle) || D.arts[1];
  const id = art.id, orig = art.ru;
  const mine = tests.filter(t => testArt(t) === id);
  const others = tests.length - mine.length;
  const ta = h('textarea', { spellcheck: 'false', 'aria-label': `Russian text of ${artName(id).toLowerCase()}` });
  ta.value = S.wtext && S.wtext[0] === id ? S.wtext[1] : orig;
  const title = h('input', { type: 'text', value: `Amend ${artName(id).toLowerCase()}`, 'aria-label': 'Bill title', style: 'flex:1' });
  const results = h('div'), billPre = h('pre', { class: 'code' }), billNote = h('p', { class: 'note' });
  function update() {
    const text = ta.value;
    S.wtext = [id, text];
    const res = mine.map(t => [t, testLang(t) === 'ru' ? evalTest(t, text) : evalTest(t, art.kk || '')]).sort((a, b) => a[1] - b[1]);
    const bad = res.filter(r => r[1] === false).length;
    put(results,
      tests.length ? h('p', { class: 'summary' }, mine.length ? [h('b', null, `${mine.length - bad} of ${mine.length}`), ` tests on ${artName(id).toLowerCase()} still hold.`] : `No charter tests look at ${artName(id).toLowerCase()}.`,
        others ? ` The other ${others} tests look at other articles and do not change.` : '') : h('p', { class: 'note' }, 'The charter tests are not in this build yet.'),
      res.length ? h('div', { class: 'tests' }, res.map(([t, ok]) => h('div', { class: 'test' },
        h('span', { class: `mk ${ok ? 'ok' : 'bad'}`, title: ok ? 'Holds' : 'Fails' }, ok ? '✓' : '×'),
        h('div', null, t.doc ? h('div', null, t.doc) : null, h('div', { class: 'nm' }, t.name),
          h('div', { class: 'q' }, `${{ says: 'Says', not_says: 'Does not say', between_says: 'Says between two phrases', between_not_says: 'Does not say between two phrases' }[t.kind] || t.kind}${testLang(t) === 'kk' ? ' (Kazakh text, not edited here)' : ''}: “${t.quote}”`,
            t.from != null ? ` between “${t.from}” and “${t.to}”` : ''))))) : null);
    const bill = billFor(id, orig, text, title.value);
    billPre.textContent = bill || '-- Edit the text to see the bill.';
    billNote.textContent = bill ? `${bill.split('\n').length - 1} clause${bill.split('\n').length > 2 ? 's' : ''}. Each quoted old text appears exactly once in the article.` : '';
  }
  ta.addEventListener('input', update);
  title.addEventListener('input', update);
  update();
  const pick = h('select', { 'aria-label': 'Article', onchange: e => { S.warticle = e.target.value; S.wtext = null; route(); } },
    D.arts.map(a => h('option', { value: a.id, selected: a.id === id || null }, `${artName(a.id)}${per[a.id] ? ` (${per[a.id]} tests)` : ''}`)));
  return h('section', null, h('h1', null, 'Write an amendment'),
    h('p', { class: 'lede' }, 'Pick an article of the 2026 Constitution and edit its Russian text. The charter tests run as you type, and the change is written out as a Lean bill you can copy.'),
    h('div', { class: 'row', style: 'margin:18px 0 22px' }, pick, h('button', { type: 'button', class: 'btn', onclick: () => { ta.value = orig; update(); } }, 'Reset'),
      h('a', { class: 'btn', href: `#article-k26-${id}` }, 'Read the article')),
    h('div', { class: 'split' }, h('div', null, ta, h('p', { class: 'note', style: 'margin-top:8px' }, 'Article 92 says amendments are made only by referendum. This is a drafting tool, not a proposal.'),
      h('h2', { style: 'font-size:18px;margin:22px 0 10px' }, 'The bill'), h('div', { class: 'row', style: 'margin-bottom:10px' }, title, copyBtn(() => billPre.textContent)), billPre, billNote),
      h('div', null, h('h2', { style: 'font-size:18px;margin-bottom:12px' }, 'Charter tests'), results)));
}

function viewMethod() {
  const s = B.stats, A = B.acts;
  const P = (...k) => h('p', null, ...k);
  return h('div', { class: 'prose' }, h('h1', { style: 'margin-bottom:18px' }, 'Method and limits'),
    h('h2', null, 'How it works'),
    P(h('b', null, 'Text as a number. '), 'Each text is stored as its UTF-8 bytes, read as one large whole number. Cutting, joining and searching text become arithmetic, which Lean’s kernel can evaluate and check without trusting any outside program.'),
    P(h('b', null, 'Replay. '), `For the 1995 Constitution we took its ${s.redactions} redactions on adilet and computed the word-level edits that turn each redaction into the next: ${num(s.edits)} in Russian and ${num(s.editsKk)} in Kazakh. Each article’s Lean file holds its first text, its dated edits and its text on 30 June 2026. A check runs the edits in order; each edit must find the exact words it removes at the exact byte it names, and the run must end on the last text.`),
    P(h('b', null, 'Looking up each edit. '), `Every edit was searched for in the texts of the seven amending acts. ${pct(s.own, s.edits)} of the Russian edits (${s.own} of ${s.edits}) stand word for word in the act of their own redaction. Some are found in another act, some are deletions the act orders by number (“пункт 4 исключить”), and a few are in no act at all. The History page lists them.`),
    s.passages ? P(h('b', null, 'Passages. '), `${num(s.passages)} checks show that inserted words stand both in the article on the day of the redaction and, letter for letter, in the act that put them there.`) : null,
    P(h('b', null, 'Cites. '), 'A line such as ', h('code', null, 'cite c : AtaZan.K95.a91 at 20180101 says "…"'), ' is a theorem that those words stood in the Russian text of that article on that day. If they did not, the file does not compile. ', h('code', null, 'citeKk'), ' does the same for Kazakh. The article reader writes these lines for you.'),
    s.rules ? P(h('b', null, 'Rules. '), `${num(s.rules)} rules say who may, must or must not do what, each with the Russian words it rests on. Lean checks that those words stand in the article on every day the rule is counted. Which office a rule belongs to, and whether it is a power, a duty, a right or a limit, is a reading, not a proof.`) : null,
    s.tests ? P(h('b', null, 'Charter tests. '), `${num(s.tests)} tests say what the 2026 text says or does not say, sometimes between two phrases. The Write page runs them in your browser on your edited text, the same way Lean runs them on the real one.`) : null,
    h('h2', null, 'What is proved and what is not'),
    h('ul', null,
      h('li', null, 'Proved by Lean: that the edits replay from the first text to the last; that each passage, cited quotation and rule quotation stands where it is said to stand; that the charter tests hold of the 2026 text; the theorems named under each finding.'),
      h('li', null, 'Not proved: what the words mean, or whether a reading of them is right. A cite shows that words are there, not how a court would read them.'),
      h('li', null, 'Not proved: that adilet’s redactions are the law as it was. We compare them with the acts, and the History page shows where the two disagree.'),
      h('li', null, 'The English text is shown for reading only. It is adilet’s unofficial translation and is not in Lean.')),
    h('h2', null, 'The text'),
    h('ul', null,
      h('li', null, 'Footnotes and adilet’s editorial notes are removed. Each paragraph is one line, runs of spaces are one space, and every text ends with a newline.'),
      h('li', null, 'Some Kazakh words on adilet mix in Latin letters that look like Kazakh ones, such as “i” and “ə”. These are mapped to the Cyrillic “і” and “ә”, so a search finds the word either way.'),
      h('li', null, 'Adilet holds the Kazakh text of the 1995 Constitution only from the 1998 redaction, so the Kazakh history starts on 7 October 1998.'),
      h('li', null, 'Dates are redaction dates: the day a redaction took effect on adilet. They can differ from the day an act was signed, adopted or published. The June 2022 referendum changed the text twice, on 8 June 2022 and, for its deferred parts, on 1 January 2023.')),
    h('h2', null, 'Sources'),
    h('ul', null,
      h('li', null, h('a', { href: adilet('K950001000_') }, 'Constitution of 30 August 1995'), ' (', h('a', { href: 'https://adilet.zan.kz/kaz/docs/K950001000_' }, 'Kazakh'), ', ', h('a', { href: 'https://adilet.zan.kz/eng/docs/K950001000_' }, 'English'), ')'),
      h('li', null, h('a', { href: adilet('K2600000000') }, 'Constitution of 2026'), ' (', h('a', { href: 'https://adilet.zan.kz/kaz/docs/K2600000000' }, 'Kazakh'), ', ', h('a', { href: 'https://adilet.zan.kz/eng/docs/K2600000000' }, 'English'), ')'),
      A.map(a => h('li', null, h('a', { href: adilet(a.ngr) }, a.name))),
      h('li', null, h('a', { href: adilet('S2600000089') }, 'Constitutional Court, normative resolution of 6 July 2026'), ' on articles 43, 72, 83 and 84 of the 2026 Constitution')),
    h('h2', null, 'Limits'),
    P('This is not an official text and not legal advice. The official texts are the Russian and Kazakh texts published by the state. The site states what the texts say and what the checks show; it takes no side on the questions they raise.'));
}

const VIEWS = { home: viewHome, history: viewHistory, articles: viewArticles, article: viewArticle, compare: viewCompare, powers: viewPowers, write: viewWrite, method: viewMethod };
try { history.scrollRestoration = 'manual'; } catch (e) { }

if (!B.has.powers) document.querySelector('#nav a[data-v=powers]').remove();
if (!B.findings.length) document.querySelector('#nav a[data-v=home]').textContent = 'Overview';
document.getElementById('theme').addEventListener('click', () => {
  const next = document.documentElement.dataset.theme === 'dark' ? 'light' : 'dark';
  document.documentElement.dataset.theme = next;
  try { localStorage.setItem('theme', next); } catch (e) { }
});
(async () => {
  const el = document.getElementById('stars');
  try {
    let n = sessionStorage.getItem('stars');
    if (n == null) {
      const r = await fetch('https://api.github.com/repos/aidxhxr/atazanlean');
      if (!r.ok) return;
      n = (await r.json()).stargazers_count;
      sessionStorage.setItem('stars', n);
    }
    if (Number.isFinite(+n)) { el.textContent = num(n); el.hidden = false; }
  } catch (e) { }
})();
addEventListener('hashchange', route);
route();
