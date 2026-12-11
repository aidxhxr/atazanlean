(() => {
"use strict";
const D = JSON.parse(document.getElementById("data").textContent);
const Q = new URLSearchParams(location.search);
const CARD = document.documentElement.classList.contains("card");
const $ = (s, r = document) => r.querySelector(s);
const SVGNS = "http://www.w3.org/2000/svg";

function h(tag, attrs, ...kids) {
  const e = document.createElement(tag);
  setAttrs(e, attrs);
  for (const k of kids.flat(9)) if (k != null && k !== false) e.append(k.nodeType ? k : String(k));
  return e;
}
function sv(tag, attrs, ...kids) {
  const e = document.createElementNS(SVGNS, tag);
  setAttrs(e, attrs);
  for (const k of kids.flat(9)) if (k != null && k !== false) e.append(k.nodeType ? k : String(k));
  return e;
}
function setAttrs(e, attrs) {
  for (const [k, v] of Object.entries(attrs || {})) {
    if (v == null || v === false) continue;
    if (k.startsWith("on")) e.addEventListener(k.slice(2), v);
    else if (k === "html") e.innerHTML = v;
    else e.setAttribute(k, v === true ? "" : v);
  }
}
const esc = t => String(t).replace(/[&<>"]/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;" })[c]);
const fmt = n => Math.round(n).toLocaleString("en-US");
const pct = (a, b) => !b ? "0%" : a && 100 * a / b < 0.1 ? "<0.1%" : (100 * a / b).toFixed(1) + "%";
const MONTHS = ["January", "February", "March", "April", "May", "June", "July", "August", "September", "October", "November", "December"];
const ymd = d => [Math.floor(d / 10000), Math.floor(d / 100) % 100, d % 100];
const fmtDay = d => { const [y, m, dd] = ymd(d); return `${dd} ${MONTHS[m - 1]} ${y}`; };
const shortDay = d => { const [y, m, dd] = ymd(d); return `${dd} ${MONTHS[m - 1].slice(0, 3)} ${y}`; };
const utc = d => { const [y, m, dd] = ymd(d); return Date.UTC(y, m - 1, dd); };
const START = D.days[0], K26 = 20260701, KK0 = D.days[1];
const toIdx = d => Math.round((utc(d) - utc(START)) / 864e5);
const fromIdx = i => { const t = new Date(utc(START) + i * 864e5); return t.getUTCFullYear() * 10000 + (t.getUTCMonth() + 1) * 100 + t.getUTCDate(); };
const dayBefore = d => fromIdx(toIdx(d) - 1);
const nowDay = (() => { const t = new Date(); return t.getFullYear() * 10000 + (t.getMonth() + 1) * 100 + t.getDate(); })();
const TODAY = Math.max(nowDay, D.built || 0, K26);
const MAXI = toIdx(TODAY);
const DAYS = [...D.days, K26];
const debounce = (f, ms) => { let t; return (...a) => { clearTimeout(t); t = setTimeout(() => f(...a), ms); }; };
const norm = s => s.toLowerCase().replace(/ё/g, "е");
const plural = (n, w) => `${fmt(n)} ${w}${n === 1 ? "" : "s"}`;

const css = n => getComputedStyle(document.documentElement).getPropertyValue(n).trim();
const INK = "var(--ink)", INK2 = "var(--ink2)", MUTED = "var(--muted)", FAINT = "var(--faint)", LINE = "var(--line)", LINE2 = "var(--line2)", PRESS = "var(--press)", BG = "var(--bg)", RED = "var(--c6)";
const ORDER = ["1995", "1998", "2007", "2011", "2017", "2019", "2022a", "2022b", "2026"];
const VARS = ["--c95", "--c1", "--c2", "--cg", "--c3", "--cg", "--c4", "--c5", "--c6"];
const LABEL = ["text of 1995", "1998 law", "2007 law", "2011 law", "2017 law", "2019 law", "2022 referendum law", "September 2022 law", "2026 Constitution"];
const GROUPS = [[[0], "Text of 1995"], [[1], "1998 law"], [[2], "2007 law"], [[4], "2017 law"], [[6], "2022 referendum"], [[7], "September 2022 law"], [[8], "New in 2026"], [[3, 5], "2011 and 2019 laws"]];
const WHAT = {
  1998: "The President’s term goes from five years to seven, and the upper age limit of 65 is dropped.",
  2007: "The term returns to five years. The two-term limit stops applying to the First President, and the text names Astana as the capital.",
  2011: "Lets the President call an early presidential election.",
  2017: "Adds the First President’s status to the things that may never change.",
  2019: "The capital is renamed. “Астана” becomes “Нур-Султан”.",
  "2022a": "Adopted at the referendum of 5 June 2022. The First President leaves the text, the death penalty is forbidden, and land belongs to the people.",
  "2022b": "One seven-year term with no re-election, and the capital is “Астана” again.",
};
const ACT = Object.fromEntries(D.acts.map(a => [a.id, a]));
const col = r => `var(${VARS[r]})`;
const rankOf = a => ORDER.indexOf(String(a));
const WROTE = ORDER.map((a, r) => r === 0 ? "Text of 1995, unchanged since" : r === 8 ? "New in 2026"
  : a === "2022a" ? "Written by the law adopted at the referendum of 5 June 2022" : `Written by the ${LABEL[r]}, in force ${fmtDay(ACT[a].days[0])}`);
let PAL = VARS.map(css);

const DOC = { k95: "1995 Constitution", k26: "2026 Constitution" };
const LANGS = { ru: "Русский", kk: "Қазақша", en: "English" };
const LANGNAME = { ru: "Russian", kk: "Kazakh", en: "English" };
const unitTitle = id => id === "preamble" ? "Preamble" : "Article " + id;
const secOf = {};
for (const doc of ["k95", "k26"]) { secOf[doc] = {}; for (const [sec, ids] of D.toc[doc]) for (const id of ids) secOf[doc][id] = sec; }
const secName = sec => sec ? "Section " + sec : "Preamble";
const secShort = sec => sec ? "Sec. " + sec : "Preamble";
const secTitle = (doc, sec, lang = "en") => sec ? (D.secs[doc][lang] || {})[sec] || D.secs[doc].ru[sec] || "" : "";
const leanId = id => id === "preamble" ? "preamble" : "a" + id.replace(/-/g, "_");
const leanName = (doc, id) => (doc === "k95" ? "AtaZan.K95." : "AtaZan.") + leanId(id);
const lstr = s => '"' + s.replace(/\\/g, "\\\\").replace(/"/g, '\\"').replace(/\n/g, "\\n").replace(/\t/g, "\\t") + '"';
const adilet = ngr => `https://adilet.zan.kz/rus/docs/${ngr}`;

const WORD = /[\p{L}\p{N}_]+/gu;
const TOK = /[\p{L}\p{N}_]+|[^\p{L}\p{N}_\s]|\s+/gu;
function fnv(s) { let x = 0x811c9dc5; for (let i = 0; i < s.length; i++) x = Math.imul(x ^ s.charCodeAt(i), 0x01000193) >>> 0; return x; }
function expand(rle) { const o = []; for (let i = 0; i < rle.length; i += 2) for (let k = 0; k < rle[i + 1]; k++) o.push(rle[i]); return o; }

/* the texts */
const T = {}, problems = [];
let replayMs = 0, matched = 0;
function prep(lang, raw) {
  const t0 = performance.now();
  const k95 = raw.k95.map(a => {
    const u = { doc: "k95", id: a.id, sec: a.sec, hash: a.h, edits: [], v: [{ day: lang === "kk" ? KK0 : START, text: a.f, who: a.f == null ? null : new Uint8Array(a.f.length) }] };
    for (const e of a.e) {
      const prev = u.v[u.v.length - 1], r = rankOf(e.a);
      let next;
      if (e.op === "c") next = { text: e.n, who: new Uint8Array(e.n.length).fill(r) };
      else if (e.op === "x") next = { text: null, who: null };
      else {
        const t = prev.text || "";
        if (t.substr(e.p, e.o.length) !== e.o) problems.push(`${lang} ${a.id}: an edit of ${e.d} did not find its words`);
        const who = new Uint8Array(t.length - e.o.length + e.n.length);
        who.set(prev.who.subarray(0, e.p));
        who.fill(r, e.p, e.p + e.n.length);
        who.set(prev.who.subarray(e.p + e.o.length), e.p + e.n.length);
        next = { text: t.slice(0, e.p) + e.n + t.slice(e.p + e.o.length), who };
      }
      next.day = e.d; next.e = e;
      e.before = prev; e.id = a.id;
      u.v.push(next); u.edits.push(e);
    }
    return u;
  });
  const k26 = D.toc.k26.flatMap(([sec, ids]) => ids.map(id => {
    const text = raw.k26[id] || "", w = wordsOf(text), [rle, src] = raw.k26w[id] || [[], []];
    w.r = expand(rle); w.src = expand(src);
    if (w.r.length !== w.n) problems.push(`${lang} 2026 ${id}: word counts differ`);
    const who = new Uint8Array(text.length);
    for (let i = 0; i < w.n; i++) {
      who.fill(w.r[i], w.s[i], w.e[i]);
      if (i + 1 < w.n && w.r[i + 1] === w.r[i] && w.src[i + 1] === w.src[i] && !text.slice(w.e[i], w.s[i + 1]).includes("\n")) who.fill(w.r[i], w.e[i], w.s[i + 1]);
    }
    return { doc: "k26", id, sec, text, who, w, edits: [] };
  }));
  const by = { k95: Object.fromEntries(k95.map(u => [u.id, u])), k26: Object.fromEntries(k26.map(u => [u.id, u])) };
  if (lang === "ru") {
    for (const u of k95) { const fin = u.v[u.v.length - 1].text; if (fin == null ? u.hash == null : fnv(fin) === u.hash) matched++; }
    replayMs = performance.now() - t0;
  }
  return { k95, k26, by };
}
function wordsOf(text) {
  const s = [], e = [];
  for (const m of text.matchAll(WORD)) { s.push(m.index); e.push(m.index + m[0].length); }
  return { s, e, n: s.length };
}
function versionAt(u, d) {
  if (u.doc === "k26") return u;
  if (d < u.v[0].day) return { text: null, who: null, day: 0 };
  let k = 0;
  for (let i = 1; i < u.v.length; i++) if (u.v[i].day <= d) k = i;
  return u.v[k];
}
function words(v) {
  if (v.w) return v.w;
  const w = wordsOf(v.text || "");
  w.r = w.s.map((a, i) => { let m = 0; for (let k = a; k < w.e[i]; k++) if (v.who[k] > m) m = v.who[k]; return m; });
  return (v.w = w);
}
const cache = {};
const load = n => cache[n] || (cache[n] = fetch(`d/${n}.json`).then(r => { if (!r.ok) throw new Error(`d/${n}.json ${r.status}`); return r.json(); }));
const lang = l => T[l] ? Promise.resolve(T[l]) : load(l).then(raw => (T[l] = l === "en" ? raw : prep(l, raw)));

function partOf(text, at) {
  const lines = text.slice(0, at).split("\n");
  const cur = lines[lines.length - 1] + text.slice(at).split("\n")[0];
  let para = null;
  const sub = (cur.match(/^(\d+(?:-\d+)?)\) /) || [])[1];
  for (let i = lines.length - 1; i >= 0; i--) {
    const m = (i === lines.length - 1 ? cur : lines[i]).match(/^(\d+(?:-\d+)?)\. /);
    if (m) { para = m[1]; break; }
  }
  return [para ? "paragraph " + para : "", sub ? "sub-paragraph " + sub : ""].filter(Boolean).join(", ");
}

/* tooltip */
const tipEl = $("#tip");
let tipHtml = "";
function tipShow(html, x, y) {
  if (html !== tipHtml) { tipEl.innerHTML = html; tipHtml = html; }
  tipEl.hidden = false;
  const w = tipEl.offsetWidth, th = tipEl.offsetHeight, vw = document.documentElement.clientWidth, vh = window.innerHeight;
  let left = x + 16, top = y + 20;
  if (left + w > vw - 8) left = Math.max(8, x - w - 16);
  if (top + th > vh - 8) top = Math.max(8, y - th - 14);
  tipEl.style.transform = `translate(${Math.round(left)}px,${Math.round(top)}px)`;
}
const tipHide = () => { tipEl.hidden = true; };
const tipFrom = ev => {
  const el = ev.target.closest ? ev.target.closest("[data-tip]") : null;
  if (el) tipShow(el.dataset.tip, ev.clientX, ev.clientY);
  else if (ev.target.id !== "hero-canvas") tipHide();
};
document.addEventListener("pointermove", tipFrom);
document.addEventListener("pointerdown", tipFrom);
document.addEventListener("pointerleave", tipHide);
window.addEventListener("scroll", tipHide, { passive: true });
const actTip = (a, extra) => `<b>${esc(a.name)}</b><div class="more">${esc(WHAT[a.id] || "")}</div><div class="more">In force ${a.days.map(fmtDay).join(" and ")}${extra ? " · " + extra : ""}</div>`;
const NEWTIP = `<b>2026 Constitution</b><div class="more">Adopted by referendum. It replaced the 1995 Constitution on 1 July 2026.</div>`;

/* hero */
const hero = (() => {
  const box = $("#hero-box"), cv = $("#hero-canvas"), ctx = cv.getContext("2d");
  const range = $("#hero-range"), tl = $("#tl"), tlSvg = $("#tl-svg"), pin = $("#tl-pin"), playBtn = $("#hero-play");
  range.max = MAXI; range.value = MAXI;
  const qd = +Q.get("day");
  let day = qd >= START ? Math.min(qd, TODAY) : TODAY, key = -1, lay = null, cur = null, frames = [], hover = null, lit = null, playing = false, raf = 0, dpr = 1;
  range.value = toIdx(day);
  const tlx = d => 20 + (toIdx(d) / MAXI) * (tl.clientWidth - 40);
  const frameOf = d => { let k = 0; for (let i = 0; i < DAYS.length; i++) if (DAYS[i] <= d) k = i; return k; };
  const docAt = d => d >= K26 ? "k26" : "k95";
  const NOTE = {
    19950830: f => `The text as adopted by referendum on 30 August 1995: ${f.arts} articles and a preamble.`,
    19981007: () => WHAT[1998],
    20070521: () => WHAT[2007],
    20110202: () => `${D.tl[3][1]} new words let the President call an early presidential election.`,
    20170310: () => `The 2017 law changes ${ACT[2017].ru.arts} articles and adds the First President’s status to the things that may never change.`,
    20190323: () => WHAT[2019],
    20220608: () => "After the referendum of 5 June 2022 the First President leaves the text. The death penalty is forbidden, and land belongs to the people.",
    20220917: () => WHAT["2022b"],
    20230101: () => "The deferred part of the 2022 referendum takes effect. The Constitutional Council becomes the Constitutional Court.",
    20260701: f => `A new Constitution replaces the old one. ${fmt(f.c[8])} of its ${fmt(f.n)} words are new, and the other ${fmt(f.n - f.c[8])} are carried over from the 1995 text.`,
  };

  function layout() {
    if (!T.ru) return;
    const W = box.clientWidth, narrow = W < 640;
    const G = narrow || CARD ? 0 : 64, pitch = narrow ? 9 : 12, bar = narrow ? 6 : 8, gap = narrow ? 3 : 5, cgap = narrow ? 3 : 4;
    const target = CARD ? 286 : +Q.get("h") || (narrow ? 540 : Math.max(330, Math.min(620, window.innerHeight - 566)));
    const units = DAYS.map(d => T.ru[docAt(d)].map(u => [u, versionAt(u, d)]).filter(x => x[1].text != null));
    const maxWords = Math.max(...units.map(us => us.reduce((n, x) => n + words(x[1]).n, 0)));
    const nsec = D.toc.k26.length, nrows = (target - nsec * cgap) / pitch - nsec * 0.5;
    const ww = Math.max(0.5, (nrows * (W - G) - 104 * gap) / maxWords);
    lay = { W, G, pitch, bar, gap, cgap, ww, narrow };
    frames = units.map(build);
    lay.H = Math.max(...frames.map(c => c.h));
    dpr = window.devicePixelRatio || 1;
    cv.width = Math.round(W * dpr); cv.height = Math.round(lay.H * dpr);
    cv.style.height = lay.H + "px";
    key = -1;
    drawTl();
    setDay(day, true);
  }

  function build(units) {
    const { W, G, pitch, bar, gap, cgap, ww } = lay;
    const segs = [], secs = [], c = new Array(9).fill(0);
    let row = 0, x = G, extra = 0, n = 0, sec, first = true, arts = 0;
    for (const [u, v] of units) {
      const w = words(v);
      if (!w.n) continue;
      if (u.id !== "preamble") arts++;
      if (first || u.sec !== sec) {
        if (x > G) { row++; x = G; }
        if (!first) extra += cgap;
        secs.push({ sec: u.sec, y: row * pitch + extra + 3 });
        sec = u.sec; first = false;
      } else x += gap;
      if (W - x < ww * 3) { row++; x = G; }
      n += w.n;
      let i = 0;
      while (i < w.n) {
        const end = Math.min(w.n, i + Math.max(1, Math.floor((W - x + 0.01) / ww)));
        for (let j = i; j < end;) {
          const r = w.r[j];
          let k = j + 1;
          while (k < end && w.r[k] === r) k++;
          segs.push({ x: x + (j - i) * ww, y: row * pitch + extra + 3, n: k - j, c: r, u, v, w0: j, a: j === i, z: k === end });
          c[r] += k - j;
          j = k;
        }
        x += (end - i) * ww; i = end;
        if (i < w.n) { row++; x = G; }
      }
    }
    return { segs, secs, n, c, arts, h: row * pitch + extra + bar + 3 };
  }

  function draw() {
    if (!lay) return;
    const { W, H, G, bar, ww } = lay, r = Math.min(2, bar / 2);
    ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
    ctx.clearRect(0, 0, W, H);
    if (G) {
      ctx.font = `11px ${css("--mono")}`;
      ctx.textBaseline = "top";
      ctx.fillStyle = css("--faint");
      for (const s of cur.secs) ctx.fillText(secShort(s.sec), 0, s.y - 2);
    }
    const hu = hover ? hover.u : null;
    const paths = PAL.map(() => [new Path2D(), new Path2D()]);
    for (const s of cur.segs) {
      const dim = hu ? s.u !== hu : lit ? !lit.has(s.c) : false, p = paths[s.c][dim ? 1 : 0], w = Math.max(1.5, s.n * ww);
      if (p.roundRect) p.roundRect(s.x, s.y, w, bar, [s.a ? r : 0, s.z ? r : 0, s.z ? r : 0, s.a ? r : 0]); else p.rect(s.x, s.y, w, bar);
    }
    const low = lit ? 0.16 : 0.3;
    PAL.forEach((c, i) => {
      ctx.fillStyle = c;
      ctx.globalAlpha = 1; ctx.fill(paths[i][0]);
      ctx.globalAlpha = low; ctx.fill(paths[i][1]);
    });
    ctx.globalAlpha = 1;
  }

  function setDay(d, force) {
    day = d;
    $("#hero-date").textContent = fmtDay(d);
    pin.style.left = tlx(d) + "px";
    $("#tl-year").textContent = Math.floor(d / 10000);
    range.setAttribute("aria-valuetext", fmtDay(d));
    const k = frameOf(d);
    if (!frames.length || (k === key && !force)) return;
    key = k; cur = frames[k]; hover = null;
    draw();
    $("#hero-count").textContent = `${fmt(cur.n)} words in ${cur.arts} articles of the ${DOC[docAt(d)]}`;
    $("#hero-note").textContent = NOTE[DAYS[k]](cur);
    legend(cur.c);
  }

  function legend(c) {
    const items = [];
    for (const [ranks, name] of GROUPS) {
      const n = ranks.reduce((s, r) => s + c[r], 0);
      if (!n) continue;
      const r = ranks[0], a = ACT[ORDER[r]];
      const tip = r === 0 ? `<b>Text of 1995</b><div class="more">Adopted by referendum on 30 August 1995</div>` : r === 8 ? NEWTIP
        : ranks.length > 1 ? `<b>The 2011 and 2019 laws</b><div class="more">${esc(WHAT[2011])} ${esc(WHAT[2019])}</div>` : actTip(a, `${fmt(n)} words in the text on this day`);
      items.push(h("span", { class: "k", "data-law": "1", "data-tip": tip, onpointerenter: () => { lit = new Set(ranks); draw(); }, onpointerleave: () => { lit = null; draw(); } },
        h("i", { class: "sw", style: `background:${col(r)}` }), name, " ", h("b", {}, fmt(n))));
    }
    $("#hero-key").replaceChildren(...items);
  }

  function drawTl() {
    const W = tl.clientWidth, base = 70, narrow = W < 640;
    const max = Math.max(...D.tl.map(t => t[1]));
    const kids = [sv("line", { x1: 0, x2: W, y1: base + 0.5, y2: base + 0.5, stroke: LINE2 })];
    for (let y = 2000; y <= Math.floor(TODAY / 10000); y += narrow ? 10 : 5) {
      const X = tlx(y * 10000 + 101);
      kids.push(sv("line", { x1: X, x2: X, y1: base, y2: base + 5, stroke: LINE2 }), sv("text", { x: X, y: base + 36, "text-anchor": "middle" }, y));
    }
    kids.push(sv("text", { x: 0, y: base + 36 }, "1995"));
    for (const [d, add] of D.tl) {
      const r = d >= K26 ? 8 : rankOf(D.red[d]), a = ACT[ORDER[r]];
      const X = tlx(d), hgt = 8 + 50 * Math.sqrt(add / max), w = r === 3 || r === 5 ? 2 : 3, set = new Set([r]);
      const tip = (r === 0 ? `<b>The 1995 Constitution</b><div class="more">Adopted by referendum, in force 30 August 1995</div>` : r === 8 ? NEWTIP : actTip(a))
        + `<div class="more">${fmt(add)} words written${r ? " on " + fmtDay(d) : ""}</div><div class="hint">Click to go to this day</div>`;
      kids.push(sv("g", { class: "tb", "data-tip": tip, onpointerenter: () => { lit = set; draw(); }, onpointerleave: () => { lit = null; draw(); }, onclick: () => { stop(); range.value = toIdx(d); setDay(d); } },
        sv("rect", { x: X - 5, y: 0, width: 10, height: base, fill: "transparent" }), sv("rect", { x: X - w / 2, y: base - hgt, width: w, height: hgt, fill: col(r) })));
    }
    tlSvg.replaceChildren(...kids);
  }

  function at(ev) {
    if (!cur) return null;
    const r = cv.getBoundingClientRect(), x = ev.clientX - r.left, y = ev.clientY - r.top, { pitch, ww } = lay;
    for (const s of cur.segs) {
      if (y >= s.y - 2 && y < s.y - 2 + pitch && x >= s.x && x < s.x + Math.max(1.5, s.n * ww)) return { u: s.u, v: s.v, w: s.w0 + Math.min(s.n - 1, Math.floor((x - s.x) / ww)), c: s.c };
    }
    return null;
  }

  function wordTip(t) {
    const u = t.u, w = words(t.v), text = t.v.text;
    const a = Math.max(0, t.w - 6), b = Math.min(w.n - 1, t.w + 6);
    const before = text.slice(w.s[a], w.s[t.w]).replace(/\s+/g, " "), word = text.slice(w.s[t.w], w.e[t.w]), after = text.slice(w.e[t.w], w.e[b]).replace(/\s+/g, " ");
    const where = partOf(text, w.s[t.w]), src = w.src && w.src[t.w];
    const who = u.doc === "k26" && t.c < 8 ? `Carried over from ${src === "preamble" ? "the preamble" : "article " + src} of the 1995 text. ${WROTE[t.c]}.` : WROTE[t.c];
    return `<b>${esc(unitTitle(u.id))}</b>${where ? ` <span class="muted">${esc(where)}</span>` : ""}`
      + (u.sec ? `<div class="more">${esc(secName(u.sec))}. ${esc(secTitle(u.doc, u.sec))}</div>` : "")
      + `<div class="ctx" lang="ru" style="--c:${col(t.c)}">${a > 0 ? "… " : ""}${esc(before)}<mark>${esc(word)}</mark>${esc(after)}${b < w.n - 1 ? " …" : ""}</div>`
      + `<div class="who"><i class="sw" style="background:${col(t.c)}"></i><span>${esc(who)}</span></div>`;
  }

  cv.addEventListener("pointermove", ev => {
    const t = at(ev);
    if (!t) { if (hover) { hover = null; draw(); } tipHide(); return; }
    const redraw = !hover || hover.u !== t.u;
    hover = t;
    if (redraw) draw();
    tipShow(wordTip(t), ev.clientX, ev.clientY);
  });
  cv.addEventListener("pointerleave", () => { hover = null; tipHide(); draw(); });
  cv.addEventListener("click", ev => {
    const t = at(ev);
    if (t && ev.pointerType !== "touch") { stop(); explore.open(t.u.doc, t.u.id, { day: Math.min(day, dayBefore(K26)), lang: "ru" }); }
  });

  range.addEventListener("input", () => { stop(); setDay(fromIdx(+range.value)); });
  function stop() { playing = false; cancelAnimationFrame(raf); playBtn.classList.remove("on"); playBtn.setAttribute("aria-label", "Play the history"); }
  function play() {
    if (+range.value >= MAXI) range.value = 0;
    playing = true; playBtn.classList.add("on"); playBtn.setAttribute("aria-label", "Pause");
    let last = performance.now(), pos = +range.value;
    const rate = MAXI / 14000;
    const step = t => {
      if (!playing) return;
      pos = Math.min(MAXI, pos + (t - last) * rate); last = t;
      range.value = Math.round(pos);
      setDay(fromIdx(Math.round(pos)));
      if (pos >= MAXI) return stop();
      raf = requestAnimationFrame(step);
    };
    raf = requestAnimationFrame(step);
  }
  playBtn.addEventListener("click", () => (playing ? stop() : play()));
  window.addEventListener("resize", debounce(layout, 120));
  setDay(day);
  return { layout, redraw: () => { PAL = VARS.map(css); draw(); }, frame: k => frames[k] };
})();

/* figures */
const FIG = {}, S = { kind: "power", holder: "President", marks: false, rules: false, act: null };
const figLabel = (x, y, t, a = {}) => sv("text", { x, y, "font-size": 12, fill: MUTED, ...a }, t);
const year = d => { const [y, m, dd] = ymd(d); return y + (m - 1) / 12 + (dd - 1) / 365; };
const anchor = (...p) => p.join("-").replace(/[^\w.-]+/g, "-");
let THM = new Set(), FILES = new Set(), P = null;
const thmLink = (file, name) => {
  const id = anchor("thm", file, name);
  return THM.has(id) ? h("a", { href: "#" + id, onclick: proofJump }, h("code", { class: "m" }, name)) : h("code", { class: "m" }, name);
};

FIG.share = W => {
  const f = hero.frame(DAYS.length - 1);
  if (!f) return null;
  const c = f.c, total = f.n;
  const rows = GROUPS.map(([ranks, name]) => ({ name: ranks[0] === 8 ? "New in 2026" : ranks[0] === 0 ? "Text of 1995" : "Carried over, written by the " + name.replace("2022 referendum", "2022 referendum law"), color: col(ranks[0]), n: ranks.reduce((s, r) => s + c[r], 0) }));
  const narrow = W < 560, lw = narrow ? 0 : 330, rh = narrow ? 44 : 30, top = 58;
  const H = top + rows.length * rh + 4, bw = W - lw - (narrow ? 0 : 170);
  const kids = [];
  let x = 0;
  for (const r of rows) {
    const w = (r.n / total) * W;
    if (r.n) kids.push(sv("rect", { x, y: 0, width: Math.max(1, w - 2), height: 26, rx: 2, fill: r.color, "data-tip": `<b>${esc(r.name)}</b><div class="more">${fmt(r.n)} words, ${pct(r.n, total)} of the 2026 text</div>` }));
    x += w;
  }
  kids.push(figLabel(0, 46, narrow ? `The ${fmt(total)} words of the 2026 text, by who wrote them` : `All ${fmt(total)} words of the 2026 text in Russian, by the law that first wrote them`));
  const max = Math.max(...rows.map(r => r.n));
  rows.forEach((r, i) => {
    const y = top + i * rh;
    if (narrow) {
      kids.push(sv("text", { x: 0, y: y + 13, "font-size": 12.5, fill: INK }, r.name));
      kids.push(sv("text", { x: W, y: y + 13, "font-size": 12, fill: MUTED, "text-anchor": "end" }, `${fmt(r.n)} · ${pct(r.n, total)}`));
      kids.push(sv("rect", { x: 0, y: y + 20, width: Math.max(2, (r.n / max) * W), height: 10, rx: 2, fill: r.color }));
    } else {
      kids.push(sv("text", { x: 0, y: y + 15, "font-size": 13, fill: INK }, r.name));
      kids.push(sv("rect", { x: lw, y: y + 5, width: Math.max(2, (r.n / max) * bw), height: 14, rx: 3, fill: r.color }));
      kids.push(sv("text", { x: lw + Math.max(2, (r.n / max) * bw) + 8, y: y + 16, "font-size": 12.5, fill: MUTED }, `${fmt(r.n)} words · ${pct(r.n, total)}`));
    }
  });
  const K = D.kept, secs = K.ru.secs.map((s, i) => ({ sec: s[0] === "preamble" ? null : s[0], ru: s[2] / s[1], kk: K.kk.secs[i][2] / K.kk.secs[i][1], n: s[1] }));
  const lw2 = narrow ? 64 : 330, bw2 = W - lw2 - 44, rh2 = 34, kids2 = [];
  const clip = t => t.length <= 36 ? t : t.slice(0, 36).replace(/[\s.,]+\S*$/, "") + "…";
  secs.forEach((s, i) => {
    const y = i * rh2;
    kids2.push(sv("text", { x: 0, y: y + 17, "font-size": 13, fill: INK }, narrow ? secShort(s.sec) : secName(s.sec), narrow || !s.sec ? null : sv("tspan", { fill: FAINT, "font-size": 12, dx: 8 }, clip(secTitle("k26", s.sec)))));
    for (const [k, v, yy, c] of [["Russian", s.ru, 3, INK], ["Kazakh", s.kk, 15, MUTED]]) {
      kids2.push(sv("rect", { x: lw2, y: y + yy, width: bw2, height: 8, fill: PRESS }), sv("rect", { x: lw2, y: y + yy, width: Math.max(1, v * bw2), height: 8, fill: c, "data-tip": `<b>${esc(secName(s.sec))}, ${k}</b><div class="more">${(100 * v).toFixed(1)}% of its words are carried over from the 1995 text</div>` }));
      kids2.push(sv("text", { x: W, y: y + yy + 8, "font-size": 11, fill: c, "text-anchor": "end" }, Math.round(100 * v) + "%"));
    }
  });
  return [sv("svg", { width: W, height: H, viewBox: `0 0 ${W} ${H}` }, kids),
    h("p", { class: "figcap" }, `Counted as in the picture at the top, where a paragraph number is a word. Without the numbers it is ${fmt(K.ru.kept)} of ${fmt(K.ru.words)} words (${pct(K.ru.kept, K.ru.words)}), the count the Lean check uses.`),
    h("h4", { style: "font-size:14px;margin:30px 0 14px" }, "Share carried over, by section"),
    sv("svg", { width: W, height: secs.length * rh2, viewBox: `0 0 ${W} ${secs.length * rh2}` }, kids2),
    h("div", { class: "keyrow plain" }, h("span", { class: "k" }, h("i", { class: "sw", style: `background:${INK}` }), "Russian text"), h("span", { class: "k" }, h("i", { class: "sw", style: `background:${MUTED}` }), "Kazakh text"))];
};

function lanes(W, rows, caption) {
  const narrow = W < 620, lw = narrow ? 0 : 214, x0 = 1995.5, x1 = 2031, top = 24, rh = narrow ? 48 : 34;
  const X = t => lw + ((t - x0) / (x1 - x0)) * (W - lw - 2);
  const kids = [];
  const H = top + rows.length * rh + 26;
  for (const y of narrow ? [2000, 2010, 2020] : [2000, 2005, 2010, 2015, 2020, 2025]) kids.push(sv("line", { x1: X(y), x2: X(y), y1: top, y2: H - 22, stroke: LINE }), sv("text", { x: X(y), y: H - 6, "font-size": 11, "text-anchor": "middle", fill: FAINT }, y));
  rows.forEach(([name, segs], i) => {
    const y = top + i * rh + (narrow ? 16 : 0);
    kids.push(sv("text", { x: 0, y: narrow ? y - 5 : y + 16, "font-size": 13, fill: INK }, name));
    for (const [a, b, label, soft, full] of segs) {
      const xa = X(year(a)), xb = b ? X(year(b)) : W, w = Math.max(2, xb - xa - 2);
      const tip = `<b>${esc(name)}: ${esc(full || label)}</b><div class="more">${fmtDay(a)} ${b ? "to " + fmtDay(dayBefore(b)) : "onward"}</div>`;
      kids.push(sv("rect", { x: xa + 1, y, width: w, height: 24, rx: 2, fill: soft ? PRESS : INK, "data-tip": tip }));
      if (w > label.length * 6.1 + 8) kids.push(sv("text", { x: xa + 1 + w / 2, y: y + 16, "font-size": 12, "text-anchor": "middle", fill: soft ? INK2 : BG, "pointer-events": "none" }, label));
    }
  });
  const xk = X(year(K26));
  kids.push(sv("line", { x1: xk, x2: xk, y1: 16, y2: H - 22, stroke: RED, "stroke-width": 1.5, "stroke-dasharray": "2 3" }), sv("text", { x: xk + 4, y: 10, "font-size": 11, "text-anchor": "end", fill: INK }, "2026 Constitution, 1 July 2026"));
  return [sv("svg", { width: W, height: H, viewBox: `0 0 ${W} ${H}` }, kids), h("p", { class: "figcap" }, caption)];
}
const TERMS = "AtaZan/Model/Terms.lean", UNCH = "AtaZan/Model/Unchangeable.lean";
FIG.terms = W => lanes(W, [
  ["Term of office", [[START, 19981007, "5 years"], [19981007, 20070521, "7 years"], [20070521, 20220917, "5 years"], [20220917, null, "7 years"]]],
  ["Re-election", [[START, 20220917, "no more than twice in a row"], [20220917, K26, "once"], [K26, null, "once", 0, "once, “in accordance with the Constitution”"]]],
  ["Age to stand", [[START, 19981007, "35–65", 0, "35 to 65"], [19981007, null, "40 and up"]]],
  ["The First President", [[20070521, 20220608, "exempt from the limit", 1]]],
], ["What articles 41 and 42 of the 1995 text, and article 43 of the 2026 text, say on each day. The dotted line is the day the 2026 Constitution took effect. ",
  thmLink(TERMS, "rule95_fits"), " proves that on every day from 30 August 1995 to 30 June 2026 the Russian text states that day’s row, and ", thmLink(TERMS, "rule95_fitsKk"), " proves the same for the Kazakh text from 1998."]);
FIG.protected = W => lanes(W, [
  ["Unitary state", [[START, null, "unchangeable"]]],
  ["Territorial integrity", [[START, null, "unchangeable"]]],
  ["Form of government", [[START, null, "unchangeable"]]],
  ["Independence", [[20170310, null, "unchangeable"]]],
  ["Founding principles", [[20170310, K26, "unchangeable"]]],
  ["The First President’s part", [[20170310, 20220608, "unchangeable", 1]]],
  ["Seven-year term, one term", [[20220917, null, "unchangeable"]]],
  ["Sovereignty", [[K26, null, "unchangeable"]]],
], ["What the Constitution called unchangeable on each day: article 91(2) of the 1995 text, then articles 2(7) and 43(5) of the 2026 text. The First President’s part is the words that the founding principles were laid down by him, and his status. ",
  thmLink(UNCH, "guarded95_fits"), " proves that on every day the 1995 clause protected exactly that day’s list."]);

FIG.readings = W => {
  const rules = [
    ["1995 text, from 17 September 2022", "one election, counted from that day", [0, 0], "k95_never_again"],
    ["2026 text, if every election counts", "one election, whenever it was held", [0, 0], "every_bars"],
    ["2026 text, as the Court read it", "only elections under the 2026 text count", [1, 0], "court_once_more"],
  ];
  const narrow = W < 620, stack = W < 900, lw = stack ? 0 : 270, x0 = lw, x1 = W - 4;
  const X = y => x0 + ((y - 2019) / (2043 - 2019)) * (x1 - x0);
  const kids = [], rowH = stack ? 54 : 46, top = 44;
  kids.push(figLabel(0, 12, narrow ? "Seven-year terms" : "Seven-year terms, starting from an election in 2022", { "font-weight": 600, fill: INK }));
  [[2022.9, 2029.9, "elected in 2022", 0], [2029.9, 2036.9, "next term", 1], [2036.9, 2043, "next term", 1]].forEach(([a, b, label, hyp]) => {
    kids.push(sv("rect", { x: X(a) + 1, y: top + 2, width: X(b) - X(a) - 2, height: 26, rx: 2, fill: hyp ? "transparent" : PRESS, stroke: hyp ? LINE2 : "none", "stroke-dasharray": hyp ? "3 3" : null }));
    kids.push(sv("text", { x: (X(a) + X(b)) / 2, y: top + 19, "font-size": 12, "text-anchor": "middle", fill: hyp ? FAINT : INK2, "pointer-events": "none" }, narrow && hyp ? "next" : label));
  });
  [2019, 2022.9, 2029.9, 2036.9, 2043].forEach(y => kids.push(sv("text", { x: X(y), y: top + 44, "font-size": 11, "text-anchor": y === 2019 ? "start" : y === 2043 ? "end" : "middle", fill: FAINT }, Math.floor(y))));
  let y = top + 62;
  rules.forEach(([name, sub, cells, thm]) => {
    if (stack) kids.push(sv("text", { x: 0, y: y + 12, "font-size": 13, fill: INK }, name, narrow ? null : sv("tspan", { fill: MUTED, "font-size": 12 }, "  " + sub)));
    else kids.push(sv("text", { x: 0, y: y + 13, "font-size": 13, fill: INK }, name), sv("text", { x: 0, y: y + 29, "font-size": 11.5, fill: FAINT }, sub));
    const cy = stack ? y + 21 : y + 4;
    kids.push(sv("line", { x1: x0, x2: x1, y1: cy + 12, y2: cy + 12, stroke: LINE }));
    [2029.9, 2036.9].forEach((ty, k) => {
      const ok = cells[k], a = X(ty) + 1, w = X(Math.min(2043, ty + 7)) - X(ty) - 2;
      kids.push(sv("rect", { x: a, y: cy, width: w, height: 24, rx: 2, fill: ok ? INK : "transparent", stroke: ok ? INK : LINE2,
        "data-tip": `<b>${ok ? "May be elected" : "May not be elected"} in ${Math.floor(ty)}</b><div class="more">${k === 0 ? "Theorem " + thm : cells[0] ? "Theorem k26_once" : "Follows from the election before"} in ${TERMS}</div>` }));
      kids.push(sv("text", { x: a + w / 2, y: cy + 16, "font-size": narrow ? 10.5 : 12, "text-anchor": "middle", fill: ok ? BG : MUTED, "pointer-events": "none" }, narrow ? (ok ? "yes" : "no") : ok ? "may run" : "barred"));
    });
    y += rowH;
  });
  const xa = X(2026.5);
  kids.push(sv("line", { x1: xa, x2: xa, y1: top - 6, y2: top + 30, stroke: RED, "stroke-width": 1.5, "stroke-dasharray": "2 3" }));
  kids.push(sv("text", narrow ? { x: W, y: 12, "font-size": 11, "text-anchor": "end", fill: INK } : { x: xa + 6, y: top - 9, "font-size": 11, fill: INK }, narrow ? "dotted: 1 Jul 2026" : "1 July 2026: the 2026 Constitution takes effect"));
  return [sv("svg", { width: W, height: y + 4, viewBox: `0 -4 ${W} ${y + 4}` }, kids),
    h("p", { class: "figcap" }, "Could a person elected President in 2022, under the 1995 text, be elected again at the next two elections? The verdicts are theorems in Model/Terms.lean: ",
      ["k95_never_again", "every_bars", "court_once_more", "k26_once", "until2036"].map((t, i) => [i ? ", " : "", thmLink(TERMS, t)]), ". The years assume every term is served in full.")];
};

FIG.guards = W => {
  const none = () => h("span", { style: "color:var(--del);font-weight:600" }, "Nothing");
  const rows = [
    ["43(1)", "The President is elected for seven years, and one person may be elected only once.", ["Article 43(5), which the Court applies under article 93"]],
    ["43(5)", "“The provisions of paragraph 1 of this article are unchangeable.”", none()],
    ["2(7)", "Sovereignty, independence, unitarity, territorial integrity and the form of government “are unchangeable”.", none()],
    ["93", "An amendment goes to a referendum only with the Constitutional Court’s finding that it fits 2(7) and 43(5).", none()],
  ];
  const step = (head, what, verdict, ok) => h("div", { class: "trio-i" }, h("div", { class: "small muted" }, head), h("div", { style: "margin:4px 0 8px" }, what), h("div", { class: "small", style: `font-weight:600;color:var(--${ok ? "ins" : "del"})` }, verdict));
  return [h("table", { class: "t" }, h("tr", {}, h("th", {}, "Article"), h("th", {}, "What it says"), h("th", {}, "What stops a referendum from changing its words")),
    rows.map(([a, says, by]) => h("tr", {}, h("td", { class: "num", style: "white-space:nowrap;font-weight:600" }, a), h("td", {}, says), h("td", {}, by)))),
  h("div", { class: "trio" },
    step("First referendum", "Strike article 43(5).", "Lawful: 43(1) is left word for word as it is.", 1),
    step("Second referendum", "Change article 43(1).", "Lawful: nothing is left to check it against.", 1),
    step("Both at once", "Change 43(1) with 43(5) still in place.", "Refused: 43(5) makes 43(1) unchangeable.", 0)),
  h("p", { class: "figcap" }, "The three verdicts are the bills StrikeFive, TwoTerms and TwoTermsAtOnce in AtaZan/Bills/TwoStep.lean, run through the same checks as any bill written below. ", thmLink(UNCH, "two_steps"), " proves the two steps lawful, and ", thmLink(UNCH, "Frame.survives_iff"), " is the general rule behind it.")];
};

const STATUS = [["own", "found word for word in its own law", INK], ["other", "found in another law", "var(--muted)"], ["ref", "a deletion the law orders by number", "var(--line2)"], ["gone", "an article removed", "none"],
  ["mark", "in no law: punctuation, case or spacing only", "color-mix(in srgb, var(--c6) 42%, var(--bg))"], ["none", "in no law: the words differ", RED]];
function statusOf(e) {
  if (e.op === "x") return ["gone", "The article was removed"];
  if (e.s === "own") return ["own", "Found word for word in this law"];
  if (e.s === "other") return ["other", `Found in the ${LABEL[rankOf(e.ca)] || "text of another law"}`];
  if (e.s === "ref") return ["ref", e.q ? `Deleted by number: «${e.q}»` : "Deleted by number"];
  return e.t ? ["mark", "In no law: punctuation, case or spacing only"] : ["none", "Not found in any law"];
}
function diffHtml(e) {
  if (e.op === "c") return `<ins>${esc(e.n.length > 420 ? e.n.slice(0, 420).replace(/\s+\S*$/, "") + " …" : e.n)}</ins>`;
  if (e.op === "x") return `<span class="muted">The article was removed.</span>`;
  const t = e.before.text || "";
  const pre = t.slice(0, e.p).match(/(?:\S+[^\S\n]+){0,7}\S*$/)[0], post = t.slice(e.p + e.o.length).match(/^\S*(?:[^\S\n]+\S+){0,7}/)[0];
  return (pre ? `<span class="gap">${pre.length < e.p ? "… " : ""}</span>${esc(pre)}` : "") + (e.o ? `<del>${esc(e.o)}</del>` : "") + (e.n ? `<ins>${esc(e.n)}</ins>` : "")
    + (post ? esc(post) + (e.p + e.o.length + post.length < t.length ? `<span class="gap"> …</span>` : "") : "");
}
function editRow(e, l, withArt) {
  const r = rankOf(e.a), [k, label] = statusOf(e);
  return h("div", { class: "hi" },
    h("div", { class: "when" }, h("button", { type: "button", title: "Show the article on this day", onclick: () => explore.open("k95", e.id, { day: e.d, lang: l }) }, shortDay(e.d))),
    h("div", {},
      h("div", { class: "who" }, h("i", { class: "sw", style: `background:${col(r)}` }), withArt ? `${unitTitle(e.id)} · ` : "", LABEL[r].replace(/^./, c => c.toUpperCase())),
      h("div", { class: `st ${k}` }, h("i"), label),
      h("div", { class: "diff", lang: l, html: diffHtml(e) })));
}
FIG.status = W => {
  if (!T.ru) return null;
  const narrow = W < 560, lw = narrow ? 0 : 200, rh = narrow ? 50 : 34, max = Math.max(...D.acts.map(a => a.ru.n)), unit = (W - lw - (narrow ? 0 : 250)) / max;
  const kids = [];
  D.acts.forEach((a, i) => {
    const y = i * rh + (narrow ? 16 : 0), r = rankOf(a.id);
    kids.push(sv("rect", { x: 0, y: narrow ? y - 14 : y + 8, width: 10, height: 10, rx: 2, fill: col(r) }), sv("text", { x: 17, y: narrow ? y - 4 : y + 17, "font-size": 13, fill: INK }, LABEL[r].replace(/^./, c => c.toUpperCase())));
    let x = lw;
    for (const [k, label, c] of STATUS) {
      const n = a.ru.by[k] || 0;
      if (!n) continue;
      const w = n * unit;
      kids.push(sv("rect", { x: x + 1, y: y + 2, width: Math.max(1.5, w - 2), height: 22, rx: 2, fill: c === "none" ? "transparent" : c, stroke: c === "none" ? LINE2 : "none", "data-tip": `<b>${plural(n, "edit")}: ${label}</b><div class="more">${esc(a.name)}</div>` }));
      if (w > 26 && k === "own") kids.push(sv("text", { x: x + w / 2, y: y + 17, "font-size": 12, "text-anchor": "middle", fill: BG, "pointer-events": "none" }, n));
      x += w;
    }
    kids.push(sv("text", narrow ? { x: W, y: y - 4, "font-size": 12, fill: MUTED, "text-anchor": "end" } : { x: x + 8, y: y + 17, "font-size": 12, fill: MUTED }, `${plural(a.ru.n, "edit")} in ${plural(a.ru.arts, "article")}`));
  });
  const H = D.acts.length * rh + (narrow ? 16 : 0);
  const all = T.ru.k95.flatMap(u => u.edits).filter(e => e.s === "none" && e.op !== "x").sort((a, b) => a.d - b.d), wordsE = all.filter(e => !e.t), marks = all.filter(e => e.t);
  const used = STATUS.filter(([k]) => D.acts.some(a => a.ru.by[k]));
  return [sv("svg", { width: W, height: H, viewBox: `0 0 ${W} ${H}` }, kids),
    h("div", { class: "keyrow plain" }, used.map(([, label, c]) => h("span", { class: "k" }, h("i", { class: "sw", style: c === "none" ? "box-shadow:inset 0 0 0 1px var(--line2)" : `background:${c}` }), label))),
    h("p", { class: "figcap" }, `All ${fmt(D.stats.edits)} edits to the Russian text, by the law of their redaction and by where their words were found.`),
    h("h4", { style: "font-size:14px;margin:30px 0 0" }, `The ${wordsE.length} that change words`),
    h("div", { class: "edits" }, wordsE.map(e => editRow(e, "ru", true))),
    S.marks ? [h("h4", { style: "font-size:14px;margin:30px 0 0" }, `The ${marks.length} that change only punctuation, case or spacing`), h("div", { class: "edits" }, marks.map(e => editRow(e, "ru", true)))]
      : h("button", { class: "btn more-btn", type: "button", onclick: () => { S.marks = true; renderFigs("status"); } }, `Show the ${marks.length} that change only punctuation, case or spacing`)];
};

FIG.powers = W => {
  if (!P) return h("p", { class: "figcap" }, "Loading the rules…");
  const kinds = P.kinds, holders = P.holders, pres = holders.find(x => x.h === "President");
  const val = (H, i) => S.kind === "all" ? Object.values(H.c).reduce((s, v) => s + (v[i] || 0), 0) : (H.c[S.kind] || [])[i] || 0;
  const Hh = W < 560 ? 250 : 330, m = { l: 34, r: 34, t: 24, b: 26 };
  const x = y => m.l + (y - 1995) / (2027.6 - 1995) * (W - m.l - m.r);
  let max = 1;
  for (const ho of holders) P.days.forEach((d, i) => { max = Math.max(max, val(ho, i)); });
  const stepv = max > 100 ? 50 : max > 40 ? 20 : max > 16 ? 10 : max > 8 ? 4 : 2, top = Math.ceil(max / stepv) * stepv;
  const y = v => m.t + (1 - v / top) * (Hh - m.t - m.b);
  const kids = [];
  for (let v = 0; v <= top; v += stepv) kids.push(sv("line", { x1: m.l, x2: W - m.r, y1: y(v), y2: y(v), stroke: LINE }), sv("text", { x: m.l - 8, y: y(v) + 4, "font-size": 11, "text-anchor": "end", fill: FAINT }, v));
  for (const yr of W < 560 ? [1995, 2005, 2015, 2025] : [1995, 2000, 2005, 2010, 2015, 2020, 2025]) kids.push(sv("text", { x: x(yr), y: Hh - 6, "font-size": 11, "text-anchor": "middle", fill: FAINT }, yr));
  const xk = x(year(K26)), end = year(TODAY), li = P.days.length - 1;
  kids.push(sv("line", { x1: xk, x2: xk, y1: m.t - 12, y2: Hh - m.b, stroke: RED, "stroke-width": 1.5, "stroke-dasharray": "2 3" }), sv("text", { x: xk - 5, y: m.t - 12, "font-size": 11, "text-anchor": "end", fill: INK }, "2026 Constitution"));
  const path = ho => P.days.map((d, i) => `${i ? "H" : "M"}${x(year(d)).toFixed(1)}${i ? "V" : ","}${y(val(ho, i)).toFixed(1)}`).join("") + `H${x(end).toFixed(1)}`;
  const sel = holders.find(ho => ho.h === S.holder) || pres;
  for (const ho of holders) if (ho !== sel) kids.push(sv("path", { d: path(ho), fill: "none", stroke: LINE2, "stroke-width": 1.5 }));
  kids.push(sv("path", { d: path(sel), fill: "none", stroke: INK, "stroke-width": 2.5, "stroke-linejoin": "round" }));
  kids.push(sv("text", { x: x(year(P.days[li - 1])) - 6, y: y(val(sel, li - 1)) - 8, "font-size": 12, "text-anchor": "end", fill: INK, "font-weight": 600 }, `${sel.h} ${val(sel, li - 1)}`));
  kids.push(sv("text", { x: x(end) + 5, y: y(val(sel, li)) + 4, "font-size": 12, fill: INK, "font-weight": 600 }, val(sel, li)));
  P.days.forEach((d, i) => {
    const rows = holders.map(ho => [ho.h, val(ho, i)]).filter(r => r[1]).sort((a, b) => b[1] - a[1]).slice(0, 8);
    const xa = x(year(d)), xb = i < li ? x(year(P.days[i + 1])) : x(end);
    kids.push(sv("rect", { x: xa, y: m.t, width: Math.max(4, xb - xa), height: Hh - m.t - m.b, fill: "transparent",
      "data-tip": `<b>${fmtDay(d)}</b><div class="more">${d >= K26 ? "2026 Constitution" : "1995 Constitution, " + (i ? LABEL[rankOf(D.red[d])] : "as adopted")}</div>` + rows.map(([n, v]) => `<div class="who" style="justify-content:space-between;gap:18px"><span>${esc(n)}</span><b>${v}</b></div>`).join("") }));
  });
  const word = { power: "powers", duty: "duties", right: "rights", limit: "limits", all: "rules" }[S.kind];
  const chips = h("div", { class: "chips" }, [["power", "Powers"], ["duty", "Duties"], ["right", "Rights"], ["limit", "Limits"], ["all", "All rules"]].filter(([k]) => k === "all" || kinds.includes(k))
    .map(([k, label]) => h("button", { class: "chip" + (k === S.kind ? " on" : ""), type: "button", onclick: () => { S.kind = k; renderFigs("powers"); } }, label)));
  const pick = h("select", { "aria-label": "Office", style: "width:auto;height:30px;font-size:13px", onchange: ev => { S.holder = ev.target.value; renderFigs("powers"); } },
    holders.filter(ho => P.days.some((d, i) => val(ho, i))).map(ho => h("option", { value: ho.h, selected: ho === sel || null }, ho.h)));
  const out = [h("div", { class: "ex-bar", style: "margin:0 0 14px" }, chips, pick), sv("svg", { width: W, height: Hh, viewBox: `0 0 ${W} ${Hh}` }, kids),
    h("p", { class: "figcap" }, `The number of ${word} each office holds on each redaction day. The bold line is the ${sel.h}; the thin lines are the other ${holders.length - 1} holders.`)];
  const rules = P.rules.filter(r => r.h === sel.h && (S.kind === "all" || r.k === S.kind));
  if (!S.rules) out.push(h("button", { class: "btn more-btn", type: "button", onclick: () => { S.rules = true; renderFigs("powers"); } }, `Show the ${fmt(rules.length)} ${word} of the ${sel.h}`));
  else {
    const span = r => {
      const o = [];
      P.days.forEach((d, i) => {
        if (!(r.d & (1 << i)) || (i && r.d & (1 << (i - 1)))) return;
        let j = i;
        while (j + 1 < P.days.length && r.d & (1 << (j + 1))) j++;
        o.push(j + 1 < P.days.length ? `${shortDay(d)} to ${shortDay(dayBefore(P.days[j + 1]))}` : d >= K26 ? `from ${shortDay(d)}` : `${shortDay(d)} to 30 Jun 2026`);
      });
      return o.join("; ");
    };
    out.push(h("table", { class: "t", style: "margin-top:20px" }, h("tr", {}, h("th", {}, "Article"), h("th", {}, "Rule"), W < 640 ? null : h("th", {}, "In force")),
      rules.map(r => h("tr", {},
        h("td", { style: "white-space:nowrap" }, h("a", { href: "#explore", onclick: ev => { ev.preventDefault(); explore.open(r.doc, r.a, { day: r.doc === "k95" ? P.days.filter((d, i) => d < K26 && r.d & (1 << i)).pop() : null, lang: "ru", hl: r.q }); } }, `${r.doc === "k95" ? "1995" : "2026"}, art ${r.a}`)),
        h("td", {}, r.t, S.kind === "all" ? h("span", { class: "muted" }, ` (${r.k})`) : null, r.q ? h("div", { class: "small muted", lang: "ru" }, `«${r.q}»`) : null),
        W < 640 ? null : h("td", { class: "small muted", style: "white-space:nowrap" }, span(r))))));
  }
  return out;
};

/* findings */
const F = Object.fromEntries(D.findings.map(f => [f.id, f]));
const short = n => n.replace(/^AtaZan\.(Model\.|Compare\.|Charter\.)?/, "");
function proofJump() { const f = $("#pf-find"); if (f && f.value) { f.value = ""; f.dispatchEvent(new Event("input")); } }
function leanRef(file, names, also = []) {
  const fl = f => { const fid = anchor("file", f); return FILES.has(fid) ? h("a", { href: "#" + fid, onclick: proofJump }, h("code", {}, f)) : h("code", {}, f); };
  return h("div", { class: "f-lean" }, "In Lean:", fl(file), also.map(fl),
    names.map(n => { const id = anchor("thm", file, short(n)); return THM.has(id) ? h("a", { href: "#" + id, onclick: proofJump }, h("code", {}, short(n))) : h("code", {}, short(n)); }));
}
const paras = t => { const s = t.match(/[^.!?]+[.!?]+(?:["”)]+)?(?:\s+|$)/g) || [t], o = []; for (let i = 0; i < s.length; i += 2) o.push(s.slice(i, i + 2).join("").trim()); return o; };
const quoteWhere = q => `${DOC[q.doc]}, ${unitTitle(q.article).toLowerCase()}`;
const quoteOpen = q => ev => { ev.preventDefault(); explore.open(q.doc, q.article, { day: q.doc === "k95" ? D.days.filter(d => d <= q.day).pop() || START : null, lang: q.lang, hl: q.text }); };
const quoteEl = q => h("div", { class: "quote" }, h("div", { class: "t", lang: q.lang }, q.text),
  h("div", { class: "m" }, h("a", { href: "#explore", onclick: quoteOpen(q) }, quoteWhere(q)), `, ${LANGNAME[q.lang]}${q.doc === "k95" && q.day ? ", as it read on " + fmtDay(q.day) : ""}`));
const figs = [];
function findings() {
  const st = D.stats, f2026 = hero.frame(DAYS.length - 1), fresh = f2026.c[8], keptN = f2026.n - fresh;
  const by = k => D.acts.reduce((s, a) => s + (a.ru.by[k] || 0), 0), noLaw = by("none") + by("mark");
  const share = K => K.kept / K.words, secs = D.kept.ru.secs.filter(s => s[0] !== "preamble").map(s => [s[0], s[2] / s[1]]).sort((a, b) => a[1] - b[1]);
  const pw = k => P ? (P.holders.find(x => x.h === "President").c.power || [])[k] : null;
  const MAIN = [
    { id: "kept", fig: "share", title: `The 2026 Constitution wrote ${fmt(fresh)} new words and kept ${fmt(keptN)} old ones`,
      lede: `It replaced the 1995 text on 1 July 2026, yet ${keptN > fresh ? "more than half" : "nearly half"} of its Russian text is carried over word for word.`,
      body: [`Of the ${fmt(f2026.n)} words of the 2026 text in Russian, ${fmt(f2026.c[0])} were already in the text adopted in 1995, and ${fmt(keptN - f2026.c[0])} more were written by the laws that amended it. The other ${fmt(fresh)} are new.`,
        "A word counts as carried over when it stands in a run of five or more words found letter for letter in the 1995 text as it read on its last day, 30 June 2026. Lean checks every run at its recorded place in both texts.",
        `The Kazakh text was reworded far more: ${pct(D.kept.kk.kept, D.kept.kk.words)} of its words are carried over, against ${pct(D.kept.ru.kept, D.kept.ru.words)} of the Russian. By section the Russian share runs from ${(100 * secs[0][1]).toFixed(1)}% in section ${secs[0][0]} (${secTitle("k26", secs[0][0])}) to ${(100 * secs[secs.length - 1][1]).toFixed(1)}% in section ${secs[secs.length - 1][0]} (${secTitle("k26", secs[secs.length - 1][0])}).`],
      file: "AtaZan/Compare.lean", lean: ["kept_sound"], also: ["AtaZan/Compare/KeptRu.lean", "AtaZan/Compare/KeptKk.lean"] },
    { id: "four-words", fig: "readings", title: "Four words restart the count of presidential terms", lede: "The 2026 text keeps the one-term rule and adds «в соответствии с Конституцией», in accordance with the Constitution." },
    { id: "unchangeable-not-self", fig: "guards", title: "The unchangeable clause does not protect itself", lede: "Two referendums can change what one cannot." },
    { id: "protected-each-day", fig: "protected", title: "What may never change was changed three times", lede: "The list of unchangeable things grew in 2017, shrank in June 2022 and grew again that September." },
    { id: "term-rules", fig: "terms", title: "Five years, seven, five, seven", lede: "What each redaction says about the President’s term, re-election and the age to stand." },
    { id: "unexplained", fig: "status", title: `${noLaw} changes to the official text are in no amending law`, lede: `Each of the ${fmt(st.edits)} edits between redactions was looked up in the law that should have made it.`,
      body: [`The edits come from comparing each official redaction with the next, word by word. Of the ${fmt(st.edits)} edits to the Russian text, ${fmt(by("own"))} stand word for word in the law of their own redaction, ${by("other")} stand in a different law, ${by("ref")} are deletions a law orders by number, and ${by("gone") === 1 ? "one is the removal of an article" : by("gone") + " are removals of articles"}.`,
        `That leaves ${noLaw}. ${by("mark")} of them change only punctuation, spacing or case. The other ${by("none")} change words, and no amending law holds the new words. Article 91’s «выносится» became «вносится» in 1998 and changed back in 2011.`,
        `The redactions are those of adilet, the state register of legal acts. Lean shows that the words differ and that ${fmt(st.passages)} inserted passages do stand, letter for letter, in the law that put them there. It cannot say why the rest differ.`],
      file: "AtaZan/Passages.lean", lean: ["passages0_ok", "passages13_ok"] },
    { id: "powers", fig: "powers", title: `${fmt(st.rules)} rules about who may do what`, lede: P ? `By this count the 1995 text gave the President ${pw(0)} powers on its first day and ${pw(P.days.length - 2)} on its last.` : "Each rule of both constitutions, filed under the office it binds or empowers.",
      body: [`Each rule of both constitutions was read and filed under the office it binds or empowers, as a power, a duty, a right or a limit: ${fmt(st.rules)} rules in all, each with the Russian words it rests on. Lean checks that those words stand in the article on every day the rule is counted.`,
        "Which office a rule belongs to, and its kind, is a reading of the text, not a proof. The 1995 and 2026 texts were split into rules in separate passes, so compare counts within one constitution: part of the change on 1 July 2026 is a difference in how finely the rules were split."],
      file: "AtaZan/Rules/K95.lean", lean: ["k95rules0_ok", "k95rules14_ok"] },
  ];
  figs.length = 0;
  $("#findings-list").replaceChildren(...MAIN.map(m => {
    const f = F[m.id] || {}, main = h("div", { class: "f-main" });
    if (FIG[m.fig]) { const box = h("div", { class: "f-fig" }); box.dataset.fig = m.fig; main.append(box); figs.push(box); }
    main.append(h("div", { class: "f-body" }, (m.body || paras(f.summary || "")).map(p => h("p", {}, p))));
    if (f.quotes && f.quotes.length) main.append(h("div", { class: "quotes" }, f.quotes.map(quoteEl)));
    main.append(leanRef(m.file || f.file, m.lean || f.lean || [], m.also));
    return h("article", { class: "finding", id: "f-" + m.id }, h("div", { class: "f-head" }, h("h3", {}, m.title), h("p", { class: "f-lede" }, m.lede)), main);
  }));
  const dr = D.drift[0], sp = D.split[0];
  const MORE = ["status-removed", "first-president-exempt", "four-words-elsewhere", "capital", "seats", "deadlines", "death-penalty", "land", "nine-days"].map(id => F[id]).filter(Boolean);
  if (dr) MORE.splice(5, 0, { title: "A cross-reference pointed at the wrong line for ten years", file: "AtaZan/Compare/Refs.lean", lean: ["drift_ok", "hits_ok"],
    summary: `From ${fmtDay(dr.spans[0].from)} to ${fmtDay(dr.spans[0].to)}, article ${dr.article}(${dr.paragraph}) of the 1995 text cited «${dr.words}». The ${LABEL[rankOf(dr.act)]} had renumbered that article, and the cited line now read «${dr.after.text}». The words it had pointed to stood one line up. Of the ${st.refs} cross-references in the Russian text, each checked on every redaction day it stands, this is the only one that lost its target.`,
    quotes: [{ doc: "k95", article: dr.article, lang: "ru", day: dr.spans[0].from, text: dr.words }] });
  if (sp) MORE.splice(6, 0, { title: "Russian and Kazakh agree almost everywhere", file: "AtaZan/Compare/Refs.lean", lean: ["split0"],
    summary: `The two texts were compared on ${fmt(st.articleDays)} article-days: whether each article exists, its numbered paragraphs and sub-paragraphs, the numbers written in digits, and what its references name. The one difference is article ${sp.article}(${sp.paragraph}) of the 1995 text, which is ${sp.rus} part in Russian and ${sp.kaz} in Kazakh from ${fmtDay(sp.spans[0].from)} to ${fmtDay(sp.spans[0].to)}.`, quotes: [] });
  $("#more-list").replaceChildren(...MORE.map(f => h("div", { id: f.id ? "f-" + f.id : null }, h("h3", {}, f.title), paras(f.summary).map(p => h("p", {}, p)),
    f.quotes && f.quotes.length ? h("p", { class: "small muted" }, "Quoted: ", f.quotes.map((q, i) => [i ? " · " : "", h("a", { href: "#explore", "data-tip": `<div class="ctx" lang="${q.lang}" style="margin-top:0">${esc(q.text)}</div><div class="hint">Click to read it in the article</div>`, onclick: quoteOpen(q) },
      `${q.doc === "k95" ? "1995" : "2026"} art ${q.article}${q.lang === "kk" ? " (Kazakh)" : ""}${q.doc === "k95" && q.day ? ", " + shortDay(q.day) : ""}`)])) : null,
    leanRef(f.file, (f.lean || []).slice(0, 6)))));
}
function renderFigs(only) {
  for (const box of figs) {
    if (typeof only === "string" && box.dataset.fig !== only) continue;
    const W = Math.max(280, box.clientWidth);
    try {
      const r = FIG[box.dataset.fig](W);
      box.replaceChildren(...[r || []].flat(9).filter(Boolean));
    } catch (err) { console.error(err); }
  }
}

/* claim and how it works */
function claim() {
  const st = D.stats, good = !problems.length && matched === T.ru.k95.length;
  $("#claim").replaceChildren(
    `The 1995 text, all ${fmt(st.edits)} edits that ${D.acts.length} laws made to it, and the 2026 text that replaced it are written in Lean, a language for proofs. Each edit has to find the exact words it removes, and replayed in order they have to rebuild the last official text letter for letter, in Russian and in Kazakh. `,
    h("span", {}, good ? `They do. ${fmt(st.theorems)} theorems, tests and citations check it, and nothing is assumed.` : `${T.ru.k95.length - matched} of ${T.ru.k95.length} texts do not match yet.`));
}
function how() {
  const st = D.stats, X = D.demo, n = T.ru.k95.length;
  const st1 = h("div", { class: "step" }, h("h3", {}, "The replay"),
    h("p", {}, `Start from the text of 1995 and apply all ${fmt(st.edits)} edits in the order they came into force. Each edit names the exact words it removes and where. If those words are not there, Lean stops.`),
    h("p", {}, `The result must equal the last official text of the preamble and all ${n - 1} articles, character for character. The Kazakh text is replayed the same way, with ${fmt(st.editsKk)} edits.`),
    h("div", { class: "demo" }, h("p", { class: "small" }, h("span", { class: "ok" }, "Checked in your browser. "),
      `This page just replayed the same ${fmt(st.edits)} edits: ${problems.length ? problems.length + " did not find their words" : "every one found its words"}, and ${matched === n ? `all ${n} texts` : `${matched} of ${n} texts`} came out identical to the last official ones (${Math.max(1, Math.round(replayMs))} ms).`)));
  const inp = h("input", { type: "text", value: "Ата Заң", "aria-label": "Type some text", maxlength: 40 });
  const out = h("div", { class: "bytes" });
  const show = () => {
    const b = new TextEncoder().encode(inp.value);
    let v = 0n;
    for (let i = b.length - 1; i >= 0; i--) v = v * 256n + BigInt(b[i]);
    out.innerHTML = `bytes: ${[...b].map(x => x.toString(16).padStart(2, "0")).join(" ") || "none"}<br>number: <span class="big">${v.toString()}</span>`;
  };
  inp.addEventListener("input", show); show();
  const a43 = new TextEncoder().encode(T.ru.by.k26["43"].text).length;
  const st2 = h("div", { class: "step" }, h("h3", {}, "Text as a number"),
    h("p", {}, "Lean checks text by arithmetic. Each Cyrillic letter is two bytes, each byte a number from 0 to 255, and the bytes read in base 256 make one whole number. Cutting text is division; joining is multiplication and addition."),
    h("p", {}, `Article 43 of the 2026 text is one number about ${fmt(Math.round(a43 * Math.log10(256)))} digits long.`),
    h("div", { class: "demo" }, inp, out));
  const i = X.law.indexOf(X.new);
  const st3 = h("div", { class: "step" }, h("h3", {}, "The lookup"),
    h("p", {}, `The edits come from comparing redactions, so each one is looked up in the law that should have made it. For ${fmt(st.passages)} inserted passages, in both languages, Lean proves that the words stand in the article on that day and, letter for letter, in the law’s own text at a recorded place.`),
    h("div", { class: "demo" }, h("p", { class: "small muted", style: "margin-bottom:6px" }, `From the ${ACT[2019].name}:`),
      h("p", { lang: "ru", style: "font-size:14px;color:var(--ink2)" }, X.law.slice(0, i), h("mark", { class: "hl" }, X.new), X.law.slice(i + X.new.length))));
  $("#steps").replaceChildren(st1, st2, st3);
  const code = `<span class="cm">-- Article 2, as the 2019 law changed it</span>\n`
    + esc(X.code).replace(/law!&quot;(.*?)&quot;/g, 'law!<span class="str">&quot;$1&quot;</span>')
    + `\n\n<span class="kw">theorem</span> ${esc(X.thm.replace(/^theorem /, "").replace(/ by decide \+kernel$/, ""))} <span class="kw">by</span> decide +kernel`;
  $("#snippet").replaceChildren(
    h("div", {}, h("pre", { class: "code", html: code })),
    h("div", {}, h("h3", {}, "What the code says"),
      h("p", {}, `On ${fmtDay(X.day)}, go to byte ${X.pos} of article 2. Check that «${X.old}» is there, byte for byte, and put «${X.new}» in its place. The first field names the law that made the change.`)),
    h("div", {}, h("h3", {}, "Why it matters"),
      h("p", {}, `Every one of the ${fmt(st.edits + st.editsKk)} edits is written this way. The theorem asks Lean’s kernel to run all the edits of section I and compare the result with the last official text. If one word were wrong, the file would not compile. A separate test breaks every edit in five ways, and Lean rejects all ${fmt(st.mutants)} broken versions.`)));
}

/* explore */
const explore = (() => {
  const list = $("#ex-units"), main = $("#ex-main"), find = $("#ex-find"), docs = $("#ex-docs");
  const st = { doc: "k26", id: "43", day: dayBefore(K26), lang: "ru", hl: null };
  const units = () => T.ru[st.doc];
  const textIn = (u, l) => l === "en" ? null : (T[l] || T.ru).by[u.doc][u.id];

  function renderList() {
    docs.replaceChildren(...["k95", "k26"].map(d => h("button", { type: "button", class: d === st.doc ? "on" : null, onclick: () => select(d, d === "k95" ? "42" : "43") }, d === "k95" ? "1995 text" : "2026 text")));
    const q = norm(find.value.trim()), kids = [];
    let last;
    for (const u of units()) {
      let hit = null;
      if (q) {
        const t = u.doc === "k26" ? u.text : u.v[u.v.length - 1].text || u.v[0].text || "";
        const i = norm(t).indexOf(q);
        const idMatch = /^\d/.test(q) ? u.id === q || u.id.startsWith(q + "-") : norm(unitTitle(u.id)).includes(q);
        if (!idMatch && i < 0) continue;
        if (!idMatch) hit = (i > 20 ? "…" : "") + t.slice(Math.max(0, i - 20), i + q.length + 30).replace(/\s+/g, " ");
      }
      if (u.sec !== last || !kids.length) { last = u.sec; if (u.sec) kids.push(h("div", { class: "ex-ch" }, secName(u.sec), h("span", {}, secTitle(u.doc, u.sec)))); }
      kids.push(h("button", { class: "ex-u" + (u.id === st.id ? " on" : ""), type: "button", onclick: () => select(st.doc, u.id) },
        h("span", {}, unitTitle(u.id), hit ? h("span", { class: "hit" }, hit) : null),
        u.edits.length ? h("span", { class: "c", title: plural(u.edits.length, "edit") }, u.edits.length) : null));
    }
    if (!kids.length) kids.push(h("p", { class: "muted small", style: "padding:10px" }, "Nothing matches."));
    list.replaceChildren(...kids);
  }

  function textHtml(text, who, src, hl) {
    const flag = new Uint8Array(text.length);
    if (hl) for (let i = text.indexOf(hl); i >= 0; i = text.indexOf(hl, i + hl.length)) flag.fill(1, i, i + hl.length);
    let out = "<p>", i = 0;
    const n = text.replace(/\n+$/, "").length;
    while (i < n) {
      if (text[i] === "\n") { out += "</p><p>"; i++; continue; }
      const r = who ? who[i] : 0, f = flag[i], s0 = src ? src(i) : null;
      let j = i + 1;
      while (j < n && text[j] !== "\n" && (who ? who[j] : 0) === r && flag[j] === f && (!src || src(j) === s0)) j++;
      let s = esc(text.slice(i, j));
      if (r || s0) {
        const tip = s0 ? `<b>Carried over from ${s0 === "preamble" ? "the preamble" : "article " + esc(s0)} of the 1995 text</b><div class="more">${esc(WROTE[r])}</div>` : `<b>${esc(WROTE[r])}</b>`;
        s = r ? `<span class="w" style="--c:${col(r)}" data-tip="${esc(tip)}">${s}</span>` : `<span data-tip="${esc(tip)}">${s}</span>`;
      }
      out += f ? `<mark class="hl">${s}</mark>` : s;
      i = j;
    }
    return out + "</p>";
  }

  function render() {
    const u = T.ru.by[st.doc][st.id], k95 = st.doc === "k95", l = st.lang;
    const dates = [...new Set(u.edits.map(e => e.d))], chipDays = [u.v ? u.v[0].day : K26, ...dates];
    const avail = d => l === "ru" || (l === "kk" ? d >= KK0 : D.enDays.some(x => x <= d));
    const dl = h("span", { class: "d" }, k95 ? fmtDay(st.day) : "In force from 1 July 2026");
    const range = h("input", { type: "range", min: 0, max: toIdx(dayBefore(K26)), value: toIdx(st.day), "aria-label": "Date", style: "flex:1;min-width:180px" });
    const chips = h("div", { class: "chips" }), body = h("div");
    const setDay = d => { st.day = d; range.value = toIdx(d); dl.textContent = fmtDay(d); body_(); hash(); };
    range.addEventListener("input", () => setDay(fromIdx(+range.value)));
    chipDays.forEach(d => chips.append(h("button", { class: "chip", type: "button", onclick: () => setDay(d) }, d === START ? "1995" : shortDay(d))));
    const langs = h("div", { class: "chips" }, Object.entries(LANGS).map(([k, name]) => h("button", { class: "chip" + (k === l ? " on" : ""), type: "button", onclick: () => { st.lang = k; lang(k).then(render); } }, name)));
    function body_() {
      const kids = [], uu = textIn(u, l);
      let text = null, who = null, src = null, v = null;
      if (l === "en") text = k95 ? ((T.en.k95[u.id] || []).filter(x => x[0] <= st.day).pop() || [])[1] || null : T.en.k26[u.id] || null;
      else if (uu) { v = versionAt(uu, st.day); text = v.text; who = v.who; if (!k95) { const w = uu.w; src = i => { let a = 0, b = w.n - 1; while (a < b) { const m = (a + b + 1) >> 1; if (w.s[m] <= i) a = m; else b = m - 1; } return w.n && w.r[a] < 8 && who[i] === w.r[a] && i >= w.s[a] ? w.src[a] || null : null; }; } }
      if (k95) [...chips.children].forEach((c, i) => c.classList.toggle("on", versionAt(u, chipDays[i]) === versionAt(u, st.day)));
      if (text == null) {
        const first = u.edits && u.edits[0];
        kids.push(h("div", { class: "atext gone" }, l === "en" ? "adilet has no English text of this article for this day. Its English redactions start in 2019."
          : l === "kk" && k95 && st.day < KK0 ? "adilet holds the Kazakh text of the 1995 Constitution only from 7 October 1998."
          : first && first.op === "c" && st.day < first.d ? `${unitTitle(u.id)} did not exist yet on ${fmtDay(st.day)}. The ${LABEL[rankOf(first.a)]} added it, in force ${fmtDay(first.d)}.`
          : `${unitTitle(u.id)} is not in the text on ${fmtDay(st.day)}.`));
      } else {
        const box = h("div", { class: "atext", lang: l, html: textHtml(text, who, src, st.hl) });
        kids.push(box);
        if (l === "en") kids.push(h("p", { class: "ex-meta" }, "adilet’s unofficial translation, shown for reading only. It is not in Lean."));
        else {
          const w = k95 ? words(v) : uu.w, old = w.r.filter(r => !r).length, fresh = w.r.filter(r => r === 8).length;
          kids.push(h("p", { class: "ex-meta" }, k95 ? `${fmt(w.n)} words on ${fmtDay(st.day)}. ${old === w.n ? "All of them are the words of 1995." : `${fmt(old)} are the words of 1995; ${fmt(w.n - old)} were written later.`}`
            : `${fmt(w.n)} words. ${fresh === w.n ? "All of them are new in 2026." : `${fmt(w.n - fresh)} are carried over from the 1995 text; ${fmt(fresh)} are new.`}`));
          const day = k95 ? st.day : "now", pre = h("pre", { class: "code wrap-code" });
          const firstLine = t => { const x = t.split("\n")[0]; return x.length <= 90 ? x : x.slice(0, 90).replace(/\s+\S*$/, ""); };
          const cite = q => { pre.textContent = `${l === "kk" ? "citeKk" : "cite"} ${st.doc}_${leanId(u.id)} : ${k95 ? "K95." : ""}${leanId(u.id)} at ${day} says ${lstr(q)}`; };
          cite(st.hl && text.includes(st.hl) ? st.hl : firstLine(text));
          box.addEventListener("mouseup", () => { const sel = String(getSelection() || "").replace(/\n+/g, "\n").trim(); if (sel && text.includes(sel)) cite(sel); });
          const btn = h("button", { class: "btn tiny", type: "button", onclick: () => { navigator.clipboard && navigator.clipboard.writeText(pre.textContent).then(() => { btn.textContent = "Copied"; setTimeout(() => (btn.textContent = "Copy"), 1400); }, () => {}); } }, "Copy");
          kids.push(h("div", { class: "cite" }, h("div", { class: "row" }, h("span", {}, "In Lean this article is ", h("code", { class: "m" }, leanName(st.doc, u.id)), ". Select words in the text to quote them: the line compiles only if they stand there on that day."), btn), pre));
        }
      }
      body.replaceChildren(...kids);
    }
    const hist = h("div", { class: "hist" });
    if (k95 && l !== "en") {
      const es = (textIn(u, l) || u).edits;
      hist.append(h("h4", {}, es.length ? `History: ${plural(es.length, "edit")}` : "History"));
      if (!es.length) hist.append(h("p", { class: "muted", style: "font-size:14.5px" }, "Never changed from 1995 until the 2026 Constitution replaced the text."));
      es.forEach(e => hist.append(editRow(e, l, false)));
    } else if (!k95) {
      const from = [...new Set((u.w.src || []).filter(Boolean))];
      hist.append(h("h4", {}, "Where it came from"), h("p", { class: "muted", style: "font-size:14.5px" }, from.length ? "Words carried over from the 1995 text come from " : "No run of five words in this article comes from the 1995 text.",
        from.map((id, i) => [i ? ", " : "", h("a", { href: "#explore", onclick: ev => { ev.preventDefault(); select("k95", id, { day: dayBefore(K26) }); } }, id === "preamble" ? "its preamble" : "article " + id)]), from.length ? "." : ""));
    }
    main.replaceChildren(
      h("div", { class: "ex-title" }, h("h3", {}, unitTitle(u.id)), h("span", { class: "muted" }, DOC[st.doc], u.sec ? ` · ${secName(u.sec)}: ${secTitle(st.doc, u.sec)}` : "", u.sec ? h("span", { lang: "ru" }, ` (${secTitle(st.doc, u.sec, l === "kk" ? "kk" : "ru")})`) : null)),
      h("div", { class: "ex-bar" }, langs),
      h("div", { class: "ex-date" }, dl, k95 ? range : null),
      ...(k95 ? [chips] : []), body, hist);
    body_();
    const m = body.querySelector("mark.hl");
    if (m) main.scrollTop = Math.max(0, m.offsetTop - main.clientHeight / 3);
  }

  const hash = () => history.replaceState(null, "", `#art-${st.doc}-${st.id}${st.doc === "k95" ? "@" + st.day : ""}`);
  function select(doc, id, o = {}, scroll) {
    if (!T.ru || !T.ru.by[doc] || !T.ru.by[doc][id]) return;
    Object.assign(st, { doc, id, hl: o.hl || null });
    if (o.day) st.day = Math.max(START, Math.min(o.day, dayBefore(K26)));
    if (o.lang) st.lang = o.lang;
    lang(st.lang).then(() => {
      renderList(); render(); showCur(); hash();
      if (scroll) $("#explore").scrollIntoView({ behavior: "smooth", block: "start" });
    });
  }
  function showCur() {
    const b = list.querySelector(".ex-u.on");
    if (b && (b.offsetTop < list.scrollTop || b.offsetTop + b.offsetHeight > list.scrollTop + list.clientHeight)) list.scrollTop = b.offsetTop - list.clientHeight / 3;
  }
  find.addEventListener("input", debounce(renderList, 100));
  function fromHash() {
    const m = decodeURIComponent(location.hash).match(/^#art(?:icle)?-(k95|k26)-([\w-]+?)(?:@(\d{8}))?$/);
    if (m && T.ru && T.ru.by[m[1]][m[2]]) { select(m[1], m[2], { day: m[3] ? +m[3] : null }); if (!document.documentElement.dataset.only) $("#explore").scrollIntoView({ block: "start" }); return true; }
    return false;
  }
  window.addEventListener("hashchange", fromHash);
  return { open: (doc, id, o) => select(doc, id, o, true), fromHash, start: () => { renderList(); render(); showCur(); } };
})();

/* write */
function tokDiff(a, b) {
  let s = 0;
  while (s < a.length && s < b.length && a[s] === b[s]) s++;
  let e = 0;
  while (e < a.length - s && e < b.length - s && a[a.length - 1 - e] === b[b.length - 1 - e]) e++;
  const A = a.slice(s, a.length - e), Bt = b.slice(s, b.length - e), n = A.length, m = Bt.length;
  if (!n && !m) return [];
  if (!n || !m || n * m > 4e6) return [[s, s + n, s, s + m]];
  const Tt = new Uint16Array((n + 1) * (m + 1));
  for (let i = n - 1; i >= 0; i--) for (let j = m - 1; j >= 0; j--)
    Tt[i * (m + 1) + j] = A[i] === Bt[j] ? Tt[(i + 1) * (m + 1) + j + 1] + 1 : Math.max(Tt[(i + 1) * (m + 1) + j], Tt[i * (m + 1) + j + 1]);
  const hunks = [];
  let i = 0, j = 0, cur = null;
  while (i < n || j < m) {
    if (i < n && j < m && A[i] === Bt[j]) { if (cur) { hunks.push(cur); cur = null; } i++; j++; continue; }
    if (!cur) cur = [i, i, j, j];
    if (j < m && (i >= n || Tt[i * (m + 1) + j + 1] >= Tt[(i + 1) * (m + 1) + j])) { j++; cur[3] = j; }
    else { i++; cur[1] = i; }
  }
  if (cur) hunks.push(cur);
  return hunks.map(([a1, a2, b1, b2]) => [a1 + s, a2 + s, b1 + s, b2 + s]);
}
function billFor(id, orig, edited, title) {
  const a = orig.match(TOK) || [], b = edited.match(TOK) || [];
  const count = (s, q) => { let c = 0, i = s.indexOf(q); while (i >= 0) { c++; i = s.indexOf(q, i + 1); } return c; };
  const ws = t => /^\s+$/.test(t);
  const merged = [];
  for (const [L, R, Lb, Rb] of tokDiff(a, b)) {
    const p = merged[merged.length - 1];
    if (p && L <= p.R + 1) { p.R = R; p.Rb = Rb; } else merged.push({ L, R, Lb, Rb });
  }
  const lines = [];
  let cur = orig, prevR = 0;
  for (let k = 0; k < merged.length; k++) {
    const c = merged[k], next = merged[k + 1], lim = next ? next.L : a.length;
    const old = () => a.slice(c.L, c.R).join("");
    let side = 0;
    while ((!old().trim() || count(cur, old()) !== 1) && (c.L > prevR || c.R < lim)) {
      const canL = c.L > prevR, canR = c.R < lim;
      if ((side++ % 2 === 0 && canL) || !canR) { c.L--; c.Lb--; } else { c.R++; c.Rb++; }
    }
    while (c.L > prevR && ws(a[c.L])) { c.L--; c.Lb--; }
    while (c.R < lim && ws(a[c.R - 1])) { c.R++; c.Rb++; }
    if (count(cur, old()) !== 1 && next) { next.L = c.L; next.Lb = c.Lb; continue; }
    const o = old(), n = b.slice(c.Lb, c.Rb).join("");
    cur = cur.replace(o, () => n);
    prevR = c.R;
    lines.push(`  in ${leanId(id)} replace ${lstr(o)} with ${lstr(n)}`);
  }
  return lines.length ? `import AtaZan.Charter\nnamespace AtaZan\n\nbill MyBill ${lstr(title)} where\n${lines.join("\n")}\n\n#lint MyBill\n#test MyBill\n\nend AtaZan\n` : "";
}
function evalTest(t, text) {
  const q = t.quote || "";
  const between = (s, a, b) => { const i = s.indexOf(a); if (i < 0) return ""; const r = s.slice(i + a.length), j = r.indexOf(b); return j < 0 ? r : r.slice(0, j); };
  switch (t.kind) {
    case "says": return text.includes(q);
    case "not_says": return !text.includes(q);
    case "between_says": return text.includes(t.from || "") && between(text, t.from || "", t.to || "").includes(q);
    case "between_not_says": return text.includes(t.from || "") && !between(text, t.from || "", t.to || "").includes(q);
  }
  return null;
}
function write() {
  const sel = $("#w-unit"), ta = $("#w-text"), tests = D.tests;
  const artOf = t => String(t.article ?? "").replace(/^a/, "").replace(/_/g, "-");
  const per = {};
  for (const t of tests) per[artOf(t)] = (per[artOf(t)] || 0) + 1;
  let og = null, last;
  for (const u of T.ru.k26) {
    if (!og || u.sec !== last) { last = u.sec; og = h("optgroup", { label: u.sec ? `${secName(u.sec)}: ${secTitle("k26", u.sec)}` : "Preamble" }); sel.append(og); }
    og.append(h("option", { value: u.id }, unitTitle(u.id) + (per[u.id] ? ` (${plural(per[u.id], "test")})` : "")));
  }
  sel.value = "43";
  const para = (t, n) => { const m = t.match(new RegExp(`(?:^|\\n)${n}\\. [^]*?(?=\\n\\d+(?:-\\d+)?\\. |$)`)); return m ? m[0].trim() : null; };

  function procedure(u, txt) {
    const out = [h("h4", {}, "Procedure"), h("div", { class: "big" }, "Article 92: a nationwide referendum, called by the President."),
      h("p", {}, "The President decides to hold it on his own initiative or on that of the Kurultai, the Government or the Қазақстан Халық Кеңесі. More than half of all voters must take part. The change passes if more than half of those voting say yes in at least two thirds of the regions, the cities of republican significance and the capital."),
      h("p", {}, "Article 93: before the vote, the Constitutional Court must find that the change fits article 2(7) and article 43(5).")];
    if (u.id === "43") {
      const p1 = para(u.text, 1) !== para(txt, 1), has5 = /(^|\n)5\. Положения пункта 1 настоящей статьи неизменны\./.test(txt);
      if (p1 && has5) out.push(h("p", { style: "color:var(--del)" }, "Your text changes paragraph 1, and paragraph 5 says paragraph 1 is unchangeable. The Court check of article 93 stops this change."));
      else if (p1) out.push(h("p", {}, "Your text changes paragraph 1 and also removes paragraph 5, which was what made it unchangeable. #lint refuses the two together; in two separate referendums each would pass."));
      else if (!has5) out.push(h("p", {}, "Your text removes paragraph 5. Nothing in the Constitution says paragraph 5 itself may not change."));
    }
    if (u.id === "2" && para(u.text, 7) !== para(txt, 7)) out.push(h("p", {}, "Your text changes paragraph 7, which lists what is unchangeable. Nothing in the Constitution says paragraph 7 itself may not change."));
    return out;
  }
  function testsCard(u, txt) {
    const kk = T.kk ? T.kk.by.k26[u.id].text : null;
    const mine = tests.filter(t => artOf(t) === u.id).map(t => [t, /^k/i.test(t.lang || "") ? (kk == null ? true : evalTest(t, kk)) : evalTest(t, txt)]).sort((a, b) => a[1] - b[1]);
    const bad = mine.filter(r => !r[1]).length;
    return [h("h4", {}, "Tests"),
      h("div", { class: "big" }, !mine.length ? `None of the ${tests.length} tests looks at this article.` : bad ? `${bad} of the ${mine.length} tests on this article would no longer hold.` : `All ${mine.length} tests on this article still hold.`),
      h("p", {}, `A test is a sentence the Constitution says today, checked by Lean. There are ${tests.length}; the other ${tests.length - mine.length} look at other articles and do not change.`),
      mine.length ? h("ul", {}, mine.map(([t, ok]) => h("li", { class: ok ? null : "bad" }, h("span", { class: "mk" }, ok ? "✓" : "×"),
        h("div", {}, h("div", {}, t.doc), h("div", { class: "t" }, t.name), h("div", { class: "q", lang: /^k/i.test(t.lang || "") ? "kk" : "ru" },
          `${{ says: "Says", not_says: "Does not say", between_says: "Says, between two phrases,", between_not_says: "Does not say, between two phrases," }[t.kind] || t.kind} «${t.quote}»${/^k/i.test(t.lang || "") ? " (Kazakh text, not edited here)" : ""}`))))) : null].filter(Boolean);
  }
  function leanCard(u, txt) {
    const code = billFor(u.id, u.text, txt, `Amend ${unitTitle(u.id).toLowerCase()}`);
    if (!code) return [h("h4", {}, "In Lean"), h("p", {}, "Change the text on the left and your amendment appears here, written in the project's bill language.")];
    const n = code.split("\n").filter(l => l.startsWith("  in ")).length;
    const btn = h("button", { class: "btn tiny", type: "button", onclick: () => { navigator.clipboard && navigator.clipboard.writeText(code).then(() => { btn.textContent = "Copied"; setTimeout(() => (btn.textContent = "Copy"), 1400); }, () => {}); } }, "Copy");
    return [h("h4", {}, "In Lean"), btn,
      h("p", { style: "margin:0 0 12px" }, `${plural(n, "instruction")}. Each one quotes words that occur exactly once in the article, as Lean requires. #lint checks the bill against the Constitution's own amendment rules, and #test reruns every test against your version.`),
      h("pre", { class: "code wrap-code" }, code)];
  }
  function update() {
    const u = T.ru.by.k26[sel.value], txt = ta.value.replace(/\r/g, "");
    const A = (u.text.match(WORD) || []).length, B = (txt.match(WORD) || []).length;
    $("#w-stat").textContent = u.text === txt ? `${fmt(A)} words, unchanged` : B === A ? `${fmt(B)} words, edited` : `${fmt(B)} words (${B > A ? "+" : "−"}${Math.abs(B - A)})`;
    $("#w-proc").replaceChildren(...procedure(u, txt));
    $("#w-tests").replaceChildren(...testsCard(u, txt));
    $("#w-lean").replaceChildren(...leanCard(u, txt));
  }
  const reset = () => { ta.value = T.ru.by.k26[sel.value].text; update(); };
  sel.addEventListener("change", reset);
  $("#w-reset").addEventListener("click", reset);
  ta.addEventListener("input", debounce(update, 150));
  reset();
  lang("kk").then(update, () => {});
}

/* proofs */
function md(t) { return esc(t).replace(/`([^`]+)`/g, '<code class="m">$1</code>'); }
function proofs(Th) {
  const files = new Map();
  for (const t of Th) { if (!files.has(t.f)) files.set(t.f, []); files.get(t.f).push(t); }
  THM = new Set(Th.map(t => anchor("thm", t.f, t.n)));
  FILES = new Set([...files.keys()].map(f => anchor("file", f)));
  const find = $("#pf-find"), KIND = { cite: "citation", test: "test", bill: "bill" };
  function render() {
    const q = find.value.trim().toLowerCase(), kids = [];
    let n = 0;
    for (const [f, ts] of files) {
      const hit = ts.filter(t => !q || (t.n + " " + (t.d || "") + " " + (t.s || "") + " " + f).toLowerCase().includes(q));
      if (!hit.length) continue;
      n += hit.length;
      kids.push(h("div", { class: "pf-file", id: anchor("file", f) }, h("h4", {}, h("a", { href: `${D.source}/blob/main/${f}` }, f), h("span", { class: "muted small" }, hit.length)),
        hit.map(t => h("div", { class: "pf-row", id: anchor("thm", t.f, t.n) }, h("div", {}, h("code", {}, t.n), KIND[t.k] ? h("span", { class: "pill" }, KIND[t.k]) : null),
          h("div", {}, t.d ? h("span", { html: md(t.d) }) : null, t.s ? h("div", { class: "says", lang: "ru" }, `«${t.s}»`) : null, !t.d && !t.s ? h("span", { class: "faint" }, /_ok$/.test(t.n) ? "Every entry in this list passes its check." : "No description.") : null)))));
    }
    $("#pf-count").textContent = q ? `${n} of ${Th.length}` : `${Th.length} theorems, tests, citations and bills in ${files.size} files · 0 sorry`;
    $("#pf-list").replaceChildren(...(kids.length ? kids : [h("p", { class: "muted", style: "margin-top:16px" }, "No theorem matches.")]));
  }
  find.addEventListener("input", render);
  render();
}

/* limits and footer */
function limits() {
  const st = D.stats;
  $("#limits").replaceChildren(h("h2", { class: "sec-title" }, "Limits and sources"), h("div", { class: "cols" },
    h("div", {}, h("h3", {}, "What is proved, and what is not"),
      h("p", {}, "Lean proves that the edits replay from the first text to the last, that each quoted passage stands where it is said to stand, that the tests hold of the 2026 text, and the theorems named under each finding."),
      h("p", {}, "It does not prove what the words mean, or how a court would read them. A citation shows that words are there. Which office a rule belongs to is a reading, not a proof."),
      h("p", {}, "It does not prove that adilet’s redactions are the law as it was. They are compared with the amending laws, and the finding above lists where the two disagree."),
      h("p", {}, `Lean counts ${fmt(st.proved)} theorems in the project, because it also counts the helper lemmas it generates for the ${fmt(st.theorems)} listed above. An audit checks every one of them and finds no axiom beyond Lean's three standard ones.`),
      h("p", {}, "This is not an official text and not legal advice. It states what the texts say and what the checks show, and takes no side on the questions they raise.")),
    h("div", {}, h("h3", {}, "The texts"),
      h("p", {}, "All texts come from ", h("a", { href: "https://adilet.zan.kz" }, "adilet.zan.kz"), ", the state register of legal acts: the ", h("a", { href: adilet("K950001000_") }, "Constitution of 30 August 1995"), " in its nine redactions, the ", h("a", { href: adilet("K2600000000") }, "Constitution of 2026"),
        ", and the amending laws: ", D.acts.map((a, i) => [i ? ", " : "", h("a", { href: adilet(a.ngr) }, shortDay(a.day))]), ". The Court’s reading of the four words is its ", h("a", { href: adilet("S2600000089") }, "normative resolution of 7 July 2026"), "."),
      h("p", {}, "Footnotes and editorial notes are removed. Each paragraph is one line, runs of spaces are one space, and Latin letters that stand in for Kazakh ones are mapped to Cyrillic."),
      h("p", {}, "adilet holds the Kazakh text of the 1995 Constitution only from the 1998 redaction, so the Kazakh history starts on 7 October 1998. The English text is adilet’s unofficial translation, shown for reading only."),
      h("p", {}, "Dates are the days a redaction took effect on adilet. The law adopted at the June 2022 referendum changed the text twice: on 8 June 2022 and, for its deferred parts, on 1 January 2023."))));
  $("#foot").replaceChildren(h("span", {}, "Atazanlean. Not an official text and not legal advice."),
    h("span", {}, `Data built ${fmtDay(D.built)} · `, h("a", { href: D.source }, "Source on GitHub")));
}

/* start */
(() => {
  const m = D.source.match(/github\.com\/([^/]+\/[^/#?]+)/);
  fetch("https://api.github.com/repos/" + m[1]).then(r => (r.ok ? r.json() : null)).then(j => {
    if (j && j.stargazers_count != null) { const b = $("#stars"); b.textContent = fmt(j.stargazers_count); b.hidden = false; }
  }).catch(() => {});
})();
$("#theme").addEventListener("click", () => {
  const t = document.documentElement.dataset.theme === "light" ? "dark" : "light";
  document.documentElement.dataset.theme = t;
  try { localStorage.setItem("theme", t); } catch (e) {}
  hero.redraw();
});
limits();
lang("ru").then(() => {
  hero.layout();
  if (document.fonts && document.fonts.ready) document.fonts.ready.then(() => hero.layout());
  if (CARD) return;
  claim(); findings(); renderFigs(); how(); explore.start(); write();
  window.addEventListener("resize", debounce(() => renderFigs(), 150));
  if (problems.length) console.warn(problems);
  let moved = false;
  for (const ev of ["wheel", "touchstart", "keydown", "pointerdown"]) window.addEventListener(ev, () => { moved = true; }, { passive: true, once: true });
  const toHash = () => {
    if (moved || location.hash.length < 2 || /^#art/.test(location.hash)) return;
    const el = document.getElementById(decodeURIComponent(location.hash.slice(1)));
    if (el) el.scrollIntoView();
  };
  if (!explore.fromHash()) toHash();
  load("powers").then(p => { P = p; findings(); renderFigs(); toHash(); }).catch(() => {});
  load("theorems").then(t => { proofs(t); findings(); renderFigs(); toHash(); }).catch(() => {});
}).catch(err => { $("#hero-note").textContent = "The page could not load its data. " + (err.message || err); });
})();
