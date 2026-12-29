// Small helpers for building the page. Text always goes in as text, never as markup.
const h = (tag, props, ...kids) => {
  const e = document.createElement(tag);
  for (const k in props || {}) {
    const v = props[k];
    if (v == null || v === false) continue;
    if (k.startsWith('on')) e.addEventListener(k.slice(2), v);
    else if (k === 'class') e.className = v;
    else if (k === 'value') e.value = v;
    else e.setAttribute(k, v === true ? '' : v);
  }
  e.append(...kids.flat(9).filter(x => x != null && x !== false).flatMap(x => (typeof x === 'string' && x.includes('∁') ? raise(x) : [x])));
  return e;
};
// A∁ gets a small raised ∁, so that it can’t be read as the letter C.
const raise = t => t.split(/(?<=[\p{L})}∅])(∁)/u).map(x => { if (x !== '∁' || t === '∁') return x; const u = document.createElement('sup'); u.textContent = x; return u; });
const s = (tag, attrs, ...kids) => {
  const e = document.createElementNS('http://www.w3.org/2000/svg', tag);
  for (const k in attrs || {}) if (k.startsWith('on')) e.addEventListener(k.slice(2), attrs[k]); else if (attrs[k] != null) e.setAttribute(k, attrs[k]);
  e.append(...kids.flat(9).filter(x => x != null && x !== false));
  return e;
};
const math = t => h('span', { class: 'math' }, t);
const press = (b, on) => b.setAttribute('aria-pressed', on ? 'true' : 'false');
const uid = (n => () => 'f' + ++n)(0);

// es: edges as pairs of indexes. w: weights. dir: edges are arrows.
// Vertices on a circle, or in rows by rank for Hasse diagrams.
function layout(n, ranks) {
  if (!ranks) return Array.from({ length: n }, (_, i) => { const a = -Math.PI / 2 + (2 * Math.PI * i) / n; return [220 + 135 * Math.cos(a), 170 + 130 * Math.sin(a)]; });
  const top = Math.max(...ranks), rows = {}, pos = [];
  ranks.forEach((r, i) => (rows[r] = rows[r] || []).push(i));
  for (const r in rows) rows[r].forEach((v, j) => { pos[v] = [220 + (j - (rows[r].length - 1) / 2) * Math.min(120, 340 / rows[r].length) + (r % 2 ? 14 : 0), 300 - (r * 260) / Math.max(1, top)]; });
  return pos;
}
const letter = i => String.fromCharCode(65 + i);
// Where to write each weight: the point on its edge that is farthest from other edges, vertices and labels.
function weightSpots(P, es) {
  const gap = ([x, y], [px, py], [qx, qy]) => { const dx = qx - px, dy = qy - py, t = Math.max(0, Math.min(1, ((x - px) * dx + (y - py) * dy) / (dx * dx + dy * dy))); return Math.hypot(x - px - t * dx, y - py - t * dy); };
  const at = [];
  es.forEach(([a, b], i) => {
    let best = null, top = -1;
    for (let k = 4; k <= 16; k++) {
      const t = k / 20, p = [P[a][0] + (P[b][0] - P[a][0]) * t, P[a][1] + (P[b][1] - P[a][1]) * t];
      const room = Math.min(...es.map((e, j) => (j === i ? 60 : gap(p, P[e[0]], P[e[1]]))), ...P.map(v => Math.hypot(p[0] - v[0], p[1] - v[1]) - 18), ...at.map(q => Math.hypot(p[0] - q[0], p[1] - q[1]) - 6), 60) - Math.abs(t - 0.5) * 6;
      if (room > top) { top = room; best = p; }
    }
    at.push(best);
  });
  return at;
}
function drawGraph({ n, es, labels, ranks, pos, onv, onv2, one, cls = () => '', ecls = () => '', name = 'Graph', w, dir }) {
  const P = pos || layout(n, ranks), lab = i => (labels ? labels[i] : letter(i)), id = uid(), edge = i => lab(es[i][0]) + (dir ? ' to ' : '–') + lab(es[i][1]) + (w ? `, weight ${w[i]}` : '');
  return s('svg', { class: 'g', viewBox: '0 0 440 340', role: onv || one ? 'group' : 'img', 'aria-label': `${name} with edges ${es.map((_, i) => edge(i)).join('; ') || 'none'}` },
    dir && s('defs', null, s('marker', { id, viewBox: '0 0 10 10', refX: 9, refY: 5, markerWidth: 6, markerHeight: 6, orient: 'auto' }, s('path', { d: 'M0 0L10 5L0 10z', fill: 'context-stroke' }))),
    es.map(([a, b], i) => {
      const at = { x1: P[a][0], y1: P[a][1], x2: P[b][0], y2: P[b][1] };
      if (dir) { const l = Math.hypot(at.x2 - at.x1, at.y2 - at.y1); at.x2 -= ((at.x2 - at.x1) / l) * 22; at.y2 -= ((at.y2 - at.y1) / l) * 22; at['marker-end'] = `url(#${id})`; }
      return [one && s('line', { ...at, class: 'hit', tabindex: 0, role: 'button', 'aria-label': `Edge ${edge(i)}`, onclick: () => one(i), onkeydown: e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); one(i); } } }), s('line', { ...at, class: 'e ' + ecls(i), 'pointer-events': 'none' })].filter(Boolean);
    }),
    w && weightSpots(P, es).map(([x, y], i) => s('text', { class: 'w', x, y, 'pointer-events': 'none' }, String(w[i]))),
    P.map(([x, y], i) => s('g', { class: `v ${onv ? 'act' : ''} ${cls(i)}`, ...(onv ? { tabindex: 0, role: 'button', 'data-v': i, 'aria-label': `Vertex ${lab(i)}`, onclick: () => onv(i), onkeydown: e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); onv(i); } } } : {}) },
      s('circle', { cx: x, cy: y, r: 20 }), s('text', { x, y }, lab(i)))));
}
// A relation as dots and arrows; mark lists elements to fill in, hot lists arrows to show in colour, onv makes the dots clickable.
function drawRel({ X, R, mark = [], pos, onv, hot = [] }) {
  const P = pos || layout(X.length), id = uid(), at = a => P[X.indexOf(a)], r = 20;
  const has = (a, b) => R.some(p => p[0] === a && p[1] === b);
  return s('svg', { class: 'g', viewBox: '0 0 440 340', role: onv ? 'group' : 'img', 'aria-label': `Relation with pairs ${R.map(p => `(${p})`).join(' ') || 'none'}` },
    s('defs', null, s('marker', { id, viewBox: '0 0 10 10', refX: 9, refY: 5, markerWidth: 6, markerHeight: 6, orient: 'auto-start-reverse' }, s('path', { d: 'M0 0L10 5L0 10z', fill: 'context-stroke' }))),
    R.map(([a, b]) => {
      const [x, y] = at(a), [u, v] = at(b), cl = 'e' + (hot.some(p => p[0] === a && p[1] === b) ? ' new' : '');
      if (a === b) { const dx = x - 220, dy = y - 170, l = Math.hypot(dx, dy) || 1, ox = dx / l, oy = dy / l, t = 0.5; const p1 = [x + r * (ox * Math.cos(t) - oy * Math.sin(t)), y + r * (oy * Math.cos(t) + ox * Math.sin(t))], p2 = [x + r * (ox * Math.cos(t) + oy * Math.sin(t)), y + r * (oy * Math.cos(t) - ox * Math.sin(t))]; return s('path', { class: cl, d: `M${p1}A13 13 0 1 0 ${p2}`, 'marker-end': `url(#${id})` }); }
      const dx = u - x, dy = v - y, l = Math.hypot(dx, dy), nx = -dy / l, ny = dx / l, bend = has(b, a) ? 22 : 0, cx = (x + u) / 2 + nx * bend * 2, cy = (y + v) / 2 + ny * bend * 2;
      const cut = (px, py) => { const ex = cx - px, ey = cy - py, m = Math.hypot(ex, ey) || 1; return [px + (ex / m) * (r + 2), py + (ey / m) * (r + 2)]; };
      return s('path', { class: cl, d: `M${cut(x, y)}Q${cx} ${cy} ${cut(u, v)}`, 'marker-end': `url(#${id})` });
    }),
    X.map(a => s('g', { class: 'v' + (mark.includes(a) ? ' on' : '') + (onv ? ' act' : ''), ...(onv ? { tabindex: 0, role: 'button', 'data-v': a, 'aria-label': `Vertex ${a}`, onclick: () => onv(a), onkeydown: e => { if (e.key === 'Enter' || e.key === ' ') { e.preventDefault(); onv(a); } } } : {}) }, s('circle', { cx: at(a)[0], cy: at(a)[1], r }), s('text', { x: at(a)[0], y: at(a)[1] }, String(a)))));
}
