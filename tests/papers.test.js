// Exam papers: every answer worked out a second way. The private past paper is included when its file is there.
try { require('../js/past-paper.js'); } catch (e) { if (e.code !== 'MODULE_NOT_FOUND') throw e; }
const L = require('../js/logic.js'), M = require('../js/maths.js'), P = require('../js/problems.js'), { PAPERS, gradePart, canon, can, cycles, LET } = require('../js/problems-papers.js');
const { Rel, Graph } = M;
let ok = 0, bad = 0;
const t = (name, x) => { if (x) ok++; else { bad++; console.log('FAILED', name); } };
const mark = (p, st) => gradePart(p, st, P.gradeField), letters = p => p.a.map(i => LET[i]).join('');
// An answer that should get full marks.
const model = p => ({ let: () => ({ s: p.a.slice() }), eq: () => ({ t: p.p.sol }), ind: () => ({ v: p.p.fields.map(f => (f.kind === 'chain' ? p.p.chainSol.join('\n') : String(f.a))) }), work: () => ({ v: p.why.replace(/[−×]/g, x => ({ '−': '-', '×': '*' }[x])).match(/[^:]*$/)[0].replace(/\.$/, '').split('=').slice(-2).join('=') }), expr: () => ({ v: p.fields.map(f => f.a) }), sketch: () => ({ gs: p.a.map(e => e.slice()) }), arrows: () => ({ es: p.a.slice() }), mats: () => ({ ms: p.fields.map(f => f.a.map(r => r.slice())) }) }[p.k]());

/* every paper */
const range = n => Array.from({ length: n }, (_, i) => i);
const fact = n => (n < 2 ? 1 : n * fact(n - 1));
for (const p of PAPERS) {
  t(`${p.id} totals 86`, p.max === 86);
  p.qs.forEach((q, i) => {
    const at = `${p.id} Q${i + 1}`;
    t(`${at} marks add up`, q.parts.reduce((a, x) => a + x.max, 0) === q.max);
    t(`${at} options differ`, new Set(q.opts || []).size === (q.opts || []).length);
    q.parts.forEach((x, j) => {
      const id = `${at} part ${j + 1}`, g = mark(x, model(x));
      t(`${id} model answer gets ${x.max}, not ${g.m} (${g.msg})`, g.m === x.max && g.ok);
      t(`${id} blank gets 0`, mark(x, {}).m === 0);
      if (x.k === 'let') {
        t(`${id} has an answer`, x.a.length > 0 && (q.multi || x.a.length === 1));
        const all = mark(x, { s: range(q.opts.length) }); if (x.a.length < q.opts.length) t(`${id} ticking everything is not full marks`, all.m < x.max);
        if (x.a.length > 1) t(`${id} one missing costs one`, mark(x, { s: x.a.slice(1) }).m === Math.max(0, x.max - 1));
        for (const m of (x.why || '').matchAll(/\(([a-h])\) (?:is the sentence|is its contra|says the same|is the same)/g)) if (!/\(a\) is the converse, and \(f\) is the same/.test(x.why)) t(`${id} explanation names an answer (${m[1]})`, letters(x).includes(m[1]));
        for (const m of (x.why || '').matchAll(/\(([a-h])\) is the converse/g)) t(`${id} the converse is not an answer`, !letters(x).includes(m[1]));
      }
      if (x.k === 'eq') { const r = L.checkEq(x.p.sol, { start: L.parse(x.p.a), goal: L.parse(x.p.b), mode: 'prop', extra: true }); t(`${id} proof`, r.done); t(`${id} needs 4 steps`, x.p.sol.split('\n').length === 5); t(`${id} half a proof`, mark(x, { t: x.p.sol.split('\n').slice(0, 3).join('\n') }).m === 4); }
      if (x.k === 'ind') { // the sum itself, for the first few n
        const chain = x.p.fields[5], term = M.parseNum(x.p.fields[3].a, ['k']), sum = M.parseNum(x.p.fields[2].a, ['k']); let s = term({ k: 0 });
        for (let k = 1; k < 8; k++) { t(`${id} formula at n = ${k}`, M.near(s, sum({ k }))); s += term({ k }); }
        t(`${id} base case`, x.p.fields[0].a === x.p.fields[1].a && chain.kind === 'chain');
        const shown = x.t.match(/that ([\d + ]+) \+ …/)[1].split('+').map(Number); t(`${id} terms shown`, shown.every((v, i) => v === term({ k: i })));
      }
      if (x.k === 'work') { t(`${id} answer alone loses a mark`, mark(x, { v: String(x.a) }).m === x.max - 1); t(`${id} wrong`, mark(x, { v: '7*3 = 21' }).m === 0); }
      if (x.k === 'expr') { // compose the printed functions
        const f = Object.fromEntries([...x.t.matchAll(/([fgh])\(x\) = (.+?)(?=, g\(|, h\(| and h\(|\. Write)/g)].map(m => [m[1], M.parseNum(m[2].replace('²', '^2').replace('−', '-'), ['x'])]));
        x.fields.forEach(d => { const fs = d.label.match(/[fgh]/g), a = M.parseNum(d.a, ['x']); t(`${id} ${d.label}`, [-3, -1, 0, 2, 5].every(v => M.near(a({ x: v }), fs.reduceRight((y, n) => f[n]({ x: y }), v)))); const shown = M.parseNum(d.how.split(' = ').pop().replace(/²/g, '^2').replace(/−/g, '-'), ['x']); t(`${id} ${d.label} as printed`, [-3, 0, 2, 5].every(v => M.near(shown({ x: v }), a({ x: v })))); });
      }
      if (x.k === 'sketch') { t(`${id} answers differ`, new Set(x.a.map(e => canon(x.n, e))).size === x.a.length); t(`${id} a repeat costs a mark`, mark(x, { gs: x.a.concat([x.a[0]]) }).m === 3); t(`${id} has 4`, x.a.length === 4); }
      if (x.k === 'arrows') { t(`${id} one missing`, mark(x, { es: x.a.slice(1) }).m === 1); }
      if (x.k === 'mats') { // reachability by walking
        const R = q.parts[4].a, X = x.X, go = a => { const s = new Set(), w = [a]; while (w.length) { const u = w.pop(); R.forEach(([p, q]) => { if (p === u && !s.has(q)) { s.add(q); w.push(q); } }); } return s; };
        t(`${id} closure`, X.every((a, i) => X.every((b, j) => x.fields[1].a[i][j] === +go(a).has(b)))); t(`${id} closure adds something`, q.parts[6].a.length > R.length);
        t(`${id} same as the sketch`, JSON.stringify(Rel.matrix(q.parts[6].a, X)) === JSON.stringify(x.fields[1].a));
        t(`${id} one wrong cell`, mark(x, { ms: x.fields.map((f, k) => f.a.map((r, i) => r.map((v, j) => (k === 1 && i === 0 && j === 0 ? 1 - v : v)))) }).m === 2);
      }
    });
    if (q.fig) { // count cycles as sequences of vertices, by trying every one
      const { n, es, pos } = q.fig; let c = 0; const go = w => { if (w.length > 2 && Graph.has(es, w[w.length - 1], w[0])) c++; range(n).forEach(v => { if (!w.includes(v) && Graph.has(es, w[w.length - 1], v)) go(w.concat(v)); }); }; range(n).forEach(v => go([v]));
      t(`${at} cycles`, q.parts[3].v === c); t(`${at} order, size, diameter`, q.parts[0].v === n && q.parts[1].v === es.length && q.parts[2].v === Graph.diameter(n, es));
      es.forEach(([a, b]) => pos.forEach((z, v) => { if (v === a || v === b) return; const [px, py] = pos[a], dx = pos[b][0] - px, dy = pos[b][1] - py, k = Math.max(0, Math.min(1, ((z[0] - px) * dx + (z[1] - py) * dy) / (dx * dx + dy * dy))); t(`${at} the edge ${a + 1}–${b + 1} stays clear of ${v + 1}`, Math.hypot(z[0] - px - k * dx, z[1] - py - k * dy) > 28); }));
      t(`${at} figure fits`, pos.every(([x, y]) => x > 24 && x < 416 && y > 24 && y < 316));
    }
  });
}

/* what a total relation can be, by trying every one on small sets */
for (const fn of [0, 1]) for (let x = 1; x <= 3; x++) for (let z = 1; z <= 3; z++) {
  const A = range(x), B = range(z), cell = A.flatMap(a => B.map(b => [a, b])), seen = [0, 0, 0, 0];
  for (let b = 0; b < 1 << cell.length; b++) { const R = cell.filter((_, i) => (b >> i) & 1); if (!Rel.totalOn(R, A) || (fn && !Rel.functional(R, A))) continue; const f = Rel.functional(R, A), i = Rel.injective(R, B), s = Rel.surjective(R, B); [f, i, s, f && i && s].forEach((v, k) => { if (v) seen[k] = 1; }); }
  t(`total ${fn ? 'functions' : 'relations'} ${x} to ${z}`, can(x, z, 0, fn).map(Number).join() === seen.join());
  for (let y = 1; y <= 3; y++) {
    const C = range(y), rels = (X, Y) => { const c = X.flatMap(a => Y.map(b => [a, b])), out = []; for (let b = 0; b < 1 << c.length; b++) { const R = c.filter((_, i) => (b >> i) & 1); if (Rel.totalOn(R, X) && (!fn || Rel.functional(R, X))) out.push(R); } return out; }, s2 = [0, 0, 0, 0];
    if (x * y > 6 || y * z > 6) continue;
    for (const R of rels(A, C)) for (const S of rels(C, B)) { const T = A.flatMap(a => B.filter(b => R.some(p => p[0] === a && S.some(q => q[0] === p[1] && q[1] === b))).map(b => [a, b])), f = Rel.functional(T, A), i = Rel.injective(T, B), s = Rel.surjective(T, B); [f, i, s, f && i && s].forEach((v, k) => { if (v) s2[k] = 1; }); }
    t(`composed ${x} to ${y} to ${z}${fn ? ', functions' : ''}`, can(x, z, y, fn).map(Number).join() === s2.join());
  }
}
/* the counting answers, by listing */
const words = (n, r, rep) => (r === 0 ? 1 : (rep ? n * words(n, r - 1, rep) : n * words(n - 1, r - 1, rep))), C = (n, r) => fact(n) / fact(r) / fact(n - r), CR = (n, r) => C(n + r - 1, r);
const Q3 = { x1: [C(7, 3), C(7, 4), 49, CR(4, 2), words(7, 3), words(4, 2), 210 * 12], x2: [C(6, 2), 32, 216, CR(5, 2), words(6, 2), words(5, 3), 30 * 60], x3: [C(9, 2), C(9, 7), 81, CR(3, 4), words(9, 3), words(3, 3), 504 * 6], x4: [C(10, 3), 100, C(6, 3), C(10, 7), words(10, 4), words(6, 2), 5040 * 30], x5: [CR(5, 3), 20, 64, C(5, 2), words(5, 2, 1), words(4, 3), 25 * 24] };
for (const p of PAPERS) if (Q3[p.id]) p.qs[2].parts.forEach((x, j) => t(`${p.id} Q3 part ${j + 1}`, (x.k === 'let' ? +p.qs[2].opts[x.a[0]] : x.a) === Q3[p.id][j]));

console.log(`${ok} passed, ${bad} failed`);
process.exit(bad ? 1 : 0);
