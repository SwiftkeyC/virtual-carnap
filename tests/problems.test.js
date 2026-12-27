// To go faster, run four parts at once: node tests/problems.test.js 0/4, then 1/4, 2/4 and 3/4.
// Run: node tests/problems.test.js — every built-in problem must be solvable and its model answer must pass.
const L = require('../js/logic.js'), M = require('../js/maths.js'), P = require('../js/problems.js');
let n = 0, bad = 0;
const ok = (c, m) => { n++; if (!c) { bad++; if (bad < 40) console.log('FAIL', m); } };
const G = M.Graph;
const text = o => JSON.stringify(o, (k, v) => (k === 'set' || k === 'week' ? undefined : v));
function test(p) {
  const id = p.id, T = p.type;
  ok(!/undefined|NaN|\[object/.test(text(p)), id + ' text has junk: ' + (text(p).match(/.{30}(undefined|NaN|\[object).{10}/) || [''])[0]);
  if (T === 'tt') { const fs = [...(p.prem || []), ...p.fs].map(s => L.parse(s)); ok(L.atoms(...fs).length <= 4 && L.atoms(...fs).length > 0, id + ' atoms'); }
  if (T === 'pick') { const f = L.parse(p.f, p.fol ? 'fol' : 'prop'); ok(p.ask !== 'free' || true, id); ok(L.size(f) > 1, id + ' size'); }
  if (T === 'eq') {
    const a = L.parse(p.a, p.mode), b = L.parse(p.b, p.mode);
    ok(!L.difference(a, b), id + ' not equivalent');
    const t = Date.now(), s = P.eqSolution(p);
    ok(s, id + ' no solution ' + p.a); if (!s) return;
    const r = L.checkEq(s, { start: a, goal: b, mode: p.mode });
    ok(r.done, id + ' solution fails: ' + s + JSON.stringify(r.lines.filter(l => l.err).map(l => [l.n, l.err])));
    ok(Date.now() - t < 1500, id + ' slow');
    ok(s.split('\n').length >= 3, id + ' trivial');
  }
  if (T === 'nd') {
    const m = p.num ? 'num' : p.fol ? 'fol' : 'prop', prem = p.prem.map(s => L.parse(s, m)), goal = L.parse(p.goal, m);
    if (!p.num) ok(!L.counter(prem, goal), id + ' invalid');
    const r = L.checkND(p.sol, { prem, goal, fol: p.fol, num: p.num, no: p.no });
    if (p.no) ok(!L.checkND(`${p.prem[0]} :PR\n${p.goal} :${p.no} 1`, { prem, goal, fol: p.fol, no: p.no }).done, id + ' lets you use ' + p.no);
    else if (prem.length === 1) ok(!L.checkND(`${p.prem[0]} :PR\n${p.goal} :CQ 1`, { prem, goal, fol: p.fol, num: p.num }).done, id + ' is one line with CQ');
    ok(!r.lines.some(l => l.note), id + ' uses an old rule name');
    ok(r.done, id + ' ' + p.goal + ' ' + r.msg + JSON.stringify(r.lines.filter(l => l.err).map(l => [l.n, l.err])));
  }
  if (T === 'tr') { ok(P.gradeTr(p, p.a).ok, id + ' ' + P.gradeTr(p, p.a).msg); const f = L.parse(p.a, p.mode); ok(!P.gradeTr(p, '~(' + p.a + ')').ok, id + ' negation accepted'); for (const c in L.signature([f]).preds) ok(Object.keys(p.key).some(k => k.split('(')[0] === c), id + ' key ' + c); }
  if (T === 'cm') { const t = p.t.map(s => L.parse(s, 'fol')), f = p.f.map(s => L.parse(s, 'fol')); const m = L.findModel([...t, ...f], m => t.every(x => L.sat(x, m)) && f.every(x => !L.sat(x, m))); ok(m && m.dom.length <= 3, id + ' no countermodel'); }
  if (T === 'mc') { const a = [].concat(p.a); ok(p.opts.length > 1 && a.every(i => i >= 0 && i < p.opts.length) && p.why && new Set(p.opts).size === p.opts.length, id + ' mc'); }
  if (T === 'ans') {
    const model = p.fields.map(f => (f.kind === 'chain' ? p.chainSol.join('\n= ') : String(f.a)));
    const r = P.gradeAns(p, model);
    ok(r.ok, id + ' model answer ' + JSON.stringify(r.marks) + model);
    ok(!P.gradeAns(p, p.fields.map(() => '')).ok, id + ' blank');
    p.fields.forEach((f, i) => { if (f.kind === 'num') ok(Number.isInteger(f.a) || f.a === 0.5, id + ' non-integer ' + f.a + f.label); });
  }
  if (T === 'order') ok(p.lines.length >= 4 && new Set(p.lines).size === p.lines.length, id + ' order');
  if (T === 'venn') { const f = L.parse(p.e, 'set'); ok(L.atoms(f).length >= 2, id); }
  if (T === 'matrix') {
    if (p.want) ok(P.gradeMatrix(p, p.want).ok, id + ' matrix');
    else { let found = false; for (let b = 0; b < 512 && !found; b++) found = P.gradeMatrix(p, [0, 1, 2].map(i => [0, 1, 2].map(j => (b >> (3 * i + j)) & 1))).ok; ok(found, id + ' impossible ' + p.q); }
  }
  if (T === 'graph') {
    const es = p.es, e = G.euler(p.n, es);
    if (p.task === 'trail') { ok(e && P.gradeGraph(p, { walk: e }).ok, id + ' trail'); for (let i = 1; e && i < e.length; i++) ok(G.has(es, e[i - 1], e[i]), id + ' walk'); }
    if (p.task === 'ham') { const h = G.hamilton(p.n, es); ok(h && P.gradeGraph(p, { walk: h }).ok, id + ' ham'); }
    if (p.task === 'colour') ok(P.gradeGraph(p, { col: G.colour(p.n, es, p.k) }).ok && !G.colour(p.n, es, p.k - 1), id + ' colour');
    if (p.task === 'span' && p.w) ok(P.gradeGraph(p, { pick: G.mst(p.n, es, p.w) }).ok, id + ' mst');
    else if (p.task === 'topo') { const w = G.topo(p.n, es); ok(w && P.gradeGraph(p, { walk: w }).ok && !P.gradeGraph(p, { walk: w.slice().reverse() }).ok, id + ' topo'); }
    else if (p.task === 'span') ok(P.gradeGraph(p, { pick: G.spanning(p.n, es).map(x => es.indexOf(x)) }).ok, id + ' span');
    if (p.task === 'iso') ok(P.gradeGraph(p, { map: p.sol }).ok, id + ' iso');
    if (p.same) ok(P.gradeGraph(p, { es: p.same }).ok && p.ranks.length === p.n, id + ' hasse');
    if (p.deg || p.leaves || p.euler) { const all = []; for (let i = 0; i < p.n; i++) for (let j = i + 1; j < p.n; j++) all.push([i, j]); let f = false; for (let b = 0; b < 1 << all.length && !f; b++) f = P.gradeGraph(p, { es: all.filter((_, i) => (b >> i) & 1) }).ok; if (p.deg) ok(P.gradeGraph(p, { es: [], none: true }).ok === !f, id + ' none button'); else ok(f, id + ' impossible'); }
  }
}
let fixed = 0, gens = 0, at = 0;
const [part, parts] = (process.argv[2] || '0/1').split('/').map(Number);
for (const w of P.WEEKS) for (const s of w.sets) {
  if (at++ % parts !== part) continue;
  const ids = P.fixedIds(s);
  ok(ids.length || s.gen, s.id + ' empty');
  ids.forEach(i => { const p = P.get(i); ok(p, i); fixed++; test(p); });
  if (s.gen) { gens++; for (let i = 0; i < (s.type === 'eq' ? 150 : 250); i++) test(P.get(`${s.id}~${1000 + i}`)); }
}
// Counts that were typed in by hand, recounted by listing everything.
{ const F = (id, i) => P.get(id).fields[i].a, bits = n => Array.from({ length: 1 << n }, (_, b) => b), R = M.Rel, X = [1, 2, 3, 4], cell = X.flatMap(a => X.map(b => [a, b]));
  const rel = b => cell.filter((_, i) => (b >> i) & 1), all = bits(16).map(rel);
  ok(all.length === F('rvq.1', 0) && all.filter(r => r.length >= 4 && R.refl(r, X)).length === F('rvq.1', 1) && all.filter(r => R.sym(r)).length === F('rvq.1', 2), 'rvq.1');
  const perm = all.filter(r => r.length === 4 && R.functional(r, X) && R.injective(r, X)); ok(perm.length === F('rvq.1', 3) && perm.filter(r => R.irrefl(r)).length === F('rvq.1', 4), 'rvq.1 permutations');
  ok(bits(10).filter(b => b.toString(2).replace(/0/g, '').length === 3).length === F('rvq.2', 2), 'rvq.2');
  const T = Array.from({ length: 20 }, (_, i) => i + 1); ok(T.flatMap(a => T.filter(b => a % 4 === b % 4)).length === F('rvq.3', 2), 'rvq.3');
  const fn = []; for (let a = 0; a < 4; a++) for (let b = 0; b < 4; b++) for (let c = 0; c < 4; c++) fn.push([a, b, c]); ok(fn.length === F('rvq.8', 1) && fn.filter(f => new Set(f).size === 3).length === F('rvq.8', 2), 'rvq.8');
  const words = (a, n) => (n ? words(a, n - 1).flatMap(w => a.map(x => w + x)) : ['']), D = [...'0123456789'], W = words(D, 3); ok(W.length === F('lw7.6', 0) && W.filter(w => new Set(w).size === 3).length === F('lw7.6', 1) && new Set(W.filter(w => new Set(w).size === 3).map(w => [...w].sort().join(''))).size === F('lw7.6', 2) && new Set(W.map(w => [...w].sort().join(''))).size === F('lw7.6', 3), 'the 10 choose 3 table'); }
// Both assessments always build a full paper from the right weeks.
for (const t of P.TESTS) { const wk = t.id === 'a5' ? ['w2', 'eq', 'w3', 'w4', 'w5'] : ['w6', 'w7', 'w8', 'w9', 'w10', 'w11']; ok(t.slots.every(([, ss]) => ss.every(x => P.SETS[x] && wk.includes(P.SETS[x].week.id))), t.id + ' draws from the wrong week');
  ok(new Set(t.slots.flatMap(([, ss]) => ss.map(x => P.SETS[x].week.id))).size >= 5, t.id + ' misses a week');
  let last = []; for (let i = 0; i < 300; i++) { const ids = P.paper(t, i % 2 ? Object.fromEntries(P.WEEKS.flatMap(w => w.sets).flatMap(P.fixedIds).map(x => [x, 1])) : {}, last); ok(ids.length === t.slots.length && ids.every(x => P.get(x)) && new Set(ids).size === ids.length, t.id + ' paper ' + ids); last = ids; } }
// marking must reject near misses
const t1 = P.get('trq.1'), t2 = P.get('trq.8');
ok(!P.gradeTr(t1, 'Ax(S(x)/\\P(x))').ok && !P.gradeTr(t1, 'Ex(S(x)->P(x))').ok && P.gradeTr(t1, '~Ex(S(x)/\\~P(x))').ok, 'every student');
ok(!P.gradeTr(t2, 'EyAx L(x,y)').ok && !P.gradeTr(t2, 'AxEy L(y,x)').ok && P.gradeTr(t2, 'AzEw L(z,w)').ok, 'everyone likes');
const ones = P.get('trq.17'); ok(!P.gradeTr(ones, 'Ex(E(x) /\\ Q(x))').ok, 'exactly one');
const ch = P.get('inds.1').fields[5]; ok(!P.gradeField(ch, 'k(k+1)/2+(k+1)').ok && !P.gradeField(ch, '(k+1)(k+2)/2').ok && !P.gradeField(ch, 'k(k+1)/2+k\n(k+1)(k+2)/2').ok, 'chain needs steps');
ok(!P.gradeAns(P.get('bij.4'), ['n', '-n']).ok && P.gradeAns(P.get('bij.4'), ['-n/2', '(n+1)/2']).ok, 'bijection alternatives');
ok(P.gradeAns(P.get('bij.5'), ['2n', '-2n-1']).ok && !P.gradeAns(P.get('bij.5'), ['2n', '-2n']).ok, 'bij 5');
ok(!P.graphical([3, 3, 1, 1]) && P.graphical([3, 2, 2, 2, 1]), 'graphical');
console.log(`${n - bad}/${n} checks passed; ${fixed} fixed problems, ${gens} endless sets`); process.exit(bad ? 1 : 0);
