// The course list, look-up of a problem by id, and marking that needs no screen.
(function (root) {
  'use strict';
  const node = typeof module !== 'undefined' && module.exports;
  const L = root.Logic || require('./logic.js'), M = root.Maths || require('./maths.js');
  const PL = root.PLogic || require('./problems-logic.js'), PM = root.PMaths || require('./problems-maths.js'), PG = root.PGraphs || require('./problems-graphs.js');
  const WEEKS = [PL.W2, PL.EQ, PL.W3, PL.W4, PM.W5, PM.W6, PM.W7, PG.W8, PG.W9, PG.W10, PG.W11];
  const SETS = {};
  WEEKS.forEach(w => w.sets.forEach(s => { SETS[s.id] = s; s.week = w; }));

  // Ids: "fill.3" is the third fixed problem of a set, "fill~88" the random one from seed 88.
  const fixedIds = s => s.items.map((_, i) => `${s.id}.${i + 1}`).concat((s.fixedSeeds || []).map(x => `${s.id}~${x}`));
  const cache = {};
  function get(id) {
    if (cache[id]) return cache[id];
    const m = /^([a-z0-9]+)([.~])(\d+)$/.exec(id), s = m && SETS[m[1]];
    if (!s) return null;
    const p = m[2] === '.' ? s.items[+m[3] - 1] : s.gen && s.gen(M.rng(+m[3]));
    return p ? (cache[id] = Object.assign({ id, type: s.type, set: s }, p)) : null;
  }
  const randomId = s => { const f = fixedIds(s); return s.gen ? `${s.id}~${100 + Math.floor(Math.random() * 1e6)}` : f[Math.floor(Math.random() * f.length)]; };

  /* ---------- the two assessments ---------- */
  // One question comes from each line: [what it tests, sets to draw it from].
  const TESTS = [
    { id: 'a5', after: 'w5', title: 'Week 5 assessment', span: 'Weeks 1 to 5', mins: 45, slots: [
      ['Truth tables', ['class', 'equiv', 'valid', 'sat']], ['Puzzles or translation', ['kk', 'kkt', 'trp']], ['Equational proof', ['eqa', 'eqb', 'eqt']],
      ['Natural deduction', ['nda', 'ndb']], ['Harder natural deduction', ['ndc', 'ndd', 'ndm']], ['English to predicate logic', ['trq', 'acc']],
      ['Proof with quantifiers', ['ndq', 'eqf', 'par']], ['Sets', ['sc', 'venn', 'cat', 'sm']], ['Proof about sets', ['sa', 'sbp']], ['Induction', ['indn', 'inds', 'indd']]] },
    { id: 'a11', after: 'w11', title: 'Week 11 assessment', span: 'Weeks 6 to 11', mins: 60, slots: [
      ['Cardinality', ['crd', 'ie', 'sp']], ['Partitions and infinite sets', ['prt', 'cty', 'fn', 'bij']], ['Counting', ['sel', 'whc', 'cr', 'c2']], ['Pigeonhole, binomial, derangements', ['pig', 'pas', 'drg', 'c3']],
      ['Graph basics', ['gf', 'gp', 'wlk', 'dst', 'gtm']], ['Graph algorithms', ['dij', 'mst', 'dag', 'gt', 'gh']], ['Digraphs and matrices', ['adj', 'dig', 'rm', 'rin']], ['Relations between sets', ['rc', 'rf', 'rwd', 'rct']],
      ['Properties of a relation', ['pr', 'sft', 'odr']], ['Closures and powers', ['cl', 'rcc', 'rpw']], ['Equivalences and orderings', ['ec', 'epr', 'hs', 'mx']], ['Long question', ['rvq']]] },
  ];
  // A fresh paper. Questions not solved yet come first, then new random ones.
  const paper = (t, done = {}, last = [], rnd = Math.random) => t.slots.map(([, sets]) => {
    const pick = xs => xs[Math.floor(rnd() * xs.length)], s = SETS[pick(sets)], fixed = fixedIds(s).filter(i => !last.includes(i)), fresh = fixed.filter(i => !done[i]);
    return s.gen && (!fresh.length || rnd() < 0.5) ? `${s.id}~${100 + Math.floor(rnd() * 1e6)}` : pick(fresh.length ? fresh : fixed.length ? fixed : fixedIds(s));
  });

  /* ---------- marking typed answers ---------- */
  const err = e => { if (e instanceof M.ReadErr || e instanceof L.SyntaxErr) return e.message; throw e; };
  const tidy = s => s.replace(/[\s*·×]/g, '').replace(/\[/g, '(').replace(/\]/g, ')').toLowerCase();
  function gradeField(fd, text) {
    if (!text || !text.trim()) return { ok: false, empty: true, msg: 'Not answered yet.' };
    try {
      if (fd.kind === 'num') {
        const v = M.parseNum(text)({});
        return M.near(v, fd.a) ? { ok: true, msg: 'Correct.' } : { ok: false, msg: `${/^\s*-?[\d.]+\s*$/.test(text) ? 'Not' : `That comes to ${+v.toPrecision(10)}, which is not`} the right value.` };
      }
      if (fd.kind === 'seq') { // a list where the order counts, like a degree sequence
        const xs = text.replace(/[(){}\[\]]/g, ' ').split(/[\s,;–-]+/).filter(Boolean), ys = fd.a.split(',');
        if (xs.join() === ys.join()) return { ok: true, msg: 'Correct.' };
        return { ok: false, msg: xs.length !== ys.length ? `That list has ${xs.length} entr${xs.length === 1 ? 'y' : 'ies'}, but it should have ${ys.length}.` : xs.slice().sort().join() === ys.slice().sort().join() ? 'The right entries, but in the wrong order.' : `Entry ${xs.findIndex((x, i) => x !== ys[i]) + 1} is wrong.` };
      }
      if (fd.kind === 'set') {
        const d = M.setDiff(M.parseVal(text), M.parseVal(fd.a));
        if (!d.missing.length && !d.extra.length) return { ok: true, msg: 'Correct.' };
        return { ok: false, msg: [d.extra.length ? `${d.extra.slice(0, 3).join(', ')} should not be in it.` : '', d.missing.length ? `${d.missing.length === 1 ? 'One member is' : d.missing.length + ' members are'} missing.` : ''].filter(Boolean).join(' ') };
      }
      if (fd.kind === 'expr') {
        const f = M.parseNum(text, fd.vars), g = M.parseNum(fd.a, fd.vars);
        if (M.sameExpr(f, g, fd.vars)) return { ok: true, msg: 'Correct.' };
        const e = Object.fromEntries(fd.vars.map(v => [v, 2]));
        return { ok: false, msg: `Not equal to the right answer. For ${fd.vars.map(v => v + ' = 2').join(', ')}, yours gives ${+f(e).toPrecision(8)}.` };
      }
      if (fd.kind === 'chain') return gradeChain(fd, text);
    } catch (e) { return { ok: false, msg: err(e) }; }
    throw new Error('field ' + fd.kind);
  }
  function gradeChain(fd, text) {
    const start = M.parseNum(fd.start, fd.vars), lines = [];
    let ok = true;
    text.split('\n').forEach((s, i) => {
      if (!s.trim()) return;
      const t = s.replace(/^\s*=\s*/, '');
      try {
        const f = M.parseNum(t, fd.vars);
        if (!M.sameExpr(f, start, fd.vars)) { ok = false; lines.push({ n: i + 1, err: `Line ${i + 1} is not equal to ${lines.length ? 'the line above' : 'hypothesis + next term'}. For ${fd.vars[0]} = 2 it gives ${+f({ [fd.vars[0]]: 2 }).toPrecision(8)}, but it should be ${+start({ [fd.vars[0]]: 2 }).toPrecision(8)}.` }); } else lines.push({ n: i + 1, t });
      } catch (e) { ok = false; lines.push({ n: i + 1, err: `Line ${i + 1}: ${err(e)}` }); }
    });
    const bad = lines.find(l => l.err);
    if (bad) return { ok: false, msg: bad.err, lines };
    const last = tidy(lines[lines.length - 1].t), reached = fd.goals.some(g => tidy(g) === last);
    if (reached && lines.length < 2) return { ok: false, msg: 'Show at least one step before the target.', lines };
    return reached ? { ok: true, msg: 'Correct. You reached the target.', lines } : { ok: false, msg: `Every line is equal so far. Finish with the target form, ${fd.goals[0]}.`, lines };
  }
  function gradeAns(p, texts) {
    const marks = p.fields.map((f, i) => (p.check ? { ok: true, msg: '' } : gradeField(f, texts[i])));
    if (p.check) {
      const fs = [];
      p.fields.forEach((f, i) => { try { if (!texts[i] || !texts[i].trim()) marks[i] = { ok: false, empty: true, msg: 'Not answered yet.' }; else fs[i] = M.parseNum(texts[i], f.vars); } catch (e) { marks[i] = { ok: false, msg: err(e) }; } });
      if (marks.every(m => m.ok)) { const r = p.check(fs); marks.forEach(m => { m.ok = r === true; m.msg = r === true ? 'Correct.' : r; }); }
    }
    return { ok: marks.every(m => m.ok), score: marks.filter(m => m.ok).length / marks.length, marks };
  }
  // English → logic: right when no row or small model separates the two.
  function gradeTr(p, text) {
    if (!text || !text.trim()) return { ok: false, empty: true, msg: 'Not answered yet.' };
    let f;
    const want = L.parse(p.a, p.mode);
    try { f = L.parse(text, p.mode); } catch (e) { return { ok: false, msg: err(e) }; }
    const free = [...L.freeVars(f)];
    if (free.length) return { ok: false, msg: `${free[0]} is free. Every variable needs a quantifier, and the brackets must cover it.` };
    const a = L.signature([f]), b = L.signature([want]);
    const odd = Object.keys(a.preds).find(k => a.preds[k] !== b.preds[k]);
    if (odd && !(odd in b.preds)) return { ok: false, msg: `${odd} is not in the key.` };
    if (odd) return { ok: false, msg: `${odd} should have ${b.preds[odd]} argument${b.preds[odd] === 1 ? '' : 's'}.` };
    const oddC = a.consts.find(c => !b.consts.includes(c));
    if (oddC) return { ok: false, msg: `${oddC} is not in the key.` };
    const d = L.difference(f, want);
    return d ? { ok: false, msg: `Reads as ${L.show(f)}, but that means something else. In this case yours is ${d.left ? 'true' : 'false'} and the sentence is ${d.left ? 'false' : 'true'}: ${d.text}.` } : { ok: true, msg: 'Correct.' };
  }
  function eqSolution(p) {
    if (p.sol) return p.sol;
    const a = L.parse(p.a, p.mode), b = L.parse(p.b, p.mode), w = L.solveEq(a, b, p.mode);
    return w && [`${L.ascii(a, p.mode)} :LHS`].concat(w.map(x => `${L.ascii(x.f, p.mode)} :${x.law}`)).join('\n');
  }
  const MATRIX_PROPS = { refl: ['reflexive', (R, X) => M.Rel.refl(R, X)], sym: ['symmetric', R => M.Rel.sym(R)], anti: ['antisymmetric', R => M.Rel.anti(R)], trans: ['transitive', R => M.Rel.trans(R)], total: ['a total ordering', (R, X) => M.Rel.total(R, X)], nonempty: ['non-empty', R => R.length > 0] };
  function gradeMatrix(p, cells) {
    if (p.want) { const n = p.want.flat().length, c = p.want.flat().filter((v, i) => v === cells.flat()[i]).length; return { ok: c === n, score: c === n ? 1 : 0, wrong: p.want.map((r, i) => r.map((v, j) => v !== cells[i][j])), msg: c === n ? 'Correct.' : `${n - c} cell${n - c === 1 ? ' is' : 's are'} wrong.` }; }
    const R = []; p.rows.forEach((a, i) => p.cols.forEach((b, j) => { if (cells[i][j]) R.push([a, b]); }));
    const bad = Object.keys(p.need).filter(k => MATRIX_PROPS[k][1](R, p.rows) !== p.need[k]);
    const gap = M.Rel.transGap(R), pr = q => `(${q[0]},${q[1]})`;
    return bad.length ? { ok: false, score: 0, msg: bad.map(k => `It is ${p.need[k] ? 'not ' : ''}${MATRIX_PROPS[k][0]}${k === 'trans' && p.need[k] && gap ? `, because ${pr(gap[0])} and ${pr(gap[1])} are there but not ${pr(gap[2])}` : ''}.`).join(' ') } : { ok: true, score: 1, msg: `Correct. R = ${M.Rel.show(R)}.` };
  }
  const G = M.Graph;
  // s: {walk:[…]} | {col:[…]} | {pick:[edge indexes]} | {es:[…], none:bool} | {map:[…]}
  function gradeGraph(p, s) {
    const V = i => (p.labels ? p.labels[i] : String.fromCharCode(65 + i)), no = msg => ({ ok: false, score: 0, msg }), yes = msg => ({ ok: true, score: 1, msg });
    if (p.task === 'trail') {
      const left = p.es.length - (s.walk.length - 1);
      if (s.walk.length < 2 || left > 0) return no(`${s.walk.length < 2 ? p.es.length : left} edge${left === 1 ? '' : 's'} still to use.`);
      return p.closed && s.walk[0] !== s.walk[s.walk.length - 1] ? no('A circuit has to end where it started.') : yes('Every edge used exactly once.');
    }
    if (p.task === 'ham') return s.walk.length === p.n + 1 && s.walk[0] === s.walk[p.n] ? yes('Every vertex visited once, and you are back at the start.') : no(`Visit all ${p.n} vertices once, then return to the start.`);
    if (p.task === 'colour') {
      if (s.col.some(c => c < 0)) return no('Some vertices have no colour yet.');
      const e = p.es.find(([a, b]) => s.col[a] === s.col[b]);
      if (e) return no(`${V(e[0])} and ${V(e[1])} are joined but have the same colour.`);
      const k = new Set(s.col).size;
      return k > p.k ? no(`That works with ${k} colours, but fewer are enough.`) : yes(`${k} colours, which is the fewest possible.`);
    }
    if (p.task === 'span') {
      const es = s.pick.map(i => p.es[i]);
      if (es.length !== p.n - 1) return no(`A spanning tree here has ${p.n - 1} edges. You have ${es.length}.`);
      if (!G.connected(p.n, es)) return no('There is a cycle, so some vertices are left out.');
      if (!p.w) return yes('A spanning tree.');
      const sum = is => is.reduce((a, i) => a + p.w[i], 0), got = sum(s.pick), best = sum(G.mst(p.n, p.es, p.w));
      return got === best ? yes(`A minimum spanning tree, with total weight ${best}.`) : no(`That is a spanning tree with total weight ${got}, but a lighter one exists.`);
    }
    if (p.task === 'topo') {
      if (s.walk.length < p.n) return no(`${p.n - s.walk.length} ${p.n - s.walk.length === 1 ? 'vertex is' : 'vertices are'} still to place.`);
      const e = p.es.find(([a, b]) => s.walk.indexOf(a) > s.walk.indexOf(b));
      return e ? no(`The edge ${V(e[0])} → ${V(e[1])} goes backwards in your order.`) : yes('Every edge goes from earlier to later, so this is a topological ordering.');
    }
    if (p.task === 'iso') {
      if (s.map.some(x => x == null || x < 0)) return no('Match every vertex.');
      if (new Set(s.map).size < p.n) return no('Two vertices are matched to the same one.');
      const e = p.es.find(([a, b]) => !G.has(p.fs, s.map[a], s.map[b]));
      return e ? no(`${V(e[0])}–${V(e[1])} is an edge on the left, but ${s.map[e[0]] + 1}–${s.map[e[1]] + 1} is not an edge on the right.`) : yes('An isomorphism. Edges match edges.');
    }
    if (p.same) {
      const miss = p.same.filter(e => !G.has(s.es, ...e)).length, extra = s.es.filter(e => !G.has(p.same, ...e));
      return !miss && !extra.length ? yes('Correct.') : no([extra.length ? `${V(extra[0][0])}–${V(extra[0][1])} should not be joined directly.` : '', miss ? `${miss} line${miss === 1 ? ' is' : 's are'} missing.` : ''].filter(Boolean).join(' '));
    }
    if (p.deg) {
      const want = p.deg.slice().sort((a, b) => b - a), possible = graphical(want);
      if (s.none) return possible ? no('Such a graph does exist.') : yes(want.reduce((a, b) => a + b, 0) % 2 ? 'Right: the degrees add up to an odd number, so no graph has them.' : 'Right: those degrees are not possible in a simple graph.');
      const got = G.deg(p.n, s.es).sort((a, b) => b - a);
      return got.join() === want.join() ? yes('Correct.') : no(`Your degrees are ${got.join(', ')}.`);
    }
    if (p.leaves) { if (!G.isTree(p.n, s.es)) return no('That is not a tree. It should be connected, with no cycles.'); const k = G.deg(p.n, s.es).filter(d => d === 1).length; return k === p.leaves ? yes('Correct.') : no(`That tree has ${k} leaves.`); }
    if (p.euler) { if (s.es.length !== p.euler) return no(`You have ${s.es.length} edges, not ${p.euler}.`); if (!G.connected(p.n, s.es)) return no('It is not connected.'); const o = G.odd(p.n, s.es); return o.length ? no(`${o.map(V).join(', ')} ${o.length === 1 ? 'has' : 'have'} odd degree.`) : yes('Connected, with every degree even.'); }
    throw new Error('graph task');
  }
  function graphical(d) { // Havel–Hakimi
    d = d.slice().sort((a, b) => b - a);
    while (d.length && d[0] > 0) { const k = d.shift(); if (k > d.length) return false; for (let i = 0; i < k; i++) if (--d[i] < 0) return false; d.sort((a, b) => b - a); }
    return true;
  }

  const Problems = { WEEKS, SETS, TESTS, paper, fixedIds, get, randomId, gradeField, gradeAns, gradeTr, gradeMatrix, gradeGraph, graphical, eqSolution };
  if (node) module.exports = Problems; else root.Problems = Problems;
})(typeof window !== 'undefined' ? window : globalThis);
