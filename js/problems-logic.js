// Problems for Topic 1 (truth tables, equational proofs, natural deduction) and Topic 2 (predicate logic).
// Each week holds sets; a set has fixed items and, where possible, gen(r) for endless random ones.
(function (root) {
  'use strict';
  const L = root.Logic || require('./logic.js');
  const F = s => L.parse(s), QF = s => L.parse(s, 'fol');

  function randF(r, names, depth) {
    if (depth === 0 || r.chance(0.12)) return r.chance(0.25) ? L.Not(L.Atom(r.pick(names))) : L.Atom(r.pick(names));
    if (r.chance(0.18)) return L.Not(randF(r, names, depth - 1));
    const a = randF(r, names, depth - 1);
    let b = randF(r, names, depth - 1);
    for (let i = 0; i < 8 && L.atoms(a).join() === L.atoms(b).join() && L.size(a) + L.size(b) < 5; i++) b = randF(r, names, depth - 1);
    return L.Bin(r.pick(['and', 'or', 'imp', 'imp', 'iff']), a, b);
  }
  const good = (r, names, depth, test) => {
    for (let i = 0; i < 200; i++) { const f = randF(r, names, depth); if (L.atoms(f).length === names.length && L.size(f) >= 4 && L.size(f) <= 10 && (!test || test(f))) return f; }
    return F('(P->Q)/\\(Q->P)');
  };
  const A = L.ascii;

  // Which bracketing does a bracket-free formula have?
  const groups = (xs, ops) => (!ops.length ? [xs[0]] : ops.flatMap((o, i) => groups(xs.slice(0, i + 1), ops.slice(0, i)).flatMap(a => groups(xs.slice(i + 1), ops.slice(i + 1)).map(b => L.Bin(o, a, b)))));
  const OP = { and: '∧', or: '∨', imp: '→', iff: '↔' };
  const full = f => (L.isBin(f) ? `(${full(f.a)} ${OP[f.t]} ${full(f.b)})` : L.show(f));
  const precQ = r => {
    const xs = ['P', 'Q', 'R', 'S'].map(n => (r.chance(0.25) ? L.Not(L.Atom(n)) : L.Atom(n)));
    let ops; do ops = [0, 1, 2].map(() => r.pick(Object.keys(OP))); while (new Set(ops).size < 2);
    const text = xs.map((x, i) => L.show(x) + (ops[i] ? ` ${OP[ops[i]]} ` : '')).join(''), right = full(F(text)).slice(1, -1);
    const opts = r.shuffle([right, ...r.sample(groups(xs, ops).map(g => full(g).slice(1, -1)).filter(t => t !== right), 3)]);
    return { q: `Which bracketing does ${text} stand for?`, opts, a: opts.indexOf(right), multi: false, why: 'From tightest to loosest: ¬, ∧, ∨, →, ↔. When the same connective repeats, brackets group to the right.' };
  };
  // Knights and knaves: each person is a letter, true when they are a knight, and each remark gives Speaker ↔ Statement.
  const PEOPLE = [['Adam', 'Becky'], ['Clara', 'Daniel'], ['Erin', 'Fred'], ['Gita', 'Hugo'], ['Ivan', 'Jess'], ['Kim', 'Leo']];
  const SAYS = [(m, o, O) => [`${O} is a knave.`, `~${o}`], (m, o, O) => [`${O} is a knight.`, o], (m, o) => ['We are both knights.', `${m} /\\ ${o}`], (m, o) => ['We are both knaves.', `~${m} /\\ ~${o}`], (m, o) => ['At least one of us is a knave.', `~${m} \\/ ~${o}`], (m, o) => ['We are the same kind.', `${m} <-> ${o}`], (m, o) => ['We are different kinds.', `${m} <-> ~${o}`], (m, o, O) => [`If I am a knight, then so is ${O}.`, `${m} -> ${o}`], (m, o, O) => [`I am a knave or ${O} is a knight.`, `~${m} \\/ ${o}`]];
  const kk = (lines, note) => ({ q: lines.map(([who, says]) => `${who}: “${says}”`).join('\n') + (note || ''), fs: lines.map(([who, , f]) => `${who[0]} <-> (${f})`), ask: 'kk' });
  const kkGen = r => { const [A1, B1] = r.pick(PEOPLE), a = A1[0], b = B1[0], x = r.pick(SAYS)(a, b, B1), y = r.pick(SAYS)(b, a, A1); return kk([[A1, ...x], [B1, ...y]]); };

  /* ---------- Week 2 ---------- */
  const W2 = {
    id: 'w2', wk: 'Week 2', topic: 'Topic 1', title: 'Truth tables',
    sets: [
      { id: 'lw2', name: 'Lecture examples', type: 'tt', about: 'The worked examples from lectures 3 and 4. Do them without looking at the slides.',
        items: [
          { fs: ['P /\\ Q -> Q /\\ P'], ask: 'class' },
          { q: 'These are two ways to write exclusive or, P ⊕ Q.', fs: ['(P \\/ Q) /\\ ~(P /\\ Q)', 'P <-> ~Q'], ask: 'equiv' },
          { q: 'If the train arrives late (P) and there are no taxis at the station (¬Q), then John is late for his meeting (R). John is not late. The train did arrive late. Therefore, there were taxis at the station.', prem: ['P /\\ ~Q -> R', '~R', 'P'], fs: ['Q'], ask: 'valid' },
          { q: 'Clara says “We are both knaves.” Therefore, Clara is a knave and Daniel is a knight.', prem: ['C <-> (~C /\\ ~D)'], fs: ['~C /\\ D'], ask: 'valid' },
          kk([['Adam', 'We are both knights.', 'A /\\ B'], ['Becky', 'Don’t believe him, he’s lying!', '~A']]),
          kk([['Erin', 'Fred is a knave.', '~F'], ['Fred', 'No, Erin is a knave!', '~E']]),
          kk([['Gita', 'We are both knaves.', '~G /\\ ~H'], ['Hugo', 'We are both knights.', 'G /\\ H']]),
        ] },
      { id: 'fill', name: 'Fill in the table', type: 'tt', about: 'Work from the inside out. ¬ comes first, then ∧, ∨, → and ↔, unless brackets say otherwise.',
        items: ['~P \\/ Q', '(P /\\ Q) -> P', '~(P \\/ Q)', 'P -> (Q -> P)', '(P -> Q) /\\ (Q -> P)', 'P <-> ~Q', '(P \\/ Q) /\\ ~(P /\\ Q)', '(P -> Q) -> R', 'P /\\ (Q \\/ R)', '~(P -> (Q /\\ R))'].map(f => ({ fs: [f], ask: 'none' })),
        gen: r => ({ fs: [A(good(r, r.chance(0.5) ? ['P', 'Q'] : ['P', 'Q', 'R'], 3))], ask: 'none' }) },
      { id: 'main', name: 'Main connective', type: 'pick', about: 'The main connective is the one evaluated last. Its column gives the value of the whole formula.',
        items: ['P -> (Q /\\ R)', '~(P \\/ Q)', '~P \\/ Q', '(P -> Q) <-> (~Q -> ~P)', '~~(P /\\ Q)', '((P /\\ Q) \\/ R) -> ~P'].map(f => ({ f, ask: 'main' })),
        gen: r => ({ f: A(good(r, ['P', 'Q', 'R'], 3)), ask: 'main' }) },
      { id: 'prec', name: 'Brackets and precedence', type: 'mc', about: 'Brackets can be left out when the order is clear: ¬ first, then ∧, ∨, → and ↔. Repeated connectives group to the right.', items: [], fixedSeeds: [1, 2, 3, 4, 5, 6], gen: precQ },
      { id: 'class', name: 'Classify a formula', type: 'tt', about: 'A tautology is true for every valuation (row) and a contradiction is false for every valuation. Anything else is contingent.',
        items: ['P \\/ ~P', '(P -> Q) /\\ (P /\\ ~Q)', '((P -> Q) /\\ P) -> Q', '(P \\/ Q) -> P', '(P -> Q) \\/ (Q -> P)', '~(P -> (Q -> P))', '((P \\/ Q) /\\ ~P) -> Q', '(P -> (Q -> R)) -> ((P -> Q) -> (P -> R))'].map(f => ({ fs: [f], ask: 'class' })),
        gen: r => { const want = r.int(0, 2); return { fs: [A(good(r, ['P', 'Q'], 3, f => { const v = L.rows(['P', 'Q']).map(x => L.ev(f, x)); return want === 0 ? v.every(Boolean) : want === 1 ? !v.some(Boolean) : v.some(Boolean) && !v.every(Boolean); }))], ask: 'class' }; } },
      { id: 'equiv', name: 'Logical equivalence', type: 'tt', about: 'Two formulas are equivalent when their main columns match on every row.',
        items: [['P -> Q', '~P \\/ Q'], ['~(P /\\ Q)', '~P /\\ ~Q'], ['P -> Q', '~Q -> ~P'], ['P -> Q', 'Q -> P'], ['P <-> Q', '(P /\\ Q) \\/ (~P /\\ ~Q)'], ['P /\\ (Q \\/ R)', '(P /\\ Q) \\/ (P /\\ R)'], ['P -> (Q -> R)', '(P /\\ Q) -> R'], ['(P -> Q) -> R', 'P -> (Q -> R)']].map(fs => ({ fs, ask: 'equiv' })),
        gen: r => { const f = good(r, ['P', 'Q'], 2); if (r.chance(0.5)) { let g = f; for (let i = 0; i < 2; i++) { const n = L.neighbours(g, L.lawsFor('prop', false).filter(l => /Cond|DeM|Dist|Bicond/.test(l.id)), 10, false); if (n.length) g = r.pick(n)[1]; } if (!L.same(f, g)) return { fs: [A(f), A(g)], ask: 'equiv' }; } return { fs: [A(f), A(good(r, ['P', 'Q'], 2, g => !L.same(f, g)))], ask: 'equiv' }; } },
      { id: 'valid', name: 'Valid arguments', type: 'tt', about: 'An argument is invalid if some row makes every premise true and the conclusion false. That row is the counterexample.',
        items: [[['P -> Q', 'P'], 'Q'], [['P -> Q', 'Q'], 'P'], [['P -> Q', '~Q'], '~P'], [['P -> Q', '~P'], '~Q'], [['P \\/ Q', '~P'], 'Q'], [['P \\/ Q', 'P'], '~Q'], [['P -> Q', 'Q -> R'], 'P -> R'], [['P \\/ Q', 'P -> R', 'Q -> R'], 'R'], [['P -> (Q \\/ R)', '~R'], 'P -> Q'], [['P -> R', 'Q -> R'], 'P \\/ Q']].map(([prem, g]) => ({ prem, fs: [g], ask: 'valid' })),
        gen: r => { const n = ['P', 'Q']; return { prem: [A(good(r, n, 2)), A(r.chance(0.5) ? L.Atom(r.pick(n)) : L.Not(L.Atom(r.pick(n))))], fs: [A(randF(r, n, 1))], ask: 'valid' }; } },
      { id: 'sat', name: 'Satisfiable', type: 'tt', about: 'Formulas are satisfiable together if at least one valuation (row) makes all of them true.',
        items: [['P \\/ Q', '~P', '~Q'], ['P -> Q', 'Q -> P', '~P'], ['P -> ~P', '~P -> P'], ['P <-> Q', 'P \\/ Q', '~Q \\/ ~P'], ['P -> Q', 'Q -> R', 'P /\\ ~R'], ['P \\/ Q', 'P -> R', '~R']].map(fs => ({ fs, ask: 'sat' })) },
      { id: 'kk', name: 'Knights and knaves', type: 'tt', about: 'Knights always tell the truth and knaves always lie. Each letter is true if that person is a knight. A solution is a row where every Speaker ↔ Statement is true.', items: [], fixedSeeds: [2, 3, 5, 8, 13, 21], gen: kkGen },
      { id: 'kkt', name: 'Puzzles into logic', type: 'tr', about: 'Write each remark as Speaker ↔ Statement. A letter is true if that person is a knight.',
        items: [['Adam', 'Becky', 'Becky is a knave.', 'A <-> ~B'], ['Clara', 'Daniel', 'We are both knaves.', 'C <-> (~C /\\ ~D)'], ['Erin', 'Fred', 'At least one of us is a knave.', 'E <-> (~E \\/ ~F)'], ['Gita', 'Hugo', 'Exactly one of us is a knight.', 'G <-> (G <-> ~H)'], ['Ivan', 'Jess', 'If I am a knight, then so is Jess.', 'I <-> (I -> J)']].map(([a, b, t, f]) => ({ en: `${a} says: ${t}`, key: { [a[0]]: `${a} is a knight`, [b[0]]: `${b} is a knight` }, a: f, mode: 'prop' })) },
      { id: 'trp', name: 'English to logic', type: 'tr', about: 'Any formula equivalent to the intended one is accepted.',
        items: [
          ['If it rains, the match is off.', { R: 'it rains', M: 'the match is off' }, 'R -> M'],
          ['The match is off only if it rains.', { R: 'it rains', M: 'the match is off' }, 'M -> R'],
          ['You pass if and only if you score at least 40.', { P: 'you pass', S: 'you score at least 40' }, 'P <-> S'],
          ['Neither Ana nor Ben came.', { A: 'Ana came', B: 'Ben came' }, '~A /\\ ~B'],
          ['Ana and Ben did not both come.', { A: 'Ana came', B: 'Ben came' }, '~(A /\\ B)'],
          ['The lift won’t run unless the power is on.', { L: 'the lift runs', P: 'the power is on' }, 'L -> P'],
          ['Either the key works or the door is stuck, but not both.', { K: 'the key works', D: 'the door is stuck' }, '(K \\/ D) /\\ ~(K /\\ D)'],
          ['Being signed in is necessary for posting.', { S: 'you are signed in', P: 'you can post' }, 'P -> S'],
          ['Being an admin is sufficient for posting.', { A: 'you are an admin', P: 'you can post' }, 'A -> P'],
          ['If the file is missing and there is no backup, the build fails.', { M: 'the file is missing', B: 'there is a backup', F: 'the build fails' }, '(M /\\ ~B) -> F'],
          ['The alarm sounds whenever the door opens, unless it has been disarmed.', { A: 'the alarm sounds', D: 'the door opens', X: 'the alarm is disarmed' }, '(D /\\ ~X) -> A'],
        ].map(([en, key, a]) => ({ en, key, a, mode: 'prop' })) },
    ],
  };

  /* ---------- Equational proofs ---------- */
  const eqs = (list, mode) => list.map(([a, b, sol]) => ({ a, b, mode, sol }));
  // Random proofs: take a pattern that needs real work and put random parts in place of its letters.
  const PATTERNS = [['(A -> B) /\\ A', 'A /\\ B'], ['~(A -> B)', 'A /\\ ~B'], ['(A /\\ B) \\/ (A /\\ ~B)', 'A'], ['A \\/ (~A /\\ B)', 'A \\/ B'], ['(A -> B) /\\ (A -> ~B)', '~A'], ['A /\\ ~(A /\\ B)', 'A /\\ ~B'], ['(A \\/ B) /\\ (~A \\/ B)', 'B'], ['(A \\/ B) -> C', '(A -> C) /\\ (B -> C)'], ['A -> (B /\\ C)', '(A -> B) /\\ (A -> C)'], ['A -> (B -> C)', '(A /\\ B) -> C'], ['~(A \\/ (~A /\\ B))', '~A /\\ ~B'], ['(A /\\ B) -> A', '?!'], ['A /\\ ~(A \\/ B)', '!?'], ['(A -> C) \\/ (B -> C)', '(A /\\ B) -> C'], ['~(A \\/ B) \\/ (~A /\\ B)', '~A'], ['A /\\ (~A \\/ B)', 'B /\\ A']];
  function randomEq(r) {
    const plug = (f, m) => (f.t === 'atom' ? m[f.n] : f.t === 'not' ? (f.a.t === 'atom' && m[f.a.n].t === 'not' && r.chance(0.5) ? L.Not(m[f.a.n]) : L.Not(plug(f.a, m))) : L.isBin(f) ? L.Bin(f.t, plug(f.a, m), plug(f.b, m)) : f);
    for (let t = 0; t < 60; t++) {
      const [a, b] = r.pick(PATTERNS).map(F), names = r.shuffle(['P', 'Q', 'R', 'S']), m = {};
      const big = r.int(0, 3); // at most one part is more than a letter
      ['A', 'B', 'C'].forEach((k, i) => { m[k] = i === big ? r.pick([L.Not(L.Atom(names[i])), L.Bin(r.pick(['and', 'or']), L.Atom(names[i]), L.Atom(names[3]))]) : L.Atom(names[i]); });
      let x = plug(a, m), y = plug(b, m);
      if (r.chance(0.3) && L.isBin(x) && (x.t === 'and' || x.t === 'or')) x = L.Bin(x.t, x.b, x.a);
      if (r.chance(0.2) && y.t !== 'top' && y.t !== 'bot') [x, y] = [y, x];
      const w = L.solveEq(x, y, 'prop', 250);
      if (!w || w.length < 3 || w.length > 9) continue;
      return { a: A(x), b: A(y), mode: 'prop', sol: [`${A(x)} :LHS`].concat(w.map(z => `${A(z.f)} :${z.law}`)).join('\n') };
    }
    return { a: '(P -> Q) /\\ P', b: 'P /\\ Q', mode: 'prop' };
  }
  // Name the law: one step made from a law with random parts put in.
  const lawQ = r => {
    const laws = L.lawsFor('prop', false), plug = (f, m) => (f.t === 'atom' ? m[f.n] : f.t === 'not' ? L.Not(plug(f.a, m)) : L.isBin(f) ? L.Bin(f.t, plug(f.a, m), plug(f.b, m)) : f);
    for (;;) {
      const law = r.pick(laws), pair = r.pick(law.pairs), ns = r.shuffle(['P', 'Q', 'R', 'S']), m = {};
      ['A', 'B', 'C'].forEach((k, i) => { m[k] = r.chance(0.2) ? L.Not(L.Atom(ns[i])) : L.Atom(ns[i]); });
      let [a, b] = pair.map(x => plug(x, m));
      if (r.chance(0.4)) [a, b] = [b, a];
      if (r.chance(0.5)) { const z = L.Atom(ns[3]), o = r.pick(['and', 'or', 'imp']); [a, b] = [L.Bin(o, z, a), L.Bin(o, z, b)]; }
      if (L.same(a, b) || laws.filter(l => L.step(a, b, l)).length !== 1) continue;
      const opts = r.shuffle([law, ...r.sample(laws.filter(l => l !== law), 3)]);
      return { q: `Which law gives this step?\n${L.show(a)}  ≡  ${L.show(b)}`, opts: opts.map(l => l.id), a: opts.indexOf(law), multi: false, why: `${law.id} (${law.name}): ${law.form.join(', or ')}.` };
    }
  };
  const EQ = {
    id: 'eq', wk: 'Week 2–3', topic: 'Topic 1', title: 'Equational proofs',
    sets: [
      { id: 'leq', name: 'Lecture examples', type: 'eq', about: 'The examples from lecture 2. Each line is a formula, a colon and a law. Start with LHS.',
        items: eqs([['P /\\ (Q /\\ P)', 'P /\\ Q', 'P /\\ (Q /\\ P) :LHS\nP /\\ (P /\\ Q) :Comm\n(P /\\ P) /\\ Q :Assoc\nP /\\ Q :Id'], ['(P -> Q) /\\ P', 'P /\\ Q', '(P -> Q) /\\ P :LHS\n(~P \\/ Q) /\\ P :Cond\n(~P /\\ P) \\/ (Q /\\ P) :Dist\n!? \\/ (Q /\\ P) :LC\nQ /\\ P :Unit\nP /\\ Q :Comm'], ['!? -> P', '?!', '!? -> P :LHS\n~!? \\/ P :Cond\n?! \\/ P :Neg\nP \\/ ?! :Comm\n?! :Zero'], ['P -> P', '?!']], 'prop') },
      { id: 'law', name: 'Name the law', type: 'mc', about: 'Quick practice with the names: each step uses exactly one law, once.', items: [], fixedSeeds: [1, 2, 3, 4, 5, 6, 7, 8], gen: lawQ },
      { id: 'eqa', name: 'Warm-up', type: 'eq', about: 'Write one formula per line, then a colon and the law. One law, used once, per line.',
        items: eqs([['(P -> Q) /\\ P', 'P /\\ Q'], ['P -> Q', '~Q -> ~P'], ['~(P -> Q)', 'P /\\ ~Q'], ['P -> ~P', '~P'], ['~P -> P', 'P'], ['~(~P /\\ Q)', 'Q -> P'], ['(P /\\ Q) \\/ (P /\\ ~Q)', 'P'], ['P <-> Q', '(~P \\/ Q) /\\ (~Q \\/ P)']], 'prop') },
      { id: 'eqb', name: 'Exam level', type: 'eq', about: 'Remove → and ↔ first with Cond and Bicond, push ¬ inwards with DeM, then use Dist, LC and Unit to simplify.',
        items: eqs([['P -> (Q -> R)', '(P /\\ Q) -> R'], ['(P \\/ Q) -> R', '(P -> R) /\\ (Q -> R)'], ['P -> (Q /\\ R)', '(P -> Q) /\\ (P -> R)'], ['P \\/ (~P /\\ Q)', 'P \\/ Q'], ['~(P \\/ (~P /\\ Q))', '~P /\\ ~Q'], ['(P -> Q) /\\ (P -> ~Q)', '~P'], ['P /\\ ~(P /\\ Q)', 'P /\\ ~Q'], ['(P \\/ Q) /\\ (~P \\/ Q)', 'Q'], ['~((P /\\ Q) -> R)', '(P /\\ Q) /\\ ~R'], ['~(P \\/ ~Q) \\/ (~P /\\ ~Q)', '~P'], ['(P -> R) \\/ (Q -> R)', '(P /\\ Q) -> R'],
          ['P <-> Q', '(P /\\ Q) \\/ (~P /\\ ~Q)', 'P <-> Q :LHS\n(P -> Q) /\\ (Q -> P) :Bicond\n(~P \\/ Q) /\\ (Q -> P) :Cond\n(~P \\/ Q) /\\ (~Q \\/ P) :Cond\n(~P /\\ (~Q \\/ P)) \\/ (Q /\\ (~Q \\/ P)) :Dist\n((~P /\\ ~Q) \\/ (~P /\\ P)) \\/ (Q /\\ (~Q \\/ P)) :Dist\n((~P /\\ ~Q) \\/ !?) \\/ (Q /\\ (~Q \\/ P)) :LC\n(~P /\\ ~Q) \\/ (Q /\\ (~Q \\/ P)) :Unit\n(~P /\\ ~Q) \\/ ((Q /\\ ~Q) \\/ (Q /\\ P)) :Dist\n(~P /\\ ~Q) \\/ (!? \\/ (Q /\\ P)) :LC\n(~P /\\ ~Q) \\/ (Q /\\ P) :Unit\n(Q /\\ P) \\/ (~P /\\ ~Q) :Comm\n(P /\\ Q) \\/ (~P /\\ ~Q) :Comm']], 'prop') },
      { id: 'eqt', name: 'Prove a tautology', type: 'eq', about: 'Rewrite the formula until only ⊤ (or ⊥) is left. Type ⊤ as ?! and ⊥ as !?.',
        items: eqs([['(P /\\ Q) -> P', '?!'], ['P -> (P \\/ Q)', '?!'], ['P -> (Q -> P)', '?!'], ['(P -> Q) /\\ (P /\\ ~Q)', '!?'], ['P /\\ ~(P \\/ Q)', '!?'], ['(P /\\ (P -> Q)) -> Q', '?!']], 'prop'),
        gen: null },
      { id: 'eqr', name: 'Random proofs', type: 'eq', about: 'Freshly generated each time. Each one can be done in nine steps or fewer.',
        items: [], gen: r => randomEq(r) },
    ],
  };

  /* ---------- Week 3: natural deduction ---------- */
  // no: a rule that can't be used, because the question is to prove that rule.
  const nds = (list, fol) => list.map(([prem, goal, sol, no]) => ({ prem, goal, sol, fol: !!fol, ...(no && { no, q: `This is the rule ${no}. Prove it without using ${no}.` }) }));
  const W3 = {
    id: 'w3', wk: 'Week 3', topic: 'Topic 1', title: 'Natural deduction',
    sets: [
      { id: 'lw3', name: 'Lecture examples', type: 'nd', about: 'Every proof from lectures 5 and 6, plus the first one from lecture 12. Try each one before you look at the model answer.',
        items: nds([
          [['P /\\ Q', 'R'], 'Q /\\ R', 'P /\\ Q :PR\nR :PR\nQ :/\\E 1\nQ /\\ R :/\\I 3,2'],
          [['(P /\\ Q) /\\ R'], 'P /\\ (Q /\\ R)', '(P /\\ Q) /\\ R :PR\nP /\\ Q :/\\E 1\nP :/\\E 2\nQ :/\\E 2\nR :/\\E 1\nQ /\\ R :/\\I 4,5\nP /\\ (Q /\\ R) :/\\I 3,6'],
          [['P /\\ Q'], 'P \\/ Q', 'P /\\ Q :PR\nP :/\\E 1\nP \\/ Q :\\/I 2'],
          [['P -> Q -> R', 'P', 'Q'], 'P /\\ R', 'P -> Q -> R :PR\nP :PR\nQ :PR\nQ -> R :->E 1,2\nR :->E 4,3\nP /\\ R :/\\I 2,5'],
          [['Q'], 'P -> Q /\\ P', 'Q :PR\n  P :AS\n  Q /\\ P :/\\I 1,2\nP -> Q /\\ P :->I 2-3'],
          [['P -> Q -> R'], 'P /\\ Q -> R', 'P -> Q -> R :PR\n  P /\\ Q :AS\n  P :/\\E 2\n  Q -> R :->E 1,3\n  Q :/\\E 2\n  R :->E 4,5\nP /\\ Q -> R :->I 2-6'],
          [[], 'P /\\ P <-> P', '  P /\\ P :AS\n  P :/\\E 1\n--\n  P :AS\n  P /\\ P :/\\I 4,4\nP /\\ P <-> P :<->I 1-2,4-5'],
          [['P -> Q'], '~Q -> ~P', 'P -> Q :PR\n  ~Q :AS\n  ~P :MT 1,2\n~Q -> ~P :->I 2-3'],
          [['P \\/ Q'], 'Q \\/ P', 'P \\/ Q :PR\n  P :AS\n  Q \\/ P :\\/I 2\n--\n  Q :AS\n  Q \\/ P :\\/I 5\nQ \\/ P :\\/E 1,2-3,5-6'],
          [['Q -> R'], 'P \\/ Q -> P \\/ R', 'Q -> R :PR\n  P \\/ Q :AS\n    P :AS\n    P \\/ R :\\/I 3\n  --\n    Q :AS\n    R :->E 1,6\n    P \\/ R :\\/I 7\n  P \\/ R :\\/E 2,3-4,6-8\nP \\/ Q -> P \\/ R :->I 2-9'],
          [['P /\\ ~Q -> R', '~R', 'P'], 'Q', 'P /\\ ~Q -> R :PR\n~R :PR\nP :PR\n~(P /\\ ~Q) :MT 1,2\n~P \\/ ~~Q :DeM 4\n  ~P :AS\n  !? :~E 3,6\n  Q :!?E 7\n--\n  ~~Q :AS\n  Q :~~E 10\nQ :\\/E 5,6-8,10-11'],
          [['A <-> (~A /\\ ~B)'], '~A /\\ B', 'A <-> (~A /\\ ~B) :PR\n  A :AS\n  ~A /\\ ~B :<->E 1,2\n  ~A :/\\E 3\n  !? :~E 2,4\n~A :~I 2-5\n  ~B :AS\n  ~A /\\ ~B :/\\I 6,7\n  A :<->E 1,8\n  !? :~E 9,6\nB :PBC 7-10\n~A /\\ B :/\\I 6,11'],
          [['(R /\\ ~L) \\/ (L /\\ ~R)', 'L <-> (R <-> D)'], '~D', '(R /\\ ~L) \\/ (L /\\ ~R) :PR\nL <-> (R <-> D) :PR\n  R /\\ ~L :AS\n  ~L :/\\E 3\n  ~(R <-> D) :BMT 2,4\n  R <-> ~D :NBD 5\n  R :/\\E 3\n  ~D :<->E 6,7\n--\n  L /\\ ~R :AS\n  L :/\\E 10\n  R <-> D :<->E 2,11\n  ~R :/\\E 10\n  ~D :BMT 12,13\n~D :\\/E 1,3-8,10-14'],
          [['L <-> ~R', 'L <-> (R <-> D)'], '~D', 'L <-> ~R :PR\nL <-> (R <-> D) :PR\n  L :AS\n  ~R :<->E 1,3\n  R <-> D :<->E 2,3\n  ~D :BMT 5,4\n--\n  ~L :AS\n  ~(R <-> D) :BMT 2,8\n  R <-> ~D :NBD 9\n  ~~R :BMT 1,8\n  R :~~E 11\n  ~D :<->E 10,12\n~D :LEM 3-6,8-13'],
        ]) },
      { id: 'nda', name: 'Direct rules', type: 'nd', about: 'Write a formula, a colon, then the rule and the lines it uses. Example: Q :->E 1,2',
        items: nds([
          [['P /\\ Q'], 'Q /\\ P', 'P /\\ Q :PR\nQ :/\\E 1\nP :/\\E 1\nQ /\\ P :/\\I 2,3'],
          [['P -> Q', 'P'], 'Q \\/ R', 'P -> Q :PR\nP :PR\nQ :->E 1,2\nQ \\/ R :\\/I 3'],
          [['P -> (Q -> R)', 'P /\\ Q'], 'R', 'P -> (Q -> R) :PR\nP /\\ Q :PR\nP :/\\E 2\nQ -> R :->E 1,3\nQ :/\\E 2\nR :->E 4,5'],
          [['P /\\ (Q /\\ R)'], '(P /\\ Q) /\\ R', 'P /\\ (Q /\\ R) :PR\nP :/\\E 1\nQ /\\ R :/\\E 1\nQ :/\\E 3\nR :/\\E 3\nP /\\ Q :/\\I 2,4\n(P /\\ Q) /\\ R :/\\I 6,5'],
          [['P <-> Q', 'Q -> R', 'P'], 'R', 'P <-> Q :PR\nQ -> R :PR\nP :PR\nQ :<->E 1,3\nR :->E 2,4'],
          [['P', '~P'], 'Q', 'P :PR\n~P :PR\n!? :~E 1,2\nQ :!?E 3'],
        ]) },
      { id: 'ndb', name: 'Conditional proof', type: 'nd', about: 'To prove ϕ → ψ, indent, assume ϕ with :AS, and work down to ψ. Then step back out and cite the whole subproof with ->I.',
        items: nds([
          [[], 'P -> P', '  P :AS\nP -> P :->I 1-1'],
          [['P -> Q', 'Q -> R'], 'P -> R', 'P -> Q :PR\nQ -> R :PR\n  P :AS\n  Q :->E 1,3\n  R :->E 2,4\nP -> R :->I 3-5'],
          [[], 'P -> (Q -> P)', '  P :AS\n    Q :AS\n    P /\\ Q :/\\I 1,2\n    P :/\\E 3\n  Q -> P :->I 2-4\nP -> (Q -> P) :->I 1-5'],
          [['P -> (Q -> R)'], '(P /\\ Q) -> R', 'P -> (Q -> R) :PR\n  P /\\ Q :AS\n  P :/\\E 2\n  Q -> R :->E 1,3\n  Q :/\\E 2\n  R :->E 4,5\n(P /\\ Q) -> R :->I 2-6'],
          [['(P /\\ Q) -> R'], 'P -> (Q -> R)', '(P /\\ Q) -> R :PR\n  P :AS\n    Q :AS\n    P /\\ Q :/\\I 2,3\n    R :->E 1,4\n  Q -> R :->I 3-5\nP -> (Q -> R) :->I 2-6'],
          [['P -> (Q /\\ R)'], '(P -> Q) /\\ (P -> R)', 'P -> (Q /\\ R) :PR\n  P :AS\n  Q /\\ R :->E 1,2\n  Q :/\\E 3\nP -> Q :->I 2-4\n  P :AS\n  Q /\\ R :->E 1,6\n  R :/\\E 7\nP -> R :->I 6-8\n(P -> Q) /\\ (P -> R) :/\\I 5,9'],
          [['P -> Q', 'Q -> P'], 'P <-> Q', 'P -> Q :PR\nQ -> P :PR\n  P :AS\n  Q :->E 1,3\n--\n  Q :AS\n  P :->E 2,6\nP <-> Q :<->I 3-4,6-7'],
        ]) },
      { id: 'ndc', name: 'Proof by cases', type: 'nd', about: 'To use ϕ ∨ ψ, make one subproof from ϕ and another from ψ, both ending in the same formula. Put -- between them.',
        items: nds([
          [['P \\/ Q'], 'Q \\/ P', 'P \\/ Q :PR\n  P :AS\n  Q \\/ P :\\/I 2\n--\n  Q :AS\n  Q \\/ P :\\/I 5\nQ \\/ P :\\/E 1,2-3,5-6'],
          [['P -> R', 'Q -> R'], '(P \\/ Q) -> R', 'P -> R :PR\nQ -> R :PR\n  P \\/ Q :AS\n    P :AS\n    R :->E 1,4\n  --\n    Q :AS\n    R :->E 2,7\n  R :\\/E 3,4-5,7-8\n(P \\/ Q) -> R :->I 3-9'],
          [['P \\/ Q', '~P'], 'Q', 'P \\/ Q :PR\n~P :PR\n  P :AS\n  !? :~E 3,2\n  Q :!?E 4\n--\n  Q :AS\nQ :\\/E 1,3-5,7-7'],
          [['P /\\ (Q \\/ R)'], '(P /\\ Q) \\/ (P /\\ R)', 'P /\\ (Q \\/ R) :PR\nP :/\\E 1\nQ \\/ R :/\\E 1\n  Q :AS\n  P /\\ Q :/\\I 2,4\n  (P /\\ Q) \\/ (P /\\ R) :\\/I 5\n--\n  R :AS\n  P /\\ R :/\\I 2,8\n  (P /\\ Q) \\/ (P /\\ R) :\\/I 9\n(P /\\ Q) \\/ (P /\\ R) :\\/E 3,4-6,8-10'],
          [['P \\/ (Q /\\ R)'], 'P \\/ Q', 'P \\/ (Q /\\ R) :PR\n  P :AS\n  P \\/ Q :\\/I 2\n--\n  Q /\\ R :AS\n  Q :/\\E 5\n  P \\/ Q :\\/I 6\nP \\/ Q :\\/E 1,2-3,5-7'],
          [['~P \\/ Q'], 'P -> Q', '~P \\/ Q :PR\n  P :AS\n    ~P :AS\n    !? :~E 2,3\n    Q :!?E 4\n  --\n    Q :AS\n  Q :\\/E 1,3-5,7-7\nP -> Q :->I 2-8'],
        ]) },
      { id: 'ndd', name: 'Negation', type: 'nd', about: 'To prove ¬ϕ, assume ϕ and reach ⊥ (type !?), then use ~I.',
        items: nds([
          [['P'], '~~P', 'P :PR\n  ~P :AS\n  !? :~E 1,2\n~~P :~I 2-3'],
          [['P -> Q', '~Q'], '~P', 'P -> Q :PR\n~Q :PR\n  P :AS\n  Q :->E 1,3\n  !? :~E 4,2\n~P :~I 3-5'],
          [['P -> Q'], '~Q -> ~P', 'P -> Q :PR\n  ~Q :AS\n    P :AS\n    Q :->E 1,3\n    !? :~E 4,2\n  ~P :~I 3-5\n~Q -> ~P :->I 2-6'],
          [['P -> ~P'], '~P', 'P -> ~P :PR\n  P :AS\n  ~P :->E 1,2\n  !? :~E 2,3\n~P :~I 2-4'],
          [['~P'], 'P -> Q', '~P :PR\n  P :AS\n  !? :~E 2,1\n  Q :!?E 3\nP -> Q :->I 2-4'],
          [['P /\\ ~Q'], '~(P -> Q)', 'P /\\ ~Q :PR\n  P -> Q :AS\n  P :/\\E 1\n  Q :->E 2,3\n  ~Q :/\\E 1\n  !? :~E 4,5\n~(P -> Q) :~I 2-6'],
          [['~(P \\/ Q)'], '~P /\\ ~Q', '~(P \\/ Q) :PR\n  P :AS\n  P \\/ Q :\\/I 2\n  !? :~E 3,1\n~P :~I 2-4\n  Q :AS\n  P \\/ Q :\\/I 6\n  !? :~E 7,1\n~Q :~I 6-8\n~P /\\ ~Q :/\\I 5,9'],
          [['~P \\/ ~Q'], '~(P /\\ Q)', '~P \\/ ~Q :PR\n  P /\\ Q :AS\n    ~P :AS\n    P :/\\E 2\n    !? :~E 4,3\n  --\n    ~Q :AS\n    Q :/\\E 2\n    !? :~E 8,7\n  !? :\\/E 1,3-5,7-9\n~(P /\\ Q) :~I 2-10'],
        ]) },
      { id: 'ndm', name: 'MT, DeM, LEM, BMT and NBD', type: 'nd', about: 'The shortcut rules from lecture 6. BMT is MT for ↔, NBD moves ¬ inside ↔, and LEM splits into the cases ϕ and ¬ϕ.',
        items: nds([
          [['P <-> Q', '~Q'], '~P', 'P <-> Q :PR\n~Q :PR\n~P :BMT 1,2'],
          [['~(P <-> Q)', 'P'], '~Q', '~(P <-> Q) :PR\nP :PR\nP <-> ~Q :NBD 1\n~Q :<->E 3,2'],
          [['P -> Q', '~P -> Q'], 'Q', 'P -> Q :PR\n~P -> Q :PR\n  P :AS\n  Q :->E 1,3\n--\n  ~P :AS\n  Q :->E 2,6\nQ :LEM 3-4,6-7'],
          [[], 'P \\/ ~P', '  P :AS\n  P \\/ ~P :\\/I 1\n--\n  ~P :AS\n  P \\/ ~P :\\/I 4\nP \\/ ~P :LEM 1-2,4-5'],
          [['~(P \\/ Q)', 'R -> P'], '~R', '~(P \\/ Q) :PR\nR -> P :PR\n~P /\\ ~Q :DeM 1\n~P :/\\E 3\n~R :MT 2,4'],
          [['P <-> Q', 'Q <-> R', '~R'], '~P', 'P <-> Q :PR\nQ <-> R :PR\n~R :PR\n~Q :BMT 2,3\n~P :BMT 1,4'],
          [['~(P /\\ Q)', 'P'], '~Q', '~(P /\\ Q) :PR\nP :PR\n~P \\/ ~Q :DeM 1\n  ~P :AS\n  !? :~E 2,4\n  ~Q :!?E 5\n--\n  ~Q :AS\n~Q :\\/E 3,4-6,8-8'],
          [['P', 'Q -> ~P'], '~Q', 'P :PR\nQ -> ~P :PR\n~~P :~~I 1\n~Q :MT 2,3'],
        ]) },
      { id: 'ndt', name: '⊤I: using ⊤ in a proof', type: 'nd', about: '⊤ is always true, so ⊤I lets you write it on any line and cite nothing. Type ⊤ as ?! and the rule as TI, as in the week 3 practical.',
        items: nds([
          [[], 'P -> ?!', '  P :AS\n  ?! :TI\nP -> ?! :->I 1-2'],
          [['?! -> P'], 'P', '?! -> P :PR\n?! :TI\nP :->E 1,2'],
          [['~?!'], 'Q', '~?! :PR\n?! :TI\n!? :~E 2,1\nQ :!?E 3'],
          [[], '(P /\\ ?!) <-> P', '  P /\\ ?! :AS\n  P :/\\E 1\n--\n  P :AS\n  ?! :TI\n  P /\\ ?! :/\\I 4,5\nP /\\ ?! <-> P :<->I 1-2,4-6'],
          [[], '(P \\/ ~P) <-> ?!', '  P \\/ ~P :AS\n  ?! :TI\n--\n  ?! :AS\n    P :AS\n    P \\/ ~P :\\/I 5\n  --\n    ~P :AS\n    P \\/ ~P :\\/I 8\n  P \\/ ~P :LEM 5-6,8-9\nP \\/ ~P <-> ?! :<->I 1-2,4-10'],
        ]) },
      { id: 'nde', name: 'Proof by contradiction (hard)', type: 'nd', about: 'When nothing direct works, assume the negation of the goal, reach ⊥, and use PBC (proof by contradiction).',
        items: nds([
          [['~~P'], 'P', '~~P :PR\n  ~P :AS\n  !? :~E 2,1\nP :PBC 2-3'],
          [['~P -> P'], 'P', '~P -> P :PR\n  ~P :AS\n  P :->E 1,2\n  !? :~E 3,2\nP :PBC 2-4'],
          [['~Q -> ~P'], 'P -> Q', '~Q -> ~P :PR\n  P :AS\n    ~Q :AS\n    ~P :->E 1,3\n    !? :~E 2,4\n  Q :PBC 3-5\nP -> Q :->I 2-6'],
          [[], 'P \\/ ~P', '  ~(P \\/ ~P) :AS\n    P :AS\n    P \\/ ~P :\\/I 2\n    !? :~E 3,1\n  ~P :~I 2-4\n  P \\/ ~P :\\/I 5\n  !? :~E 6,1\nP \\/ ~P :PBC 1-7'],
          [['~(P -> Q)'], 'P /\\ ~Q', '~(P -> Q) :PR\n  ~P :AS\n    P :AS\n    !? :~E 3,2\n    Q :!?E 4\n  P -> Q :->I 3-5\n  !? :~E 6,1\nP :PBC 2-7\n  Q :AS\n    P :AS\n    Q /\\ P :/\\I 9,10\n    Q :/\\E 11\n  P -> Q :->I 10-12\n  !? :~E 13,1\n~Q :~I 9-14\nP /\\ ~Q :/\\I 8,15'],
          [['~(P /\\ Q)'], '~P \\/ ~Q', '~(P /\\ Q) :PR\n  ~(~P \\/ ~Q) :AS\n    ~P :AS\n    ~P \\/ ~Q :\\/I 3\n    !? :~E 4,2\n  P :PBC 3-5\n    ~Q :AS\n    ~P \\/ ~Q :\\/I 7\n    !? :~E 8,2\n  Q :PBC 7-9\n  P /\\ Q :/\\I 6,10\n  !? :~E 11,1\n~P \\/ ~Q :PBC 2-12'],
          [['P -> Q'], '~P \\/ Q', 'P -> Q :PR\n  ~(~P \\/ Q) :AS\n    P :AS\n    Q :->E 1,3\n    ~P \\/ Q :\\/I 4\n    !? :~E 5,2\n  ~P :~I 3-6\n  ~P \\/ Q :\\/I 7\n  !? :~E 8,2\n~P \\/ Q :PBC 2-9'],
          [[], '((P -> Q) -> P) -> P', '  (P -> Q) -> P :AS\n    ~P :AS\n      P :AS\n      !? :~E 3,2\n      Q :!?E 4\n    P -> Q :->I 3-5\n    P :->E 1,6\n    !? :~E 7,2\n  P :PBC 2-8\n((P -> Q) -> P) -> P :->I 1-9'],
        ]) },
    ],
  };

  /* ---------- Week 4: predicate logic ---------- */
  const K1 = { 'S(x)': 'x is a student', 'P(x)': 'x passed', 'a': 'Aisha' };
  const K2 = { 'L(x,y)': 'x likes y', 'a': 'Aisha', 'b': 'Ben' };
  const K3 = { 'C(x)': 'x is a cat', 'D(x)': 'x is a dog', 'H(x,y)': 'x chases y' };
  const K4 = { 'E(x)': 'x is even', 'Q(x)': 'x is prime', 'G(x,y)': 'x is greater than y' };
  const structQ = r => {
    const dom = [1, 2, 3], P = dom.filter(() => r.chance(0.55)), R = dom.flatMap(a => dom.map(b => [a, b])).filter(() => r.chance(0.42));
    const m = { dom, preds: { P: new Set(P.map(String)), R: new Set(R.map(x => x.join(','))) }, consts: {} };
    const pool = ['Ax P(x)', 'Ex ~P(x)', 'AxEy R(x,y)', 'ExAy R(x,y)', 'Ex R(x,x)', 'Ax R(x,x)', 'AyEx R(x,y)', 'EyAx R(x,y)', 'AxAy(R(x,y) -> R(y,x))', 'Ax(P(x) -> Ey R(x,y))', 'Ex(P(x) /\\ R(x,x))', 'Ax(P(x) -> R(x,x))', 'Ex(P(x) /\\ ~Ey R(x,y))', 'AxAy((P(x) /\\ P(y)) -> R(x,y))', 'Ex(P(x) -> Ay P(y))'];
    const fs = r.sample(pool, 4).map(QF);
    const pr = xs => (xs.length ? `{${xs.map(x => (Array.isArray(x) ? `(${x})` : x)).join(', ')}}` : '∅');
    return { q: `The domain is {1, 2, 3}, with P = ${pr(P)} and R = ${pr(R)}. Tick every sentence that is true.`, multi: true, rel: { X: dom, R, mark: P }, opts: fs.map(f => L.show(f)), a: fs.map((f, i) => (L.sat(f, m) ? i : -1)).filter(i => i >= 0), why: fs.map(f => `${L.show(f)} is ${L.sat(f, m) ? 'true' : 'false'}`).join('. ') + '.' };
  };
  const KA = { 'IsUser(u)': 'u is a user', 'IsAdmin(u)': 'u is an admin user', 'IsLocked(f)': 'f is a locked file', 'HasAccess(u,f)': 'user u has access to file f', 'CanRead(u,f)': 'user u can read file f' };
  const REQ2 = 'AuAf(IsAdmin(u) -> CanRead(u,f))', REQ4 = 'AuAf(CanRead(u,f) -> HasAccess(u,f) /\\ ~IsLocked(f))';
  const W4 = {
    id: 'w4', wk: 'Week 4', topic: 'Topic 2', title: 'Predicate logic',
    sets: [
      { id: 'lw4', name: 'Lecture examples', type: 'nd', about: 'The arguments from lectures 7 and 8. In ∀I and ∃E, use a new name such as a or x0 for the unknown individual.',
        items: nds([
          [['Ax(B(x) -> F(x))', 'B(b)'], 'F(b)', 'Ax(B(x) -> F(x)) :PR\nB(b) :PR\nB(b) -> F(b) :AE 1\nF(b) :->E 3,2'],
          [['B(c)', '~F(c)'], 'Ex(B(x) /\\ ~F(x))', 'B(c) :PR\n~F(c) :PR\nB(c) /\\ ~F(c) :/\\I 1,2\nEx(B(x) /\\ ~F(x)) :EI 3'],
          [['Swan(c)', '~White(c)'], '~Ax(Swan(x) -> White(x))', 'Swan(c) :PR\n~White(c) :PR\n  Ax(Swan(x) -> White(x)) :AS\n  Swan(c) -> White(c) :AE 3\n  White(c) :->E 4,1\n  !? :~E 5,2\n~Ax(Swan(x) -> White(x)) :~I 3-6'],
          [['Ax L(x,b)', 'Ay(L(b,y) -> y = m)'], 'b = m', 'Ax L(x,b) :PR\nAy(L(b,y) -> y = m) :PR\nL(b,b) :AE 1\nL(b,b) -> b = m :AE 2\nb = m :->E 4,3'],
          [['Ax(B(x) -> F(x))', 'Ax B(x)'], 'Ax F(x)', 'Ax(B(x) -> F(x)) :PR\nAx B(x) :PR\nB(a) -> F(a) :AE 1\nB(a) :AE 2\nF(a) :->E 3,4\nAx F(x) :AI 5'],
          [['Ax L(x,b)', 'Ay(L(b,y) -> y = m)'], 'Ax L(x,m)', 'Ax L(x,b) :PR\nAy(L(b,y) -> y = m) :PR\nL(b,b) :AE 1\nL(b,b) -> b = m :AE 2\nb = m :->E 4,3\nL(a,b) :AE 1\nL(a,m) :=E 5,6\nAx L(x,m) :AI 7'],
          [['Ax(B(x) -> F(x))', 'Ex B(x)'], 'Ex F(x)', 'Ax(B(x) -> F(x)) :PR\nEx B(x) :PR\n  B(a) :AS\n  B(a) -> F(a) :AE 1\n  F(a) :->E 4,3\n  Ex F(x) :EI 5\nEx F(x) :EE 2,3-6'],
          [[REQ2, REQ4, 'IsAdmin(a)', 'IsLocked(g)'], '!?', `${REQ2} :PR\n${REQ4} :PR\nIsAdmin(a) :PR\nIsLocked(g) :PR\nAf(IsAdmin(a) -> CanRead(a,f)) :AE 1\nIsAdmin(a) -> CanRead(a,g) :AE 5\nCanRead(a,g) :->E 6,3\nAf(CanRead(a,f) -> HasAccess(a,f) /\\ ~IsLocked(f)) :AE 2\nCanRead(a,g) -> HasAccess(a,g) /\\ ~IsLocked(g) :AE 8\nHasAccess(a,g) /\\ ~IsLocked(g) :->E 9,7\n~IsLocked(g) :/\\E 10\n!? :~E 4,11`],
        ], true).concat([
          { type: 'eq', a: 'Ex(B(x) -> F(x))', b: 'Ex ~B(x) \\/ Ex F(x)', mode: 'fol', sol: 'Ex(B(x) -> F(x)) :LHS\nEx(~B(x) \\/ F(x)) :Cond\nEx ~B(x) \\/ Ex F(x) :QD' },
          { type: 'cm', q: 'The moon is made of rock. Some rocks float in water. Therefore, the moon floats in water. Show that this is invalid.', t: ['R(m)', 'Ex(R(x) /\\ F(x))'], f: ['F(m)'] },
        ]) },
      { id: 'free', name: 'Free and bound variables', type: 'pick', about: 'A variable is bound if it sits inside the scope of a quantifier for that same variable. Otherwise it is free.',
        items: ['Ax(P(x) -> Q(y))', 'Ax P(x) -> Q(x)', 'Ex(R(x,y) /\\ Ay S(y,x))', 'AxEy R(x,y) \\/ P(y)', 'Ax(P(x) /\\ Ex Q(x)) -> R(x,z)', 'Ey(R(x,y) -> Ax R(x,y))'].map(f => ({ f, ask: 'free', fol: true })) },
      { id: 'trq', name: 'English to predicate logic', type: 'tr', about: '“All A are B” uses →. “Some A is B” uses ∧. Any equivalent formula is accepted.',
        items: [
          ['Every student passed.', K1, 'Ax(S(x) -> P(x))'],
          ['Some student passed.', K1, 'Ex(S(x) /\\ P(x))'],
          ['No student passed.', K1, 'Ax(S(x) -> ~P(x))'],
          ['Not every student passed.', K1, 'Ex(S(x) /\\ ~P(x))'],
          ['Only students passed.', K1, 'Ax(P(x) -> S(x))'],
          ['Aisha is a student who passed.', K1, 'S(a) /\\ P(a)'],
          ['If Aisha passed, then every student passed.', K1, 'P(a) -> Ax(S(x) -> P(x))'],
          ['Everyone likes someone.', K2, 'AxEy L(x,y)'],
          ['There is someone whom everyone likes.', K2, 'EyAx L(x,y)'],
          ['Nobody likes Ben.', K2, '~Ex L(x,b)'],
          ['Everyone who likes Aisha likes Ben.', K2, 'Ax(L(x,a) -> L(x,b))'],
          ['Aisha likes everyone except herself.', K2, 'Ax(L(a,x) <-> ~(x=a))'],
          ['Every dog chases some cat.', K3, 'Ax(D(x) -> Ey(C(y) /\\ H(x,y)))'],
          ['Some cat is chased by every dog.', K3, 'Ey(C(y) /\\ Ax(D(x) -> H(x,y)))'],
          ['No cat chases a dog.', K3, 'AxAy((C(x) /\\ D(y)) -> ~H(x,y))'],
          ['For every number there is a greater prime.', K4, 'AxEy(Q(y) /\\ G(y,x))'],
          ['There is exactly one even prime.', K4, 'Ex((E(x) /\\ Q(x)) /\\ Ay((E(y) /\\ Q(y)) -> y=x))'],
          ['There are at least two primes.', K4, 'ExEy((Q(x) /\\ Q(y)) /\\ ~(x=y))'],
        ].map(([en, key, a]) => ({ en, key, a, mode: 'fol' })) },
      { id: 'acc', name: 'Access control requirements', type: 'tr', about: 'The system from lecture 7. Any equivalent formula is accepted. Predicate names can be whole words: IsAdmin(u).',
        items: [
          ['Admins are a special kind of user.', 'Au(IsAdmin(u) -> IsUser(u))'],
          ['Admins can read every file on the storage system.', REQ2],
          ['Non-admin users cannot read locked files.', 'AuAf(~IsAdmin(u) /\\ IsLocked(f) -> ~CanRead(u,f))'],
          ['A user can read a file only if they have permission and the file is not locked.', REQ4],
          ['There is at least one file that no non-admin user has permission to access.', 'EfAu(~IsAdmin(u) -> ~HasAccess(u,f))'],
          ['If a file is locked, no user can read it unless they are an admin.', 'Af(IsLocked(f) -> Au(CanRead(u,f) -> IsAdmin(u)))'],
          ['Some file can be read by everyone.', 'EfAu CanRead(u,f)'],
          ['No admin has access to every file.', '~Eu(IsAdmin(u) /\\ Af HasAccess(u,f))'],
        ].map(([en, a]) => ({ en, key: KA, a, mode: 'fol' })) },
      { id: 'par', name: 'Odd and even numbers', type: 'nd', about: 'Lecture 8 proofs about numbers. EQR does the same thing to both sides of an equation, PolyEq (“arithmetic” on the slides) tidies up, and Chain joins the equations together.',
        items: [
          [['Ax(IsOdd(x) <-> Ey(x = 2*y + 1))'], 'IsOdd(5)', 'Ax(IsOdd(x) <-> Ey(x = 2*y + 1)) :PR\nIsOdd(5) <-> Ey(5 = 2*y + 1) :AE 1\n5 = 2*2 + 1 :PolyEq\nEy(5 = 2*y + 1) :EI 3\nIsOdd(5) :<->E 2,4'],
          [['Ax(IsEven(x) <-> Ey(x = 2*y))'], 'IsEven(4*a)', 'Ax(IsEven(x) <-> Ey(x = 2*y)) :PR\nIsEven(4*a) <-> Ey(4*a = 2*y) :AE 1\n4*a = 2*(2*a) :PolyEq\nEy(4*a = 2*y) :EI 3\nIsEven(4*a) :<->E 2,4'],
          [['Ex(n = 2*x + 1)'], 'Ex(n^2 = 2*x + 1)', 'Ex(n = 2*x + 1) :PR\n  n = 2*m + 1 :AS\n  n^2 = (2*m + 1)^2 :EQR 2\n  ... = 2*(2*m^2 + 2*m) + 1 :PolyEq\n  n^2 = 2*(2*m^2 + 2*m) + 1 :Chain 3-4\n  Ex(n^2 = 2*x + 1) :EI 5\nEx(n^2 = 2*x + 1) :EE 1,2-6'],
          [['Ex(n = 2*x)'], 'Ex(n^2 = 2*x)', 'Ex(n = 2*x) :PR\n  n = 2*m :AS\n  n^2 = (2*m)^2 :EQR 2\n  ... = 2*(2*m^2) :PolyEq\n  n^2 = 2*(2*m^2) :Chain 3-4\n  Ex(n^2 = 2*x) :EI 5\nEx(n^2 = 2*x) :EE 1,2-6'],
          [['Ex(a = 2*x)', 'Ex(b = 2*x)'], 'Ex(a + b = 2*x)', 'Ex(a = 2*x) :PR\nEx(b = 2*x) :PR\n  a = 2*m :AS\n    b = 2*n :AS\n    a + b = 2*m + b :EQR 3\n    ... = 2*m + 2*n :EQR 4\n    ... = 2*(m + n) :PolyEq\n    a + b = 2*(m + n) :Chain 5-7\n    Ex(a + b = 2*x) :EI 8\n  Ex(a + b = 2*x) :EE 2,4-9\nEx(a + b = 2*x) :EE 1,3-10'],
          [['Ax(IsOdd(x) <-> Ey(x = 2*y + 1))', 'IsOdd(a)'], 'Ey(a + 1 = 2*y)', 'Ax(IsOdd(x) <-> Ey(x = 2*y + 1)) :PR\nIsOdd(a) :PR\nIsOdd(a) <-> Ey(a = 2*y + 1) :AE 1\nEy(a = 2*y + 1) :<->E 3,2\n  a = 2*m + 1 :AS\n  a + 1 = (2*m + 1) + 1 :EQR 5\n  ... = 2*(m + 1) :PolyEq\n  a + 1 = 2*(m + 1) :Chain 6-7\n  Ey(a + 1 = 2*y) :EI 8\nEy(a + 1 = 2*y) :EE 4,5-9'],
        ].map(([prem, goal, sol]) => ({ prem, goal, sol, num: true })) },
      { id: 'pnq', name: 'PolyNeq: proving ≠', type: 'nd', about: 'PolyNeq gives a line t₁ ≠ t₂ when the two sides can never be equal, and it cites nothing. Type ≠ as !=. It says the same as ¬(t₁ = t₂), so it works with ¬E. It is on your reference sheet, not on the slides.',
        items: [
          [[], '2 + 2 != 5', '2 + 2 != 5 :PolyNeq'],
          [[], 'An(n + 1 != n)', 'a + 1 != a :PolyNeq\nAn(n + 1 != n) :AI 1'],
          [[], 'Ex(x + x != x*x)', '3 + 3 != 3*3 :PolyNeq\nEx(x + x != x*x) :EI 1'],
          [[], '~Ax(x^2 = 2*x)', '  Ax(x^2 = 2*x) :AS\n  3^2 = 2*3 :AE 1\n  3^2 != 2*3 :PolyNeq\n  !? :~E 2,3\n~Ax(x^2 = 2*x) :~I 1-4'],
          [['a = b'], 'a != b + 1', 'a = b :PR\nb != b + 1 :PolyNeq\na != b + 1 :=E 1,2'],
          [[], '~Ex(x = x + 1)', '  Ex(x = x + 1) :AS\n    m = m + 1 :AS\n    m != m + 1 :PolyNeq\n    !? :~E 2,3\n  !? :EE 1,2-4\n~Ex(x = x + 1) :~I 1-5'],
        ].map(([prem, goal, sol]) => ({ prem, goal, sol, num: true })) },
      { id: 'plt', name: 'PolyLt: proving <', type: 'nd', about: 'PolyLt gives a line t₁ < t₂ when the left side is always smaller, and it cites nothing. It is on your reference sheet, not on the slides.',
        items: [
          [[], '3^2 < 10', '3^2 < 10 :PolyLt'],
          [[], 'Ex(0 < x /\\ x < 5)', '0 < 3 :PolyLt\n3 < 5 :PolyLt\n0 < 3 /\\ 3 < 5 :/\\I 1,2\nEx(0 < x /\\ x < 5) :EI 3'],
          [[], 'An(2*n < n^2 + 2)', '2*a < a^2 + 2 :PolyLt\nAn(2*n < n^2 + 2) :AI 1'],
          [[], 'AnEm(n < m)', 'a < a + 1 :PolyLt\nEm(a < m) :EI 1\nAnEm(n < m) :AI 2'],
          [['Ax(IsBig(x) <-> 100 < x)'], 'IsBig(5^3)', 'Ax(IsBig(x) <-> 100 < x) :PR\nIsBig(5^3) <-> 100 < 5^3 :AE 1\n100 < 5^3 :PolyLt\nIsBig(5^3) :<->E 2,3'],
          [['a = b + 1'], 'b < a', 'a = b + 1 :PR\nb < b + 1 :PolyLt\nb < a :=E 1,2'],
        ].map(([prem, goal, sol]) => ({ prem, goal, sol, num: true })) },
      { id: 'struct', name: 'True in a structure', type: 'mc', about: 'Arrows show R, and filled dots are in P. For ∀, check every element. For ∃, find one that works.', items: [], fixedSeeds: [3, 11, 25, 42], gen: structQ },
      { id: 'cm', name: 'Build a countermodel', type: 'cm', about: 'Choose a domain and say which elements each predicate holds of. Write pairs as [0,1].',
        items: [
          [['Ex P(x)'], ['Ax P(x)']], [['Ex P(x)', 'Ex Q(x)'], ['Ex(P(x) /\\ Q(x))']], [['Ax(P(x) \\/ Q(x))'], ['Ax P(x) \\/ Ax Q(x)']],
          [['Ax(P(x) -> Q(x))', 'Q(a)'], ['P(a)']], [['Ax(P(x) -> Q(x))'], ['Ex P(x)']], [['AxEy R(x,y)'], ['EyAx R(x,y)']],
          [['Ax P(x) -> Ax Q(x)'], ['Ax(P(x) -> Q(x))']],
          [['AxAy(R(x,y) -> R(y,x))', 'AxAyAz((R(x,y) /\\ R(y,z)) -> R(x,z))'], ['Ax R(x,x)']], [['Ax ~R(x,x)', 'AxEy R(x,y)'], ['AxAy(R(x,y) -> R(y,x))']],
        ].map(([t, f]) => ({ t, f })) },
      { id: 'eqf', name: 'Equational proofs with quantifiers', type: 'eq', about: 'QN moves ¬ past a quantifier and flips it, QD splits ∀ over ∧ and ∃ over ∨, and QX swaps two of the same quantifier. The laws from Topic 1 also work inside quantifiers.',
        items: eqs([['~Ex ~P(x)', 'Ax P(x)'], ['~Ax(P(x) -> Q(x))', 'Ex(P(x) /\\ ~Q(x))'], ['~Ex(P(x) /\\ Q(x))', 'Ax(P(x) -> ~Q(x))'], ['~AxEy R(x,y)', 'ExAy ~R(x,y)'], ['~Ex(P(x) /\\ ~Q(x))', 'Ax(P(x) -> Q(x))'], ['Ax P(x) /\\ Ax Q(x)', 'Ax(Q(x) /\\ P(x))'], ['Ex(P(x) -> Q(x))', 'Ax P(x) -> Ex Q(x)'], ['~Ex(P(x) \\/ Q(x))', 'Ax ~P(x) /\\ Ax ~Q(x)']], 'fol') },
      { id: 'ndq', name: 'Natural deduction with quantifiers', type: 'nd', about: 'Type AE, AI, EE, EI for the quantifier rules. For ∀I and ∃E, the name must be new (arbitrary).',
        items: nds([
          [['Ax(P(x) -> Q(x))', 'P(a)'], 'Q(a)', 'Ax(P(x) -> Q(x)) :PR\nP(a) :PR\nP(a) -> Q(a) :AE 1\nQ(a) :->E 3,2'],
          [['P(a) /\\ Q(a)'], 'Ex(P(x) /\\ Q(x))', 'P(a) /\\ Q(a) :PR\nEx(P(x) /\\ Q(x)) :EI 1'],
          [['Ax(P(x) -> Q(x))', 'Ax P(x)'], 'Ax Q(x)', 'Ax(P(x) -> Q(x)) :PR\nAx P(x) :PR\nP(a) -> Q(a) :AE 1\nP(a) :AE 2\nQ(a) :->E 3,4\nAx Q(x) :AI 5'],
          [['Ax(P(x) -> Q(x))', 'Ax(Q(x) -> R(x))'], 'Ax(P(x) -> R(x))', 'Ax(P(x) -> Q(x)) :PR\nAx(Q(x) -> R(x)) :PR\nP(a) -> Q(a) :AE 1\nQ(a) -> R(a) :AE 2\n  P(a) :AS\n  Q(a) :->E 3,5\n  R(a) :->E 4,6\nP(a) -> R(a) :->I 5-7\nAx(P(x) -> R(x)) :AI 8'],
          [['Ax(P(x) -> Q(x))', 'Ex P(x)'], 'Ex Q(x)', 'Ax(P(x) -> Q(x)) :PR\nEx P(x) :PR\n  P(a) :AS\n  P(a) -> Q(a) :AE 1\n  Q(a) :->E 4,3\n  Ex Q(x) :EI 5\nEx Q(x) :EE 2,3-6'],
          [['Ex(P(x) /\\ Q(x))'], 'Ex P(x) /\\ Ex Q(x)', 'Ex(P(x) /\\ Q(x)) :PR\n  P(a) /\\ Q(a) :AS\n  P(a) :/\\E 2\n  Q(a) :/\\E 2\n  Ex P(x) :EI 3\n  Ex Q(x) :EI 4\n  Ex P(x) /\\ Ex Q(x) :/\\I 5,6\nEx P(x) /\\ Ex Q(x) :EE 1,2-7'],
          [['ExAy R(x,y)'], 'AyEx R(x,y)', 'ExAy R(x,y) :PR\n  Ay R(a,y) :AS\n  R(a,b) :AE 2\n  Ex R(x,b) :EI 3\n  AyEx R(x,y) :AI 4\nAyEx R(x,y) :EE 1,2-5'],
          [['~Ex P(x)'], 'Ax ~P(x)', '~Ex P(x) :PR\n  P(a) :AS\n  Ex P(x) :EI 2\n  !? :~E 3,1\n~P(a) :~I 2-4\nAx ~P(x) :AI 5', 'CQ'],
          [['Ax ~P(x)'], '~Ex P(x)', 'Ax ~P(x) :PR\n  Ex P(x) :AS\n    P(a) :AS\n    ~P(a) :AE 1\n    !? :~E 3,4\n  !? :EE 2,3-5\n~Ex P(x) :~I 2-6', 'CQ'],
          [['~Ax P(x)'], 'Ex ~P(x)', '~Ax P(x) :PR\n  ~Ex ~P(x) :AS\n    ~P(a) :AS\n    Ex ~P(x) :EI 3\n    !? :~E 4,2\n  P(a) :PBC 3-5\n  Ax P(x) :AI 6\n  !? :~E 7,1\nEx ~P(x) :PBC 2-8', 'CQ'],
          [['a = b', 'P(a)'], 'P(b)', 'a = b :PR\nP(a) :PR\nP(b) :=E 1,2'],
        ], true) },
    ],
  };

  const API = { W2, EQ, W3, W4, randF, eqs };
  if (typeof module !== 'undefined' && module.exports) module.exports = API; else root.PLogic = API;
})(typeof window !== 'undefined' ? window : globalThis);
