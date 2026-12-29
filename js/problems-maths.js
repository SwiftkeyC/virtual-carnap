// Problems for weeks 5 to 7: sets, induction, cardinality and counting.
// Answers are computed from the engine wherever that is possible, never typed twice.
(function (root) {
  'use strict';
  const L = root.Logic || require('./logic.js'), M = root.Maths || require('./maths.js');
    const eqs = (list, mode) => list.map(([a, b, sol]) => ({ a, b, mode, sol }));
  const setStr = xs => (xs.length ? `{${xs.join(', ')}}` : '∅');
  const num = (label, a) => ({ label, kind: 'num', a });
  const set = (label, a) => ({ label, kind: 'set', a });
  const expr = (label, a, vars = ['k'], from) => ({ label, kind: 'expr', a, vars, from });
  const N = x => M.parseNum(x)({});
  const mc = (q, opts, a, why, extra) => Object.assign({ q, opts, a, why, multi: Array.isArray(a) }, extra);
  const V = i => String.fromCharCode(65 + i);

  /* ---------- Week 5: sets and induction ---------- */
  const evalSet = (f, env, U) => U.filter(x => L.ev(f, Object.fromEntries(Object.keys(env).map(k => [k, env[k].includes(x)]))));
  const calc = (A, B, C, U, exprs) => ({
    q: `Let 𝕌 = ${setStr(U)}, A = ${setStr(A)}, B = ${setStr(B)}, C = ${setStr(C)}. Work out each set.`,
    fields: exprs.map(e => { const f = L.parse(e, 'set'); return set(L.show(f, 'set'), setStr(evalSet(f, { A, B, C }, U))); }),
    sol: 'Do the brackets first. ' + exprs.map(e => { const f = L.parse(e, 'set'); return `${L.show(f, 'set')} = ${setStr(evalSet(f, { A, B, C }, U))}`; }).join('; ') + '.',
  });
  const U8 = [1, 2, 3, 4, 5, 6, 7, 8];
  // sum-type induction: term t(i), closed form c(n), start value s
  const sumInd = (shown, t, c, s, goals, chain) => {
    const at = (e, v) => M.parseNum(e, ['n'])({ n: v });
    const T = M.parseNum(t, ['i']);
    const sub = (e, x) => e.replace(/n/g, x);
    return {
      q: `Prove by induction that ${shown} for all n ≥ ${s}.`,
      fields: [
        num(`Base case: the left side when n = ${s}`, T({ i: s })), num(`Base case: the right side when n = ${s}`, at(c, s)),
        expr('Induction hypothesis: the sum up to k equals', sub(c, 'k')),
        expr('The next term (i = k + 1) is', t.replace(/i/g, '(k+1)')),
        expr('What you must reach: the formula at n = k + 1', sub(c, '(k+1)')),
        { label: 'Inductive step: start from hypothesis + next term, one expression per line, until you reach the target', kind: 'chain', a: sub(c, '(k+1)'), start: `${sub(c, 'k')}+${t.replace(/i/g, '(k+1)')}`, goals, vars: ['k'] },
      ],
      sol: `Base case: both sides are ${at(c, s)}. Assume the claim for k. Then the sum up to k + 1 is\n${chain.join('\n')}\nThat is the formula with n = k + 1, so the claim holds for all n ≥ ${s}.`,
      chainSol: chain,
    };
  };
  const divInd = (d, shown, f, s, m, rest) => {
    const at = v => M.parseNum(f, ['n'])({ n: v });
    return {
      q: `Prove by induction that ${shown} is divisible by ${d} for all n ≥ ${s}. Write f(n) = ${shown}.`,
      fields: [
        num(`Base case: f(${s})`, at(s)),
        expr('f(k + 1), written out', f.replace(/n/g, '(k+1)')),
        expr(`Inductive step: f(k + 1) = ${m === 1 ? '' : m + ' · '}f(k) + ${d} · ( ? ). Fill in the bracket`, rest),
      ],
      sol: `f(${s}) = ${at(s)}, which is divisible by ${d}. If ${d} divides f(k), then f(k + 1) = ${m === 1 ? '' : m + '·'}f(k) + ${d}(${rest}). Both parts are divisible by ${d}, so f(k + 1) is too.`,
    };
  };
  // Carnap-style induction and set-builder proofs, in the layout of lectures 9 and 10.
  const nums = list => list.map(([goal, sol, prem = []]) => ({ type: 'nd', prem, goal, sol, num: true }));
  const sbs = list => list.map(([a, b, sol]) => ({ type: 'eq', a, b, mode: 'sb', sol }));
  const ODD = ['An(sum k<=n (2*k + 1) = (n + 1)^2)', 'sum k<=0 (2*k + 1) = 2*0 + 1 :SumZ\n... = (0 + 1)^2 :PolyEq\nsum k<=0 (2*k + 1) = (0 + 1)^2 :Chain 1-2\n  sum k<=m (2*k + 1) = (m + 1)^2 :AS\n  sum k<=m+1 (2*k + 1) = sum k<=m (2*k + 1) + (2*(m + 1) + 1) :SumS\n  ... = (m + 1)^2 + (2*(m + 1) + 1) :EQR 4\n  ... = ((m + 1) + 1)^2 :PolyEq\n  sum k<=m+1 (2*k + 1) = ((m + 1) + 1)^2 :Chain 5-7\nAn(sum k<=n (2*k + 1) = (n + 1)^2) :Ind 3,4-8'];
  const TRI = ['An(2 * sum k<=n k = n*(n + 1))', 'sum k<=0 k = 0 :SumZ\n2 * sum k<=0 k = 2*0 :EQR 1\n... = 0*(0 + 1) :PolyEq\n2 * sum k<=0 k = 0*(0 + 1) :Chain 2-3\n  2 * sum k<=m k = m*(m + 1) :AS\n  sum k<=m+1 k = sum k<=m k + (m + 1) :SumS\n  2 * sum k<=m+1 k = 2*(sum k<=m k + (m + 1)) :EQR 6\n  ... = 2 * sum k<=m k + 2*(m + 1) :PolyEq\n  ... = m*(m + 1) + 2*(m + 1) :EQR 5\n  ... = (m + 1)*((m + 1) + 1) :PolyEq\n  2 * sum k<=m+1 k = (m + 1)*((m + 1) + 1) :Chain 7-10\nAn(2 * sum k<=n k = n*(n + 1)) :Ind 4,5-11'];
  const EVP = ['AnEx(n*(n + 1) = 2*x)', '0*(0 + 1) = 2*0 :PolyEq\nEx(0*(0 + 1) = 2*x) :EI 1\n  Ex(k*(k + 1) = 2*x) :AS\n    k*(k + 1) = 2*m :AS\n    (k + 1)*((k + 1) + 1) = k*(k + 1) + 2*(k + 1) :PolyEq\n    ... = 2*m + 2*(k + 1) :EQR 4\n    ... = 2*(m + k + 1) :PolyEq\n    (k + 1)*((k + 1) + 1) = 2*(m + k + 1) :Chain 5-7\n    Ex((k + 1)*((k + 1) + 1) = 2*x) :EI 8\n  Ex((k + 1)*((k + 1) + 1) = 2*x) :EE 3,4-9\nAnEx(n*(n + 1) = 2*x) :Ind 2,3-10'];
  const UID = ['A & U', 'A', 'A & U :LHS\n{x | x in A /\\ x in U} :&-def\n{x | x in A /\\ ?!} :U-def\n{x | x in A} :Unit\nA :'];
  const W5 = {
    id: 'w5', wk: 'Week 5', topic: 'Topic 3', title: 'Sets and induction',
    sets: [
      { id: 'lw5', name: 'Lecture examples', type: 'eq', about: 'The examples from lectures 9 and 10, plus the induction proof from lecture 12.',
        items: [
          ...sbs([UID]),
          mc('Let Cars, HGVs, Busses and RoadVehicles be sets. Which one says “no vehicle is both a heavy goods vehicle and a car”?', ['Cars ∩ HGVs = ∅', 'Cars ∪ HGVs = ∅', 'Cars ⊆ HGVs', 'Cars \\ HGVs = ∅'], 0, 'Nothing is in both sets, so the intersection is empty. The sets are disjoint.', { type: 'mc' }),
          ...nums([ODD, TRI, EVP]),
          mc('Which statement is the strong induction rule, StInd?', ['Prove ϕ(0). Then assume ϕ(k) and prove ϕ(k + 1).', 'Fix m, assume ϕ(k) for every k < m, and prove ϕ(m).', 'Prove ϕ(∅). Then assume ϕ(S), and prove ϕ({x} ∪ S) for some x ∉ S.', 'Prove ϕ(m) for one m that you choose.'], 1, 'StInd has no separate base case, because m = 0 is covered: there is no k < 0 to assume anything about. The first option is Ind and the third is FinInd.', { type: 'mc' }),
        ] },
      { id: 'cat', name: 'English into sets', type: 'mc', about: '“All” is ⊆, “no” is an empty intersection, and “some” is a non-empty intersection.',
        items: [
          mc('All cars are road vehicles.', ['Cars ⊆ RoadVehicles', 'RoadVehicles ⊆ Cars', 'Cars ∩ RoadVehicles ≠ ∅', 'Cars ∈ RoadVehicles'], 0, 'Every member of Cars is a member of RoadVehicles.'),
          mc('Some cars are public transport.', ['Cars ⊆ PublicTransport', 'Cars ∩ PublicTransport ≠ ∅', 'Cars ∪ PublicTransport ≠ ∅', 'Cars \\ PublicTransport ≠ ∅'], 1, 'At least one thing is in both sets.'),
          mc('Road vehicles that are not cars include HGVs and busses.', ['HGVs ∪ Busses ⊆ RoadVehicles \\ Cars', 'RoadVehicles \\ Cars ⊆ HGVs ∪ Busses', 'HGVs ∩ Busses ⊆ RoadVehicles \\ Cars', 'HGVs ∪ Busses = RoadVehicles ∩ Cars'], 0, 'Everything that is an HGV or a bus is a road vehicle and not a car. It doesn’t say that nothing else is.'),
          mc('Busses and aeroplanes are both forms of public transport.', ['Busses ∩ Aeroplanes ⊆ PublicTransport', 'PublicTransport ⊆ Busses ∪ Aeroplanes', 'Busses ∪ Aeroplanes ⊆ PublicTransport', 'Busses ∩ Aeroplanes = PublicTransport'], 2, 'Anything in either set is public transport, so the union is a subset.'),
          mc('Some road vehicles are not cars.', ['RoadVehicles ∩ Cars = ∅', 'RoadVehicles \\ Cars ≠ ∅', 'Cars \\ RoadVehicles ≠ ∅', 'RoadVehicles ⊆ Cars∁'], 1, 'Something is left when the cars are taken away.'),
          mc('Tick everything that says “A and B are disjoint”.', ['A ∩ B = ∅', 'A ⊆ B∁', 'A \\ B = A', 'A ∪ B = 𝕌', 'A ∪ B∁ = B∁'], [0, 1, 2, 4], 'All but A ∪ B = 𝕌 say that nothing is in both. That one says that everything is in at least one of them.'),
        ] },
      { id: 'sbp', name: 'Set-builder proofs', type: 'eq', about: 'Turn sets into {x | …} with the -def laws, use the laws of logic inside, then turn back. Type & for ∩, | for ∪, \' for ∁ and “in” for ∈.',
        items: sbs([
          ["(A & B)'", "A' | B'", "(A & B)' :LHS\n{x | ~(x in A & B)} :'-def\n{x | ~(x in A /\\ x in B)} :&-def\n{x | ~(x in A) \\/ ~(x in B)} :DeM\n{x | x in A' \\/ ~(x in B)} :'-def\n{x | x in A' \\/ x in B'} :'-def\nA' | B' :|-def"],
          ["A & A'", '{}', "A & A' :LHS\n{x | x in A /\\ x in A'} :&-def\n{x | x in A /\\ ~(x in A)} :'-def\n{x | !?} :LC\n{} :{}-def"],
          ['A | {}', 'A', 'A | {} :LHS\n{x | x in A \\/ x in {}} :|-def\n{x | x in A \\/ !?} :{}-def\n{x | x in A} :Unit\nA :'],
          ['A \\ B', "A & B'", "A \\ B :LHS\n{x | x in A /\\ ~(x in B)} :\\-def\n{x | x in A /\\ x in B'} :'-def\nA & B' :&-def"],
          ['A & (B | C)', '(A & B) | (A & C)', 'A & (B | C) :LHS\n{x | x in A /\\ x in B | C} :&-def\n{x | x in A /\\ (x in B \\/ x in C)} :|-def\n{x | (x in A /\\ x in B) \\/ (x in A /\\ x in C)} :Dist\n{x | x in A & B \\/ (x in A /\\ x in C)} :&-def\n{x | x in A & B \\/ x in A & C} :&-def\n(A & B) | (A & C) :|-def'],
          ['A | U', 'U', 'A | U :LHS\n{x | x in A \\/ x in U} :|-def\n{x | x in A \\/ ?!} :U-def\n{x | ?!} :Zero\nU :U-def'],
          ['A \\ A', '{}', 'A \\ A :LHS\n{x | x in A /\\ ~(x in A)} :\\-def\n{x | !?} :LC\n{} :{}-def'],
        ]) },
      { id: 'indn', name: 'Induction in Carnap', type: 'nd', about: 'Prove the claim for 0, then open a subproof from ϕ(k) to ϕ(k + 1), and finish with Ind. Lines that start with … = carry on from the line above.',
        items: nums([
          ['An(sum k<=n (2*k) = n*(n + 1))', 'sum k<=0 (2*k) = 2*0 :SumZ\n... = 0*(0 + 1) :PolyEq\nsum k<=0 (2*k) = 0*(0 + 1) :Chain 1-2\n  sum k<=m (2*k) = m*(m + 1) :AS\n  sum k<=m+1 (2*k) = sum k<=m (2*k) + 2*(m + 1) :SumS\n  ... = m*(m + 1) + 2*(m + 1) :EQR 4\n  ... = (m + 1)*((m + 1) + 1) :PolyEq\n  sum k<=m+1 (2*k) = (m + 1)*((m + 1) + 1) :Chain 5-7\nAn(sum k<=n (2*k) = n*(n + 1)) :Ind 3,4-8'],
          ['An(sum k<=n (4*k + 1) = (n + 1)*(2*n + 1))', 'sum k<=0 (4*k + 1) = 4*0 + 1 :SumZ\n... = (0 + 1)*(2*0 + 1) :PolyEq\nsum k<=0 (4*k + 1) = (0 + 1)*(2*0 + 1) :Chain 1-2\n  sum k<=m (4*k + 1) = (m + 1)*(2*m + 1) :AS\n  sum k<=m+1 (4*k + 1) = sum k<=m (4*k + 1) + (4*(m + 1) + 1) :SumS\n  ... = (m + 1)*(2*m + 1) + (4*(m + 1) + 1) :EQR 4\n  ... = ((m + 1) + 1)*(2*(m + 1) + 1) :PolyEq\n  sum k<=m+1 (4*k + 1) = ((m + 1) + 1)*(2*(m + 1) + 1) :Chain 5-7\nAn(sum k<=n (4*k + 1) = (n + 1)*(2*n + 1)) :Ind 3,4-8'],
          ['AnEx(n^3 + 2*n = 3*x)', '0^3 + 2*0 = 3*0 :PolyEq\nEx(0^3 + 2*0 = 3*x) :EI 1\n  Ex(k^3 + 2*k = 3*x) :AS\n    k^3 + 2*k = 3*m :AS\n    (k + 1)^3 + 2*(k + 1) = (k^3 + 2*k) + 3*(k^2 + k + 1) :PolyEq\n    ... = 3*m + 3*(k^2 + k + 1) :EQR 4\n    ... = 3*(m + k^2 + k + 1) :PolyEq\n    (k + 1)^3 + 2*(k + 1) = 3*(m + k^2 + k + 1) :Chain 5-7\n    Ex((k + 1)^3 + 2*(k + 1) = 3*x) :EI 8\n  Ex((k + 1)^3 + 2*(k + 1) = 3*x) :EE 3,4-9\nAnEx(n^3 + 2*n = 3*x) :Ind 2,3-10'],
          ['An(Ex(n = 2*x) \\/ Ex(n = 2*x + 1))', '0 = 2*0 :PolyEq\nEx(0 = 2*x) :EI 1\nEx(0 = 2*x) \\/ Ex(0 = 2*x + 1) :\\/I 2\n  Ex(k = 2*x) \\/ Ex(k = 2*x + 1) :AS\n    Ex(k = 2*x) :AS\n      k = 2*m :AS\n      k + 1 = 2*m + 1 :EQR 6\n      Ex(k + 1 = 2*x + 1) :EI 7\n    Ex(k + 1 = 2*x + 1) :EE 5,6-8\n    Ex(k + 1 = 2*x) \\/ Ex(k + 1 = 2*x + 1) :\\/I 9\n  --\n    Ex(k = 2*x + 1) :AS\n      k = 2*m + 1 :AS\n      k + 1 = (2*m + 1) + 1 :EQR 13\n      ... = 2*(m + 1) :PolyEq\n      k + 1 = 2*(m + 1) :Chain 14-15\n      Ex(k + 1 = 2*x) :EI 16\n    Ex(k + 1 = 2*x) :EE 12,13-17\n    Ex(k + 1 = 2*x) \\/ Ex(k + 1 = 2*x + 1) :\\/I 18\n  Ex(k + 1 = 2*x) \\/ Ex(k + 1 = 2*x + 1) :\\/E 4,5-10,12-19\nAn(Ex(n = 2*x) \\/ Ex(n = 2*x + 1)) :Ind 3,4-20'],
        ]) },
      { id: 'sc', name: 'Set operations', type: 'ans', about: 'Write sets in curly brackets. Order and repeats don’t matter. The empty set is {} or ∅.',
        items: [calc([1, 2, 3, 4], [3, 4, 5], [1, 5, 8], U8, ['A & B', 'A | B', 'A \\ B']), calc([1, 3, 5, 7], [2, 3, 5], [5, 6, 7], U8, ["A'", '(A & B) | C', 'A \\ (B | C)']), calc([2, 4, 6, 8], [1, 2, 3, 4], [4, 5, 6], U8, ["(A | B)'", 'A & (B \\ C)', "A' & B'"])],
        gen: r => { const s = () => U8.filter(() => r.chance(0.45)); const ex = r.sample(['A & B', 'A | C', 'A \\ B', "A'", '(A & B) | C', 'A \\ (B | C)', "(A | B)'", 'A & (B \\ C)', "(A & C)'", '(A \\ B) | (B \\ A)', "(B | C)' | A", '(A | B) & C'], 3); return calc(s(), s(), s(), U8, ex); } },
      { id: 'sm', name: 'Member or subset?', type: 'mc', about: '∈ asks “is this one of the things in the set?”. ⊆ asks “is everything in here also in there?”.',
        items: [
          mc('Let A = {1, 2, {3}}. Tick every true statement.', ['3 ∈ A', '{3} ∈ A', '{3} ⊆ A', '{1, 2} ⊆ A', '{1, 2} ∈ A', '∅ ⊆ A'], [1, 3, 5], 'The members of A are 1, 2 and {3}. So {3} is a member, but 3 is not, and {3} ⊆ A would need 3 ∈ A. ∅ is a subset of every set.'),
          mc('Let B = {∅, {∅}}. Tick every true statement.', ['∅ ∈ B', '∅ ⊆ B', '{∅} ∈ B', '{∅} ⊆ B', '{{∅}} ⊆ B', '{{∅}} ∈ B'], [0, 1, 2, 3, 4], 'B has two members: ∅ and {∅}. {∅} ⊆ B because ∅ ∈ B, and {{∅}} ⊆ B because {∅} ∈ B. But {{∅}} is not itself a member.'),
          mc('Which hold for all sets A and B?', ['A ∩ B ⊆ A', 'A ⊆ A ∩ B', 'A ⊆ A ∪ B', 'A \\ B ⊆ B', 'If A ⊆ B then A ∪ B = B', 'If A ⊆ B then A ∩ B = A'], [0, 2, 4, 5], 'A ⊆ A ∩ B fails when A has something outside B. A \\ B shares nothing with B, so it is only a subset of B when it is empty.'),
        ] },
      { id: 'venn', name: 'Venn diagrams', type: 'venn', about: 'Click the regions that belong to the set.',
        items: ['A & B', "A \\ B", '(A & B) | C', 'A & (B | C)', "(A | B)'", '(A \\ B) | (A \\ C)', "(A & B & C)'", '(A | B) \\ (A & B)'].map(e => ({ e })),
        gen: r => { const n = ['A', 'B', 'C']; const g = d => (d === 0 ? (r.chance(0.2) ? L.Not(L.Atom(r.pick(n))) : L.Atom(r.pick(n))) : L.Bin(r.pick(['and', 'or', 'diff']), g(d - 1), g(d - 1))); let f, on; do { f = g(2); on = L.rows(n).filter(v => L.ev(f, v)).length; } while (L.atoms(f).length < 3 || on < 1 || on > 7); return { e: L.ascii(f, 'set') }; } },
      { id: 'sa', name: 'Set identities', type: 'eq', about: 'The same method as equational proofs, with the laws written for sets. Type & for ∩, | for ∪, \\ for difference and \' for complement (∁).',
        items: eqs([["A & (B | A')", 'A & B'], ["(A \\ B)'", "A' | B"], ['A \\ (B & C)', '(A \\ B) | (A \\ C)'], ['(A | B) \\ C', '(A \\ C) | (B \\ C)'], ['A | (B \\ A)', 'A | B'], ['(A \\ B) | (A & B)', 'A'], ['A \\ (A \\ B)', 'A & B'], ['A & (B \\ A)', '{}'], ['(A \\ B) \\ C', 'A \\ (B | C)']], 'set') },
      { id: 'inds', name: 'Induction: sums', type: 'ans', about: 'Type expressions in k, like k(k+1)/2 or 2^(k+1). Any correct form is accepted.',
        items: [
          sumInd('1 + 2 + … + n = n(n + 1)/2', 'i', 'n(n+1)/2', 1, ['(k+1)(k+2)/2', '(k+1)((k+1)+1)/2'], ['k(k+1)/2 + (k+1)', '(k(k+1) + 2(k+1))/2', '(k+1)(k+2)/2']),
          sumInd('1 + 3 + 5 + … + (2n − 1) = n²', '2i-1', 'n^2', 1, ['(k+1)^2'], ['k^2 + (2(k+1) - 1)', 'k^2 + 2k + 1', '(k+1)^2']),
          sumInd('2 + 4 + … + 2n = n(n + 1)', '2i', 'n(n+1)', 1, ['(k+1)(k+2)', '(k+1)((k+1)+1)'], ['k(k+1) + 2(k+1)', '(k+1)(k+2)']),
          sumInd('2⁰ + 2¹ + … + 2ⁿ = 2ⁿ⁺¹ − 1', '2^i', '2^(n+1)-1', 0, ['2^(k+2)-1', '2^((k+1)+1)-1'], ['2^(k+1) - 1 + 2^(k+1)', '2*2^(k+1) - 1', '2^(k+2) - 1']),
          sumInd('1² + 2² + … + n² = n(n + 1)(2n + 1)/6', 'i^2', 'n(n+1)(2n+1)/6', 1, ['(k+1)(k+2)(2k+3)/6', '(k+1)((k+1)+1)(2(k+1)+1)/6'], ['k(k+1)(2k+1)/6 + (k+1)^2', '(k+1)(k(2k+1) + 6(k+1))/6', '(k+1)(2k^2 + 7k + 6)/6', '(k+1)(k+2)(2k+3)/6']),
          sumInd('1·2 + 2·3 + … + n(n + 1) = n(n + 1)(n + 2)/3', 'i(i+1)', 'n(n+1)(n+2)/3', 1, ['(k+1)(k+2)(k+3)/3', '(k+1)((k+1)+1)((k+1)+2)/3'], ['k(k+1)(k+2)/3 + (k+1)((k+1)+1)', '(k(k+1)(k+2) + 3(k+1)(k+2))/3', '(k+1)(k+2)(k+3)/3']),
          sumInd('1/(1·2) + 1/(2·3) + … + 1/(n(n + 1)) = n/(n + 1)', '1/(i(i+1))', 'n/(n+1)', 1, ['(k+1)/(k+2)', '(k+1)/((k+1)+1)'], ['k/(k+1) + 1/((k+1)((k+1)+1))', '(k(k+2) + 1)/((k+1)(k+2))', '(k+1)^2/((k+1)(k+2))', '(k+1)/(k+2)']),
        ] },
      { id: 'indd', name: 'Induction: divisibility', type: 'ans', about: 'Rewrite f(k + 1) so that f(k) appears, and show that the rest is a multiple of the divisor.',
        items: [divInd(3, 'n^3 − n', 'n^3-n', 1, 1, 'k^2+k'), divInd(3, '4^n − 1', '4^n-1', 1, 4, '1'), divInd(5, '6^n − 1', '6^n-1', 1, 6, '1'), divInd(2, 'n^2 + n', 'n^2+n', 1, 1, 'k+1'), divInd(6, 'n^3 + 5n', 'n^3+5n', 1, 1, 'k(k+1)/2+1'), divInd(9, '4^n + 15n − 1', '4^n+15n-1', 1, 4, '2-5k')] },
      { id: 'indo', name: 'Put the proof in order', type: 'order', about: 'Every line belongs in the proof. Move them into the right order.',
        items: [
          { q: 'Claim: 2ⁿ > n for all n ≥ 1.', lines: ['We use induction on n. Base case, n = 1: 2¹ = 2 > 1.', 'Induction hypothesis: assume 2ᵏ > k for some k ≥ 1.', 'Then 2ᵏ⁺¹ = 2 · 2ᵏ > 2k, by the hypothesis.', 'Also 2k = k + k ≥ k + 1, because k ≥ 1.', 'Together, 2ᵏ⁺¹ > k + 1, which is the claim for k + 1.', 'By induction, 2ⁿ > n for all n ≥ 1.'] },
          { q: 'Claim: a set with n members has 2ⁿ subsets.', lines: ['Base case, n = 0: ∅ has exactly one subset, itself, and 2⁰ = 1.', 'Induction hypothesis: every set with k members has 2ᵏ subsets.', 'Take a set S with k + 1 members, and pick some x in S.', 'The subsets of S without x are exactly the subsets of S \\ {x}, so by the hypothesis there are 2ᵏ.', 'Adding x to each of those gives the subsets that contain x, so there are 2ᵏ of these as well.', 'So S has 2ᵏ + 2ᵏ = 2ᵏ⁺¹ subsets, and the claim follows by induction.'] },
          { q: 'Claim: A ∩ (B ∪ C) ⊆ (A ∩ B) ∪ (A ∩ C).', lines: ['Let x be any member of A ∩ (B ∪ C).', 'Then x ∈ A, and x ∈ B ∪ C.', 'From x ∈ B ∪ C, either x ∈ B or x ∈ C.', 'If x ∈ B, then x ∈ A ∩ B. If x ∈ C, then x ∈ A ∩ C.', 'In both cases x ∈ (A ∩ B) ∪ (A ∩ C).', 'Since x was arbitrary, the first set is a subset of the second.'] },
        ] },
    ],
  };

  /* ---------- Week 6: cardinality and infinite sets ---------- */
  const KINDS = ['Finite', 'Countably infinite', 'Uncountably infinite'];
  const isInt = x => Math.abs(x - Math.round(x)) < 1e-9;
  // Check that n ↦ f(n) on 0,1,2,… (or 1,2,…) hits exactly the wanted values once each.
  const bijection = (inCod, covers, f, arg = n => n) => {
    const seen = new Map();
    for (let n = 0; n < 400; n++) {
      const y = f(n), k = Math.round(y);
      if (!isInt(y)) return `f(${arg(n)}) isn’t a whole number.`;
      if (!inCod(k)) return `f(${arg(n)}) = ${k}, which is outside the target set.`;
      if (seen.has(k)) return `Not one-to-one: f(${arg(seen.get(k))}) and f(${arg(n)}) are both ${k}.`;
      seen.set(k, n);
    }
    const miss = covers.find(y => !seen.has(y));
    return miss === undefined ? true : `Not onto: nothing maps to ${miss}.`;
  };
  const zig = i => (i % 2 ? -(i + 1) / 2 : i / 2); // 0, −1, 1, −2, 2, …
  const fun = (q, inj, sur, why) => mc(q, ['Injective', 'Surjective', 'A bijection (1-1 correspondence)'], [...(inj ? [0] : []), ...(sur ? [1] : []), ...(inj && sur ? [2] : [])], why);
  const ieGen = r => {
    const ab = r.int(3, 12), ac = r.int(3, 12), bc = r.int(3, 12), abc = r.int(1, Math.min(ab, ac, bc) - 1);
    const a = ab + ac - abc + r.int(2, 20), b = ab + bc - abc + r.int(2, 20), c = ac + bc - abc + r.int(2, 20), un = a + b + c - ab - ac - bc + abc, none = r.int(1, 15);
    return { q: `In a group of ${un + none} students, ${a} take Maths, ${b} take Physics and ${c} take Chemistry. ${ab} take Maths and Physics, ${ac} take Maths and Chemistry, ${bc} take Physics and Chemistry, and ${abc} take all three.`, fields: [num('How many take at least one subject?', un), num('How many take none?', none), num('How many take exactly one?', a + b + c - 2 * (ab + ac + bc) + 3 * abc)], sol: `#(M ∪ P ∪ C) = ${a} + ${b} + ${c} − ${ab} − ${ac} − ${bc} + ${abc} = ${un}. None: ${un + none} − ${un} = ${none}. Exactly one: add the singles, take off each pair twice, then add the triple three times.` };
  };
  const BETTY = 'Ax(L(b,x) <-> ~L(x,x)) :PR\nL(b,b) <-> ~L(b,b) :AE 1\n  L(b,b) :AS\n  ~L(b,b) :<->E 2,3\n  !? :~E 3,4\n--\n  ~L(b,b) :AS\n  L(b,b) :<->E 2,7\n  !? :~E 7,8\n!? :LEM 3-5,7-9';
  const cardQ = (a, b, i) => ({ q: `A and B are finite sets with #A = ${a}, #B = ${b} and #(A ∩ B) = ${i}.`, fields: [num('#(A ∪ B)', a + b - i), num('#(A \\ B)', a - i), num('#(A × B)', a * b), num('#(ℙ(A ∩ B))', 2 ** i), num('#(ℙA × B)', 2 ** a * b)], sol: `#(A ∪ B) = ${a} + ${b} − ${i}. #(A \\ B) = ${a} − ${i}. The product rule gives ${a} · ${b}. A set with n members has 2ⁿ subsets, so the last two are 2^${i} and 2^${a} · ${b}.` });
  // Families of sets, some of which are partitions of S and some of which break one condition.
  const partQ = r => {
    const n = r.int(5, 7), S = Array.from({ length: n }, (_, i) => i + 1);
    const split = () => { for (;;) { const k = r.int(2, 4), c = S.map(() => r.int(0, k - 1)), ps = Array.from({ length: k }, (_, j) => S.filter((_, i) => c[i] === j)); if (ps.every(x => x.length)) return ps; } };
    const make = [
      () => [split(), null],
      () => { const p = split(), j = p.findIndex(x => x.length > 1); if (j < 0) return [split(), null]; const x = r.pick(p[j]); p[j] = p[j].filter(y => y !== x); return [p, `${x} is not covered`]; },
      () => { const p = split(), x = r.pick(p[0]); p[1] = p[1].concat(x).sort((a, b) => a - b); return [p, `${x} is in two of the sets`]; },
      () => [split().concat([[]]), '∅ is not allowed as a part'],
    ];
    for (;;) {
      const rows = [0, r.int(0, 3), r.int(1, 3), r.int(1, 3)].map(k => make[k]()), show = rows.map(([p]) => `{${p.map(setStr).join(', ')}}`);
      if (new Set(show).size < 4 || rows.some(([p, bad]) => !bad !== (p.every(x => x.length) && p.flat().length === n && new Set(p.flat()).size === n))) continue;
      const o = r.shuffle([0, 1, 2, 3]);
      return mc(`Let S = ${setStr(S)}. Tick every partition of S.`, o.map(i => show[i]), o.map((i, j) => (rows[i][1] ? -1 : j)).filter(j => j >= 0), 'The parts must be non-empty, cover all of S, and not overlap. ' + o.filter(i => rows[i][1]).map(i => `${show[i]}: ${rows[i][1]}.`).join(' '));
    }
  };
  const W6 = {
    id: 'w6', wk: 'Week 6', topic: 'Topic 3', title: 'Cardinality and infinite sets',
    sets: [
      { id: 'lw6', name: 'Lecture examples', type: 'ans', about: 'The examples from lecture 11. #A is the number of members of A, and ℙA is its power set.',
        items: [
          { q: 'Here insert x A means A with the single element x added.', fields: [num('#∅', 0), num('#(insert Atlantic (insert Indian (insert Pacific ∅)))', 3), num('#(insert 1 {1, 2, 3})', 3), num('#(insert 4 {1, 2, 3})', 4)], sol: '#∅ = 0, and #(insert x A) = #A + 1 when x ∉ A. If x is already in A, nothing changes.' },
          { q: 'Let D = {Mon, Tue, Wed, Thu, Fri} and T = {AM, PM}.', fields: [num('#(D × T)', 10), num('#(ℙT)', 4), num('#(D × T × T)', 20)], sol: 'The product rule gives 5 · 2 = 10, and 5 · 2 · 2 = 20. #(ℙT) = 2² = 4.' },
          { q: 'You have three sandwich ingredients: salami, cheese and lettuce.', fields: [num('How many different sandwiches are possible, counting the empty one?', 8), num('How many have at least two ingredients?', 4)], sol: 'A sandwich is a subset of the ingredients, so there are 2³ = 8. Three have two ingredients and one has all three.' },
          { q: '𝔹 = {True, False}.', fields: [num('#(𝔹³), the rows of a truth table with 3 variables', 8), num('How many rows does a table with 6 variables have?', 64), num('How many different final columns are possible with 2 variables?', 16)], sol: '#(𝔹ⁿ) = 2ⁿ. With 2 variables there are 4 rows, and each can be T or F, so there are 2⁴ = 16 columns.' },
          { type: 'nd', q: '“Betty only loves those people who do not love themselves.” Show that Betty can’t exist.', prem: ['Ax(L(b,x) <-> ~L(x,x))'], goal: '!?', fol: true, sol: BETTY },
          mc('Hilbert’s hotel has rooms 1, 2, 3, … and they are all full. One new guest arrives. What works?', ['The guest in room n moves to room n + 1, and the new guest takes room 1.', 'The new guest walks along until there is an empty room.', 'The guest in the last room leaves.', 'Nothing works, because the hotel is full.'], 0, 'n ↦ n + 1 is injective and misses room 1. There is no last room, and walking along never finds an empty one.', { type: 'mc' }),
          mc('Now infinitely many new guests arrive, numbered 1, 2, 3, … What works?', ['The guest in room n moves to room n + 1.', 'The guest in room n moves to room 2n, and new guest k takes room 2k − 1.', 'The guest in room n moves to room n + 1000.', 'Nothing works.'], 1, 'Doubling frees every odd room, which is a countably infinite number of rooms. Moving by a fixed amount only frees finitely many.', { type: 'mc' }),
        ] },
      { id: 'crd', name: 'Cardinality laws', type: 'ans', about: 'Sum, product, subtraction and power set. You can type sums such as 2^4 * 3.', items: [cardQ(5, 7, 2), cardQ(4, 4, 0)], fixedSeeds: [3], gen: r => { const a = r.int(3, 8), b = r.int(3, 9); return cardQ(a, b, r.int(0, Math.min(a, b, 5))); } },
      { id: 'prt', name: 'Partitions', type: 'mc', about: 'A partition of S is a set of non-empty sets that cover all of S and are disjoint from each other.',
        items: [mc('Let S = {1, 2, 3, 4, 5}. Tick every partition of S.', ['{{1, 2}, {3}, {4, 5}}', '{{1}, {2, 3, 4}, {5}}', '{{1, 2}, {2, 3}, {4, 5}}', '{{1, 2}, {4, 5}}', '{{1, 2, 3, 4, 5}}', '{{1, 2, 3}, {4, 5}, ∅}'], [0, 1, 4], 'The third has 2 in two parts, the fourth misses 3, and the last has an empty part. One single part is fine.'), mc('Which of these are partitions of ℕ?', ['{Evens, Odds}', '{Evens, Primes}', '{{0}, {1, 2, 3, …}}', '{Multiples of 2, Multiples of 3}'], [0, 2], '2 is both even and prime, 9 is in neither Evens nor Primes, and 6 is a multiple of both 2 and 3.')], fixedSeeds: [2, 5], gen: partQ },
      { id: 'sp', name: 'Power sets and products', type: 'ans', about: 'ℙA is the set of all subsets of A, and it has 2^#A members. A × B is the set of ordered pairs (a, b).',
        items: [
          { q: 'Let A = {1, 2} and B = {x, y}. Write out each set.', fields: [set('ℙA', '{{},{1},{2},{1,2}}'), set('A × B', '{(1,x),(1,y),(2,x),(2,y)}')], sol: 'ℙA has 2² = 4 members, and always includes ∅ and A itself. A × B has 2 · 2 = 4 pairs.' },
          { q: 'Write out each set. Watch the difference between ∅ and {∅}.', fields: [set('ℙ∅', '{{}}'), set('ℙ{∅}', '{{},{{}}}'), set('{1, 2} × ∅', '{}')], sol: 'ℙ∅ = {∅} has one member. ℙ{∅} = {∅, {∅}} has two. There are no pairs with a second part from ∅, so {1, 2} × ∅ = ∅.' },
          { q: 'Let A = {a, b, c}.', fields: [set('The subsets of A with exactly two members', '{{a,b},{a,c},{b,c}}'), num('#(ℙA)', 8), num('#(ℙℙA)', 256), num('#(A × ℙA)', 24)], sol: '#(ℙA) = 2³ = 8, #(ℙℙA) = 2⁸ = 256, and #(A × ℙA) = 3 · 8 = 24.' },
          { q: 'Let A = {1, {1}, {1, 2}}.', fields: [num('#A', 3), set('A ∩ ℙ{1, 2}', '{{1},{1,2}}'), set('A \\ {1}', '{{1},{1,2}}')], sol: 'ℙ{1, 2} = {∅, {1}, {2}, {1, 2}}, so the shared members are {1} and {1, 2}. Removing the number 1 from A leaves the same two sets.' },
        ] },
      { id: 'ie', name: 'Inclusion–exclusion', type: 'ans', about: 'The subtraction rule: #(A ∪ B) = #A + #B − #(A ∩ B). With three sets, include the singles, exclude the pairs, and include the triple.',
        items: [
          { q: '#A = 12, #B = 9 and #(A ∩ B) = 4.', fields: [num('#(A ∪ B)', 17), num('#(A \\ B)', 8), num('#(A × B)', 108)], sol: '12 + 9 − 4 = 17. 12 − 4 = 8. 12 · 9 = 108.' },
          { q: '#(A ∪ B) = 30, #A = 18 and #B = 20.', fields: [num('#(A ∩ B)', 8), num('#(ℙ(A ∩ B))', 256)], sol: '#(A ∩ B) = 18 + 20 − 30 = 8, so its power set has 2⁸ = 256 members.' },
        ], fixedSeeds: [5, 9], gen: ieGen },
      { id: 'fn', name: 'Injective, surjective, bijective', type: 'mc', about: 'Injective: no two inputs share an output. Surjective: every element of the target set is hit. ℕ = {0, 1, 2, …}.',
        items: [
          fun('f : ℤ → ℤ, f(x) = x + 5', true, true, 'It has the inverse y ↦ y − 5, so it is a bijection.'),
          fun('f : ℕ → ℕ, f(x) = x + 1', true, false, 'Nothing maps to 0.'),
          fun('f : ℤ → ℤ, f(x) = x²', false, false, 'f(2) = f(−2), and nothing maps to −1.'),
          fun('f : ℤ → ℕ, f(x) = |x|', false, true, 'f(1) = f(−1), but every natural number n is f(n).'),
          fun('f : ℝ → ℝ, f(x) = x³', true, true, 'Every real number has exactly one real cube root.'),
          fun('f : ℕ → ℕ, f(x) = ⌊x/2⌋', false, true, 'f(0) = f(1) = 0, but every n is f(2n).'),
          fun('f : ℕ × ℕ → ℕ, f(a, b) = a + b', false, true, 'f(0, 1) = f(1, 0), but every n is f(n, 0).'),
          fun('f : ℕ × ℕ → ℕ, f(a, b) = 2ᵃ · 3ᵇ', true, false, 'Prime factorisations are unique, so it is injective. Nothing maps to 5.'),
        ] },
      { id: 'cty', name: 'Countable or uncountable', type: 'mc', about: 'A set is countable if you can step along a list of its members and reach any one of them. Every member has a position.',
        items: [
          ['ℤ, the integers', 1, 'List them as 0, 1, −1, 2, −2, …'], ['ℚ, the rational numbers', 1, 'Go along the diagonals of the grid of fractions p/q, skipping repeats.'], ['ℝ, the real numbers', 2, 'Cantor’s diagonal argument shows that no list can contain them all.'],
          ['ℙℕ, all subsets of ℕ', 2, 'By Cantor’s theorem, ℙS is strictly larger than S for every set S.'], ['All finite subsets of ℕ', 1, 'For each n there are only finitely many finite subsets with largest member n, so list them in order of n.'], ['All finite strings over {0, 1}', 1, 'List them by length, and alphabetically within each length.'],
          ['All infinite sequences of 0s and 1s', 2, 'Flip the diagonal of any supposed list to get a sequence that isn’t on it.'], ['The interval (0, 1) of real numbers', 2, 'It has the same size as ℝ.'], ['ℕ × ℕ × ℕ', 1, 'A finite product of countable sets is countable.'],
          ['All programs in Python', 1, 'Every program is a finite string over a finite alphabet.'], ['All functions from ℕ to {0, 1}', 2, 'These are the infinite 0/1 sequences.'], ['All functions from {0, 1} to ℕ', 1, 'Such a function is just a pair of natural numbers.'],
          ['The set of primes below one million', 0, 'It is a subset of a finite set.'], ['The irrational numbers', 2, 'If they were countable, then ℝ would be a union of two countable sets, and so countable.'],
        ].map(([s, a, why]) => mc(s, KINDS, a, why)) },
      { id: 'bij', name: 'Build a bijection', type: 'ans', about: 'Type a formula in n. The app checks that it is one-to-one and onto. Here ℕ starts at 0.',
        items: [
          { q: 'Give a bijection from ℕ = {0, 1, 2, …} to the even numbers {0, 2, 4, …}.', fields: [expr('f(n) =', '2n', ['n'])], check: ([f]) => bijection(y => y >= 0 && y % 2 === 0, [0, 2, 4, 6, 8, 10], n => f({ n })), sol: 'f(n) = 2n.' },
          { q: 'Give a bijection from ℕ = {0, 1, 2, …} to the odd numbers {1, 3, 5, …}.', fields: [expr('f(n) =', '2n+1', ['n'])], check: ([f]) => bijection(y => y > 0 && y % 2 === 1, [1, 3, 5, 7, 9], n => f({ n })), sol: 'f(n) = 2n + 1.' },
          { q: 'Give a bijection from ℕ = {0, 1, 2, …} to {5, 6, 7, …}.', fields: [expr('f(n) =', 'n+5', ['n'])], check: ([f]) => bijection(y => y >= 5, [5, 6, 7, 8], n => f({ n })), sol: 'f(n) = n + 5.' },
          { q: 'Give a bijection from ℕ to ℤ, using one formula when n is even and another when n is odd.', fields: [expr('f(n) when n is even', 'n/2', ['n']), expr('f(n) when n is odd', '-(n+1)/2', ['n'])], check: ([f, g]) => bijection(() => true, [0, 1, -1, 2, -2, 3, -3, 4, -4, 5, -5], n => (n % 2 ? g : f)({ n })), sol: 'Even n go to 0, 1, 2, … by n/2. Odd n go to −1, −2, −3, … by −(n + 1)/2.' },
          { q: 'Give a bijection from ℤ to ℕ, using one formula for n ≥ 0 and another for n < 0.', fields: [expr('f(n) when n ≥ 0', '2n', ['n']), expr('f(n) when n < 0', '-2n-1', ['n'])], check: ([f, g]) => bijection(y => y >= 0, [0, 1, 2, 3, 4, 5, 6, 7], i => { const n = zig(i); return (n < 0 ? g : f)({ n }); }, zig), sol: 'n ≥ 0 goes to 2n (the evens). n < 0 goes to −2n − 1 (the odds).' },
        ] },
      { id: 'cto', name: 'Put the proof in order', type: 'order', about: 'These are the classic proofs. Know how each one is built.',
        items: [
          { q: 'Claim: the set of infinite 0/1 sequences is uncountable (Cantor’s diagonal argument).', lines: ['Suppose, for contradiction, that there is a list s₀, s₁, s₂, … containing every infinite 0/1 sequence.', 'Define a new sequence d: its nth entry is 1 if the nth entry of sₙ is 0, and 0 otherwise.', 'So for every n, d differs from sₙ at position n.', 'Hence d is not equal to any sequence on the list.', 'But d is an infinite 0/1 sequence, so it should be on the list. This is a contradiction.', 'So no such list exists, and the set is uncountable.'] },
          { q: 'Claim: no function f : S → ℙS is surjective (Cantor’s theorem).', lines: ['Let f : S → ℙS be any function.', 'Define D = {x | x ∈ S ∧ x ∉ f(x)}, which is a subset of S.', 'Suppose, for contradiction, that D = f(d) for some d ∈ S.', 'By the definition of D, d ∈ D if and only if d ∉ f(d).', 'Since f(d) = D, this says d ∈ D if and only if d ∉ D, a contradiction.', 'So D is not in the range of f, and f is not surjective.'] },
          { q: 'Claim: √2 is irrational.', lines: ['Suppose, for contradiction, that √2 = a/b, where a and b are integers with no common factor.', 'Squaring gives a² = 2b², so a² is even.', 'So a is even, and we can write a = 2c.', 'Substituting gives 4c² = 2b², so b² = 2c².', 'So b² is even, and therefore b is even.', 'Now 2 divides both a and b, which contradicts having no common factor.'] },
          { q: 'Claim: if A ∩ B = ∅ then #(A ∪ B) = #A + #B (the sum rule, by FinInd on A).', lines: ['Base case, A = ∅: #(∅ ∪ B) = #B = 0 + #B = #∅ + #B.', 'Assume the claim for a set S, take some x ∉ S, and suppose ({x} ∪ S) ∩ B = ∅.', 'Then S ∩ B = ∅, so the assumption gives #(S ∪ B) = #S + #B.', 'Also x ∉ S ∪ B, so #({x} ∪ (S ∪ B)) = 1 + #(S ∪ B).', 'That is 1 + #S + #B = #({x} ∪ S) + #B, which is the claim for {x} ∪ S.', 'By finite set induction, the claim holds for every finite set A.'] },
          { q: 'Claim: there is no set R of all sets that do not contain themselves (Russell’s paradox).', lines: ['Suppose there is such a set, R = {A | A ∉ A}.', 'For every set A, this means A ∈ R ↔ A ∉ A.', 'Take A to be R itself, which gives R ∈ R ↔ R ∉ R.', 'If R ∈ R then R ∉ R, and if R ∉ R then R ∈ R. Both cases give ⊥.', 'So by LEM we get ⊥ without any extra assumption, and there is no such set R.'] },
        ] },
    ],
  };

  /* ---------- Week 7: counting ---------- */
  const cnt = (q, e, sol) => ({ q, fields: [num('Answer', N(e))], sol: `${sol} The answer is ${N(e).toLocaleString('en-GB')}.` });
  const WORDS = ['BANANA', 'LETTER', 'SUCCESS', 'COMMITTEE', 'BALLOON', 'PEPPER', 'COFFEE', 'TENNESSEE', 'PARALLEL', 'ADDRESS', 'BOOKKEEPER', 'ANAGRAM', 'STATISTICS', 'ALGEBRA', 'ASSESS'];
  const countGen = [
    r => { const w = r.pick(WORDS), c = {}; [...w].forEach(x => { c[x] = (c[x] || 0) + 1; }); const rep = Object.values(c).filter(x => x > 1); const e = `${w.length}!/(${rep.map(x => x + '!').join('*')})`; return cnt(`How many different arrangements are there of the letters of ${w}?`, e, `There are ${w.length} letters, and repeated letters can swap without changing the word: ${w.length}!/(${rep.map(x => x + '!').join(' · ')}).`); },
    r => { const w = r.int(5, 9), m = r.int(5, 9), k = r.int(3, 5), a = r.int(1, k - 1); return cnt(`A committee of ${k} is chosen from ${w} women and ${m} men. How many committees have exactly ${a} ${a === 1 ? 'woman' : 'women'}?`, `C(${w},${a})*C(${m},${k - a})`, `Choose the women, then the men: C(${w},${a}) · C(${m},${k - a}).`); },
    r => { const w = r.int(4, 8), m = r.int(4, 8), k = r.int(3, 4); return cnt(`A team of ${k} is chosen from ${w} women and ${m} men. How many teams have at least one woman?`, `C(${w + m},${k})-C(${m},${k})`, `Count all teams and take off those with no women: C(${w + m},${k}) − C(${m},${k}).`); },
    r => { const n = r.pick([100, 200, 300, 500, 1000]), [a, b, l] = r.pick([[2, 3, 6], [2, 5, 10], [3, 5, 15], [4, 6, 12], [3, 7, 21], [6, 10, 30]]); const f = x => Math.floor(n / x); return cnt(`How many integers from 1 to ${n} are divisible by ${a} or by ${b}?`, `${f(a)}+${f(b)}-${f(l)}`, `Inclusion–exclusion: ⌊${n}/${a}⌋ + ⌊${n}/${b}⌋ − ⌊${n}/${l}⌋ = ${f(a)} + ${f(b)} − ${f(l)}. (Both means divisible by ${l}, their least common multiple.)`); },
    r => { const n = r.int(6, 15), k = r.int(3, 5); return cnt(`How many ways are there to share ${n} identical sweets among ${k} children, if some may get none?`, `C(${n + k - 1},${k - 1})`, `Each sweet goes to one of ${k} children, and order doesn’t matter. So this is a ${n}-combination of ${k} things with repetition: (${n} + ${k} − 1)!/(${n}! · ${k - 1}!) = C(${n + k - 1},${k - 1}).`); },
    r => { const n = r.int(8, 15), k = r.int(3, 5); return cnt(`How many ways are there to share ${n} identical sweets among ${k} children, if each gets at least one?`, `C(${n - 1},${k - 1})`, `Give each child one first, then share the other ${n - k}: C(${n - k}+${k - 1},${k - 1}) = C(${n - 1},${k - 1}).`); },
    r => { const n = r.int(6, 10), k = r.int(2, 4); return cnt(`How many bit strings of length ${n} contain exactly ${k} ones?`, `C(${n},${k})`, `Choose which ${k} of the ${n} positions hold a 1: C(${n},${k}).`); },
    r => { const n = r.int(5, 9), a = r.int(2, 4), k = r.int(2, n - 2); return cnt(`What is the coefficient of x^${k} in (x + ${a})^${n}?`, `C(${n},${k})*${a}^${n - k}`, `Binomial theorem: C(${n},${k}) · ${a}^${n - k}.`); },
    r => { const n = r.int(5, 10), k = r.int(3, 4); return cnt(`${n} runners are in a race. In how many ways can first to ${['', '', '', 'third', 'fourth'][k]} place be filled?`, `P(${n},${k})`, `Order matters and nobody repeats: ${Array.from({ length: k }, (_, i) => n - i).join(' · ')}.`); },
    r => { const b = r.pick([['months of the year', 12, 'birthday month'], ['days of the week', 7, 'birthday weekday']]), k = r.int(3, 5); return cnt(`What is the smallest number of people that guarantees at least ${k} share the same ${b[2]}?`, `${b[1]}*${k - 1}+1`, `Pigeonhole: with ${b[1]} · ${k - 1} people there could be only ${k - 1} for each of the ${b[1]} ${b[0]}. One more forces ${k}.`); },
    r => { const l = r.int(2, 3), d = r.int(2, 4); return cnt(`A code is ${l} capital letters followed by ${d} digits. How many codes have no repeated letter and no repeated digit?`, `P(26,${l})*P(10,${d})`, `Product rule, one fewer choice each time: P(26,${l}) · P(10,${d}).`); },
    r => { const n = r.int(4, 7); return cnt(`${n} people stand in a row. In how many ways can they stand if two of them, Ana and Ben, must be next to each other?`, `2*${n - 1}!`, `Glue Ana and Ben together: ${n - 1}! orders of the blocks, and 2 orders inside the pair.`); },
  ];
  const cap = t => t[0].toUpperCase() + t.slice(1), sup = n => String(n).replace(/\d/g, d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);
  const seq = (label, xs) => ({ label, kind: 'seq', a: xs.join(',') });
  const C = M.choose, row = n => Array.from({ length: n + 1 }, (_, i) => C(n, i));
  const FOUR = ['nʳ', 'n!/(n − r)!', 'n!/(r!(n − r)!)', '(r + n − 1)!/(r!(n − 1)!)'];
  const fourQ = (n, r, what = 'elements') => ({ q: `You choose r = ${r} from n = ${n} ${what}. How many ways are there?`, fields: [num('Order matters, repeats allowed', n ** r), num('Order matters, no repeats', M.perm(n, r)), num('Order doesn’t matter, no repeats', C(n, r)), num('Order doesn’t matter, repeats allowed', C(n + r - 1, r))], sol: `In order: nʳ = ${n}${sup(r)}, n!/(n − r)! = ${n}!/${n - r}!, n!/(r!(n − r)!) = ${n}!/(${r}! · ${n - r}!), and (r + n − 1)!/(r!(n − 1)!) = ${n + r - 1}!/(${r}! · ${n - 1}!).` });
  const PIG = [['students', 'grades A to E', 5, 'get the same grade'], ['people', 'days of the week', 7, 'were born on the same day of the week'], ['people', 'months', 12, 'share a birthday month'], ['decimal digits', 'values 0 to 9', 10, 'are the same'], ['socks', 'colours', 4, 'have the same colour'], ['parcels', 'lockers', 9, 'go in the same locker']];
  const pigQ = (i, n, r) => { const [who, , m, what] = PIG[i]; return { q: `${cap(who)} and ${PIG[i][1]} (${m} of them).`, fields: [num(`With ${n} ${who}, what is the largest number that you can be sure ${what}?`, Math.ceil(n / m)), num(`How many ${who} do you need to be sure that at least ${r} ${what}?`, m * (r - 1) + 1)], sol: `Forward: ⌈n/m⌉ = ⌈${n}/${m}⌉ = ${Math.ceil(n / m)}. Reverse: m(r − 1) + 1 = ${m} · ${r - 1} + 1 = ${m * (r - 1) + 1}, because with ${m * (r - 1)} there could be exactly ${r - 1} for each of the ${m}.` }; };
  const pasQ = (n, k, a) => ({ q: `Pascal’s triangle and (x + y)${sup(n)}.`, fields: [seq(`Row ${n} of the triangle, which gives the coefficients of (x + y)${sup(n)}`, row(n)), num(`C(${n},${k}) = C(${n}, ? ) with a different number`, n - k), num(`C(${n},${k}) + C(${n},${k + 1})`, C(n + 1, k + 1)), num(`The coefficient of x${sup(k)} in (x + ${a})${sup(n)}`, C(n, k) * a ** (n - k))], sol: `Each entry is the sum of the two above it. Symmetry: C(n,r) = C(n,n − r). Pascal’s identity: C(${n},${k}) + C(${n},${k + 1}) = C(${n + 1},${k + 1}) = ${C(n + 1, k + 1)}. Last one: C(${n},${k}) · ${a}${sup(n - k)}.` });
  const derQ = n => ({ q: `${n} students swap solution papers. Each student gets exactly one paper back.`, fields: [num('How many ways are there in total?', M.fact(n)), num('In how many does nobody get their own paper?', M.derange(n)), num('In how many does exactly one student get their own paper?', n * M.derange(n - 1))], sol: `All orders: ${n}! = ${M.fact(n)}. Derangements: !${n} = ${n}!/e rounded to the nearest whole number = ${M.derange(n)}, about 37% of the total. Exactly one: choose who, then derange the other ${n - 1}: ${n} · ${M.derange(n - 1)}.` });
  const discQ = cs => { const names = ['blue', 'red', 'green', 'white'], n = cs.reduce((a, b) => a + b, 0), used = cs.map((c, i) => `${c} ${names[i]}`), e = cs.filter(c => c > 1).map(c => c + '!'); return { q: `There are ${n} coloured discs: ${used.slice(0, -1).join(', ')} and ${used[used.length - 1]}. Discs of the same colour look the same.`, fields: [num('How many ways are there to arrange them in a line?', M.fact(n) / cs.reduce((a, c) => a * M.fact(c), 1)), num('Each arrangement was counted how many times in n!?', cs.reduce((a, c) => a * M.fact(c), 1))], sol: `Division rule: ${n}! arrangements if all were different, and each one is counted ${e.join(' · ') || '1'} times. So ${n}!${e.length ? `/(${e.join(' · ')})` : ''}.` }; };
  const W7 = {
    id: 'w7', wk: 'Week 7', topic: 'Topic 4', title: 'Counting',
    sets: [
      { id: 'lw7', name: 'Lecture examples', type: 'ans', about: 'The worked examples from the seven Topic 4 lectures. You can type the sum instead of the number, like 26^3*10^3 or C(10,3).',
        items: [
          { q: 'Sum rule and product rule.', fields: [num('A bowl has 3 apples and 4 oranges. How many ways are there to take one piece of fruit?', 7), num('A wine rack has 10 columns and 9 rows. How many bottles does it hold?', 90), num('How many subsets of a 10-element set have one or two members?', 55)], sol: '3 + 4 = 7. 10 · 9 = 90. C(10,1) + C(10,2) = 10 + 45 = 55, which is n(n + 1)/2 for n = 10.' },
          { q: 'A number plate is three letters followed by three digits.', fields: [num('How many plates are there?', 17576000), num('How many have no repeated letter and no repeated digit?', 11232000), num('What percentage is lost by not allowing repeats, to the nearest whole number?', 36)], sol: '26³ · 10³ = 17,576,000. Without repeats: 26 · 25 · 24 · 10 · 9 · 8 = 11,232,000. That is 64% of the total, so 36% is lost.' },
          discQ([3, 1, 1]), discQ([3, 2]),
          { q: 'The pigeonhole principle, ⌈n/m⌉.', fields: [num('21 decimal digits: at least how many must be the same?', 3), num('8,000,000 Londoners with up to 44,000 hairs each: at least how many share a number? Use 44,000 boxes.', 182), num('12 children in one family: at least how many were born on the same day of the week?', 2), num('5 possible grades: how many students are needed to be sure that six get the same one?', 26)], sol: '⌈21/10⌉ = 3. ⌈8,000,000/44,000⌉ = 182. ⌈12/7⌉ = 2. In reverse, 5 · (6 − 1) + 1 = 26.' },
          fourQ(10, 3, 'decimal digits'),
          { q: 'Expand (x + y)⁴.', fields: [seq('The coefficients, starting from x⁴', [1, 4, 6, 4, 1]), num('Their sum', 16)], sol: '(x + y)⁴ = x⁴ + 4x³y + 6x²y² + 4xy³ + y⁴. Putting x = y = 1 shows that they add up to 2⁴.' },
          derQ(3),
          { q: 'Derangements, !n = n!/e rounded to the nearest whole number.', fields: [num('!4', 9), num('!5', 44), num('!10', 1334961)], sol: '24/e ≈ 8.83, 120/e ≈ 44.15 and 3,628,800/e ≈ 1,334,960.9.' },
        ] },
      { id: 'whc', name: 'Which formula?', type: 'mc', about: 'Ask two questions. Does order matter? Can something be chosen more than once?',
        items: [
          ['The code on a 4-digit combination lock', 0, 'Order matters (2746 is not 6472), and digits can repeat.'], ['Gold, silver and bronze in a race with 8 runners', 1, 'Order matters, and nobody can win two medals.'], ['Six National Lottery numbers from 1 to 49', 2, 'Order doesn’t matter, and each number is used once at most.'], ['The six coins in your purse, from 8 kinds of coin', 3, 'Order doesn’t matter, and you can have two of the same kind.'],
          ['A chair, a secretary and a treasurer, chosen from 12 people', 1, 'The three jobs are different, so order matters. One person has one job.'], ['A committee of 3 equal members, chosen from 12 people', 2, 'The members are equal, so order doesn’t matter.'], ['An 8-letter password of lowercase letters', 0, 'Order matters, and letters can repeat.'], ['A bowl with 3 scoops of ice cream, from 5 flavours', 3, 'In a bowl the order doesn’t matter, and you can have the same flavour twice.'],
          ['The answers to a 10-question quiz with choices A to D', 0, 'Order matters (question 1 is not question 2), and choices repeat.'], ['The first 5 cards you turn over, one by one, from a deck', 1, 'You see them in order, and no card comes twice.'],
        ].map(([q, a, why]) => mc(`How many possibilities are there? ${q}.`, FOUR, a, why)) },
      { id: 'sel', name: 'Four ways to choose', type: 'ans', about: 'The table from lecture 5: with or without order, with or without repeats. C(10,3) and P(10,3) work here.', items: [fourQ(5, 2), fourQ(6, 4)], fixedSeeds: [4], gen: r => { const n = r.int(4, 12); return fourQ(n, r.int(2, Math.min(5, n - 1)), r.pick(['elements', 'letters', 'cards', 'flavours'])); } },
      { id: 'pig', name: 'Pigeonhole principle', type: 'ans', about: 'With n things in m boxes, some box has at least ⌈n/m⌉. In reverse, you need m(r − 1) + 1 things to be sure of r in one box.', items: [pigQ(0, 23, 6), pigQ(1, 100, 4)], fixedSeeds: [6], gen: r => { const i = r.int(0, PIG.length - 1); return pigQ(i, r.int(PIG[i][2] + 1, 90), r.int(2, 7)); } },
      { id: 'pas', name: 'Pascal and binomial', type: 'ans', about: 'Type a row as numbers separated by commas.', items: [pasQ(5, 2, 2)], fixedSeeds: [1, 3], gen: r => { const n = r.int(4, 8); let k; do k = r.int(1, n - 1); while (2 * k === n); return pasQ(n, k, r.int(2, 3)); } },
      { id: 'drg', name: 'Division rule and derangements', type: 'ans', about: 'If each outcome was counted d times, divide by d. A derangement leaves nobody with their own item.', items: [derQ(4), discQ([2, 2, 2])], fixedSeeds: [2], gen: r => (r.chance(0.4) ? derQ(r.int(4, 8)) : discQ(Array.from({ length: r.int(2, 4) }, () => r.int(1, 4)).map((c, i) => (i ? c : Math.max(2, c))))) },
      { id: 'c1', name: 'Product and sum rules', type: 'ans', about: 'You can type the sum instead of the number: 26^2*10^4, 10!, C(10,3), P(10,3).',
        items: [
          cnt('How many 4-digit PINs are there (0000 is allowed)?', '10^4', 'Four independent choices of ten digits: 10⁴.'),
          cnt('How many bit strings of length 8 start with 1 or end with 00?', '2^7+2^6-2^5', '2⁷ start with 1, 2⁶ end with 00, and 2⁵ do both.'),
          cnt('How many 3-digit even numbers have no repeated digit?', '9*8+4*8*8', 'Ending in 0: 9 · 8. Ending in 2, 4, 6 or 8: 4 choices, then 8 for the first digit (not 0) and 8 for the middle one.'),
          cnt('How many functions are there from a 4-element set to a 3-element set?', '3^4', 'Each of the 4 inputs has 3 possible outputs: 3⁴.'),
          cnt('How many of the functions from a 3-element set to a 5-element set are injective?', 'P(5,3)', 'The outputs must all differ: 5 · 4 · 3.'),
          cnt('How many of the functions from a 4-element set to a 2-element set are surjective?', '2^4-2', 'All 2⁴ functions, minus the 2 constant ones.'),
        ] },
      { id: 'c2', name: 'Permutations and combinations', type: 'ans', about: 'Does order matter? If yes, count r-permutations, P(n, r). If no, count r-combinations, C(n, r).',
        items: [
          cnt('How many different arrangements are there of the letters of MISSISSIPPI?', '11!/(4!*4!*2!)', '11 letters, with 4 I, 4 S and 2 P: 11!/(4! · 4! · 2!).'),
          cnt('How many ways are there to choose 4 people from 10?', 'C(10,4)', 'Order doesn’t matter: C(10,4).'),
          cnt('A committee of 5 is chosen from 7 women and 6 men. How many have exactly 3 women?', 'C(7,3)*C(6,2)', 'Choose the women, then the men: C(7,3) · C(6,2).'),
          cnt('How many 5-card hands from a 52-card deck contain exactly two aces?', 'C(4,2)*C(48,3)', 'Two of the 4 aces and three of the other 48 cards: C(4,2) · C(48,3).'),
          cnt('Six people sit at a round table. How many seatings are there, if rotations count as the same?', '5!', 'Fix one person and arrange the rest: 5!.'),
          cnt('Five people stand in a row. In how many ways can they stand if Ana and Ben must not be next to each other?', '5!-2*4!', 'All 5! orders, minus the 2 · 4! where they are together.'),
          cnt('How many shortest paths go from (0, 0) to (5, 3), moving only right or up by one?', 'C(8,3)', '8 moves, and you choose which 3 go up: C(8,3).'),
        ] },
      { id: 'c3', name: 'Repetition, pigeonhole, binomial', type: 'ans', about: 'r-combinations with repetition: (r + n − 1)!/(r!(n − 1)!), which is C(r + n − 1, r).',
        items: [
          cnt('How many solutions does x + y + z = 10 have in non-negative integers?', 'C(12,2)', 'Each of the 10 units goes to x, y or z, and order doesn’t matter. So this is a 10-combination of 3 things with repetition: (10 + 3 − 1)!/(10! · 2!) = C(12,2).'),
          cnt('How many solutions does x + y + z = 10 have in positive integers?', 'C(9,2)', 'Put 1 in each first, leaving 7 to share: C(9,2).'),
          cnt('How many people guarantee that at least 3 share a birthday month?', '2*12+1', '24 people could be spread two per month. The 25th makes three.'),
          cnt('What is the coefficient of x³ in (2 + x)⁵?', 'C(5,3)*2^2', 'C(5,3) · 2².'),
          cnt('How many integers from 1 to 1000 are divisible by 2, 3 or 5?', '500+333+200-166-100-66+33', 'Inclusion–exclusion: 500 + 333 + 200 − 166 − 100 − 66 + 33.'),
          cnt('How many subsets of a 6-element set have at least 2 members?', '2^6-1-6', 'All 2⁶ subsets, minus the empty set and the 6 singletons.'),
        ] },
      { id: 'cr', name: 'Random questions', type: 'ans', about: 'A mix of every counting method. First decide whether order matters and whether repeats are allowed.', items: [], gen: r => r.pick(countGen)(r) },
    ],
  };

  const API = { W5, W6, W7, H: { setStr, num, set, expr, seq, mc, V, N, cnt, sup, sumInd } };
  if (typeof module !== 'undefined' && module.exports) module.exports = API; else root.PMaths = API;
})(typeof window !== 'undefined' ? window : globalThis);
