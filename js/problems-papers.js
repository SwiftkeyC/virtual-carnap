// Five practice exams with six questions and 86 marks each, and the builders for them.
// Answers are worked out from the data below, not typed in. tests/papers.test.js works them out a second way.
(function (root) {
  'use strict';
  const L = root.Logic || require('./logic.js'), M = root.Maths || require('./maths.js'), { Rel, Graph } = M;
  const { sumInd } = (root.PMaths || require('./problems-maths.js')).H;
  const LET = 'abcdefgh', list = xs => (xs.length < 2 ? xs.join('') : `${xs.slice(0, -1).join(', ')} and ${xs[xs.length - 1]}`);

  /* ---------- Question 1: logic ---------- */
  // opts: formulas, or [what the paper prints, formula]. says: [sentence, formula, why]. eq: [left, right, proof, hint].
  const logic = ({ key, opts, says, eq }) => {
    const fs = opts.map(o => L.parse(Array.isArray(o) ? o[1] : o));
    return {
      name: 'Logic', max: 14, about: 'This question is about logic.', key, multi: true,
      opts: opts.map((o, i) => (Array.isArray(o) ? o[0] : L.show(fs[i]))),
      note: 'For parts (i) to (iii), choose every letter that applies. If several formulas are equivalent, choose them all.',
      parts: says.map(([t, f, why]) => ({ k: 'let', max: 2, t, a: fs.flatMap((g, i) => (L.difference(g, L.parse(f)) ? [] : [i])), why })).concat({
        k: 'eq', max: 8, t: `Demonstrate that ${eq[4] || `${L.show(L.parse(eq[0]))} ≡ ${L.show(L.parse(eq[1]))}`} is correct. Do not use truth tables. Start from the left-hand side and name the law you use on each line.${eq[3] ? ' ' + eq[3] : ''}`,
        p: { a: eq[0], b: eq[1], sol: eq[2], mode: 'prop', allow: ['Abs'] },
      }),
    };
  };

  /* ---------- Question 2: sets and induction ---------- */
  const sets = ({ about, opts, words, exprs, ind }) => {
    const P = x => L.parse(Array.isArray(x) ? x[1] : x, 'set'), fs = opts.map(P), shown = x => (Array.isArray(x) ? x[0] : L.show(P(x), 'set')), find = e => fs.flatMap((g, i) => (L.difference(g, P(e)) ? [] : [i]));
    return {
      name: 'Sets and induction', max: 14, about: `This question is about sets and proofs. ${about}`, opts: opts.map(shown),
      note: 'For parts (i) to (viii), choose one letter.',
      parts: words.map(([t, e, why]) => ({ k: 'let', max: 1, t, a: find(e), why })).concat(
        exprs.map(([e, why, old]) => ({ k: 'let', max: 1, t: `Which set is equal to ${old || shown(e)}?`, a: find(e), why })),
        { k: 'ind', max: 6, t: `Using induction, prove that ${ind[0]} for all n ≥ ${ind[3]}.`, p: sumInd(...ind) }),
    };
  };

  /* ---------- Question 3: counting ---------- */
  // picks: [question, value, why]. codes: [question, value, working, marks]
  const counting = ({ about, opts, picks, codes }) => ({
    name: 'Combinatorics', max: 15, about: `This question is concerned with combinatorics. ${about}`, opts: opts.map(String), note: 'For parts (i) to (iv), choose one letter. For parts (v) to (vii), type your working and your answer, like 5*4 = 20.',
    parts: picks.map(([t, v, why]) => ({ k: 'let', max: 2, t, a: opts.flatMap((o, i) => (o === v ? [i] : [])), why })).concat(codes.map(([t, v, why, max = 2]) => ({ k: 'work', max, t, a: v, why }))),
  });

  /* ---------- Question 4: graphs ---------- */
  // Every cycle as a set of vertices in order, starting from its smallest vertex, one direction only.
  const cycles = (n, es) => { const A = Graph.adj(n, es), out = []; const go = (p, s) => A[p[p.length - 1]].forEach(w => { if (w === s && p.length > 2 && p[1] < p[p.length - 1]) out.push(p); else if (w > s && !p.includes(w)) go(p.concat(w), s); }); for (let s = 0; s < n; s++) go([s], s); return out; };
  const FACT = {
    order: (n, es) => ['What is the order of the graph in Figure 1?', n, `The order is the number of vertices: ${n}.`],
    size: (n, es) => ['What is the size of the graph in Figure 1?', es.length, `The size is the number of edges: ${es.length}.`],
    diam: (n, es) => { let b = null; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) { const d = Graph.dist(n, es, i, j); if (!b || d.d > b.d) b = d; } return ['What is the diameter of the graph in Figure 1?', b.d, `The diameter is the largest distance between two vertices. Vertices ${b.path[0] + 1} and ${b.path[b.d] + 1} are ${b.d} apart: ${b.path.map(v => v + 1).join(' – ')}. No two are farther apart.`]; },
    cyc: (n, es) => { const c = cycles(n, es), tot = c.reduce((a, x) => a + 2 * x.length, 0); return ['How many cycles are in the graph in Figure 1?', tot, `On your revision sheet a cycle is a sequence of vertices, so the starting vertex and the direction both count. A cycle through k vertices can be written in 2k ways. ${c.length > 3 ? `There are ${[3, 4, 5, 6].map(k => [c.filter(x => x.length === k).length, k]).filter(x => x[0]).map(([a, k]) => `${a} different ones with ${k} vertices`).join(' and ')}, so ${[3, 4, 5, 6].map(k => [c.filter(x => x.length === k).length, k]).filter(x => x[0]).map(([a, k]) => `${a} × ${2 * k}`).join(' + ')} = ${tot}` : `${c.length === 1 ? 'The only one here is' : 'The different ones here are'} ${list(c.map(x => x.map(v => v + 1).join('\u00a0–\u00a0')))}, so ${c.map(x => `2 × ${x.length}`).join(' + ')} = ${tot}`}.`]; },
    dag: k => [`What is the maximum size of a directed acyclic graph (DAG) of order ${k}?`, k * (k - 1) / 2, `Put the vertices in a topological order. Each pair can have one edge, from earlier to later, so there are ${k} × ${k - 1}/2 = ${k * (k - 1) / 2}.`],
    complete: k => [`What is the size of the complete graph K${sub(k)}?`, k * (k - 1) / 2, `Every pair of vertices is joined, so there are ${k} × ${k - 1}/2 = ${k * (k - 1) / 2} edges.`],
    span: k => [`A connected graph has order ${k}. What is the size of any spanning tree in it?`, k - 1, `A spanning tree is a tree on all ${k} vertices, and a tree with n vertices has n − 1 edges: ${k - 1}.`],
  };
  const sub = n => String(n).replace(/\d/g, d => '₀₁₂₃₄₅₆₇₈₉'[d]);
  // Graphs to sketch, one from each isomorphism class.
  const perms = n => (n ? perms(n - 1).flatMap(p => Array.from({ length: n }, (_, i) => p.slice(0, i).concat(n - 1, p.slice(i)))) : [[]]);
  const canon = (n, es) => perms(n).map(p => es.map(([a, b]) => (p[a] < p[b] ? `${p[a]}${p[b]}` : `${p[b]}${p[a]}`)).sort().join()).sort()[0];
  const TESTS = {
    all: () => true, few: (n, es) => es.length <= 2, alone: (n, es) => Graph.deg(n, es).includes(0), looped: (n, es) => Graph.connected(n, es) && es.length >= n,
    two: (n, es) => Math.max(...Graph.deg(n, es)) === 2, tri: (n, es) => cycles(n, es).some(c => c.length === 3),
  };
  const classes = (n, test) => { const all = [], out = new Map(); for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) all.push([i, j]); for (let b = 0; b < 1 << all.length; b++) { const es = all.filter((_, i) => (b >> i) & 1); if (TESTS[test](n, es)) { const c = canon(n, es); if (!out.has(c)) out.set(c, es); } } return [...out.values()].sort((a, b) => a.length - b.length); };
  // sketch: [n, test, question, why]
  const graphs = ({ pos, es, opts, facts, sketch }) => {
    const n = pos.length, E = es.map(([a, b]) => [a - 1, b - 1]);
    return {
      name: 'Graphs', max: 14, about: 'This question is about graphs. The first four parts are about the graph in Figure 1.', fig: { n, es: E, pos, labels: pos.map((_, i) => String(i + 1)), name: 'Figure 1' }, opts: opts.map(String), note: 'For parts (i) to (v), choose one letter.',
      parts: facts.map(f => { const [t, v, why] = Array.isArray(f) ? FACT[f[0]](f[1]) : FACT[f](n, E); return { k: 'let', max: 2, t, a: opts.flatMap((o, i) => (o === v ? [i] : [])), v, why }; }).concat({ k: 'sketch', max: 4, t: sketch[2], n: sketch[0], test: sketch[1], a: classes(sketch[0], sketch[1]), why: sketch[3] }),
    };
  };

  /* ---------- Question 5: relations between sets, and functions ---------- */
  // What a total relation (or total function) from x things to z things can be, through y things on the way if it is a composition.
  const can = (x, z, y, fn) => { const m = y ? Math.min(y, z) : z; return [true, x <= m, fn ? z <= (y ? Math.min(x, y) : x) : true, x === z && (!y || x <= y)]; };
  const props = (R, A, B) => { const f = Rel.functional(R, A), i = Rel.injective(R, B), s = Rel.surjective(R, B); return [f, i, s, f && i && s && Rel.totalOn(R, A)]; };
  const yes = bs => bs.flatMap((b, i) => (b ? [i] : []));
  const between = ({ about, parts, fns: [f, g, h, one, two] }) => ({
    name: 'Relations and functions', max: 14, about: `This question is about set relations. ${about}`, multi: true, opts: ['a relation that is a function', 'injective relation', 'surjective relation', 'bijective relation'],
    note: 'For parts (i) to (iv), choose every letter that applies.',
    parts: parts.map(p => {
      if (p.R) {
        const a = props(p.R, p.A, p.B), at = (k, v) => p.R.filter(q => q[k] === v), many = p.A.find(x => at(0, x).length > 1), hit = p.B.find(y => at(1, y).length > 1), miss = p.B.find(y => !at(1, y).length), out = p.A.find(x => !at(0, x).length);
        return { k: 'let', max: 2, t: p.t, a: yes(a), why: [a[0] ? 'Function: nothing in the source has two arrows.' : `Not a function: ${many} is related to ${list(at(0, many).map(q => q[1]))}.`, a[1] ? 'Injective: nothing in the target is hit twice.' : `Not injective: ${list(at(1, hit).map(q => q[0]))} both go to ${hit}.`, a[2] ? 'Surjective: everything in the target is hit.' : `Not surjective: nothing goes to ${miss}.`, a[3] ? 'It is total too, so it is a bijection.' : a[0] && a[1] && a[2] ? `Not a bijection: it isn’t total, because ${out} is related to nothing.` : 'So it is not a bijection.'].join(' ') };
      }
      const [x, y, z] = p.n.length === 3 ? p.n : [p.n[0], 0, p.n[1]], a = can(x, z, y, p.fn);
      const why = [a[0] && 'A function is possible: send each element to exactly one place.',
        a[1] ? `Injective is possible, because there is room to send ${x} elements to different places.` : y && x > y ? `Injective is impossible: ${x} elements must share ${y} places on the way, so two of them end up together.` : `Injective is impossible: it is total, so ${x} elements must share ${z} places.`,
        a[2] ? (p.fn ? 'Surjective is possible, because there are enough elements to reach everything.' : `Surjective is possible${x < z ? ', because in a relation one element may go to several places' : ''}.`) : `Surjective is impossible: each element goes to only one place, so at most ${Math.min(x, y || x)} of the ${z} are reached.`,
        a[3] ? 'The sizes match, so a bijection is possible.' : 'So a bijection is impossible.'];
      return { k: 'let', max: 2, t: p.t, a: yes(a), why: why.join(' ') };
    }).concat({ k: 'expr', max: 6, t: `Three functions f, g and h are defined on ℤ (the integers) by the equations f(x) = ${f}, g(x) = ${g} and h(x) = ${h}. Write down the equations that define each composition.`, vars: ['x'], fields: [one, two].map(([lab, a, how]) => ({ label: `(${lab})(x) =`, a, how, max: 3 })), why: `Start with the function nearest to x and work outwards. ${one[2]}. ${two[2]}.` }),
  });

  /* ---------- Question 6: relations on one set ---------- */
  const X3 = [1, 2, 3], V = ['A', 'B', 'C', 'D'], read = t => t.split(' ').map(r => [...r].map(Number)), pairs = (m, X) => m.flatMap((r, i) => r.flatMap((v, j) => (v ? [[X[i], X[j]]] : [])));
  const prop5 = R => [Rel.sym(R), Rel.anti(R), Rel.refl(R, X3), Rel.irrefl(R), Rel.trans(R)];
  const one = ({ rs, m }) => {
    const ms = rs.map(read), R = pairs(read(m), V), R2 = Rel.comp(R, R), plus = Rel.tClose(R), mat = Q => Rel.matrix(Q, V), pr = p => `(${p[0]},${p[1]})`, news = plus.filter(p => !Rel.has(R, ...p));
    const pw = [R, R2, Rel.comp(R2, R), Rel.comp(Rel.comp(R2, R), R)].map(q => JSON.stringify(mat(q))), more = plus.filter(p => !Rel.has(R, ...p) && !Rel.has(R2, ...p));
    return {
      name: 'Relations and closure', max: 15, about: 'Consider these adjacency matrices, which represent relations on a single set.', multi: true, mats: ms.map((x, i) => [`M for R${sub(i + 1)}`, x]), opts: ['symmetric', 'antisymmetric', 'reflexive', 'irreflexive', 'transitive'],
      note: 'For parts (i) to (iv), choose every letter that applies.',
      parts: ms.map((x, i) => {
        const Q = pairs(x, X3), a = prop5(Q), one = Q.find(([p, q]) => !Rel.has(Q, q, p)), two = Q.find(([p, q]) => p !== q && Rel.has(Q, q, p)), gap = Rel.transGap(Q), d = X3.filter(k => Rel.has(Q, k, k)).length;
        return { k: 'let', max: 2, t: `Which classifications apply to relation R${sub(i + 1)}?`, a: yes(a), why: [a[0] ? 'Symmetric: the matrix is its own mirror image in the diagonal.' : `Not symmetric: ${pr(one)} is there but ${pr([one[1], one[0]])} is not.`, a[1] ? 'Antisymmetric: no 1 off the diagonal is mirrored by another 1.' : `Not antisymmetric: ${pr(two)} and ${pr([two[1], two[0]])} are both there.`, d === 3 ? 'Reflexive: the diagonal is all 1s.' : d === 0 ? 'Irreflexive: the diagonal is all 0s.' : 'The diagonal has both 0s and 1s, so it is neither reflexive nor irreflexive.', a[4] ? 'Transitive: squaring the matrix gives no new 1s.' : `Not transitive: ${pr(gap[0])} and ${pr(gap[1])} are there but ${pr(gap[2])} is not.`].join(' ') };
      }).concat(
        { k: 'arrows', max: 2, before: { t: 'Now consider this adjacency matrix, which represents a relation R on V = {A, B, C, D}.', mats: [['M for R', read(m)]] }, t: 'Sketch the graph of relation R. A is at the top left, then B, C and D go clockwise.', X: V, a: R, why: 'Each 1 in the matrix is one arrow, from its row to its column. A 1 on the diagonal is a loop.' },
        { k: 'mats', max: 3, t: 'Use the adjacency matrix to find the transitive closure of R, giving the transitive relation R⁺. Fill in R² as your working, and then R⁺.', X: V, given: read(m), fields: [{ label: 'M for R²', a: mat(R2), max: 1 }, { label: 'M for R⁺', a: mat(plus), max: 2 }], why: `R has 4 vertices, so R⁺ = R ∪ R² ∪ R³ ∪ R⁴. ${pw[1] === pw[2] && pw[2] === pw[3] ? 'Here R², R³ and R⁴ are all the same, so nothing changes after R².' : more.length ? `R³ or R⁴ adds ${list(more.map(pr))}, which R² does not have.` : 'R³ and R⁴ add nothing that is not already in R or R².'} The new pairs in R⁺ are ${list(news.map(pr))}.` },
        { k: 'arrows', max: 2, t: 'Sketch the graph of relation R⁺, with the vertices in the same places.', X: V, a: plus, extra: news, why: `Keep every arrow of R and add the new pairs: ${list(news.map(pr))}.` }),
    };
  };

  /* ====================================================================================
     The papers
     ==================================================================================== */
  const TOTAL = 'A total relation is given as', SM = (n, xs) => `${n} = {${xs}}`;
  const PAPERS = [
    { id: 'x1', title: 'Practice exam 1', qs: [
      logic({
        key: [['D', 'the door is locked'], ['L', 'the light is on'], ['H', 'someone is home']],
        opts: ['~L \\/ ~D', 'L -> H', 'D /\\ (H \\/ L)', '~L -> ~H', '~L /\\ ~D', 'H -> L', '(D /\\ H) \\/ (D /\\ L)', '~(L /\\ D)'],
        says: [['If someone is home, then the light is on.', 'H -> L', '(f) is the sentence itself. (d) is its contrapositive. (b) is the converse, which is different.'], ['The door is locked, and someone is home or the light is on.', 'D /\\ (H \\/ L)', '(c) is the sentence itself. (g) is the same formula after Distributivity.'], ['It is not true that the light is on and the door is locked.', '~(L /\\ D)', '(h) is the sentence itself. DeMorgan turns it into (a). Watch out for (e), which says that both are false.']],
        eq: ['P /\\ (P -> Q)', 'P /\\ Q', 'P /\\ (P -> Q) :LHS\nP /\\ (~P \\/ Q) :Cond\n(P /\\ ~P) \\/ (P /\\ Q) :Dist\n!? \\/ (P /\\ Q) :LC\nP /\\ Q :Unit'],
      }),
      sets({
        about: 'Let A be the set of people that own a cat, and B the set of people that own a dog.', opts: ["A' & B'", 'U', 'A & B', "A & B'", 'A', '{}'],
        words: [['What is the set of people that own both a cat and a dog?', 'A & B', 'In A and in B is A ∩ B.'], ['What is the set of people that own neither a cat nor a dog?', "A' & B'", 'Not in A and not in B is A∁ ∩ B∁.']],
        exprs: [["A | A'", 'Law of Tautology: everything is either in A or not in A.'], ["B & B'", 'Law of Contradiction: nothing is both in B and not in B.'], ["(A | B)'", 'DeMorgan: (A ∪ B)∁ = A∁ ∩ B∁.'], ['A & (A | B)', 'Absorption: A is already inside A ∪ B.'], ['A \\ B', 'Take away everything in B: A \\ B = A ∩ B∁.'], ["(A')'", 'Double Negation: the complement of the complement is A.']],
        ind: ['1 + 5 + 9 + … + (4n − 3) = n(2n − 1)', '4i-3', 'n(2n-1)', 1, ['(k+1)(2k+1)', '(k+1)(2(k+1)-1)'], ['k(2k-1) + (4(k+1) - 3)', '2k^2 + 3k + 1', '(k+1)(2k+1)']],
      }),
      counting({
        about: 'Two sets, with cardinalities of seven and four, are given as follows: A = {1, 2, 3, 4, 5, 6, 7}, B = {w, x, y, z}.', opts: [10, 21, 35, 49, 42],
        picks: [['How many subsets of cardinality three can be constructed from set A?', 35, 'Combination without repetition: C(7,3) = 7!/(3! 4!) = 35.'], ['How many subsets of cardinality four can be constructed from set A?', 35, 'Choosing 4 to keep is the same as choosing 3 to leave out: C(7,4) = C(7,3) = 35.'], ['How many ordered pairs (2-tuples) can be constructed from set A? (Repetition is allowed.)', 49, 'Permutation with repetition: 7² = 49.'], ['How many combinations of 2 elements can be constructed from set B when repetition is allowed?', 10, 'Combination with repetition: (4 + 2 − 1)!/(2! 3!) = 5!/(2! 3!) = 10.']],
        codes: [['A three-digit code is made from the digits in set A. The same digit cannot be used twice. How many codes are there? Show your working.', 210, 'Permutation without repetition: 7!/4! = 7 × 6 × 5 = 210.'], ['A two-letter code is made from set B, again without repetition. How many codes are there? Show your working.', 12, '4!/2! = 4 × 3 = 12.'], ['A five-character code is the three-digit code from part (v) followed by the two-letter code from part (vi). How many five-character codes are there? Show your working.', 2520, 'Product rule: 210 × 12 = 2520.', 3]],
      }),
      graphs({
        pos: [[50, 70], [50, 230], [145, 150], [245, 150], [320, 60], [400, 150], [320, 240]], es: [[1, 2], [2, 3], [1, 3], [3, 4], [4, 5], [5, 6], [6, 7], [4, 7]], opts: [2, 4, 7, 8, 10, 14, 21], facts: ['order', 'size', 'diam', 'cyc', ['dag', 5]],
        sketch: [4, 'few', 'Sketch all the non-isomorphic simple graphs of order 4 that have at most two edges.', 'There is one with no edges and one with a single edge. With two edges, they either share a vertex or they don’t.'],
      }),
      between({
        about: 'Consider three sets, A, B and C, as follows: A = {1, 2, 3}; B = {a, b, c, d, e}; C = {α, β, γ}.',
        parts: [{ n: [3, 5], t: `${TOTAL} R : A ↔ B. Which of the listed classifications are possible?` }, { n: [5, 3], t: 'Given a total relation R : B ↔ A, which of the listed relations are possible?' }, { n: [3, 3], t: 'Given a total relation R : A ↔ C, which of the listed relations are possible?' }, { n: [5, 3, 3], t: 'A relation B ↔ C is composed from two total relations, B ↔ A followed by A ↔ C. Which of the listed relations are possible?' }],
        fns: ['3x', 'x − 2', 'x²', ['f ∘ g ∘ h', '3(x^2-2)', 'f(g(h(x))) = f(g(x²)) = f(x² − 2) = 3(x² − 2)'], ['h ∘ g ∘ f', '(3x-2)^2', 'h(g(f(x))) = h(g(3x)) = h(3x − 2) = (3x − 2)²']],
      }),
      one({ rs: ['010 101 010', '111 011 001', '011 001 000', '110 110 001'], m: '0100 0010 0001 0001' }),
    ] },

    { id: 'x2', title: 'Practice exam 2', qs: [
      logic({
        key: [['T', 'the train is late'], ['B', 'the bus is late'], ['W', 'I walk']],
        opts: ['W -> T', '~T /\\ ~B', '~B -> ~W', 'T -> W', '~T -> ~W', '~(T /\\ B)', 'W -> B', '~(T \\/ B)'],
        says: [['I walk only if the train is late.', 'W -> T', '“Only if” points to the right-hand side, so this is W → T, which is (a). (e) is its contrapositive. (d) is the converse.'], ['If the bus is not late, then I don’t walk.', '~B -> ~W', '(c) is the sentence itself. (g) is its contrapositive.'], ['Neither the train nor the bus is late.', '~T /\\ ~B', '(b) says that both are not late. DeMorgan turns it into (h). (f) only says that they are not both late.']],
        eq: ['~(P \\/ (~P /\\ Q))', '~P /\\ ~Q', '~(P \\/ (~P /\\ Q)) :LHS\n~((P \\/ ~P) /\\ (P \\/ Q)) :Dist\n~(?! /\\ (P \\/ Q)) :LT\n~(P \\/ Q) :Unit\n~P /\\ ~Q :DeM'],
      }),
      sets({
        about: 'Let A be the set of people that speak French, and B the set of people that speak Spanish.', opts: ['A | B', "A' | B'", 'B', '{}', "A' & B", 'U'],
        words: [['What is the set of people that speak Spanish but not French?', "A' & B", 'In B and not in A is A∁ ∩ B.'], ['What is the set of people that speak at least one of the two languages?', 'A | B', 'In A or in B is A ∪ B.']],
        exprs: [["(A & B)'", 'DeMorgan: (A ∩ B)∁ = A∁ ∪ B∁.'], ['B | (A & B)', 'Absorption: A ∩ B is already inside B.'], ['A & {}', 'Zero law: nothing is in ∅, so nothing is in both.'], ['B | U', 'Zero law: 𝕌 already has everything in it.'], ['B \\ A', 'Take away everything in A: B \\ A = B ∩ A∁, and the order doesn’t matter.'], ["(A' & B')'", 'DeMorgan, then Double Negation twice, gives A ∪ B.']],
        ind: ['3 + 5 + 7 + … + (2n + 1) = n(n + 2)', '2i+1', 'n(n+2)', 1, ['(k+1)(k+3)', '(k+1)((k+1)+2)'], ['k(k+2) + (2(k+1) + 1)', 'k^2 + 4k + 3', '(k+1)(k+3)']],
      }),
      counting({
        about: 'Two sets, with cardinalities of six and five, are given as follows: A = {a, b, c, d, e, f}, B = {1, 2, 3, 4, 5}.', opts: [216, 15, 32, 10, 36],
        picks: [['How many subsets of cardinality two can be constructed from set A?', 15, 'Combination without repetition: C(6,2) = 6 × 5/2 = 15.'], ['How many subsets does set B have altogether, including ∅ and B itself?', 32, 'Each element is either in or out, so there are 2⁵ = 32.'], ['How many 3-tuples can be constructed from set A? (Repetition is allowed.)', 216, 'Permutation with repetition: 6³ = 216.'], ['How many combinations of 2 elements can be constructed from set B when repetition is allowed?', 15, 'Combination with repetition: (5 + 2 − 1)!/(2! 4!) = 6!/(2! 4!) = 15.']],
        codes: [['A two-letter code is made from the letters in set A. The same letter cannot be used twice. How many codes are there? Show your working.', 30, 'Permutation without repetition: 6!/4! = 6 × 5 = 30.'], ['A three-digit code is made from set B, again without repetition. How many codes are there? Show your working.', 60, '5!/2! = 5 × 4 × 3 = 60.'], ['A five-character code is the two-letter code from part (v) followed by the three-digit code from part (vi). How many five-character codes are there? Show your working.', 1800, 'Product rule: 30 × 60 = 1800.', 3]],
      }),
      graphs({
        pos: [[110, 60], [260, 60], [260, 210], [110, 210], [385, 60]], es: [[1, 2], [2, 3], [3, 4], [1, 4], [1, 3], [2, 5]], opts: [3, 5, 6, 8, 20, 28, 56], facts: ['order', 'size', 'diam', 'cyc', ['dag', 8]],
        sketch: [4, 'alone', 'Sketch all the non-isomorphic simple graphs of order 4 that have at least one vertex of degree 0.', 'Leave one vertex alone. The other three then form any simple graph of order 3, and there are four of those: 0, 1, 2 or 3 edges.'],
      }),
      between({
        about: 'Let A = {1, 2, 3} and B = {x, y, z}. Four relations from A to B are given. A bijective relation must also be total.',
        parts: [[[1, 'y'], [2, 'z'], [3, 'x']], [[1, 'x'], [1, 'y'], [2, 'z']], [[1, 'x'], [2, 'x'], [3, 'z']], [[1, 'x'], [2, 'z']]].map((R, i) => ({ R, A: [1, 2, 3], B: ['x', 'y', 'z'], t: `Which classifications apply to R${sub(i + 1)} = ${Rel.show(R)}?` })),
        fns: ['x + 3', '2x', 'x²', ['f ∘ g ∘ h', '2x^2+3', 'f(g(h(x))) = f(g(x²)) = f(2x²) = 2x² + 3'], ['h ∘ f ∘ g', '(2x+3)^2', 'h(f(g(x))) = h(f(2x)) = h(2x + 3) = (2x + 3)²']],
      }),
      one({ rs: ['000 000 000', '110 011 001', '100 010 110', '101 010 101'], m: '1010 0001 0100 0000' }),
    ] },

    { id: 'x3', title: 'Practice exam 3', qs: [
      logic({
        key: [['E', 'the exam is hard'], ['S', 'I study'], ['P', 'I pass']],
        opts: ['P -> S', '~S \\/ P', '(E /\\ ~S) -> ~P', 'S -> P', 'P <-> S', '~S -> ~P', 'E -> (~S -> ~P)', '(P -> S) /\\ (S -> P)'],
        says: [['If I study, then I pass.', 'S -> P', '(d) is the sentence itself. Cond turns it into (b). (a) is the converse, and (f) is the same as (a).'], ['I pass if and only if I study.', 'P <-> S', '(e) is the sentence itself. Bicond turns it into (h).'], ['If the exam is hard and I don’t study, then I don’t pass.', '(E /\\ ~S) -> ~P', '(c) is the sentence itself. (g) says the same with the two conditions one after the other: P ∧ Q → R is equivalent to P → (Q → R).']],
        eq: ['(P -> Q) /\\ (P -> R)', 'P -> (Q /\\ R)', '(P -> Q) /\\ (P -> R) :LHS\n(~P \\/ Q) /\\ (P -> R) :Cond\n(~P \\/ Q) /\\ (~P \\/ R) :Cond\n~P \\/ (Q /\\ R) :Dist\nP -> (Q /\\ R) :Cond'],
      }),
      sets({
        about: 'Let A be the set of people that play chess, and B the set of people that play football.', opts: ['A | B', 'A & B', 'A', 'A \\ B', '{}', 'B'],
        words: [['What is the set of people that play chess but not football?', 'A \\ B', 'In A and not in B is A \\ B.'], ['What is the set of people that play both?', 'A & B', 'In A and in B is A ∩ B.']],
        exprs: [['A & U', 'Unit law: everything in A is in 𝕌 too.'], ["(A & B) | (A & B')", 'Distributivity gives A ∩ (B ∪ B∁) = A ∩ 𝕌 = A.'], ["A \\ B'", 'A \\ B∁ = A ∩ (B∁)∁ = A ∩ B.'], ['A | (B \\ A)', 'Start with A and add the rest of B, which gives A ∪ B.'], ['(A \\ B) & B', 'A \\ B has nothing from B in it, so they share nothing.'], ["(A | B) & (A' | B)", 'Distributivity gives (A ∩ A∁) ∪ B = ∅ ∪ B = B.']],
        ind: ['2 + 6 + 10 + … + (4n − 2) = 2n²', '4i-2', '2n^2', 1, ['2(k+1)^2'], ['2k^2 + (4(k+1) - 2)', '2k^2 + 4k + 2', '2(k^2 + 2k + 1)', '2(k+1)^2']],
      }),
      counting({
        about: 'Set A holds nine different books, and set B = {r, g, b} holds three colours.', opts: [72, 15, 36, 12, 81],
        picks: [['How many subsets of cardinality two can be constructed from set A?', 36, 'Combination without repetition: C(9,2) = 9 × 8/2 = 36.'], ['How many subsets of cardinality seven can be constructed from set A?', 36, 'Choosing 7 to keep is the same as choosing 2 to leave out: C(9,7) = C(9,2) = 36.'], ['How many 4-tuples can be constructed from set B? (Repetition is allowed.)', 81, 'Permutation with repetition: 3⁴ = 81.'], ['How many combinations of 4 elements can be constructed from set B when repetition is allowed?', 15, 'Combination with repetition: (3 + 4 − 1)!/(4! 2!) = 6!/(4! 2!) = 15.']],
        codes: [['Three different books from set A are put on a shelf, and the order matters. In how many ways can this be done? Show your working.', 504, 'Permutation without repetition: 9!/6! = 9 × 8 × 7 = 504.'], ['The three colours in set B are used once each, in some order. How many orders are there? Show your working.', 6, '3! = 3 × 2 × 1 = 6.'], ['Each of the three books from part (v) gets a coloured sticker, using the colours in an order from part (vi). How many different shelves are possible? Show your working.', 3024, 'Product rule: 504 × 6 = 3024.', 3]],
      }),
      graphs({
        pos: [[60, 90], [150, 40], [230, 110], [190, 220], [80, 210], [330, 110], [405, 200]], es: [[1, 2], [2, 3], [3, 4], [4, 5], [1, 5], [3, 6], [6, 7]], opts: [1, 4, 5, 7, 10, 14, 21], facts: ['order', 'size', 'diam', 'cyc', ['complete', 7]],
        sketch: [4, 'looped', 'Sketch all the non-isomorphic simple graphs of order 4 that are connected and contain a cycle.', 'A connected graph of order 4 with 3 edges is a tree, so you need at least 4 edges. With 4 edges there are two: the square, and a triangle with one extra edge. With 5 edges there is one, and with 6 there is K₄.'],
      }),
      between({
        about: 'Consider three sets, A, B and C, as follows: A = {1, 2, 3, 4}; B = {p, q}; C = {α, β, γ, δ}. This time every relation is a total function, so each element goes to exactly one place.',
        parts: [{ fn: 1, n: [4, 2], t: 'f : A → B is a total function. Which of the listed classifications are possible?' }, { fn: 1, n: [2, 4], t: 'Given a total function f : B → A, which of the listed classifications are possible?' }, { fn: 1, n: [4, 4], t: 'Given a total function f : A → C, which of the listed classifications are possible?' }, { fn: 1, n: [4, 2, 4], t: 'A function A → C is composed from two total functions, A → B followed by B → C. Which of the listed classifications are possible?' }],
        fns: ['x²', 'x − 1', '5x', ['f ∘ g ∘ h', '(5x-1)^2', 'f(g(h(x))) = f(g(5x)) = f(5x − 1) = (5x − 1)²'], ['h ∘ g ∘ f', '5(x^2-1)', 'h(g(f(x))) = h(g(x²)) = h(x² − 1) = 5(x² − 1)']],
      }),
      one({ rs: ['111 000 000', '011 101 110', '101 011 001', '100 010 000'], m: '0100 0010 1000 1000' }),
    ] },

    { id: 'x4', title: 'Practice exam 4', qs: [
      logic({
        key: [['K', 'I have my key'], ['G', 'the gate is open'], ['H', 'I get home']],
        opts: ['K -> H', '~(K \\/ G) -> ~H', 'K /\\ ~G', 'H -> K', '(K \\/ G) -> H', '~(K -> G)', '~K \\/ H', 'H -> (K \\/ G)'],
        says: [['I get home only if I have my key or the gate is open.', 'H -> (K \\/ G)', '“Only if” points to the right-hand side, so this is (h). (b) is its contrapositive. (e) is the converse.'], ['I have my key, but the gate is not open.', 'K /\\ ~G', '“But” means “and”, so this is (c). (f) is the same: K → G is false only when K is true and G is false.'], ['If I have my key, then I get home.', 'K -> H', '(a) is the sentence itself. Cond turns it into (g).']],
        eq: ['~(P -> ~Q)', 'P /\\ Q', '~(P -> ~Q) :LHS\n~(~P \\/ ~Q) :Cond\n~~P /\\ ~~Q :DeM\nP /\\ ~~Q :DN\nP /\\ Q :DN'],
      }),
      sets({
        about: 'Let A be the set of people that drink tea, and B the set of people that drink coffee.', opts: ["B'", 'A & B', "A' | B'", 'U', "A'", "A' & B'"],
        words: [['What is the set of people that don’t drink tea?', "A'", 'Not in A is A∁.'], ['What is the set of people that drink neither tea nor coffee?', "A' & B'", 'Not in A and not in B is A∁ ∩ B∁.']],
        exprs: [["(A & B)'", 'DeMorgan: (A ∩ B)∁ = A∁ ∪ B∁.'], ["A' | (A' & B)", 'Absorption: A∁ ∩ B is already inside A∁.'], ["B' & B'", 'Idempotence: B∁ ∩ B∁ = B∁.'], ["{}'", 'Negated Constants: everything is outside ∅, so ∅∁ = 𝕌.'], ["(A' | B')'", 'DeMorgan, then Double Negation twice, gives A ∩ B.'], ["(A | B)'", 'DeMorgan: (A ∪ B)∁ = A∁ ∩ B∁.']],
        ind: ['1 + 2 + 4 + … + 2ⁿ⁻¹ = 2ⁿ − 1', '2^(i-1)', '2^n-1', 1, ['2^(k+1)-1'], ['2^k - 1 + 2^k', '2*2^k - 1', '2^(k+1) - 1']],
      }),
      counting({
        about: 'Two sets, with cardinalities of ten and six, are given as follows: A = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9}, B = {p, q, r, s, t, u}.', opts: [20, 45, 90, 100, 120],
        picks: [['How many subsets of cardinality three can be constructed from set A?', 120, 'Combination without repetition: C(10,3) = 10!/(3! 7!) = 120.'], ['How many ordered pairs (2-tuples) can be constructed from set A? (Repetition is allowed.)', 100, 'Permutation with repetition: 10² = 100.'], ['How many subsets of cardinality three can be constructed from set B?', 20, 'Combination without repetition: C(6,3) = 6!/(3! 3!) = 20.'], ['How many subsets of cardinality seven can be constructed from set A?', 120, 'Choosing 7 to keep is the same as choosing 3 to leave out: C(10,7) = C(10,3) = 120.']],
        codes: [['A four-digit PIN is made from the digits in set A. The same digit cannot be used twice. How many PINs are there? Show your working.', 5040, 'Permutation without repetition: 10!/6! = 10 × 9 × 8 × 7 = 5040.'], ['A two-letter code is made from set B, again without repetition. How many codes are there? Show your working.', 30, '6!/4! = 6 × 5 = 30.'], ['A password is the two-letter code from part (vi) followed by the PIN from part (v). How many passwords are there? Show your working.', 151200, 'Product rule: 30 × 5040 = 151200.', 3]],
      }),
      graphs({
        pos: [[60, 70], [60, 230], [165, 150], [275, 70], [275, 230], [395, 230]], es: [[1, 2], [2, 3], [1, 3], [3, 4], [4, 5], [3, 5], [5, 6]], opts: [2, 3, 4, 6, 7, 12, 15], facts: ['order', 'size', 'diam', 'cyc', ['span', 8]],
        sketch: [4, 'two', 'Sketch all the non-isomorphic simple graphs of order 4 whose maximum degree is 2.', 'Every part of such a graph is a path or a cycle, and at least one vertex has degree 2. That leaves a path of 3 vertices with one vertex alone, a triangle with one vertex alone, the path of 4 vertices, and the square.'],
      }),
      between({
        about: 'Consider three sets, A, B and C, as follows: A = {1, 2, 3, 4, 5}; B = {a, b, c}; C = {α, β, γ, δ, ε, ζ}.',
        parts: [{ n: [5, 3], t: `${TOTAL} R : A ↔ B. Which of the listed classifications are possible?` }, { n: [5, 6], t: 'Given a total relation R : A ↔ C, which of the listed relations are possible?' }, { n: [5, 5], t: 'Given a total relation R : A ↔ A, which of the listed relations are possible?' }, { n: [5, 6, 3], t: 'A relation A ↔ B is composed from two total relations, A ↔ C followed by C ↔ B. Which of the listed relations are possible?' }],
        fns: ['2x + 1', 'x²', 'x − 4', ['f ∘ g ∘ h', '2(x-4)^2+1', 'f(g(h(x))) = f(g(x − 4)) = f((x − 4)²) = 2(x − 4)² + 1'], ['h ∘ g ∘ f', '(2x+1)^2-4', 'h(g(f(x))) = h(g(2x + 1)) = h((2x + 1)²) = (2x + 1)² − 4']],
      }),
      one({ rs: ['010 001 100', '110 111 011', '110 110 000', '001 000 000'], m: '0001 1000 0010 0010' }),
    ] },

    { id: 'x5', title: 'Practice exam 5', qs: [
      logic({
        key: [['A', 'the alarm rings'], ['F', 'there is a fire'], ['D', 'there is a drill']],
        opts: ['F /\\ ~A', '(F /\\ D) -> A', '~F \\/ A', '(F \\/ D) -> A', '~(F -> A)', 'A -> (F \\/ D)', '(F -> A) /\\ (D -> A)', 'F -> A'],
        says: [['The alarm rings if there is a fire or a drill.', '(F \\/ D) -> A', 'What follows “if” goes on the left, so this is (d). (g) says the same for each case separately. (f) is the converse.'], ['There isn’t a fire, or the alarm rings.', '~F \\/ A', '(c) is the sentence itself. Cond turns it into (h).'], ['There is a fire, but the alarm doesn’t ring.', 'F /\\ ~A', '“But” means “and”, so this is (a). (e) is the same: F → A is false only when F is true and A is false.']],
        eq: ['P \\/ ~(P -> Q)', 'P', 'P \\/ ~(P -> Q) :LHS\nP \\/ ~(~P \\/ Q) :Cond\nP \\/ (~~P /\\ ~Q) :DeM\nP \\/ (P /\\ ~Q) :DN\nP :Abs', 'Hint: the law of absorption, P ∨ (P ∧ Q) ≡ P, is useful. Type it as :Abs.'],
      }),
      sets({
        about: 'Let A be the set of students that take maths, and B the set of students that take physics.', opts: ['A', "A | B'", '{}', "B'", "A & B'", "A' | B"],
        words: [['What is the set of students that take maths but not physics?', "A & B'", 'In A and not in B is A ∩ B∁.'], ['What is the set of students that don’t take physics?', "B'", 'Not in B is B∁.']],
        exprs: [["(A & B')'", 'DeMorgan and Double Negation: (A ∩ B∁)∁ = A∁ ∪ B.'], ["(A' & B)'", 'DeMorgan and Double Negation: (A∁ ∩ B)∁ = A ∪ B∁.'], ['A | (A \\ B)', 'A \\ B is already inside A.'], ['A \\ U', 'Taking everything away leaves ∅.'], ["(B | B)'", 'Idempotence: B ∪ B = B, so the complement is B∁.'], ["A & (A | B')", 'Absorption: A is already inside A ∪ B∁.']],
        ind: ['2 + 5 + 8 + … + (3n − 1) = n(3n + 1)/2', '3i-1', 'n(3n+1)/2', 1, ['(k+1)(3k+4)/2', '(k+1)(3(k+1)+1)/2'], ['k(3k+1)/2 + (3(k+1) - 1)', '(3k^2 + 7k + 4)/2', '(k+1)(3k+4)/2']],
      }),
      counting({
        about: 'Two sets, with cardinalities of five and four, are given as follows: A = {a, b, c, d, e}, B = {1, 2, 3, 4}.', opts: [64, 20, 10, 32, 35],
        picks: [['How many combinations of 3 elements can be constructed from set A when repetition is allowed?', 35, 'Combination with repetition: (5 + 3 − 1)!/(3! 4!) = 7!/(3! 4!) = 35.'], ['How many elements does A × B have?', 20, 'Product rule: 5 × 4 = 20 ordered pairs.'], ['How many 3-tuples can be constructed from set B? (Repetition is allowed.)', 64, 'Permutation with repetition: 4³ = 64.'], ['How many subsets of cardinality two can be constructed from set A?', 10, 'Combination without repetition: C(5,2) = 5 × 4/2 = 10.']],
        codes: [['A two-letter code is made from the letters in set A. This time the same letter can be used twice. How many codes are there? Show your working.', 25, 'Permutation with repetition: 5² = 5 × 5 = 25.'], ['A three-digit code is made from set B. The same digit cannot be used twice. How many codes are there? Show your working.', 24, 'Permutation without repetition: 4!/1! = 4 × 3 × 2 = 24.'], ['A five-character code is the two-letter code from part (v) followed by the three-digit code from part (vi). How many five-character codes are there? Show your working.', 600, 'Product rule: 25 × 24 = 600.', 3]],
      }),
      graphs({
        pos: [[70, 270], [170, 40], [270, 270], [170, 185], [400, 270]], es: [[1, 2], [2, 3], [1, 3], [1, 4], [2, 4], [3, 4], [3, 5]], opts: [2, 3, 5, 7, 10, 45, 48], facts: ['order', 'size', 'diam', 'cyc', ['dag', 10]],
        sketch: [4, 'tri', 'Sketch all the non-isomorphic simple graphs of order 4 that contain a triangle.', 'Draw a triangle first. The fourth vertex can then be joined to 0, 1, 2 or 3 of its corners.'],
      }),
      between({
        about: 'Let A = {1, 2, 3, 4} and B = {a, b, c}. A bijective relation must also be total.',
        parts: [[[1, 'a'], [2, 'b'], [3, 'c']], [[1, 'a'], [2, 'a'], [3, 'b'], [4, 'c']], [[1, 'b'], [3, 'b']]].map((R, i) => ({ R, A: [1, 2, 3, 4], B: ['a', 'b', 'c'], t: `Which classifications apply to the relation R${sub(i + 1)} : A ↔ B, where R${sub(i + 1)} = ${Rel.show(R)}?` })).concat({ R: [['a', 1], ['a', 2], ['b', 3], ['c', 4]], A: ['a', 'b', 'c'], B: [1, 2, 3, 4], t: 'Which classifications apply to the inverse of R₂, which is a relation B ↔ A?' }),
        fns: ['−x', 'x + 6', 'x²', ['f ∘ g ∘ h', '-(x^2+6)', 'f(g(h(x))) = f(g(x²)) = f(x² + 6) = −(x² + 6)'], ['h ∘ g ∘ f', '(6-x)^2', 'h(g(f(x))) = h(g(−x)) = h(−x + 6) = (6 − x)²']],
      }),
      one({ rs: ['110 010 011', '010 100 000', '001 001 000', '101 110 011'], m: '0100 1000 1001 0001' }),
    ] },
  ];
  const ready = p => { p.mins = 120; p.max = p.qs.reduce((a, q) => a + q.max, 0); p.about = p.about || 'It has six questions, written with the symbols and names on your slides.'; return p; };
  PAPERS.forEach(ready);

  /* ---------- marking one part ---------- */
  const clamp = (x, a, b) => Math.max(a, Math.min(b, x));
  const G = Graph;
  // st is what the reader has entered. gradeField comes from problems.js. Gives {m, max, msg, empty, fields?}.
  function gradePart(p, st, gradeField) {
    const out = (m, msg, more) => ({ m, max: p.max, ok: m === p.max, msg, ...more }), none = () => out(0, 'Not answered yet.', { empty: true }), names = is => is.map(i => `(${LET[i]})`).join(', ');
    if (p.k === 'let') {
      const s = st.s || [];
      if (!s.length) return none();
      const extra = s.filter(i => !p.a.includes(i)), miss = p.a.filter(i => !s.includes(i));
      if (!extra.length && !miss.length) return out(p.max, 'Correct.');
      // Each letter that is wrong or missing costs a mark. With one right letter it is all or nothing.
      const m = p.a.length === 1 ? 0 : clamp(p.max - extra.length - miss.length, 0, p.max);
      return out(m, !extra.length ? `Right so far, but ${miss.length === 1 ? 'one letter is' : miss.length + ' letters are'} missing.` : `${names(extra)} ${extra.length === 1 ? 'is' : 'are'} wrong${miss.length && s.length > extra.length ? ', and something is missing' : ''}.`);
    }
    if (p.k === 'eq') {
      const a = L.parse(p.p.a), r = L.checkEq(st.t || '', { start: a, goal: L.parse(p.p.b), mode: 'prop', extra: true }), u = r.lines.filter(l => !l.blank), bad = u.findIndex(l => l.err), good = (bad < 0 ? u.length : bad) - 1;
      if (u.length < 2) return none();
      return r.done ? out(p.max, 'Correct.') : out(clamp(2 * good, 0, p.max - 2), r.msg);
    }
    if (p.k === 'ind') {
      const v = st.v || [], fields = p.p.fields.map((f, i) => gradeField(f, v[i]));
      if (fields.every(f => f.empty)) return out(0, 'Not answered yet.', { empty: true, fields });
      const part = (is, max) => { const k = is.filter(i => fields[i].ok).length; return Math.floor((max * k) / is.length); };
      const b = part([0, 1], 2), s = part([2, 3, 4], 2), c = part([5], 2);
      return out(b + s + c, `Base case ${b} of 2, setting up the step ${s} of 2, algebra ${c} of 2.`, { fields });
    }
    if (p.k === 'work') { // 5*4 = 20: every side has to come to the right number
      const t = (st.v || '').trim();
      if (!t) return none();
      const xs = t.split('=').map(x => x.trim()).filter(Boolean), plain = x => /^[\d\s,.]+$/.test(x);
      const vals = xs.map(x => gradeField({ kind: 'num', a: p.a }, x.replace(/(\d),(?=\d{3}\b)/g, '$1'))), wrong = vals.findIndex(x => !x.ok), work = xs.some((x, i) => !plain(x) && vals[i].ok), ans = plain(xs[xs.length - 1]) && vals[xs.length - 1].ok;
      if (wrong < 0 && work && ans) return out(p.max, 'Correct.');
      const m = clamp((work ? 1 : 0) + (ans ? p.max - 1 : 0), 0, p.max - 1);
      return out(m, wrong >= 0 ? `${xs[wrong]}: ${vals[wrong].msg}` : work ? 'The working is right. Now finish it with = and the number.' : 'The number is right, but the marks are also for the working. Type it like 5*4 = 20.');
    }
    if (p.k === 'expr') {
      const v = st.v || [], fields = p.fields.map((f, i) => gradeField({ kind: 'expr', vars: p.vars, a: f.a }, v[i]));
      const m = fields.reduce((a, f, i) => a + (f.ok ? p.fields[i].max : 0), 0);
      return out(m, fields.every(f => f.empty) ? 'Not answered yet.' : m === p.max ? 'Correct.' : `${fields.filter(f => f.ok).length} of ${fields.length} right.`, { fields, empty: fields.every(f => f.empty) });
    }
    if (p.k === 'sketch') {
      const gs = st.gs || [];
      if (!gs.length) return none();
      const want = p.a.map(es => canon(p.n, es)), seen = new Set(), marks = gs.map(es => { const c = canon(p.n, es); if (!want.includes(c)) return 'This one doesn’t fit the question.'; if (seen.has(c)) return 'This is isomorphic to an earlier one.'; seen.add(c); return ''; });
      const bad = marks.filter(Boolean).length, m = clamp(Math.floor((p.max * seen.size) / want.length) - bad, 0, p.max);
      return out(m, m === p.max ? 'Correct.' : [`${seen.size} of ${want.length} found.`, bad ? `${bad} should not be there, and each of those costs a mark.` : ''].filter(Boolean).join(' '), { marks });
    }
    if (p.k === 'arrows') {
      const es = st.es || [];
      if (!es.length) return none();
      const extra = es.filter(e => !Rel.has(p.a, ...e)), miss = p.a.filter(e => !Rel.has(es, ...e)), n = extra.length + miss.length, w = ([a, b]) => (a === b ? `the loop at ${a}` : `${a} → ${b}`);
      return n ? out(clamp(p.max - n, 0, p.max), [extra.length ? `${w(extra[0])} should not be there.` : '', miss.length ? `${miss.length} arrow${miss.length === 1 ? ' is' : 's are'} missing.` : ''].filter(Boolean).join(' ').replace(/^t/, 'T')) : out(p.max, 'Correct.');
    }
    if (p.k === 'mats') {
      if (!st.ms || !st.ms.flat(2).some(Boolean)) return none();
      const wrong = p.fields.map((f, i) => f.a.map((r, x) => r.map((v, y) => v !== st.ms[i][x][y]))), n = wrong.map(w => w.flat().filter(Boolean).length);
      const m = p.fields.reduce((a, f, i) => a + clamp(f.max - n[i], 0, f.max), 0);
      return out(m, m === p.max ? 'Correct.' : p.fields.map((f, i) => `${f.label}: ${n[i] ? `${n[i]} cell${n[i] === 1 ? '' : 's'} wrong` : 'right'}.`).join(' '), { wrong });
    }
    throw new Error('part ' + p.k);
  }

  const API = { PAPERS, gradePart, canon, can, cycles, LET, B: { logic, sets, counting, graphs, between, one, ready, TOTAL } };
  if (typeof module !== 'undefined' && module.exports) module.exports = API; else root.PPapers = API;
})(typeof window !== 'undefined' ? window : globalThis);
