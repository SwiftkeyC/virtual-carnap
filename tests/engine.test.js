// Run: node tests/engine.test.js
const L = require('../js/logic.js'), M = require('../js/maths.js');
let n = 0, bad = 0;
const ok = (c, m) => { n++; if (!c) { bad++; console.log('FAIL', m); } };
const throws = (f, m) => { try { f(); ok(false, m); } catch (e) { ok(e instanceof L.SyntaxErr || e instanceof M.ReadErr, m + ' threw ' + e); } };
const p = s => L.parse(s), q = s => L.parse(s, 'fol'), s = x => L.parse(x, 'set');

// parsing + printing round trips
for (const [a, b] of [['P->Q', 'P → Q'], ['~P\\/Q', '¬P ∨ Q'], ['(P/\\Q)->~~R', 'P ∧ Q → ¬¬R'], ['P v Q', 'P ∨ Q'], ['p <-> q', 'P ↔ Q'], ['!? \\/ P', '⊥ ∨ P'], ['P/\\Q/\\R', 'P ∧ (Q ∧ R)'], ['P->Q->R', 'P → Q → R'], ['(P->Q)->R', '(P → Q) → R'], ['P/\\Q\\/R', '(P ∧ Q) ∨ R'], ['P/\\Q->Q/\\P', 'P ∧ Q → Q ∧ P'], ['P<->Q->R', 'P ↔ (Q → R)'], ['not P and Q', '¬P ∧ Q'], ['P & Q', 'P ∧ Q'], ['~(P|Q)', '¬(P ∨ Q)']]) ok(L.show(p(a)) === b, a + ' => ' + L.show(p(a)));
for (const [a, b] of [['Ax(P(x)->Ey R(x,y))', '∀x(P(x) → ∃y R(x,y))'], ['AxEyRxy', '∀x∃y R(x,y)'], ['~Ex~P(x)', '¬∃x¬P(x)'], ['a=b', 'a = b'], ['a != b', 'a ≠ b'], ['~(a = b)', 'a ≠ b'], ['~~(a = b)', '¬(a ≠ b)'], ['Ax(x != a)', '∀x(x ≠ a)'], ['A(a) /\\ E(b)', 'A(a) ∧ E(b)'], ['∀x P(x) → Q(a)', '∀x P(x) → Q(a)'], ['Ax. P(x)', '∀x P(x)'], ['ExEy ~(x=y)', '∃x∃y(x ≠ y)'], ['Ax(x = a)', '∀x(x = a)'], ['AuAf(~IsAdmin(u) /\\ IsLocked(f) -> ~CanRead(u,f))', '∀u∀f(¬IsAdmin(u) ∧ IsLocked(f) → ¬CanRead(u,f))'], ['Aa P(a)', '∀a P(a)'], ['Ax in A P(x)', '∀x(x ∈ A → P(x))']]) ok(L.show(q(a)) === b, a + ' => ' + L.show(q(a)));
for (const f of ['P/\\', '(P', 'P)', 'P Q', '', '≡P']) throws(() => p(f), 'should reject ' + f);
for (const f of ['P(x', 'x', 'Ax']) throws(() => q(f), 'should reject ' + f);
ok(L.show(s("(A n B)".replace('n', '∩')), 'set') === 'A ∩ B', 'set1');
ok(L.show(s("(A \\/ B)'"), 'set') === '(A ∪ B)∁', 'set2');
ok(L.show(s("A \\ (B & C)"), 'set') === 'A \\ (B ∩ C)', 'set3');
ok(L.show(s("A''"), 'set') === '(A∁)∁', 'set4 ' + L.show(s("A''"), 'set'));
ok(L.show(s("{} | U"), 'set') === '∅ ∪ 𝕌', 'set5');
// ascii re-parses to the same formula
for (const f of ['P->(Q<->~R)', '!? \\/ _T_', '~(P/\\(Q\\/~R))']) ok(L.same(p(L.ascii(p(f))), p(f)), 'ascii ' + f);
for (const f of ['Ax(P(x)->Ey(R(x,y)/\\~(x=y)))', 'ExAy R(x,y)', '~Ax ~(x=a)']) ok(L.same(q(L.ascii(q(f))), q(f)), 'ascii ' + f + ' ' + L.ascii(q(f)));
ok(L.same(q('AxEyR(x,y)'), q('AyExR(y,x)')) && !L.same(q('AxEyR(x,y)'), q('AyExR(x,y)')), 'alpha');

// the user's own two worked examples, exactly as in the notes
const eq = (t, a, b, mode = 'prop') => L.checkEq(t, { start: L.parse(a, mode), goal: L.parse(b, mode), mode });
let r = eq('(P -> Q) /\\ P :LHS\n(~P \\/ Q) /\\ P :Cond\n(~P /\\ P) \\/ (Q /\\ P) :Dist\n!? \\/ (Q /\\ P) :LC\nQ /\\ P :Unit\nP /\\ Q :Comm', '(P->Q)/\\P', 'P/\\Q');
ok(r.done, 'notes example 1 ' + JSON.stringify(r.lines.map(l => l.err)));
r = eq('P -> Q :LHS\n~P \\/ Q :Cond\nQ \\/ ~P :Comm\n~~Q \\/ ~P :DN\n~Q -> ~P :Cond (backwards)', 'P->Q', '~Q->~P');
ok(r.done, 'notes example 2 ' + JSON.stringify(r.lines.map(l => l.err)));
// wrong steps
const e0 = (a, b, law, mode = 'prop', extra = true) => L.checkEq(`${a} :LHS\n${b} :${law}`, { mode, extra }).lines[1], e1 = (...x) => e0(...x).err;
ok(/Not equivalent/.test(e1('P->Q', 'P\\/Q', 'Cond')), 'noneq');
ok(/DeM/.test(e1('~(P/\\Q)', '~P\\/~Q', 'Dist')), 'wrong name');
ok(/more than once/.test(e1('(P/\\Q)\\/(R/\\S)', '(Q/\\P)\\/(S/\\R)', 'Comm')), 'multi');
ok(/exact shape/.test(e1('Q\\/P', '~Q->P', 'Cond')), 'strict cond');
ok(/smaller steps/.test(e1('~(P->Q)', 'P/\\~Q', 'Cond')), 'big step');
ok(/isn't one/.test(e1('P', 'P', 'Foo')), 'unknown law');
ok(/Nothing/.test(e1('P/\\Q', 'P/\\Q', 'Comm')), 'nochange');
ok(!e1('P/\\(Q\\/~(R\\/S))', 'P/\\(Q\\/(~R/\\~S))', 'DeM'), 'deep');
ok(!e1('P\\/(P/\\Q)', 'P', 'Abs') && !e1('P', 'P\\/(P/\\Q)', 'Abs'), 'abs');
ok(!e1('P', 'P/\\_T_', 'Unit') && !e1('P/\\!?', '!?', 'Ann'), 'unit ann');
ok(e1('P\\/!?', '!?', 'Ann') && e1('P/\\_T_', '_T_', 'Unit'), 'unit/ann false forms');
// quantifier laws
ok(!e1('~Ax P(x)', 'Ex ~P(x)', 'QN', 'fol') && !e1('~Ax P(x)', 'Ey ~P(y)', 'QN', 'fol'), 'qn');
ok(!e1('Ax(P(x)/\\Q(x))', 'Ax P(x) /\\ Ay Q(y)', 'QD', 'fol'), 'qd');
ok(e1('Ax(P(x)\\/Q(x))', 'Ax P(x) \\/ Ax Q(x)', 'QD', 'fol'), 'qd bad');
// QSA and QSE split as on the reference sheet: And/Or, and Conditional
const SHEET = { QSA: [['Ax(P(x) \\/ Q(a))', 'Ax P(x) \\/ Q(a)'], ['Ex(P(x) /\\ Q(a))', 'Ex P(x) /\\ Q(a)'], ['Ax(Q(a) \\/ P(x))', 'Q(a) \\/ Ax P(x)'], ['Ex(Q(a) /\\ P(x))', 'Q(a) /\\ Ex P(x)']], QSE: [['Ax(P(x) -> Q(a))', 'Ex P(x) -> Q(a)'], ['Ex(P(x) -> Q(a))', 'Ax P(x) -> Q(a)'], ['Ax(Q(a) -> P(x))', 'Q(a) -> Ax P(x)'], ['Ex(Q(a) -> P(x))', 'Q(a) -> Ex P(x)']],
  QN: [['~Ax P(x)', 'Ex ~P(x)'], ['~Ex P(x)', 'Ax ~P(x)']], QD: [['Ax(P(x) /\\ Q(x))', 'Ax P(x) /\\ Ax Q(x)'], ['Ex(P(x) \\/ Q(x))', 'Ex P(x) \\/ Ex Q(x)']], QX: [['AxAy R(x,y)', 'AyAx R(x,y)'], ['ExEy R(x,y)', 'EyEx R(x,y)']], VR: [['Ax P(x)', 'Ay P(y)'], ['Ex P(x)', 'Ey P(y)']] };
for (const id in SHEET) for (const [a, b] of SHEET[id]) for (const [x, y] of [[a, b], [b, a]]) { ok(!e1(x, y, id, 'fol', false), `sheet ${id}: ${x} to ${y}`); for (const o of ['QSA', 'QSE', 'QN', 'QD']) if (o !== id) ok(e1(x, y, o, 'fol', false), `${x} to ${y} is not ${o}`); }
const PSHEET = { Comm: ['P /\\ Q|Q /\\ P', 'P \\/ Q|Q \\/ P', 'P <-> Q|Q <-> P'], Assoc: ['(P /\\ Q) /\\ R|P /\\ (Q /\\ R)', '(P \\/ Q) \\/ R|P \\/ (Q \\/ R)'], Id: ['P /\\ P|P', 'P \\/ P|P'], Unit: ['P /\\ _T_|P', 'P \\/ !?|P'], Zero: ['P /\\ !?|!?', 'P \\/ _T_|_T_'], LT: ['P \\/ ~P|_T_'], LC: ['P /\\ ~P|!?'], Neg: ['~_T_|!?', '~!?|_T_'], DN: ['~~P|P'], Dist: ['P \\/ (Q /\\ R)|(P \\/ Q) /\\ (P \\/ R)', 'P /\\ (Q \\/ R)|(P /\\ Q) \\/ (P /\\ R)'], DeM: ['~(P /\\ Q)|~P \\/ ~Q', '~(P \\/ Q)|~P /\\ ~Q'], Cond: ['P -> Q|~P \\/ Q'], Bicond: ['P <-> Q|(P -> Q) /\\ (Q -> P)'] };
for (const id in PSHEET) for (const z of PSHEET[id]) { const [a, b] = z.split('|'); ok(!e1(a, b, id, 'prop', false) && !e1(b, a, id, 'prop', false), `sheet ${id}: ${z}`); }
// every name and abbreviation on the sheet, spelled the same way
const NAMES = { Comm: 'Commutativity', Assoc: 'Associativity', Id: 'Idempotence', Unit: 'Unit Laws', Zero: 'Zero Laws', LT: 'Law of Tautology', LC: 'Law of Contradiction', Neg: 'Negated Constants', DN: 'Double Negation', Dist: 'Distributivity', DeM: 'DeMorgan’s Laws', Cond: 'Material Conditional', Bicond: 'Biconditional Exchange', QN: 'Quantifier Negation', QD: 'Quantifier Distribution', QSA: 'Quantifier Rules of Passage (And/Or)', QSE: 'Quantifier Rules of Passage (Conditional)', QX: 'Quantifier Exchange', VR: 'Variable Renaming' };
for (const id in NAMES) { const l = L.LAWS.find(x => x.id === id); ok(l && l.name === NAMES[id] && !l.extra && !l.note, 'name of ' + id); if (!/^QS/.test(id)) ok((L.findLaw(NAMES[id], 'fol') || {}).id === id, 'full name ' + id); }
ok(L.LAWS.filter(l => l.extra).map(l => l.id).join() === 'Abs' && Object.keys(L.RULES).filter(k => L.RULES[k].x).join() === 'DS', 'only Abs and DS are off the sheets');
for (const k of ['∧I', '∧E', '∨I', 'R', '→E', 'MT', '¬¬E', '¬¬I', '¬E', '⊥E', '→I', '¬I', '∨E', 'PBC', 'LEM', 'DeM', 'NBD', '↔E', 'BMT', '↔I', '∀E', '∃I', '∀I', '∃E', 'CQ', '=I', '=E', 'EQR', 'Ind', 'Chain', 'SumZ', 'SumS', 'PolyEq', '⊤I', 'PolyNeq', 'PolyLt']) ok(L.RULES[k] && !L.RULES[k].x, 'deduction rule ' + k);
ok(!e1('Ax(P(x)->Q(a))', 'Ex P(x) -> Q(a)', 'QSE', 'fol'), 'qse');
ok(e1('Ax(P(x)->Q(a))', 'Ax P(x) -> Q(a)', 'QSE', 'fol'), 'qse bad');
ok(e1('Ax P(x) \\/ Q(x)', 'Ax(P(x)\\/Q(x))', 'QSA', 'fol'), 'qsa capture');
ok(!e1('AxAy R(x,y)', 'AyAx R(x,y)', 'QX', 'fol') && e1('AxEy R(x,y)', 'EyAx R(x,y)', 'QX', 'fol'), 'qx');
ok(!e1('Ax~Ey R(x,y)', 'AxAy~R(x,y)', 'QN', 'fol'), 'qn deep');
ok(!e1('Ax P(x)', 'Ay P(y)', 'VR', 'fol'), 'vr');
ok(/slides/.test(e1('P\\/(P/\\Q)', 'P', 'Abs', 'prop', false)), 'extras are off by default');
ok(/calls this LT/.test(e0('P\\/~P', '_T_', 'LEM').note) && /calls this Zero/.test(e0('P/\\!?', '!?', 'Ann').note) && !e0('P/\\!?', '!?', 'Zero').note, 'old names get a note');
ok(!e1("A & A'", '{}', 'LC', 'set') && !e1("A | A'", 'U', 'LT', 'set'), 'LC and LT for sets');
ok(!e1('A & B', '{x | x in A /\\ x in B}', '&-def', 'sb') && !e1('{x | x in A /\\ x in U}', '{x | x in A /\\ _T_}', 'U-def', 'sb') && !e1('{x | x in A}', 'A', '', 'sb') && !e1("{x | x in A'}", '{x | ~(x in A)}', "'-def", 'sb'), 'set-builder steps');
ok(e1('A & B', '{x | x in A \\/ x in B}', '&-def', 'sb') && /inside/.test(e1("(A & B)'", "A' | B'", 'DeM', 'sb')) && e1('A & B', 'B & A', '', 'sb'), 'set-builder wrong steps');
ok(!e1("(A & B)'", "A' | B'", 'DeM', 'set') && !e1('A \\ B', "A & B'", 'Diff', 'set') && !e1("A & A'", '{}', 'Comp', 'set'), 'set laws');
// every law pair is sound
for (const l of L.LAWS) for (const [a, b] of l.pairs) if (L.propOnly(a) && L.propOnly(b)) ok(!L.difference(a, b), 'law ' + l.id);
// search finds the notes' chains
for (const [a, b] of [['(P->Q)/\\P', 'P/\\Q'], ['P->Q', '~Q->~P'], ['~(P->Q)', 'P/\\~Q']]) { const w = L.solveEq(p(a), p(b)); ok(w && w.length, 'solve ' + a); if (w) { const t = [L.ascii(p(a)) + ' :LHS', ...w.map(x => L.ascii(x.f) + ' :' + x.law)].join('\n'); ok(eq(t, a, b).done, 'solution checks ' + t); } }
{ const w = L.solveEq(q('~Ax(P(x)->Q(x))'), q('Ex(P(x)/\\~Q(x))'), 'fol'); ok(w, 'solve fol'); if (w) ok(eq([L.ascii(q('~Ax(P(x)->Q(x))')) + ' :LHS', ...w.map(x => L.ascii(x.f) + ' :' + x.law)].join('\n'), '~Ax(P(x)->Q(x))', 'Ex(P(x)/\\~Q(x))', 'fol').done, 'fol chain'); }

// natural deduction: manual example (separator counts as a line)
const nd = (t, prem, goal, o = {}) => { const mode = o.num ? 'num' : o.fol ? 'fol' : 'prop'; return L.checkND(t, Object.assign({ extra: true, prem: prem.map(x => L.parse(x, mode)), goal: L.parse(goal, mode) }, o)); };
const okd = (x, m) => ok(x.done, m + ' ' + x.msg + JSON.stringify(x.lines.filter(l => l.err).map(l => [l.n, l.err])));
okd(nd('   A \\/ B:AS\n      A:AS\n      B \\/ A:\\/I 2\n   --\n      B:AS\n      B \\/ A:\\/I 5\n   B \\/ A:\\/E 1,2-3,5-6\n(A \\/ B) -> (B \\/ A):->I 1-7', [], '(A\\/B)->(B\\/A)'), 'manual');
const err = (t, prem, goal, re, m, o) => { const x = nd(t, prem, goal, o); ok(!x.done && x.lines.some(l => l.err && re.test(l.err)), m + ' got ' + JSON.stringify(x.lines.map(l => l.err)) + x.done); };
err('  P :AS\n  Q :!?E 1\nP->Q :->I 1-2', [], 'P->Q', /⊥/, 'bad ⊥E');
err('  P :AS\nP :R 1', [], 'P', /closed/, 'leak from subproof');
err('P :AS', [], 'P', /indent/, 'as at margin');
err('P :PR', [], 'P', /no premises/, 'invented premise');
err('  P :AS\n  P :R 1\n  P -> P :->I 1-2', [], 'P->P', /still open/, 'cite open');
err('  P :AS\n  Q :AS', [], 'P', /first line/, 'two AS');
err('P->Q :PR\nQ :PR\nP :->E 1,2', ['P->Q', 'Q'], 'P', /→E/, 'affirming consequent');
err('P\\/Q :PR\n  P :AS\n--\n  Q :AS\nP :\\/E 1,2-2,4-4', ['P\\/Q'], 'P', /end with/, 'bad vE');
err('P :R 2\nP :PR', ['P'], 'P', /after/, 'forward cite');
err('P :R 1', ['P'], 'P', /after this one or is this one/, 'self cite');
ok(!nd('  P :AS\n  P :R 1', [], 'P').done, 'goal inside subproof');
// eigenvariable conditions
const F = { fol: true };
okd(nd('Ax P(x) :PR\nP(a) :AE 1\nEx P(x) :EI 2', ['Ax P(x)'], 'Ex P(x)', F), 'AE EI');
err('P(a) :PR\nAx P(x) :AI 1', ['P(a)'], 'Ax P(x)', /arbitrary/, 'AI on premise name', F);
err('  P(a) :AS\n  Ax P(x) :AI 1\nP(a) -> Ax P(x) :->I 1-2', [], 'P(a)->Ax P(x)', /arbitrary/, 'AI on assumption', F);
err('Ax R(x,x) :PR\nR(a,a) :AE 1\nAy R(a,y) :AI 2', ['Ax R(x,x)'], 'Ay R(a,y)', /still in/, 'AI leaves name', F);
err('Ex P(x) :PR\n  P(a) :AS\n  P(a) :R 2\nP(a) :EE 1,2-3', ['Ex P(x)'], 'P(a)', /conclusion/, 'EE leak', F);
err('Ex P(x) :PR\nQ(a) :PR\n  P(a) :AS\n  P(a) /\\ Q(a) :/\\I 3,2\n  Ex(P(x)/\\Q(x)) :EI 4\nEx(P(x)/\\Q(x)) :EE 1,3-5', ['Ex P(x)', 'Q(a)'], 'Ex(P(x)/\\Q(x))', /already used/, 'EE used name', F);
err('AxEy R(x,y) :PR\nEy R(a,y) :AE 1\n  R(a,b) :AS\n  Ax R(x,b) :AI 3\n  EyAx R(x,y) :EI 4\nEyAx R(x,y) :EE 2,3-5', ['AxEy R(x,y)'], 'EyAx R(x,y)', /arbitrary/, 'quantifier swap fallacy', F);
err('P(x) :PR', ['P(a)'], 'P(a)', /free/, 'free var', F);
okd(nd('a=b :PR\nP(a) :PR\nP(b) :=E 1,2', ['a=b', 'P(a)'], 'P(b)', F), '=E');
okd(nd('a=b :PR\na=a :=I\nb=a :=E 1,2', ['a=b'], 'b=a', F), '=sym');
ok(nd('P :PR\nP :R 1', ['P'], 'P', { extra: false }).done, 'R is on the sheet');
{ const ds = 'P \\/ Q :PR\n~P :PR\nQ :DS 1,2', pr = ['P \\/ Q', '~P']; ok(nd(ds, pr, 'Q').done && !nd(ds, pr, 'Q', { extra: false }).done, 'extra rules toggle'); }
for (const [a, b] of [['~Ex P(x)', 'Ax ~P(x)'], ['Ax ~P(x)', '~Ex P(x)'], ['~Ax P(x)', 'Ex ~P(x)'], ['Ex ~P(x)', '~Ax P(x)']]) { const t = r => `${a} :PR\n${b} :${r} 1`, o = { fol: true, extra: false }, x = nd(t('CQ'), [a], b, o); ok(x.done && !x.lines[1].note, 'CQ ' + a); ok(/calls this CQ/.test(nd(t('QN'), [a], b, o).lines[1].note), 'QN gets a note'); ok(nd(t('CQ1'), [a], b, o).done, 'CQ1'); ok(/prove CQ itself/.test(nd(t('CQ'), [a], b, { ...o, no: 'CQ' }).lines[1].err), 'CQ banned'); }
ok(!nd('!? :PR\nP :X 1', ['!?'], 'P', { extra: false }).lines[1].note, 'X is on the sheet, so no note');
for (const [t, prem, goal, re] of [['~~P :PR\nP :DNE 1', ['~~P'], 'P', /¬¬E/], ['!? :PR\nP :EFQ 1', ['!?'], 'P', /⊥E/], ['P/\\Q :PR\nP :/\\E1 1', ['P/\\Q'], 'P', /./]]) { const x = nd(t, prem, goal, { extra: false }); ok(x.done && x.lines.some(l => re.test(l.note || '')) || (goal === 'P' && x.done), 'old name ' + t); }
for (const [a, b] of [['->I', '→I'], ['vE', '∨E'], ['\\/E', '∨E'], ['/\\I', '∧I'], ['&I', '∧I'], ['~I', '¬I'], ['-E', '¬E'], ['<->I', '↔I'], ['AE', '∀E'], ['3E', '∃E'], ['EE', '∃E'], ['@I', '∀I'], ['=E', '=E'], ['x', '⊥E'], ['ip', 'PBC'], ['A/->I', 'AS'], ['RAA', 'PBC'], ['!?E', '⊥E'], ['~~E', '¬¬E'], ['pbc', 'PBC'], ['bmt', 'BMT'], ['ind', 'Ind'], ['eqr', 'EQR'], ['Arithmetic', 'PolyEq'], ['polyeq', 'PolyEq'], ['chain', 'Chain'], ['cq', 'CQ']]) ok(L.normRule(a).rule === b, 'rule ' + a + ' ' + L.normRule(a).rule);

// lecture rules
okd(nd('P <-> Q :PR\n~P :PR\n~Q :BMT 1,2', ['P<->Q', '~P'], '~Q'), 'BMT');
err('P <-> Q :PR\n~P :PR\nQ :BMT 1,2', ['P<->Q', '~P'], 'Q', /BMT/, 'bad BMT');
okd(nd('~(P <-> Q) :PR\n~P <-> Q :NBD 1', ['~(P<->Q)'], '~P<->Q'), 'NBD'); okd(nd('P <-> ~Q :PR\n~(P <-> Q) :NBD 1', ['P<->~Q'], '~(P<->Q)'), 'NBD back');
err('~(P <-> Q) :PR\n~P <-> ~Q :NBD 1', ['~(P<->Q)'], '~P<->~Q', /NBD/, 'bad NBD');
const Nm = { num: true };
okd(nd('2 + 2 = 4 :arithmetic', [], '2+2=4', Nm), 'arithmetic'); err('n + 1 = n :arithmetic', [], 'n+1=n', /Not equal/, 'bad arithmetic', Nm);
err('a = b :PR\nc = d :PR\na = d :chain 1-2', ['a=b', 'c=d'], 'a=d', /join/, 'broken chain', Nm);
err('0 = 0 :arithmetic\n  k = 0 :AS\n  k + 1 = 0 :arithmetic\nAn(n = 0) :Ind 1,2-3', [], 'An(n=0)', /Not equal/, 'false induction', Nm);
err('P(0) :PR\nP(k) :PR\n  P(k) :AS\n  P(k+1) :PR\nAn P(n) :Ind 1,3-4', ['P(0)', 'P(k)'], 'An P(n)', /./, 'induction on a used name', Nm);
err('a = 2*m :PR\na^2 = (2*m)^2 + 1 :EQR 1', ['a=2*m'], 'a^2=(2*m)^2+1', /same apart/, 'bad EQR', Nm);
err('sum k<=0 k = 1 :SumZ', [], 'sum k<=0 k = 1', /first term/, 'bad SumZ', Nm); err('sum k<=n+1 k = sum k<=n k + n :SumS', [], 'sum k<=n+1 k = sum k<=n k + n', /last term/, 'bad SumS', Nm);
// No rule that only cites lines may ever accept a step that a truth table refutes.
{ const r = M.rng(5), at = ['P', 'Q'], g = d => (d === 0 || r.chance(0.3) ? (r.chance(0.08) ? L.BOT : L.Atom(r.pick(at))) : r.chance(0.35) ? L.Not(g(d - 1)) : L.Bin(r.pick(['and', 'or', 'imp', 'iff']), g(d - 1), g(d - 1)));
  const hits = {}, I = (a, b) => L.Bin('imp', a, b), B = (a, b) => L.Bin('iff', a, b), N = L.Not;
  // half the tries start from a shape that some rule needs, so every rule gets real accepted steps
  const shape = (x, y) => r.pick([[L.Bin('and', x, y), x], [I(x, y), x], [I(x, y), N(y)], [I(x, y), N(x)], [B(x, y), x], [B(x, y), y], [B(x, y), N(x)], [B(x, y), N(y)], [N(B(x, y)), x], [B(N(x), y), x], [L.Bin('or', x, y), N(x)], [L.Bin('or', x, y), N(y)], [N(N(x)), y], [N(L.Bin('and', x, y)), y], [N(L.Bin('or', x, y)), y], [x, N(x)], [L.BOT, x]]);
  const parts = f => [f, ...(f.a ? parts(f.a) : []), ...(f.b ? parts(f.b) : [])];
  for (const [id, R] of Object.entries(L.RULES)) if (!R.s && R.l && !R.q && !R.n && !R.lines) for (let i = 0; i < 600; i++) {
    const x = g(1), y = g(1), sh = shape(x, y), ls = R.l === 1 ? [sh[0]] : r.shuffle(sh), base = [x, y, N(x), N(y)], pool = ls.flatMap(parts).flatMap(z => [z, N(z), N(N(z))]).concat(L.BOT, ...base.flatMap(p => base.flatMap(q => ['and', 'or', 'iff', 'imp'].map(o => L.Bin(o, p, q)))));
    for (const F of pool) if (R.f(F, ls, [], { open: [] }) === true) { hits[id] = (hits[id] || 0) + 1; ok(!L.counter(ls, F), `unsound ${id}: ${ls.map(x => L.show(x))} ⊢ ${L.show(F)}`); }
  }
  for (const [id, R] of Object.entries(L.RULES)) if (!R.s && R.l && !R.q && !R.n && !R.lines) ok(hits[id] >= 20, `soundness test accepted only ${hits[id] || 0} steps by ${id}`);
  if (process.argv.includes('-v')) console.log(hits); }

// models
ok(L.counter([q('AxEyR(x,y)')], q('EyAxR(x,y)')), 'counter swap');
ok(!L.counter([q('EyAxR(x,y)')], q('AxEyR(x,y)')), 'no counter');
ok(!L.difference(q('~AxP(x)'), q('Ex~P(x)')), 'fol equiv');

// maths
const N = x => M.parseNum(x)({});
for (const [a, b] of [['10!/(3!*7!)', 120], ['C(10,3)', 120], ['10C3', 120], ['P(5,2)', 20], ['2^3^2', 512], ['-2^2', -4], ['2(3+4)', 14], ['26^2*10^3', 676000], ['1/4+1/4', .5], ['2C(5,2)', 20], ['3!!', 720], ['C(3,5)', 0]]) ok(M.near(N(a), b), a + '=' + N(a));
for (const f of ['', '2+', '(2', '2)', 'k', '10 3', '2,3']) throws(() => N(f), 'num reject ' + f);
const V = (a, b, v = ['k']) => M.sameExpr(M.parseNum(a, v), M.parseNum(b, v), v);
ok(V('k(k+1)/2+(k+1)', '(k+1)(k+2)/2') && !V('k(k+1)/2', '(k+1)(k+2)/2') && V('2^(k+1)-1', '2*2^k-1') && !V('2^k', '2k'), 'expr');
const cv = x => M.canon(M.parseVal(x));
ok(cv('{2,1,2}') === cv('{1,2}') && cv('{{1},{}}') === cv('{∅,{1}}') && cv('{(1,2)}') !== cv('{(2,1)}') && cv('{{1,2}}') !== cv('{1,2}') && cv('{<1,2>}') === cv('{(1,2)}'), 'sets');
ok(M.powerset([1, 2, 3]).length === 8, 'pow');
for (const f of ['1,2', '{1,2', '{1 2}', '{,}', '']) throws(() => cv(f), 'set reject ' + f);
const R = M.Rel;
ok(R.show(R.comp([[1, 2]], [[2, 3]])) === '{(1,3)}' && R.trans([[1, 2], [2, 3], [1, 3]]) && !R.trans([[1, 2], [2, 1]]) && R.trans([[1, 2]]), 'rel');
ok(R.hasse([[1, 1], [2, 2], [4, 4], [1, 2], [2, 4], [1, 4]]).length === 2, 'hasse');
const G = M.Graph, K4 = [[0, 1], [0, 2], [0, 3], [1, 2], [1, 3], [2, 3]];
ok(G.chromatic(4, K4) === 4 && !G.euler(4, K4) && G.hamilton(4, K4).length === 5 && G.euler(3, [[0, 1], [1, 2], [0, 2]]).length === 4, 'graph');
for (let i = 0; i < 200; i++) { const r = M.rng(i), nn = r.int(4, 7), g = G.random(r, nn, r.int(nn - 1, nn + 3)); ok(G.connected(nn, g) && new Set(g.map(String)).size === g.length, 'random graph'); const w = G.euler(nn, g); if (w) ok(w.length === g.length + 1, 'euler len'); }
{ // new graph and relation helpers, checked against slow definitions
  for (let i = 0; i < 150; i++) {
    const r = M.rng(900 + i), nn = r.int(4, 6), g = G.random(r, nn, r.int(nn, nn + 3)), w = g.map(() => r.int(1, 9));
    const D = Array.from({ length: nn }, (_, a) => Array.from({ length: nn }, (_, b) => (a === b ? 0 : Infinity))); g.forEach(([a, b], j) => { D[a][b] = D[b][a] = w[j]; });
    for (let k = 0; k < nn; k++) for (let a = 0; a < nn; a++) for (let b = 0; b < nn; b++) D[a][b] = Math.min(D[a][b], D[a][k] + D[k][b]);
    G.dijkstra(nn, g, w, 0).forEach((x, j) => { ok(x.d === D[0][j], 'dijkstra ' + i); let s = 0; for (let k = 1; k < x.path.length; k++) s += w[g.findIndex(e => G.has([e], x.path[k - 1], x.path[k]))]; ok(s === x.d && x.path[0] === 0, 'dijkstra path ' + i); });
    let best = Infinity; for (let b = 0; b < 1 << g.length; b++) { const es = g.filter((_, j) => (b >> j) & 1); if (es.length === nn - 1 && G.connected(nn, es)) best = Math.min(best, w.reduce((a, x, j) => a + ((b >> j) & 1 ? x : 0), 0)); }
    ok(G.mst(nn, g, w).reduce((a, j) => a + w[j], 0) === best, 'mst ' + i);
  }
  const perms = xs => (xs.length ? xs.flatMap((x, i) => perms(xs.filter((_, j) => j !== i)).map(p => [x, ...p])) : [[]]);
  for (let k = 0; k <= 6; k++) ok(M.derange(k) === perms([...Array(k).keys()]).filter(p => p.every((x, i) => x !== i)).length, 'derange ' + k);
  ok(M.derange(10) === 1334961, 'derange 10 from the slides');
  ok(G.topo(3, [[0, 1], [1, 2], [2, 0]]) === null && G.topo(3, [[2, 1], [1, 0]]).join() === '2,1,0', 'topo');
  const kd = (es, w) => { const k = G.kind(es, w); return k && [k.walk, k.trail, k.path, k.circuit, k.cycle].map(Number).join(''); }, T3 = [[0, 1], [1, 2], [0, 2], [2, 3]];
  ok(kd(T3, [0, 1, 2]) === '11100' && kd(T3, [0, 1, 2, 0]) === '11011' && kd(T3, [0, 1, 0]) === '10000' && kd(T3, [0, 3]) === null && kd(T3, [0, 1, 2, 0, 1]) === '10000' && kd(T3, [3, 2, 0, 1, 2]) === '11000', 'kinds of walk');
  ok(R.show(R.pow([[1, 2], [2, 3], [3, 1]], 3, [1, 2, 3])) === '{(1,1), (2,2), (3,3)}' && R.not([[1, 1]], [1, 2]).length === 3, 'powers and complement');
}
// ⊤I, PolyNeq and PolyLt
{
  const nd = (t, o = { num: true }) => { const r = L.checkND(t, o), l = r.lines[r.lines.length - 1]; return l.err ? 'x ' + l.err : l.note ? 'n' : 'ok'; }, N = x => L.parse(x, 'num');
  for (const t of ['?! :TI', '_T_ :TI', '⊤ :⊤I', '?! :?!I', '_T_ :_T_I', 'true :ti', '1 :TI']) ok(nd(t, {}) === 'ok', '⊤I ' + t);
  for (const o of [{ fol: true }, { num: true }]) ok(nd('?! :TI', o) === 'ok', '⊤I in every kind of proof');
  for (const t of ['P :TI', '!? :TI', '~!? :TI', '?! \\/ P :TI', 'P1 :TI']) ok(/^x ⊤I only/.test(nd(t, {})), '⊤I must refuse ' + t);
  ok(/^x/.test(nd('P :PR\n?! :TI 1', {})) && /^x/.test(nd('2 + 2 != 5 :PolyNeq', { fol: true })) && /only for questions about numbers/.test(nd('?! :PolyLt', {})), 'wrong places');
  ok(L.ascii(L.TOP) === '?!' && L.same(L.parse('?!'), L.parse('1')) && L.parse('P1').n === 'P1', 'typing ⊤');
  for (const [a, b] of [['n < n + 1', 'n < n + 1'], ['n + 1 > n', 'n < n + 1'], ['An(n < 3 -> n != 4)', '∀n(n < 3 → n ≠ 4)'], ['An(n < n + 1)', '∀n(n < n + 1)'], ['~(n < 2)', '¬(n < 2)'], ['(n + 1) * 2 < 3 /\\ 1 < 2', '(n + 1)*2 < 3 ∧ 1 < 2'], ['1 < 2 <-> 2 > 1', '1 < 2 ↔ 1 < 2'], ['7 ≠ 2*3', '7 ≠ 2*3'], ['(1 < 2)', '1 < 2'], ['1<2->3<4', '1 < 2 → 3 < 4']]) { ok(L.show(N(a)) === b, `${a} shows as ${L.show(N(a))}`); ok(L.same(N(L.ascii(N(a))), N(a)), 'typing back ' + a); }
  for (const t of ['n <= 3', '3 >= n', 'n <', '< 3', 'n + 1', '1 < 2 < 3']) throws(() => N(t), 'should reject ' + t);
  ok(!L.same(N('a < b'), N('b < a')) && !L.same(N('a < b'), N('a = b')) && L.same(N('An(n < 2)'), N('Am(m < 2)')) && [...L.freeVars(N('x < 2'))].join() === 'x' && [...L.consts(N('a < b'))].join() === 'a,b', 'less than in formulas');
  // Against brute force: every line a₁x² + b₁x + c₁ ? a₂x² + b₂x + c₂ with small numbers.
  const R = [-3, -1, 0, 1, 2, 5], reals = []; for (let x = -40; x <= 40; x += 0.125) reals.push(x);
  let seen = { ok: 0, n: 0, x: 0 };
  for (const a of [-2, -1, 0, 1, 3]) for (const b of R) for (const c of R) for (const [a2, b2, c2] of [[0, 0, 0], [1, 2, 3], [2, -3, 4]]) {
    const f = x => a2 * x * x + b2 * x + c2 - (a * x * x + b * x + c), txt = (o) => `${a}*k^2 + ${b}*k + ${c} ${o} ${a2}*k^2 + ${b2}*k + ${c2}`.replace(/([+*<=]) -(\d)/g, '$1 (-$2)');
    const A = a2 - a, B = b2 - b, C = c2 - c, disc = B * B - 4 * A * C;
    for (const [rule, op, good, real] of [['PolyNeq', '!=', v => v !== 0, A ? disc < 0 : !B && C !== 0], ['PolyLt', '<', v => v > 0, A ? A > 0 && disc < 0 : !B && C > 0]]) {
      const got = nd(`${txt(op)} :${rule}`), nat = Array.from({ length: 200 }, (_, x) => f(x)).every(good), w = real ? 'ok' : nat ? 'n' : 'x';
      ok(got[0] === w[0], `${rule} ${txt(op)}: ${got}, expected ${w}`); seen[w]++;
      if (real) ok(reals.every(x => good(f(x))), 'real check ' + txt(op));
      const m = /with k = (\d+) it says/.exec(got); if (w === 'x') ok(m ? !good(f(+m[1])) : /never true|is false/.test(got), 'counterexample ' + txt(op) + ' ' + got);
    }
  }
  ok(seen.ok > 50 && seen.n > 50 && seen.x > 50, 'enough of each kind ' + JSON.stringify(seen));
  for (const [t, w] of [['n < n^2 + 1000000 :PolyLt', 'ok'], ['n < 1000000 :PolyLt', 'x'], ['1000000 != n :PolyNeq', 'x'], ['a + b < a + b + 1 :PolyLt', 'ok'], ['0 < a + b + 1 :PolyLt', 'n'], ['a != b :PolyNeq', 'x'], ['a*b != 7 :PolyNeq', 'x'], ['n/2 < n/2 + 1/3 :PolyLt', 'ok'], ['2*n != 7 :PolyNeq', 'n'], ['0 < 2^n :PolyLt', 'x'], ['0 < 1/n :PolyLt', 'x'], ['f(a) < f(a) + 1 :PolyLt', 'ok'], ['~(2 + 2 = 5) :PolyNeq', 'ok'], ['2 + 2 = 4 :PolyNeq', 'x'], ['1 < 2 :PolyNeq', 'x'], ['1 != 2 :PolyLt', 'x'], ['1 != 2 :PolyEq', 'x'], ['1 < 2 :PolyEq', 'x'], ['~(2 < 1) :PolyLt', 'x']]) ok(nd(t)[0] === w[0], `${t} gives ${nd(t)}`);
  ok(/^x/.test(nd('a = b :PR\nb < b + 1 :PolyLt\nb + 1 < a :=E 1,2', { num: true, prem: [N('a = b')] })) && nd('a = b :PR\nb < b + 1 :PolyLt\nb < a + 1 :=E 1,2', { num: true, prem: [N('a = b')] }) === 'ok', '=E inside <');
  ok(nd('  a < 3 :AS\n  a < 3 :R 1\nAx(x < 3 -> x < 3) :AI 1')[0] === 'x' && nd('a < a + 1 :PolyLt\nAx(x < x + 1) :AI 1') === 'ok' && nd('2 < 3 :PolyLt\nEx(x < 3) :EI 1') === 'ok' && /^x/.test(nd('a < a + 1 :PolyLt\nAx(x < a + 1) :AI 1')), 'quantifier rules with <');
}
console.log(`${n - bad}/${n} engine checks passed`); process.exit(bad ? 1 : 0);
