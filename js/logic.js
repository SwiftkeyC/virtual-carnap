// Logic engine: parsing, truth tables, equational proofs, Fitch proofs, finite models.
// Names of laws and rules, precedence and symbols follow the MFCS lecture slides.
// Plain script: defines window.Logic in the browser, module.exports in Node.
(function (root) {
  'use strict';

  /* ---------- syntax trees ---------- */
  const Atom = n => ({ t: 'atom', n });
  const BOT = { t: 'bot' }, TOP = { t: 'top' };
  const Not = a => ({ t: 'not', a });
  const Mem = a => ({ t: 'mem', a }), Comp = a => ({ t: 'comp', a }); // x ∈ A, {x | …}
  const Bin = (t, a, b) => ({ t, a, b });
  const Q = (t, v, a) => ({ t, v, a });
  const Var = n => ({ t: 'var', n });
  const Fn = (n, ...args) => ({ t: 'fn', n, args });
  const Num = n => ({ t: 'num', n: String(n) });
  const BINS = { and: 1, or: 1, imp: 1, iff: 1, diff: 1 }, UNS = { not: 1, mem: 1, comp: 1 };
  const isBin = f => !!BINS[f.t];
  const isUn = f => !!UNS[f.t];
  const isQ = f => f.t === 'all' || f.t === 'ex';

  class SyntaxErr extends Error {}
  const fail = m => { throw new SyntaxErr(m); };

  /* ---------- tokeniser ---------- */
  // Modes: prop, fol, num (fol with arithmetic), set, sb (sets with {x | …}).
  const SETTOK = [['empty', /∅|\{\s*\}|empty\b/yi], ['comp', /\{\s*x\s*[|:]/y], ['}', /\}/y], ['cap', /∩|&|cap\b/yi], ['cup', /∪|\||cup\b/yi], ['diff', /\\(?!\/)|∖|-(?!>)|−/y], ['post', /ᶜ|∁|'|’|\^c/y], ['U', /𝕌|U(?![A-Za-z0-9_])/yu]];
  const VAR1 = '\\s*[a-z](?![a-z])';
  const RELS = [['iff', /<->|<=>|<>|↔|⟷|⇔/y], ['imp', /->|=>|→|⇒|⊃/y], ['bot', /_\|_|!\?|⊥|false\b/y], ['top', /\?!|_T_|⊤|true\b/y], ['and', /\/\\|∧|and\b/y], ['or', /\\\/|∨|or\b/y]];
  const LEXERS = {
    set: [['cap', /\/\\/y], ['cup', /\\\//y], ...SETTOK, ['not', /~|¬/y], ['(', /[(\[]/y], [')', /[)\]]/y], ['P', /[A-Z][A-Za-z]*(_?\d+)?/y]],
    sb: [...RELS, ...SETTOK, ['nmem', /x\s*∉/y], ['mem', /x\s*(∈|in\b)/y], ['not', /~|¬|not\b/y], ['(', /[(\[]/y], [')', /[)\]]/y], ['P', /[A-Z][A-Za-z]*(_?\d+)?/y]],
    prop: [...RELS, ['top', /1(?!\d)/y], ['imp', />/y], ['and', /&&?|\^/y], ['or', /\|\|?/y], ['neq', /!=|≠/y], ['not', /-|~|¬|!|not\b/y], ['(', /[(\[]/y], [')', /[)\]]/y], [',', /,/y], ['=', /=/y], ['.', /\./y], ['or', /v(?![a-z0-9])/y], ['P', /[A-Za-z](_?\d+)?/y]],
  };
  const FOLTOK = [['all', new RegExp(`∀|@|A(?=${VAR1})`, 'y')], ['ex', new RegExp(`∃|E(?=${VAR1})`, 'y')], ['nmem', /∉/y], ['mem', /∈|in\b/y], ['P', /[A-Z][A-Za-z]+(_?\d+)?(?=\s*\()/y], ['S', /[ℕℤℚℝ]|𝔹|𝕌/yu], ['P', /[A-Z](_?\d+)?/y], ['fn', /[a-z]{2,}(?=\s*\()/y], ['x', /[a-z](_?\d+)?/y]];
  LEXERS.fol = [...LEXERS.prop.slice(0, -2), ['ex', new RegExp(`3(?=${VAR1})`, 'y')], ...FOLTOK];
  LEXERS.num = [...RELS, ['neq', /!=|≠/y], ['le', /<=|≤/y], ['ge', />=|≥/y], ['lt', /</y], ['gt', />/y], ['not', /~|¬|!|not\b/y], ['(', /[(\[]/y], [')', /[)\]]/y], [',', /,/y], ['=', /=/y], ['sum', /∑|Σ|sum\b/y], ['n', /\d+/y], ['+', /\+/y], ['-', /-|−/y], ['*', /[*·×]/y], ['/', /\//y], ['^', /\^/y], ['.', /\./y], ...FOLTOK];
  function lex(src, mode) {
    const out = [];
    if (mode === 'num') src = src.replace(/²/g, '^2').replace(/³/g, '^3');
    for (let i = 0; i < src.length;) {
      if (/\s/.test(src[i])) { i++; continue; }
      let hit = null;
      for (const [k, re] of LEXERS[mode]) { re.lastIndex = i; const m = re.exec(src); if (m) { hit = [k, m[0]]; break; } }
      if (hit) { out.push({ k: hit[0], s: hit[1] }); i += hit[1].length; continue; }
      const c = String.fromCodePoint(src.codePointAt(i));
      if (mode === 'set') fail(`I can't read “${c}” in a set expression.`);
      if (mode === 'sb' && c === '{') fail('Write set-builder notation as {x | …}, always with x.');
      if (c === '≡') fail('≡ is not part of a formula. Use <-> for “if and only if”.');
      if ((c === '/' || c === '\\') && mode !== 'num') fail('Type /\\ for “and”, \\/ for “or”.');
      fail(`I can't read “${c}” here.`);
    }
    return out;
  }

  /* ---------- parser ---------- */
  // Quantifiers and ¬ bind tightest, then ∧, ∨, →, ↔. Two-place connectives group to the right.
  const ORDER = ['iff', 'imp', 'or', 'and'];
  function parse(src, mode = 'prop') {
    if (!src || !src.trim()) fail('There is no formula here.');
    const ts = lex(src, mode), fol = mode === 'fol' || mode === 'num', scope = [];
    let p = 0;
    const pk = () => ts[p] || { k: 'end', s: '' };
    const eat = k => { if (pk().k !== k) return false; p++; return true; };
    const need = (k, msg) => { if (!eat(k)) fail(msg); };
    const within = (v, go) => { scope.push(v); try { return go(); } finally { scope.pop(); } };
    let inTop = false; // reading the upper end of a sum, where a bracket may follow straight away

    const formula = (i = 0) => {
      if (i === ORDER.length) return unary();
      const a = formula(i + 1);
      return eat(ORDER[i]) ? Bin(ORDER[i], a, formula(i)) : a;
    };
    function unary() {
      const t = pk();
      if (t.k === 'not') { p++; return Not(unary()); }
      if (t.k === 'all' || t.k === 'ex') {
        p++;
        const v = pk();
        if (v.k !== 'x') fail('A quantifier needs a variable straight after it, like Ax or Ey.');
        p++;
        const n = sub(v.s), inSet = eat('mem') ? setName() : null;
        eat('.'); eat(',');
        const body = within(n, unary);
        // ∀x∈A P(x) is short for ∀x(x ∈ A → P(x)), and ∃x∈A P(x) for ∃x(x ∈ A ∧ P(x)). In arithmetic everything is in ℕ.
        return Q(t.k, n, inSet && !(mode === 'num' && inSet === 'ℕ') ? Bin(t.k === 'all' ? 'imp' : 'and', member(Var(n), inSet), body) : body);
      }
      return primary();
    }
    const setName = () => { const t = pk(); if (t.k !== 'S' && t.k !== 'P') fail('Expected the name of a set after ∈.'); p++; return t.s === 'N' && mode === 'num' ? 'ℕ' : sub(t.s); };
    const member = (t, n) => ({ t: 'pred', n: '∈' + n, args: [t] });
    function primary() {
      const t = pk();
      if (t.k === '(') {
        if (mode === 'num') { const q = p; try { return equation(); } catch (e) { if (!(e instanceof SyntaxErr)) throw e; p = q; } }
        p++;
        const f = formula();
        need(')', 'A closing bracket is missing.');
        return f;
      }
      if (t.k === 'bot') { p++; return BOT; }
      if (t.k === 'top') { p++; return TOP; }
      if (mode === 'sb') {
        if (t.k === 'mem') { p++; return Mem(setExpr()); }
        if (t.k === 'nmem') { p++; return Not(Mem(setExpr())); }
        fail(t.k === 'end' ? 'The set stops too early.' : 'Inside { x | … }, each part should be a statement such as x ∈ A.');
      }
      if (t.k === 'P') {
        p++;
        if (!fol) return Atom(sub(t.s[0].toUpperCase() + t.s.slice(1)));
        const args = [];
        if (pk().k === '(' && (t.s.replace(/[_\d]/g, '').length > 1 || looksLikeArgs())) {
          p++;
          do args.push(term()); while (eat(','));
          need(')', `Close the bracket after ${t.s}(…`);
        } else {
          while (pk().k === 'x') args.push(name());
        }
        return args.length ? { t: 'pred', n: sub(t.s), args } : Atom(sub(t.s));
      }
      if (fol && startsTerm(t)) return equation();
      if (t.k === 'end') fail('The formula stops too early.');
      if (t.k === ')') fail('There is a closing bracket with nothing before it.');
      fail(`“${t.s}” can't go there.`);
    }
    const startsTerm = t => t.k === 'x' || t.k === 'fn' || (mode === 'num' && ['n', 'sum', '-', '('].includes(t.k));
    function equation() {
      const s = pk().s, a = term();
      if (eat('=')) return { t: 'eq', l: a, r: term() };
      if (eat('neq')) return Not({ t: 'eq', l: a, r: term() });
      if (eat('lt')) return { t: 'lt', l: a, r: term() };
      if (eat('gt')) return { t: 'lt', l: term(), r: a }; // a > b is b < a
      if (pk().k === 'le' || pk().k === 'ge') fail(`There is no rule for ${pk().k === 'le' ? '≤' : '≥'} on your sheet. Use <, = or ≠.`);
      if (eat('mem')) return member(a, setName());
      if (eat('nmem')) return Not(member(a, setName()));
      fail(mode === 'num' ? 'This is a number, not a statement. An =, ≠ or < is missing.' : `“${s}” is a name, not a statement. Predicates start with a capital letter, like P(${s}).`);
    }
    // After a one-letter predicate, "(" starts arguments unless it holds a statement.
    function looksLikeArgs() {
      let d = 0;
      for (let i = p; i < ts.length; i++) {
        if (ts[i].k === '(') d++;
        else if (ts[i].k === ')') { if (--d === 0) return true; }
        else if (!['x', ',', 'fn', 'n', '+', '-', '*', '/', '^', 'sum', 'le'].includes(ts[i].k)) return false;
      }
      return true;
    }
    // Terms: + and − group to the left, then * and /, then ^.
    function term() {
      if (mode !== 'num') return name();
      let a = product();
      for (;;) { const k = pk().k; if (k !== '+' && k !== '-') return a; p++; a = Fn(k, a, product()); }
    }
    function product() {
      let a = eat('-') ? Fn('neg', power()) : power();
      for (;;) {
        const k = pk().k;
        if (k === '*' || k === '/') { p++; a = Fn(k, a, power()); continue; }
        if (!inTop && a.t === 'num' && (k === 'x' || k === '(')) fail(`Type * for times: ${a.n}*${k === 'x' ? pk().s : '(…)'}.`);
        return a;
      }
    }
    const power = () => { const a = factor(); return eat('^') ? Fn('^', a, power()) : a; };
    function factor() {
      const t = pk();
      if (t.k === 'n') { p++; return Num(+t.s); }
      if (t.k === '(') { p++; const a = term(); need(')', 'A closing bracket is missing.'); return a; }
      if (t.k === 'sum') {
        p++;
        const v = pk();
        if (v.k !== 'x') fail('Write a sum like this: sum k<=n (2*k+1).');
        p++;
        need('le', 'Write a sum like this: sum k<=n (2*k+1).');
        inTop = true;
        const hi = term();
        inTop = false;
        const body = within(sub(v.s), power);
        return { t: 'fn', n: 'sum', v: sub(v.s), args: [hi, body] };
      }
      return name();
    }
    function name() {
      const t = pk();
      if (t.k !== 'x' && t.k !== 'fn') fail('Expected a variable or a name here.');
      p++;
      const n = sub(t.s);
      if (t.k === 'fn' || (pk().k === '(' && /^[f-h]$/.test(n) && !scope.includes(n))) {
        p++;
        const args = [];
        do args.push(term()); while (eat(','));
        need(')', `Close the bracket after ${t.s}(…`);
        return Fn(n, ...args);
      }
      // A letter under a quantifier is a variable. Any other letter names an individual, except loose s–z.
      return { t: scope.includes(n) || /^[s-z]$/.test(n) ? 'var' : 'const', n };
    }
    // Sets: ∩ binds tighter than ∪. A difference next to either needs brackets.
    const mixed = () => { if (['diff', 'cap', 'cup'].includes(pk().k)) fail('Add brackets: it isn’t clear what \\ applies to.'); };
    function setExpr() {
      const a = setUnary();
      if (eat('diff')) { const b = setUnary(); mixed(); return Bin('diff', a, b); }
      return cupTail(capTail(a));
    }
    const capTail = a => { if (!eat('cap')) return a; const b = capTail(setUnary()); if (pk().k === 'diff') mixed(); return Bin('and', a, b); };
    const cupTail = a => { if (!eat('cup')) return a; const b = cupTail(capTail(setUnary())); if (pk().k === 'diff') mixed(); return Bin('or', a, b); };
    function setUnary() {
      const t = pk();
      let f;
      if (t.k === 'not') { p++; return Not(setUnary()); }
      if (t.k === '(') { p++; f = setExpr(); need(')', 'A closing bracket is missing.'); }
      else if (t.k === 'empty') { p++; f = BOT; }
      else if (t.k === 'U') { p++; f = TOP; }
      else if (t.k === 'P') { p++; f = Atom(sub(t.s)); }
      else if (t.k === 'comp') { p++; if (mode !== 'sb') fail('Set-builder notation isn’t used in this question.'); f = Comp(formula()); need('}', 'Close the set with }.'); }
      else if (t.k === 'mem' || t.k === 'nmem') fail('∩ and ∪ join sets. Between two statements, type /\\ or \\/.');
      else fail(t.k === 'end' ? 'The expression stops too early.' : t.k === ')' ? 'There is a closing bracket with nothing before it.' : `“${t.s}” can't go there.`);
      while (eat('post')) f = Not(f);
      return f;
    }
    const f = mode === 'set' || mode === 'sb' ? setExpr() : formula();
    if (p < ts.length) {
      if (pk().k === ')') fail('There is one closing bracket too many.');
      fail(mode === 'sb' && ['and', 'or'].includes(pk().k) ? 'Between sets, type & for ∩ and | for ∪.' : `Something is missing before “${pk().s}”.`);
    }
    return f;
  }
  const sub = s => s.replace('_', '');

  /* ---------- printing ---------- */
  const SYM = { and: ' ∧ ', or: ' ∨ ', imp: ' → ', iff: ' ↔ ', diff: ' \\ ' };
  const SSYM = { and: ' ∩ ', or: ' ∪ ', diff: ' \\ ' };
  const SASC = { and: ' & ', or: ' | ', diff: ' \\ ' };
  const ASC = { and: ' /\\ ', or: ' \\/ ', imp: ' -> ', iff: ' <-> ', diff: ' \\ ' };
  const TPREC = { '+': 1, '-': 1, '*': 2, '/': 2, '^': 3, neg: 2, sum: 3 };
  function termStr(t, asc, p = 0) {
    if (t.t !== 'fn') return t.n;
    const q = TPREC[t.n], [a, b] = t.args, s = (x, k) => termStr(x, asc, k), wrap = x => (p > q ? `(${x})` : x);
    if (!q) return `${t.n}(${t.args.map(x => s(x, 0)).join(',')})`;
    if (t.n === 'neg') return wrap(`-${s(a, 3)}`);
    if (t.n === 'sum') return wrap(`${asc ? 'sum ' : '∑'}${t.v}${asc ? '<=' : '≤'}${s(a, 0).replace(/ /g, '')} ${s(b, 3)}`);
    if (t.n === '^') return wrap(b.t === 'num' && !asc ? s(a, 4) + [...b.n].map(d => '⁰¹²³⁴⁵⁶⁷⁸⁹'[d]).join('') : `${s(a, 4)}^${s(b, 3)}`);
    return wrap(s(a, q) + (t.n === '*' ? '*' : ` ${t.n} `) + s(b, q + 1));
  }
  // The slides leave out brackets around ∧ and ∨ inside → and ↔, and to the right of →.
  const bare = (up, f, right) => (up === 'iff' || up === 'imp') && (f.t === 'and' || f.t === 'or' || (up === 'imp' && right && f.t === 'imp'));

  const isRel = f => f.t === 'eq' || f.t === 'lt' || (f.t === 'not' && f.a.t === 'eq'); // t = u, t < u or t ≠ u

  // Tokens carry the node they stand for, so tables and pickers can attach to symbols.
  // i is the token's place in the fully bracketed formula, which stays the same whatever brackets are shown.
  function toks(f, mode = 'prop', style = 'uni') {
    const out = [], asc = style === 'ascii';
    let i = 0;
    const put = (s, k, n) => out.push({ s, k, n, i: i++ });
    const br = (on, go) => { if (on) put('(', 'par'); else i++; go(); if (on) put(')', 'par'); else i++; };
    const go = (f, up, right, S) => {
      const down = (g, r) => go(g, f.t, r, S);
      switch (f.t) {
        case 'atom': return put(f.n, 'atom', f);
        case 'bot': return put(S ? (asc ? '{}' : '∅') : asc ? '!?' : '⊥', 'atom', f);
        case 'top': return put(S ? (asc ? 'U' : '𝕌') : asc ? '?!' : '⊤', 'atom', f);
        case 'pred': return put(f.n[0] === '∈' ? `${termStr(f.args[0], asc)} ${asc ? 'in ' : '∈ '}${f.n.slice(1)}` : `${f.n}(${f.args.map(a => termStr(a, asc)).join(',')})`, 'atom', f);
        case 'eq': case 'lt': return put(`${termStr(f.l, asc)} ${f.t === 'eq' ? '=' : '<'} ${termStr(f.r, asc)}`, 'atom', f);
        case 'mem': put(asc ? 'x in ' : 'x ∈ ', 'op', f); return go(f.a, 'mem', false, true);
        case 'comp': put('{x | ', 'op', f); go(f.a, null, false, false); return put('}', 'par');
        case 'not':
          if (S) {
            if (f.a.t === 'not') br(true, () => down(f.a)); else down(f.a);
            return put(asc ? "'" : '∁', 'op', f);
          }
          if (f.a.t === 'eq') return put(`${termStr(f.a.l, asc)} ${asc ? '!=' : '≠'} ${termStr(f.a.r, asc)}`, 'atom', f);
          put(asc ? '~' : '¬', 'op', f);
          if (isRel(f.a) || f.a.t === 'mem' || (f.a.t === 'pred' && f.a.n[0] === '∈')) br(true, () => down(f.a)); else down(f.a);
          return;
        case 'all': case 'ex':
          put((asc ? { all: 'A', ex: 'E' } : { all: '∀', ex: '∃' })[f.t] + f.v, 'op', f);
          if (f.a.t === 'pred' || f.a.t === 'atom') put(' ', 'sp');
          if (isRel(f.a)) br(true, () => down(f.a)); else down(f.a);
          return;
        default: {
          const both = () => { down(f.a); put((S ? (asc ? SASC : SSYM) : asc ? ASC : SYM)[f.t], 'op', f); down(f.b, true); };
          if (!up || up === 'mem') both(); else br(!(!S && bare(up, f, right)), both);
        }
      }
    };
    go(f, null, false, mode === 'set' || mode === 'sb');
    return out;
  }
  const show = (f, mode) => toks(f, mode).map(t => t.s).join('');
  const ascii = (f, mode) => toks(f, mode, 'ascii').map(t => t.s).join('');

  /* ---------- variables, substitution, equality ---------- */
  function substT(t, v, r) {
    if (t.t === 'fn') return t.v ? { t: 'fn', n: t.n, v: t.v, args: [substT(t.args[0], v, r), t.v === v ? t.args[1] : substT(t.args[1], v, r)] } : { t: 'fn', n: t.n, args: t.args.map(a => substT(a, v, r)) };
    return t.t === 'var' && t.n === v ? r : t;
  }
  function subst(f, v, r) {
    switch (f.t) {
      case 'pred': return { t: 'pred', n: f.n, args: f.args.map(a => substT(a, v, r)) };
      case 'eq': case 'lt': return { t: f.t, l: substT(f.l, v, r), r: substT(f.r, v, r) };
      case 'all': case 'ex': return f.v === v ? f : Q(f.t, f.v, subst(f.a, v, r));
      default: return isUn(f) ? { t: f.t, a: subst(f.a, v, r) } : isBin(f) ? Bin(f.t, subst(f.a, v, r), subst(f.b, v, r)) : f;
    }
  }
  function walkTerms(f, cb, bound = []) {
    const g = (t, b) => { if (t.t !== 'fn') cb(t, b); else if (t.v) { g(t.args[0], b); g(t.args[1], b.concat(t.v)); } else t.args.forEach(a => g(a, b)); };
    if (f.t === 'pred') f.args.forEach(a => g(a, bound));
    else if (f.t === 'eq' || f.t === 'lt') { g(f.l, bound); g(f.r, bound); }
    else if (isUn(f)) walkTerms(f.a, cb, bound);
    else if (isQ(f)) walkTerms(f.a, cb, bound.concat(f.v));
    else if (isBin(f)) { walkTerms(f.a, cb, bound); walkTerms(f.b, cb, bound); }
  }
  function freeVars(f) {
    const s = new Set();
    walkTerms(f, (t, b) => { if (t.t === 'var' && !b.includes(t.n)) s.add(t.n); });
    return s;
  }
  function consts(f) {
    const s = new Set();
    walkTerms(f, t => { if (t.t === 'const') s.add(t.n); });
    return s;
  }
  let fresh = 0;
  const newVar = () => Var('§' + ++fresh);
  // Two sums with their counters given the same new name, so the bodies can be compared.
  const level = (a, b) => { const z = newVar(); return [a, b].map(t => [t.args[0], substT(t.args[1], t.v, z)]); };
  function termEq(a, b) {
    if (a.t !== b.t || a.n !== b.n) return false;
    if (a.t !== 'fn') return true;
    const [x, y] = a.v && b.v ? level(a, b) : [a.args, b.args];
    return x.length === y.length && x.every((u, i) => termEq(u, y[i]));
  }
  function same(f, g) { // equal up to renaming bound variables
    if (f === g) return true;
    if (f.t !== g.t) return false;
    switch (f.t) {
      case 'bot': case 'top': return true;
      case 'atom': return f.n === g.n;
      case 'pred': return f.n === g.n && f.args.length === g.args.length && f.args.every((a, i) => termEq(a, g.args[i]));
      case 'eq': case 'lt': return termEq(f.l, g.l) && termEq(f.r, g.r);
      case 'not': case 'mem': case 'comp': return same(f.a, g.a);
      case 'all': case 'ex':
        if (f.v === g.v) return same(f.a, g.a);
        { const z = newVar(); return same(subst(f.a, f.v, z), subst(g.a, g.v, z)); }
      default: return same(f.a, g.a) && same(f.b, g.b);
    }
  }
  const size = f => isUn(f) || isQ(f) ? 1 + size(f.a) : isBin(f) ? 1 + size(f.a) + size(f.b) : 1;

  /* ---------- arithmetic: terms as polynomials with exact fractions ---------- */
  // A polynomial maps a monomial's text to {c: [numerator, denominator], m: {atom: exponent}}.
  const gcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
  const frac = (n, d) => { const g = gcd(n, d) || 1n; if (d < 0n) { n = -n; d = -d; } return [n / g, d / g]; };
  const mkey = m => Object.keys(m).sort().map(k => `${k}^${m[k]}`).join('·');
  const addTo = (P, c, m) => { const k = mkey(m), o = P.get(k), s = o ? frac(o.c[0] * c[1] + c[0] * o.c[1], o.c[1] * c[1]) : c; if (s[0]) P.set(k, { c: s, m }); else P.delete(k); };
  const pconst = (n, d = 1n) => { const P = new Map(); addTo(P, frac(BigInt(n), d), {}); return P; };
  const patom = a => new Map([[a + '^1', { c: [1n, 1n], m: { [a]: 1 } }]]);
  const padd = (A, B, s = 1n) => { const P = new Map(A); B.forEach(({ c, m }) => addTo(P, [s * c[0], c[1]], m)); return P; };
  const pmul = (A, B) => { const P = new Map(); A.forEach(x => B.forEach(y => { const m = { ...x.m }; for (const k in y.m) m[k] = (m[k] || 0) + y.m[k]; addTo(P, frac(x.c[0] * y.c[0], x.c[1] * y.c[1]), m); })); return P; };
  const ptext = P => [...P.keys()].sort().map(k => `${P.get(k).c.join('/')}[${k}]`).join('+');
  const pval = P => (P.size === 0 ? [0n, 1n] : P.size === 1 && P.has('') ? P.get('').c : null);
  function poly(t) {
    if (t.t === 'num') return pconst(t.n);
    if (t.t !== 'fn') return patom(t.n);
    if (t.v) { const z = Var('#' + t.v.length); return patom(`sum{${ptext(poly(t.args[0]))}|${ptext(poly(substT(t.args[1], t.v, z)))}}`); }
    const A = t.args.map(poly), [a, b] = A;
    switch (t.n) {
      case '+': return padd(a, b);
      case '-': return padd(a, b, -1n);
      case 'neg': return padd(new Map(), a, -1n);
      case '*': return pmul(a, b);
      case '/': { const d = pval(b); return d && d[0] ? pmul(a, pconst(d[1], d[0])) : pmul(a, patom(`1/{${ptext(b)}}`)); }
      case '^': { // only whole-number powers, as in Carnap's polynomial checker
        const e = pval(b);
        if (!e || e[1] !== 1n || e[0] < 0n || e[0] > 12n) return patom(`{${ptext(a)}}^{${ptext(b)}}`);
        let P = pconst(1);
        for (let i = 0n; i < e[0]; i++) P = pmul(P, a);
        return P;
      }
    }
    return patom(`${t.n}(${A.map(ptext).join(',')})`);
  }
  const polyEq = (a, b) => ptext(poly(a)) === ptext(poly(b));
  // Is l < r (strict) or l ≠ r true for all natural numbers? Gives {yes, real, at}: real says the claim is also
  // plainly true for every real number, and at is a counterexample {letter: number}. {} means it could not decide.
  function polyAlways(l, r, strict) {
    const D = padd(poly(r), poly(l), -1n), c = pval(D), good = x => (strict ? x > 0n : x !== 0n);
    if (c) return good(c[0]) ? { yes: true, real: true } : { at: {} };
    const ms = [...D.values()], vs = [...new Set(ms.flatMap(x => Object.keys(x.m).filter(k => x.m[k])))].sort();
    if (!vs.every(v => /^[a-z]\d*$/.test(v))) return { odd: true };
    const d = ms.reduce((q, x) => q * x.c[1] / gcd(q, x.c[1]), 1n), at = e => ms.reduce((s, { c: q, m }) => s + q[0] * d / q[1] * vs.reduce((p, v, i) => p * BigInt(e[i]) ** BigInt(m[v] || 0), 1n), 0n);
    const bad = e => ({ at: Object.fromEntries(vs.map((v, i) => [v, e[i]])) });
    if (vs.length === 1) { // past the bound the sign never changes again, so trying every number up to it is enough
      const co = []; ms.forEach(({ c: q, m }) => { co[m[vs[0]] || 0] = q[0] * d / q[1]; });
      const n = co.length - 1, abs = x => (x < 0n ? -x : x), top = abs(co[n]), k = i => co[i] || 0n;
      const real = n === 2 && k(1) * k(1) < 4n * k(2) * k(0) && (!strict || k(2) > 0n);
      if (real) return { yes: true, real };
      let B = 0n; for (let i = 0; i < n; i++) if (abs(k(i)) > B) B = abs(k(i));
      B = B / top + 2n;
      if (B > 20000n) return good(at([B])) ? {} : bad([B]);
      for (let x = 0; x <= Number(B); x++) if (!good(at([x]))) return bad([x]);
      return { yes: true };
    }
    if (vs.length < 5) for (let i = 0; i < 6 ** vs.length; i++) { const e = vs.map((_, j) => Math.floor(i / 6 ** j) % 6); if (!good(at(e))) return bad(e); }
    const one = s => ms.every(x => x.c[0] * s > 0n) && D.has(''); // a sum of plus terms and a positive number
    return one(1n) || (!strict && one(-1n)) ? { yes: true } : {};
  }
  const putIn = (f, at) => Object.keys(at).reduce((g, v) => ({ ...g, l: swapAll(g.l, v, at[v]), r: swapAll(g.r, v, at[v]) }), f);
  const swapAll = (t, v, n) => (t.t === 'fn' ? { ...t, args: t.args.map(a => swapAll(a, v, n)) } : t.t !== 'num' && t.n === v ? Num(n) : t);
  // The value when every letter stands for v; NaN when a function has no fixed meaning.
  function valT(t, v, env = {}) {
    if (t.t === 'num') return +t.n;
    if (t.t !== 'fn') return t.n in env ? env[t.n] : v;
    if (t.v) { let s = 0; for (let k = 0, hi = valT(t.args[0], v, env); k <= hi && k < 999; k++) s += valT(t.args[1], v, { ...env, [t.v]: k }); return s; }
    const [a, b] = t.args.map(x => valT(x, v, env));
    return { '+': a + b, '-': a - b, neg: -a, '*': a * b, '/': a / b, '^': Math.pow(a, b) }[t.n] ?? NaN;
  }

  /* ---------- propositional semantics ---------- */
  function atoms(...fs) {
    const s = new Set();
    const go = f => { if (f.t === 'atom') s.add(f.n); else if (f.a) { go(f.a); if (f.b) go(f.b); } };
    fs.forEach(go);
    return [...s].sort();
  }
  function ev(f, v) {
    switch (f.t) {
      case 'atom': return !!v[f.n];
      case 'bot': return false;
      case 'top': return true;
      case 'not': return !ev(f.a, v);
      case 'mem': case 'comp': return ev(f.a, v);
      case 'and': return ev(f.a, v) && ev(f.b, v);
      case 'or': return ev(f.a, v) || ev(f.b, v);
      case 'imp': return !ev(f.a, v) || ev(f.b, v);
      case 'iff': return ev(f.a, v) === ev(f.b, v);
      case 'diff': return ev(f.a, v) && !ev(f.b, v);
    }
    throw new Error('ev ' + f.t);
  }
  function rows(names) { // T first, last letter flips fastest
    const n = names.length, out = [];
    for (let i = 0; i < 1 << n; i++) {
      const v = {};
      names.forEach((a, j) => { v[a] = !((i >> (n - 1 - j)) & 1); });
      out.push(v);
    }
    return out;
  }
  const propOnly = f => f.t !== 'pred' && f.t !== 'eq' && f.t !== 'lt' && !isQ(f) && (!f.a || propOnly(f.a)) && (!f.b || propOnly(f.b));
  const rowStr = v => Object.keys(v).map(k => `${k}=${v[k] ? 'T' : 'F'}`).join(', ');

  /* ---------- finite models ---------- */
  function signature(fs) {
    const preds = {}, cs = new Set();
    const go = f => {
      if (f.t === 'atom') preds[f.n] = 0;
      if (f.t === 'pred') preds[f.n] = f.args.length;
      if (f.a) go(f.a);
      if (f.b) go(f.b);
    };
    fs.forEach(f => { go(f); consts(f).forEach(c => cs.add(c)); });
    return { preds, consts: [...cs].sort() };
  }
  // model: {dom:[0,1], preds:{P:Set("0","0,1")}, consts:{a:0}}; a 0-place predicate holds when its set has "".
  function sat(f, m, env = {}) {
    const val = t => {
      if (t.t === 'var') { if (!(t.n in env)) throw new SyntaxErr(`${t.n} is a free variable.`); return env[t.n]; }
      if (t.t === 'const') return m.consts[t.n];
      throw new SyntaxErr('Function symbols are not used in these models.');
    };
    switch (f.t) {
      case 'atom': return !!(m.preds[f.n] && m.preds[f.n].has(''));
      case 'pred': return !!(m.preds[f.n] && m.preds[f.n].has(f.args.map(val).join(',')));
      case 'eq': return val(f.l) === val(f.r);
      case 'bot': return false;
      case 'top': return true;
      case 'not': return !sat(f.a, m, env);
      case 'and': return sat(f.a, m, env) && sat(f.b, m, env);
      case 'or': return sat(f.a, m, env) || sat(f.b, m, env);
      case 'imp': return !sat(f.a, m, env) || sat(f.b, m, env);
      case 'iff': return sat(f.a, m, env) === sat(f.b, m, env);
      case 'all': return m.dom.every(d => sat(f.a, m, Object.assign({}, env, { [f.v]: d })));
      case 'ex': return m.dom.some(d => sat(f.a, m, Object.assign({}, env, { [f.v]: d })));
    }
    throw new Error('sat ' + f.t);
  }
  function tuples(dom, k) {
    let out = [''];
    for (let i = 0; i < k; i++) out = out.flatMap(p => dom.map(d => (p === '' && i === 0 ? '' + d : p + ',' + d)));
    return out;
  }
  // Look for a small model where want(m) holds. Exhaustive when the space is small, random otherwise.
  function findModel(fs, want, tries = 2500, maxDom = 4) {
    const sig = signature(fs), names = Object.keys(sig.preds);
    let seed = 12345;
    const rnd = () => { seed = (seed * 1103515245 + 12345) & 0x7fffffff; return seed / 0x7fffffff; };
    for (let n = 1; n <= maxDom; n++) {
      const dom = [...Array(n).keys()];
      const slots = names.flatMap(p => tuples(dom, sig.preds[p]).map(t => [p, t]));
      const cCombos = Math.pow(n, sig.consts.length);
      const build = (bit, cIdx) => {
        const m = { dom, preds: {}, consts: {} };
        names.forEach(p => { m.preds[p] = new Set(); });
        slots.forEach(([p, t], i) => { if (bit(i)) m.preds[p].add(t); });
        sig.consts.forEach((c, i) => { m.consts[c] = Math.floor(cIdx / Math.pow(n, i)) % n; });
        return m;
      };
      const total = Math.pow(2, slots.length) * cCombos;
      if (total <= 5000) {
        for (let c = 0; c < cCombos; c++) for (let b = 0; b < 1 << slots.length; b++) {
          const m = build(i => (b >> i) & 1, c);
          if (want(m)) return m;
        }
      } else {
        for (let k = 0; k < tries; k++) {
          const density = [0.5, 0.25, 0.75][k % 3];
          const m = build(() => rnd() < density, Math.floor(rnd() * cCombos));
          if (want(m)) return m;
        }
      }
    }
    return null;
  }
  // null when no difference was found; otherwise {text, row|model} showing one.
  function difference(f, g) {
    if (propOnly(f) && propOnly(g)) {
      for (const v of rows(atoms(f, g))) if (ev(f, v) !== ev(g, v)) return { row: v, text: rowStr(v), left: ev(f, v) };
      return null;
    }
    const names = [...new Set([...freeVars(f), ...freeVars(g)])];
    const close = h => names.reduce((a, v) => subst(a, v, { t: 'const', n: '°' + v }), h);
    const F = close(f), G = close(g);
    const m = findModel([F, G], m => sat(F, m) !== sat(G, m));
    return m ? { model: m, text: modelStr(m), left: sat(F, m) } : null;
  }
  function modelStr(m) {
    const parts = [`domain {${m.dom.join(', ')}}`];
    for (const p in m.preds) {
      const s = m.preds[p];
      if (s.has('') || (s.size === 0 && !Object.keys(m.preds).length)) parts.push(`${p} true`);
      else parts.push(`${p.replace('∈', '')} = {${[...s].map(t => (t.includes(',') ? `(${t})` : t)).join(', ')}}`);
    }
    for (const c in m.consts) parts.push(`${c.replace('°', '')} = ${m.consts[c]}`);
    return parts.join('; ');
  }
  // Is prem ⊢ goal refuted by some row / small model?
  function counter(prem, goal) {
    if ([...prem, goal].every(propOnly)) {
      for (const v of rows(atoms(...prem, goal))) if (prem.every(p => ev(p, v)) && !ev(goal, v)) return { row: v, text: rowStr(v) };
      return null;
    }
    const m = findModel([...prem, goal], m => prem.every(p => sat(p, m)) && !sat(goal, m));
    return m ? { model: m, text: modelStr(m) } : null;
  }

  /* ---------- equational laws, named as on the MFCS Equational Logic Reference Sheet ---------- */
  const S = s => parse(s, 'prop');
  const P2 = list => list.map(([a, b]) => [S(a), S(b)]);
  const m_ = (n, no) => ({ t: 'atom', n, no });
  const X = '§x', Y = '§y';
  const phi = m_('A'), psi = m_('C'), out = m_('B', [X]);
  const shift = (q, o, flip, q2) => [Q(q, X, flip ? Bin(o, out, phi) : Bin(o, phi, out)), flip ? Bin(o, out, Q(q2 || q, X, phi)) : Bin(o, Q(q2 || q, X, phi), out)];
  const A_ = Atom('A'), B_ = Atom('B'), mA = Mem(A_), mB = Mem(B_), And = (a, b) => Bin('and', a, b);
  const both = 'prop fol set sb', pf = 'prop fol sb';
  // extra: not on the slides or the sheets, so off unless switched on. note: what the slides say about the name.
  // lv: the law only makes sense between sets, or only between statements.
  const LAWS = [
    { id: 'DN', name: 'Double Negation', modes: both, alias: ['DOUBLENEG', 'DNE', 'DNI', 'INV', 'DC'], pairs: P2([['~~A', 'A']]), form: ['¬¬P ≡ P'], sform: ['(A∁)∁ = A'] },
    { id: 'Cond', name: 'Material Conditional', modes: pf, lv: 'form', alias: ['CONDITIONAL', 'IMP', 'IMPL', 'MI'], pairs: P2([['A -> B', '~A \\/ B']]), form: ['P → Q ≡ ¬P ∨ Q'] },
    { id: 'Bicond', name: 'Biconditional Exchange', modes: pf, lv: 'form', alias: ['BICONDITIONAL', 'BIC', 'IFF', 'EQUIV'], pairs: P2([['A <-> B', '(A -> B) /\\ (B -> A)']]), form: ['P ↔ Q ≡ (P → Q) ∧ (Q → P)'] },
    { id: 'DeM', name: 'DeMorgan’s Laws', modes: both, alias: ['DM', 'DEMORGAN'], pairs: P2([['~(A /\\ B)', '~A \\/ ~B'], ['~(A \\/ B)', '~A /\\ ~B']]), form: ['¬(P ∧ Q) ≡ ¬P ∨ ¬Q', '¬(P ∨ Q) ≡ ¬P ∧ ¬Q'], sform: ['(A ∩ B)∁ = A∁ ∪ B∁', '(A ∪ B)∁ = A∁ ∩ B∁'] },
    { id: 'Comm', name: 'Commutativity', modes: both, alias: ['COMMUTATIVITY', 'COM'], pairs: P2([['A /\\ B', 'B /\\ A'], ['A \\/ B', 'B \\/ A'], ['A <-> B', 'B <-> A']]), form: ['P ∧ Q ≡ Q ∧ P', 'P ∨ Q ≡ Q ∨ P', 'P ↔ Q ≡ Q ↔ P'], sform: ['A ∩ B = B ∩ A', 'A ∪ B = B ∪ A'] },
    { id: 'Assoc', name: 'Associativity', modes: both, alias: ['ASSOCIATIVITY', 'ASS'], pairs: P2([['A /\\ (B /\\ C)', '(A /\\ B) /\\ C'], ['A \\/ (B \\/ C)', '(A \\/ B) \\/ C']]), form: ['P ∧ (Q ∧ R) ≡ (P ∧ Q) ∧ R', 'P ∨ (Q ∨ R) ≡ (P ∨ Q) ∨ R'], sform: ['A ∩ (B ∩ C) = (A ∩ B) ∩ C', 'A ∪ (B ∪ C) = (A ∪ B) ∪ C'] },
    { id: 'Dist', name: 'Distributivity', modes: both, alias: ['DISTRIBUTIVITY', 'DISTR'], pairs: P2([['A /\\ (B \\/ C)', '(A /\\ B) \\/ (A /\\ C)'], ['(B \\/ C) /\\ A', '(B /\\ A) \\/ (C /\\ A)'], ['A \\/ (B /\\ C)', '(A \\/ B) /\\ (A \\/ C)'], ['(B /\\ C) \\/ A', '(B \\/ A) /\\ (C \\/ A)']]), form: ['P ∧ (Q ∨ R) ≡ (P ∧ Q) ∨ (P ∧ R)', 'P ∨ (Q ∧ R) ≡ (P ∨ Q) ∧ (P ∨ R)'], sform: ['A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)', 'A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)'] },
    { id: 'LC', name: 'Law of Contradiction', modes: both, alias: ['CONTRADICTION', 'CONTR', 'NC'], pairs: P2([['A /\\ ~A', '!?'], ['~A /\\ A', '!?']]), form: ['P ∧ ¬P ≡ ⊥'], sform: ['A ∩ A∁ = ∅'] },
    { id: 'LT', name: 'Law of Tautology', modes: both, alias: ['LEM', 'EM', 'EXCLUDEDMIDDLE', 'TAUTOLOGY', 'TND'], pairs: P2([['A \\/ ~A', '_T_'], ['~A \\/ A', '_T_']]), form: ['P ∨ ¬P ≡ ⊤'], sform: ['A ∪ A∁ = 𝕌'] },
    { id: 'Unit', name: 'Unit Laws', modes: both, alias: ['IDENTITY', 'IDENT', 'UNITS'], pairs: P2([['A /\\ _T_', 'A'], ['_T_ /\\ A', 'A'], ['A \\/ !?', 'A'], ['!? \\/ A', 'A']]), form: ['P ∧ ⊤ ≡ P', 'P ∨ ⊥ ≡ P'], sform: ['A ∩ 𝕌 = A', 'A ∪ ∅ = A'] },
    { id: 'Zero', name: 'Zero Laws', modes: both, alias: ['ANN', 'ANNIHILATION', 'DOM', 'DOMINATION', 'NULL'], pairs: P2([['A /\\ !?', '!?'], ['!? /\\ A', '!?'], ['A \\/ _T_', '_T_'], ['_T_ \\/ A', '_T_']]), form: ['P ∧ ⊥ ≡ ⊥', 'P ∨ ⊤ ≡ ⊤'], sform: ['A ∩ ∅ = ∅', 'A ∪ 𝕌 = 𝕌'] },
    { id: 'Id', name: 'Idempotence', modes: both, alias: ['IDEM', 'IDEMPOTENCE', 'IDEMP', 'IDEMPOTENT'], pairs: P2([['A /\\ A', 'A'], ['A \\/ A', 'A']]), form: ['P ∧ P ≡ P', 'P ∨ P ≡ P'], sform: ['A ∩ A = A', 'A ∪ A = A'] },
    { id: 'Neg', name: 'Negated Constants', modes: both, alias: ['NEGATION', 'NT', 'NB'], pairs: P2([['~_T_', '!?'], ['~!?', '_T_']]), form: ['¬⊤ ≡ ⊥', '¬⊥ ≡ ⊤'], sform: ['𝕌∁ = ∅', '∅∁ = 𝕌'] },
    { id: 'Diff', name: 'Set difference', modes: 'set', lv: 'set', note: 'Your slides and reference sheets don’t name this law, so Diff is this app’s own name.', alias: ['DIFFERENCE', 'MINUS'], pairs: [[Bin('diff', A_, B_), And(A_, Not(B_))]], sform: ['A \\ B = A ∩ B∁'] },
    { id: '∩-def', name: 'Definition of ∩', modes: 'sb', alias: [], sform: ['A ∩ B = {x | x ∈ A ∧ x ∈ B}', 'x ∈ A ∩ B ≡ x ∈ A ∧ x ∈ B'], pairs2: [[And(A_, B_), Comp(And(mA, mB)), 'set'], [Mem(And(A_, B_)), And(mA, mB), 'form']] },
    { id: '∪-def', name: 'Definition of ∪', modes: 'sb', alias: [], sform: ['A ∪ B = {x | x ∈ A ∨ x ∈ B}', 'x ∈ A ∪ B ≡ x ∈ A ∨ x ∈ B'], pairs2: [[Bin('or', A_, B_), Comp(Bin('or', mA, mB)), 'set'], [Mem(Bin('or', A_, B_)), Bin('or', mA, mB), 'form']] },
    { id: '\\-def', name: 'Definition of \\', modes: 'sb', alias: [], sform: ['A \\ B = {x | x ∈ A ∧ ¬(x ∈ B)}', 'x ∈ A \\ B ≡ x ∈ A ∧ ¬(x ∈ B)'], pairs2: [[Bin('diff', A_, B_), Comp(And(mA, Not(mB))), 'set'], [Mem(Bin('diff', A_, B_)), And(mA, Not(mB)), 'form']] },
    { id: '∁-def', name: 'Definition of ∁', modes: 'sb', alias: [], sform: ['A∁ = {x | ¬(x ∈ A)}', 'x ∈ A∁ ≡ ¬(x ∈ A)', 'A∁ = 𝕌 \\ A'], pairs2: [[Not(A_), Comp(Not(mA)), 'set'], [Not(A_), Comp(And(Mem(TOP), Not(mA))), 'set'], [Not(A_), Bin('diff', TOP, A_), 'set'], [Mem(Not(A_)), Not(mA), 'form']] },
    { id: '𝕌-def', name: 'Definition of 𝕌', modes: 'sb', alias: [], sform: ['x ∈ 𝕌 ≡ ⊤', '𝕌 = {x | ⊤}'], pairs2: [[Mem(TOP), TOP, 'form'], [TOP, Comp(TOP), 'set']] },
    { id: '∅-def', name: 'Definition of ∅', modes: 'sb', alias: [], sform: ['x ∈ ∅ ≡ ⊥', '∅ = {x | ⊥}'], pairs2: [[Mem(BOT), BOT, 'form'], [BOT, Comp(BOT), 'set']] },
    { id: '∈-def', name: 'Set-builder', modes: 'sb', note: 'The slide leaves the reason blank for this step, and so can you.', alias: [], sform: ['{x | x ∈ A} = A'], pairs2: [[Comp(mA), A_, 'set']] },
    { id: 'QN', name: 'Quantifier Negation', modes: 'fol', alias: ['CQ', 'QDEM'], pairs: [[Not(Q('all', X, phi)), Q('ex', X, Not(phi))], [Not(Q('ex', X, phi)), Q('all', X, Not(phi))]], form: ['¬∃x P(x) ≡ ∀x ¬P(x)', '¬∀x P(x) ≡ ∃x ¬P(x)'] },
    { id: 'QD', name: 'Quantifier Distribution', modes: 'fol', alias: ['QDIST'], pairs: [[Q('all', X, Bin('and', phi, psi)), Bin('and', Q('all', X, phi), Q('all', X, psi))], [Q('ex', X, Bin('or', phi, psi)), Bin('or', Q('ex', X, phi), Q('ex', X, psi))]], form: ['∀x(P(x) ∧ Q(x)) ≡ ∀x P(x) ∧ ∀x Q(x)', '∃x(P(x) ∨ Q(x)) ≡ ∃x P(x) ∨ ∃x Q(x)'] },
    { id: 'QX', name: 'Quantifier Exchange', modes: 'fol', alias: ['QE'], pairs: ['all', 'ex'].map(q => [Q(q, X, Q(q, Y, phi)), Q(q, Y, Q(q, X, phi))]), form: ['∀x∀y P(x,y) ≡ ∀y∀x P(x,y)', '∃x∃y P(x,y) ≡ ∃y∃x P(x,y)'] },
    { id: 'Abs', name: 'Absorption', modes: both, extra: true, alias: ['ABSORPTION', 'ABSORB'], pairs: P2([['A /\\ (A \\/ B)', 'A'], ['A /\\ (B \\/ A)', 'A'], ['(A \\/ B) /\\ A', 'A'], ['(B \\/ A) /\\ A', 'A'], ['A \\/ (A /\\ B)', 'A'], ['A \\/ (B /\\ A)', 'A'], ['(A /\\ B) \\/ A', 'A'], ['(B /\\ A) \\/ A', 'A']]), form: ['P ∧ (P ∨ Q) ≡ P', 'P ∨ (P ∧ Q) ≡ P'], sform: ['A ∩ (A ∪ B) = A', 'A ∪ (A ∩ B) = A'] },
    { id: 'QSA', name: 'Quantifier Rules of Passage (And/Or)', modes: 'fol', alias: [], pairs: [shift('all', 'or'), shift('ex', 'and'), shift('all', 'or', 1), shift('ex', 'and', 1)], form: ['∀x(P(x) ∨ Q) ≡ ∀x P(x) ∨ Q', '∃x(P(x) ∧ Q) ≡ ∃x P(x) ∧ Q', '∀x(Q ∨ P(x)) ≡ Q ∨ ∀x P(x)', '∃x(Q ∧ P(x)) ≡ Q ∧ ∃x P(x)'] },
    { id: 'QSE', name: 'Quantifier Rules of Passage (Conditional)', modes: 'fol', alias: [], pairs: [shift('all', 'imp', 0, 'ex'), shift('ex', 'imp', 0, 'all'), shift('all', 'imp', 1), shift('ex', 'imp', 1)], form: ['∀x(P(x) → Q) ≡ ∃x P(x) → Q', '∃x(P(x) → Q) ≡ ∀x P(x) → Q', '∀x(Q → P(x)) ≡ Q → ∀x P(x)', '∃x(Q → P(x)) ≡ Q → ∃x P(x)'] },
    { id: 'VR', name: 'Variable Renaming', modes: 'fol', alias: ['ALPHA'], pairs: [], form: ['∀x P(x) ≡ ∀y P(y)', '∃x P(x) ≡ ∃y P(y)'] },
  ];
  LAWS.forEach(l => { l.pairs = l.pairs2 || l.pairs; delete l.pairs2; });
  // In a set-builder proof the laws of logic only work inside { x | … }; sets change by their definitions.
  const SB = LAWS.map(l => (/-def$/.test(l.id) ? l : { ...l, lv: 'form' }));
  const lawsFor = (mode, extra = true) => (mode === 'sb' ? SB : LAWS).filter(l => l.modes.split(' ').includes(mode) && (extra || !l.extra));
  const DEFS = { '∩': '∩&/\\', '∪': '∪|\\/', '\\': '\\∖-', '∁': "∁ᶜ'’~", '𝕌': '𝕌U', '∅': '∅{}', '∈': '∈{x|xin' };
  function findLaw(name, mode) {
    const d = /^(.+?)[\s-]*def\.?$/i.exec(name.trim());
    if (d && mode === 'sb') { const k = d[1].replace(/\s/g, ''), hit = Object.keys(DEFS).find(s => s === k) || Object.keys(DEFS).find(s => DEFS[s].includes(k)); return hit ? LAWS.find(l => l.id === hit + '-def') : null; }
    const n = name.replace(/\(.*?\)|backwards?|reversed?|[\s.\d’']/gi, '').toUpperCase();
    if (mode === 'set' && /^COMP(LEMENT)?$/.test(n)) return { ...LAWS.find(l => l.id === 'LC'), oldComp: true };
    const all = lawsFor(mode), full = all.filter(l => l.name.replace(/\(.*?\)|[\s’]/g, '').toUpperCase() === n);
    return all.find(l => l.id.toUpperCase() === n) || all.find(l => l.alias.includes(n)) || (full.length === 1 ? full[0] : null);
  }

  const startLv = mode => (mode === 'set' || mode === 'sb' ? 'set' : 'form');
  const into = (f, lv) => (f.t === 'mem' ? 'set' : f.t === 'comp' ? 'form' : lv);
  const kind = f => (f.t === 'atom' || f.t === 'comp' || f.t === 'diff' ? 'set' : f.t === 'mem' || f.t === 'imp' || f.t === 'iff' ? 'form' : isBin(f) ? kind(f.a) || kind(f.b) : f.t === 'not' ? kind(f.a) : null);
  const fits = (law, pair, lv) => (!law.lv || law.lv === lv) && (!pair[2] || pair[2] === lv);
  function match(p, f, s) {
    if (p.t === 'atom') {
      if (s[p.n]) return same(s[p.n], f);
      if (p.no) { const fv = freeVars(f); if (p.no.some(v => fv.has(v))) return false; }
      s[p.n] = f;
      return true;
    }
    if (p.t !== f.t) return false;
    if (p.t === 'bot' || p.t === 'top') return true;
    if (isUn(p)) return match(p.a, f.a, s);
    if (isQ(p)) return match(p.a, subst(f.a, f.v, Var(p.v)), s);
    return match(p.a, f.a, s) && match(p.b, f.b, s);
  }
  // One use of a law, anywhere inside the formula, in either direction.
  function step(f, g, law, lv = 'form') {
    for (const pair of law.pairs) {
      if (!fits(law, pair, lv)) continue;
      const [l, r] = pair;
      let s = {};
      if (match(l, f, s) && match(r, g, s)) return 'fwd';
      s = {};
      if (match(r, f, s) && match(l, g, s)) return 'bwd';
    }
    if (f.t !== g.t) return null;
    if (isUn(f)) return step(f.a, g.a, law, into(f, lv));
    if (isQ(f)) { const z = newVar(); return step(subst(f.a, f.v, z), subst(g.a, g.v, z), law, lv); }
    if (isBin(f)) {
      if (same(f.a, g.a)) return step(f.b, g.b, law, lv);
      if (same(f.b, g.b)) return step(f.a, g.a, law, lv);
    }
    return null;
  }
  // The same law used in several separate places at once.
  function multi(f, g, law, lv = 'form') {
    if (same(f, g)) return true;
    if (step(f, g, law, lv)) return true;
    if (f.t !== g.t) return false;
    if (isUn(f)) return multi(f.a, g.a, law, into(f, lv));
    if (isQ(f)) { const z = newVar(); return multi(subst(f.a, f.v, z), subst(g.a, g.v, z), law, lv); }
    return isBin(f) && multi(f.a, g.a, law, lv) && multi(f.b, g.b, law, lv);
  }

  function build(p, s) {
    if (p.t === 'atom') return s[p.n] || null;
    if (p.t === 'bot' || p.t === 'top') return p;
    if (isUn(p)) { const a = build(p.a, s); return a && { t: p.t, a }; }
    if (isQ(p)) {
      const a = build(p.a, s);
      if (!a) return null;
      const used = freeVars(a);
      const v = [p.v === Y ? s['§ny'] : s['§nx'], 'x', 'y', 'z', 'w', 'u'].find(n => n && !used.has(n) && !capture(a, p.v, n)) || 't';
      return Q(p.t, v, subst(a, p.v, Var(v)));
    }
    const a = build(p.a, s), b = build(p.b, s);
    return a && b && Bin(p.t, a, b);
  }
  // Would renaming v to n inside f be captured by an inner quantifier?
  function capture(f, v, n) {
    if (isQ(f)) return (f.v === n && freeVars(f).has(v)) || capture(f.a, v, n);
    if (isUn(f)) return capture(f.a, v, n);
    return isBin(f) && (capture(f.a, v, n) || capture(f.b, v, n));
  }
  function qnames(p, f, s) { // remember the reader's own variable names
    if (isQ(p) && isQ(f)) { s[p.v === X ? '§nx' : '§ny'] = f.v; qnames(p.a, f.a, s); }
    else if (isUn(p) && p.t === f.t) qnames(p.a, f.a, s);
    else if (isBin(p) && p.t === f.t) { qnames(p.a, f.a, s); qnames(p.b, f.b, s); }
  }
  // Every formula one law-step away.
  function neighbours(f, laws, cap, dn = true, lv0 = 'form') {
    const res = [];
    const here = (f, lv) => {
      const o = [];
      for (const law of laws) for (const pair of law.pairs) {
        if (!fits(law, pair, lv)) continue;
        const [l, r] = pair;
        for (const [a, b] of [[l, r], [r, l]]) {
          if (b === l && r.t === 'atom' && law.id !== '∈-def' && !(dn && law.id === 'DN')) continue; // Unit, Id, Abs backwards invent parts
          const s = {};
          if (!match(a, f, s)) continue;
          // ∩ and ∧ share a node type, so check that a set law was matched with sets.
          if (pair[2] && Object.keys(s).some(k => kind(s[k]) === 'form')) continue;
          qnames(a, f, s);
          const g = build(b, s);
          if (g) o.push([law, g]);
        }
      }
      return o;
    };
    const go = (f, wrap, lv) => {
      for (const [law, g] of here(f, lv)) { const w = wrap(g); if (size(w) <= cap) res.push([law, w]); }
      if (isUn(f)) go(f.a, g => wrap({ t: f.t, a: g }), into(f, lv));
      else if (isQ(f)) go(f.a, g => wrap(Q(f.t, f.v, g)), lv);
      else if (isBin(f)) { go(f.a, g => wrap(Bin(f.t, g, f.b)), lv); go(f.b, g => wrap(Bin(f.t, f.a, g)), lv); }
    };
    go(f, g => g, lv0);
    return res;
  }
  // Two-sided search for a chain of laws from f to g: [{law, f}, …] or null. Only uses laws from the lectures.
  function solveEq(f, g, mode = 'prop', ms = 900) {
    if (same(f, g)) return [];
    // Adding ¬¬ everywhere makes the search explode, so try without it first.
    return search(f, g, mode, ms, false) || search(f, g, mode, ms, true);
  }
  function search(f, g, mode, ms, dn) {
    const laws = lawsFor(mode, false).filter(l => l.pairs.length), cap = Math.max(size(f), size(g)) + 5;
    const key = h => show(h, mode), t0 = Date.now();
    const side = [new Map([[key(f), { f }]]), new Map([[key(g), { f: g }]])];
    let fr = [[side[0].get(key(f))], [side[1].get(key(g))]];
    const path = n => { const o = []; for (; n.from; n = n.from) o.unshift(n); return o; };
    while ((fr[0].length || fr[1].length) && Date.now() - t0 < ms) {
      const w = !fr[1].length || (fr[0].length && fr[0].length <= fr[1].length) ? 0 : 1, next = [];
      for (const n of fr[w]) {
        if (Date.now() - t0 > ms) return null;
        for (const [law, h] of neighbours(n.f, laws, cap, dn, startLv(mode))) {
          const k = key(h);
          if (side[w].has(k)) continue;
          const node = { f: h, from: n, law };
          side[w].set(k, node);
          const o = side[1 - w].get(k);
          if (o) {
            const L = w === 0 ? node : o, R = w === 0 ? o : node;
            const res = path(L).map(x => ({ law: x.law.id, f: x.f }));
            for (let r = R; r.from; r = r.from) res.push({ law: r.law.id, f: r.from.f });
            return res;
          }
          next.push(node);
        }
      }
      fr[w] = next;
    }
    return null;
  }

  const splitJust = line => { const i = line.lastIndexOf(':'); return i < 0 ? [line, null] : [line.slice(0, i), line.slice(i + 1).trim()]; };
  const errMsg = e => { if (e instanceof SyntaxErr) return e.message; throw e; };
  const NOTLEC = (id, what) => `${id} isn't one of the ${what} on your slides or reference sheets. To allow it, tick “Allow extra ${what}” in the panel.`;

  function checkEq(text, { start = null, goal = null, mode = 'prop', extra = false } = {}) {
    const res = [], sets = mode === 'set' || mode === 'sb', lv = startLv(mode);
    let prev = null, first = null;
    text.split('\n').forEach((raw, i) => {
      const r = { n: i + 1, blank: !raw.trim() };
      res.push(r);
      if (r.blank) return;
      const [ftxt, just] = splitJust(raw);
      try { r.f = parse(ftxt.replace(/^\s*(≡|=(?!>))\s*/, ''), mode); } catch (e) { r.err = errMsg(e); return; }
      r.rule = just;
      if (!first) {
        first = r;
        r.kind = 'start';
        if (just === null || !just) r.err = 'End the first line with :LHS, as on the slides.';
        else if (!/^(PR|LHS|RHS|PREMISE|START)$/i.test(just)) r.err = 'The first line is where you start from, so its reason is :LHS.';
        else if (start && !same(r.f, start) && !(goal && same(r.f, goal))) r.err = `Start from ${show(start, mode)}.`;
        prev = r;
        return;
      }
      const from = prev;
      prev = r;
      const setb = LAWS.find(l => l.id === '∈-def');
      if (!just) { if (mode === 'sb' && from.f && step(from.f, r.f, setb, lv)) { r.law = ''; return; } r.err = 'Add a colon and the law you used, for example :DeM.'; return; }
      const name = just.replace(/\s+/g, '').toUpperCase();
      if (/^SIMP/.test(name)) { r.err = 'Do this in two lines: LC or LT first, then Unit or Zero.'; return; }
      let law = findLaw(just, mode);
      if (!law) { r.err = `“${just}” isn't one of the laws. Try ${lawsFor(mode, extra).map(l => l.id).join(', ')}.`; return; }
      if (law.oldComp && from.f) { law = ['LC', 'LT'].map(id => LAWS.find(l => l.id === id)).find(l => step(from.f, r.f, l, lv)) || law; r.note = `Accepted. Your course calls this ${law.id}.`; }
      else if (/^(LEM|EM|ANN|ANNIHILATION|TND)$/.test(name)) r.note = `Accepted. Your course calls this ${law.id}.`;
      r.law = law.id;
      if (law.extra && !extra) { r.err = NOTLEC(law.id, 'laws'); return; }
      if (!from.f) { r.err = 'The line above has a mistake, so this one can’t be checked yet.'; return; }
      if (same(from.f, r.f)) {
        if (law.id === 'VR' && show(from.f) !== show(r.f)) return;
        if (step(from.f, r.f, law, lv)) return;
        r.err = 'Nothing has changed from the line above.';
        return;
      }
      const d = step(from.f, r.f, law, lv);
      if (d) { r.dir = d; return; }
      if (mode === 'sb' && !/-def$/.test(law.id) && step(from.f, r.f, LAWS.find(l => l.id === law.id), lv)) { r.err = `Here ${law.id} only works inside { x | … }. Turn the sets into set-builder form with the -def laws first.`; return; }
      const diff = difference(from.f, r.f);
      if (diff) {
        r.err = sets
          ? `Not equal to the line above: an element with ${diff.text.replace(/=T/g, ' yes').replace(/=F/g, ' no')} is in one but not the other.`
          : `Not equivalent to the line above. Test ${diff.text}: the line above is ${diff.left ? 'true' : 'false'}, this one is ${diff.left ? 'false' : 'true'}.`;
        return;
      }
      const other = lawsFor(mode, false).find(l => step(from.f, r.f, l, lv));
      if (other) { r.err = `Right move, wrong name: this step is ${other.id}${/def$/.test(other.id) ? '' : ` (${other.name})`}.`; return; }
      if (law.id === 'Cond') {
        const loose = { pairs: P2([['~A -> B', 'A \\/ B']]) };
        if (step(from.f, r.f, loose, lv)) { r.err = 'Cond needs the exact shape ¬P ∨ Q. Put in a double negation with DN first.'; return; }
      }
      r.err = multi(from.f, r.f, law, lv)
        ? `That is ${law.id} used more than once. Use one line for each.`
        : `Still equivalent, but not one use of ${law.id}. Split it into smaller steps${law.id === 'Dist' || law.id === 'Abs' ? ', or use Comm first' : ''}.`;
    });
    res.forEach(r => { if (r.err) delete r.note; });
    const used = res.filter(r => !r.blank), last = used[used.length - 1];
    const bad = used.some(r => r.err);
    let done = false, msg = '';
    if (!used.length) msg = 'Write the first line, ending in :LHS.';
    else if (bad) msg = 'Some lines still have mistakes.';
    else if (goal && start) {
      const target = same(first.f, start) ? goal : start;
      done = used.length > 1 && same(last.f, target);
      msg = done ? 'Proof complete.' : `Every line is right so far. Keep going until you reach ${show(target, mode)}.`;
    } else msg = 'Every line is right so far.';
    return { lines: res, done, msg, last: last && last.f && !last.err ? last.f : null, first: first && first.f };
  }

  /* ---------- natural deduction, named as on the MFCS Natural Deduction Reference sheet ---------- */
  // Every accepted spelling of a rule. Old names from other courses still work and get a note.
  const RALIAS = { MP: '→E', EFQ: '⊥E', EXPLOSION: '⊥E', IP: 'PBC', RAA: 'PBC', PC: 'PBC', DNE: '¬¬E', DN: '¬¬E', DNI: '¬¬I', REIT: 'R', TND: 'LEM', EM: 'LEM', QN: 'CQ', '⊥I': '¬E', DM: 'DeM', '↔MT': 'BMT', ARITH: 'PolyEq', UNFOLD: 'EQR', INDUCTION: 'Ind' };
  // X, TI and arithmetic are the course's own second names, so they get no note.
  const PLAIN = { X: '⊥E', TI: '⊤I', ARITHMETIC: 'PolyEq', PREMISE: 'PR', PREM: 'PR', P: 'PR', PR: 'PR', ASS: 'AS', ASSUMPTION: 'AS', ASSUME: 'AS', A: 'AS', HYP: 'AS', AS: 'AS' };
  function normRule(r) {
    if (/^A\//.test(r)) return { rule: 'AS' };
    let s = r.replace(/\s+/g, '').replace(/_\|_|!\?/g, '⊥').replace(/_T_|\?!/g, '⊤').replace(/<->|<=>|<>/g, '↔').replace(/->|=>|⊃/g, '→').replace(/\/\\|&/g, '∧').replace(/\\\/|\|/g, '∨');
    s = s.replace(/^[v](?=[IE]$)/, '∨').replace(/^>(?=[IEie]$)/, '→').replace(/^[~\-!]+/, x => '¬'.repeat(x.length)).replace(/^[A@](?=[IE]$)/, '∀').replace(/^[E3](?=[IE]$)/, '∃');
    if (/^[∧∨→↔¬∀∃=⊥⊤]+[ie]$/.test(s)) s = s.slice(0, -1) + s.slice(-1).toUpperCase();
    const U = s.toUpperCase(), known = Object.keys(RULES).find(k => k === s || k.toUpperCase() === U);
    if (known) return { rule: known };
    if (PLAIN[U]) return { rule: PLAIN[U] };
    if (RALIAS[U]) return { rule: RALIAS[U], alias: r };
    return { rule: null };
  }
  const neg = (a, b) => (a.t === 'not' && same(a.a, b)) || (b.t === 'not' && same(b.a, a));
  // Term t with body[v:=t] equal to g, {t:null} when v does not occur, or null.
  function instance(body, v, g) {
    let t = null, ok = true;
    const T = (a, b) => {
      if (a.t === 'var' && a.n === v) { if (t) ok = ok && termEq(t, b); else t = b; return; }
      if (a.t !== b.t || a.n !== b.n || (a.args && a.args.length !== b.args.length)) { ok = false; return; }
      if (a.args) { const [x, y] = a.v ? level(a, b) : [a.args, b.args]; x.forEach((u, i) => T(u, y[i])); }
    };
    const go = (f, g) => {
      if (!ok) return;
      if (f.t !== g.t) { ok = false; return; }
      if (f.t === 'pred') { if (f.n !== g.n || f.args.length !== g.args.length) ok = false; else f.args.forEach((a, i) => T(a, g.args[i])); }
      else if (f.t === 'atom') ok = f.n === g.n;
      else if (f.t === 'eq' || f.t === 'lt') { T(f.l, g.l); T(f.r, g.r); }
      else if (f.t === 'not') go(f.a, g.a);
      else if (isQ(f)) { if (f.v === v) ok = same(f, g); else { const z = newVar(); go(subst(f.a, f.v, z), subst(g.a, g.v, z)); } }
      else if (isBin(f)) { go(f.a, g.a); go(f.b, g.b); }
    };
    go(body, g);
    if (!ok || (t && JSON.stringify(t).includes('§'))) return null;
    return { t };
  }
  // y is x with some copies of a swapped for b
  function swapT(x, y, a, b) {
    if (termEq(x, y) || (termEq(x, a) && termEq(y, b))) return true;
    if (x.t !== 'fn' || y.t !== 'fn' || x.n !== y.n || x.args.length !== y.args.length) return false;
    const [u, w] = x.v ? level(x, y) : [x.args, y.args];
    return u.every((k, i) => swapT(k, w[i], a, b));
  }
  function eqReplace(f, g, a, b) { // g is f with some a's swapped for b's
    if (f.t !== g.t) return false;
    if (f.t === 'pred') return f.n === g.n && f.args.length === g.args.length && f.args.every((x, i) => swapT(x, g.args[i], a, b));
    if (f.t === 'eq' || f.t === 'lt') return swapT(f.l, g.l, a, b) && swapT(f.r, g.r, a, b);
    if (f.t === 'not') return eqReplace(f.a, g.a, a, b);
    if (isQ(f)) { const z = newVar(); return eqReplace(subst(f.a, f.v, z), subst(g.a, g.v, z), a, b); }
    if (isBin(f)) return eqReplace(f.a, g.a, a, b) && eqReplace(f.b, g.b, a, b);
    return same(f, g);
  }
  const swap = (ls, t) => t(ls[0], ls[1]) === true || t(ls[1], ls[0]) === true;
  const sh = f => show(f), tm = t => termStr(t);
  const byLaw = (id, F, a) => LAWS.find(l => l.id === id).pairs.some(([l, r]) => [[l, r], [r, l]].some(([p, q]) => { const s = {}; return match(p, a, s) && match(q, F, s); }));
  const NAME = 'Use a name for it, like a, m or x0.';
  // Is c new? Not in the result, and not in any premise or open assumption.
  const usedIn = (c, ctx) => ctx.open.some(h => consts(h).has(c));
  // The sum side of a defining equation, with the other side.
  const sumSide = F => (F.t !== 'eq' ? null : F.l.v ? [F.l, F.r] : F.r.v ? [F.r, F.l] : null);
  const plus1 = t => Fn('+', t, Num(1));
  const NBD = [['~(A <-> B)', '~A <-> B'], ['~(A <-> B)', 'A <-> ~B']].map(p => p.map(S));
  // PolyNeq and PolyLt: true, a reason why not, or a note when the claim leans on more than the sheet shows.
  function claim(rule, f, say) {
    const a = polyAlways(f.l, f.r, f.t === 'lt');
    if (a.yes) return a.real || { note: `Accepted, because letters stand for 0, 1, 2, … here. The sheet doesn’t say that for ${rule}, so your real Carnap may refuse this line.` };
    if (a.odd) return `${rule} only works on numbers and letters joined by +, −, * and whole-number powers.`;
    if (!a.at) return `This app can’t decide that one. Try ${rule} with one letter and smaller numbers.`;
    const ks = Object.keys(a.at);
    return ks.length ? `Not always true: with ${ks.map(k => `${k} = ${a.at[k]}`).join(' and ')} it says ${sh(say(putIn(f, a.at)))}.` : `${sh(say(f))} is ${consts(f).size ? 'never true' : 'false'}.`;
  }
  // l: cited lines, s: cited subproofs, x: not on the slides or the sheets, q: needs predicates, n: needs arithmetic
  const RULES = {
    '∧I': { l: 2, s: 0, f: (F, ls) => F.t !== 'and' ? '∧I makes a formula ϕ ∧ ψ.' : swap(ls, (a, b) => same(F.a, a) && same(F.b, b)) || `Cite one line with ${sh(F.a)} and one with ${sh(F.b)}.` },
    '∧E': { l: 1, s: 0, f: (F, [a]) => a.t !== 'and' ? `∧E needs a line of the form ϕ ∧ ψ, but that line is ${sh(a)}.` : same(F, a.a) || same(F, a.b) || `From ${sh(a)} you can only take ${sh(a.a)} or ${sh(a.b)}.` },
    '∨I': { l: 1, s: 0, f: (F, [a]) => F.t !== 'or' ? '∨I makes a formula ϕ ∨ ψ.' : same(F.a, a) || same(F.b, a) || `One side of the ∨ has to be ${sh(a)}.` },
    '∨E': { l: 1, s: 2, f: (F, [a], ss) => a.t !== 'or' ? `∨E needs a line ϕ ∨ ψ first, but that line is ${sh(a)}.` : !swap(ss, (x, y) => same(x.as, a.a) && same(y.as, a.b)) ? `The two subproofs must assume ${sh(a.a)} and ${sh(a.b)}.` : ss.every(x => same(x.end, F)) || `Both subproofs must end with ${sh(F)}.` },
    '→I': { l: 0, s: 1, f: (F, _, [x]) => F.t !== 'imp' ? '→I makes a formula ϕ → ψ.' : !same(x.as, F.a) ? `The subproof should assume ${sh(F.a)}.` : same(x.end, F.b) || `The subproof should end with ${sh(F.b)}.` },
    '→E': { l: 2, s: 0, f: (F, ls) => swap(ls, (a, b) => a.t === 'imp' && same(a.a, b) && same(a.b, F)) || (ls.some(a => a.t === 'imp') ? '→E needs ϕ → ψ and exactly ϕ, and gives ψ.' : 'Neither cited line is a conditional ϕ → ψ.') },
    MT: { l: 2, s: 0, f: (F, ls) => swap(ls, (a, b) => a.t === 'imp' && b.t === 'not' && same(b.a, a.b) && F.t === 'not' && same(F.a, a.a)) || 'MT needs ϕ → ψ and ¬ψ, and gives ¬ϕ.' },
    '¬I': { l: 0, s: 1, f: (F, _, [x]) => F.t !== 'not' ? '¬I makes a formula ¬ϕ.' : !same(x.as, F.a) ? `The subproof should assume ${sh(F.a)}.` : x.end.t === 'bot' || 'The subproof has to end in ⊥ (type !?).' },
    '¬E': { l: 2, s: 0, f: (F, ls) => F.t !== 'bot' ? '¬E always gives ⊥ (type !?).' : neg(ls[0], ls[1]) || 'Cite a formula and its negation.' },
    '⊥E': { l: 1, s: 0, f: (F, [a]) => a.t === 'bot' || '⊥E needs a line with ⊥. From it you can get anything.' },
    '⊤I': { l: 0, s: 0, f: F => F.t === 'top' || '⊤I only gives the line ⊤ (type ?!).' },
    '¬¬E': { l: 1, s: 0, f: (F, [a]) => (a.t === 'not' && a.a.t === 'not' && same(a.a.a, F)) || '¬¬E goes from ¬¬ϕ to ϕ.' },
    '¬¬I': { l: 1, s: 0, f: (F, [a]) => (F.t === 'not' && F.a.t === 'not' && same(F.a.a, a)) || '¬¬I goes from ϕ to ¬¬ϕ.' },
    PBC: { l: 0, s: 1, f: (F, _, [x]) => x.end.t !== 'bot' ? 'The subproof has to end in ⊥ (type !?).' : (x.as.t === 'not' && same(x.as.a, F)) || (F.t === 'not' && same(F.a, x.as) ? 'That is ¬I, not PBC.' : `PBC should assume ${sh(Not(F))}.`) },
    LEM: { l: 0, s: 2, f: (F, _, ss) => !swap(ss, (x, y) => y.as.t === 'not' && same(y.as.a, x.as)) ? 'The two subproofs must assume ϕ and ¬ϕ.' : ss.every(x => same(x.end, F)) || `Both subproofs must end with ${sh(F)}.` },
    '↔I': { l: 0, s: 2, f: (F, _, ss) => F.t !== 'iff' ? '↔I makes a formula ϕ ↔ ψ.' : swap(ss, (x, y) => same(x.as, F.a) && same(x.end, F.b) && same(y.as, F.b) && same(y.end, F.a)) || `One subproof goes from ${sh(F.a)} to ${sh(F.b)}, the other goes back.` },
    '↔E': { l: 2, s: 0, f: (F, ls) => swap(ls, (a, b) => a.t === 'iff' && ((same(a.a, b) && same(a.b, F)) || (same(a.b, b) && same(a.a, F)))) || '↔E needs ϕ ↔ ψ and one side of it, and gives the other side.' },
    BMT: { l: 2, s: 0, f: (F, ls) => swap(ls, (a, b) => a.t === 'iff' && b.t === 'not' && F.t === 'not' && ((same(a.a, b.a) && same(a.b, F.a)) || (same(a.b, b.a) && same(a.a, F.a)))) || 'BMT needs ϕ ↔ ψ and the negation of one side, and gives the negation of the other side.' },
    NBD: { l: 1, s: 0, f: (F, [a]) => NBD.some(([l, r]) => [[l, r], [r, l]].some(([p, q]) => { const s = {}; return match(p, a, s) && match(q, F, s); })) || 'NBD goes between ¬(ϕ ↔ ψ) and ¬ϕ ↔ ψ or ϕ ↔ ¬ψ.' },
    DeM: { l: 1, s: 0, f: (F, [a]) => byLaw('DeM', F, a) || 'That is not one of the four De Morgan forms (it must apply to the whole line).' },
    '∀E': { l: 1, s: 0, q: 1, f: (F, [a]) => a.t !== 'all' ? '∀E needs a line that starts with ∀.' : !!instance(a.a, a.v, F) || `Replace every ${a.v} in ${sh(a.a)} by the same name. Take off one quantifier on each line.` },
    '∃I': { l: 1, s: 0, q: 1, f: (F, [a]) => F.t !== 'ex' ? '∃I makes a formula that starts with ∃.' : !!instance(F.a, F.v, a) || `${sh(a)} is not an instance of ${sh(F)}.` },
    '∀I': { l: 1, s: 0, q: 1, box: 1, f: (F, [a], _, ctx) => {
      if (F.t !== 'all') return '∀I makes a formula that starts with ∀.';
      const i = instance(F.a, F.v, a);
      if (!i) return `${sh(a)} is not an instance of ${sh(F)}.`;
      if (!i.t) return true;
      if (i.t.t !== 'const') return `The cited line should be about one unknown individual. ${NAME}`;
      const c = i.t.n;
      if (consts(F).has(c)) return `${c} is still in ${sh(F)}. Replace every ${c}.`;
      return !usedIn(c, ctx) || `${c} is not arbitrary: it appears in a premise or an open assumption.`;
    } },
    '∃E': { l: 1, s: 1, q: 1, f: (F, [a], [x], ctx) => {
      if (a.t !== 'ex') return '∃E needs a line that starts with ∃.';
      const i = instance(a.a, a.v, x.as);
      if (!i) return `The subproof should assume ${sh(a.a)} with a new name for ${a.v}.`;
      if (!same(x.end, F)) return `The subproof should end with ${sh(F)}.`;
      if (!i.t) return true;
      if (i.t.t !== 'const') return `The assumption should be about one unknown individual. ${NAME}`;
      const c = i.t.n;
      if (consts(F).has(c)) return `${c} can't appear in the conclusion.`;
      if (consts(a).has(c)) return `${c} is already in ${sh(a)}. Pick a new name.`;
      return !usedIn(c, ctx) || `${c} is already used in a premise or open assumption. Pick a new name.`;
    } },
    '=I': { l: 0, s: 0, q: 1, f: F => (F.t === 'eq' && termEq(F.l, F.r)) || '=I only gives lines like a = a.' },
    '=E': { l: 2, s: 0, q: 1, f: (F, ls) => swap(ls, (e, a) => e.t === 'eq' && (eqReplace(a, F, e.l, e.r) || eqReplace(a, F, e.r, e.l))) || '=E swaps one side of an equation for the other in the second line.' },
    EQR: { l: 1, s: 0, q: 1, f: (F, [e]) => e.t !== 'eq' ? `EQR needs a line t₁ = t₂, but that line is ${sh(e)}.` : F.t !== 'eq' ? 'EQR gives an equation f(t₁) = f(t₂).' : swapT(F.l, F.r, e.l, e.r) || swapT(F.l, F.r, e.r, e.l) || `The two sides must be the same apart from swapping ${tm(e.l)} for ${tm(e.r)}. Check that ${tm(e.l)} appears exactly like that.` },
    PolyEq: { l: 0, s: 0, n: 1, f: F => {
      if (F.t !== 'eq') return 'PolyEq only gives equations.' + (F.t === 'lt' ? ' For < use PolyLt.' : isRel(F) ? ' For ≠ use PolyNeq.' : '');
      if (polyEq(F.l, F.r)) return true;
      const v = [2, 3, 5].find(v => Math.abs(valT(F.l, v) - valT(F.r, v)) > 1e-9);
      return v === undefined ? 'These two sides are not equal by arithmetic alone.' : `Not equal: with ${v} for every letter, the left side is ${+valT(F.l, v).toPrecision(8)} and the right side is ${+valT(F.r, v).toPrecision(8)}.`;
    } },
    PolyNeq: { l: 0, s: 0, n: 1, f: F => F.t !== 'not' || F.a.t !== 'eq' ? 'PolyNeq only gives lines with ≠ (type !=).' + (F.t === 'lt' ? ' For < use PolyLt.' : F.t === 'eq' ? ' For = use PolyEq.' : '') : claim('PolyNeq', F.a, x => Not(x)) },
    PolyLt: { l: 0, s: 0, n: 1, f: F => F.t !== 'lt' ? 'PolyLt only gives lines with <.' + (F.t === 'eq' ? ' For = use PolyEq.' : isRel(F) ? ' For ≠ use PolyNeq.' : '') : claim('PolyLt', F, x => x) },
    SumZ: { l: 0, s: 0, n: 1, f: F => { const u = sumSide(F); if (!u) return 'SumZ gives an equation with a sum on one side.'; const [s, o] = u; return s.args[0].n !== '0' ? 'SumZ is for a sum that stops at 0.' : polyEq(o, substT(s.args[1], s.v, Num(0))) || `That sum is just its first term, ${tm(substT(s.args[1], s.v, Num(0)))}.`; } },
    SumS: { l: 0, s: 0, n: 1, f: F => {
      if (F.t !== 'eq' || !(F.l.v || F.r.v)) return 'SumS gives an equation with a sum on one side.';
      let hint = '';
      for (const [s, o] of [[F.l, F.r], [F.r, F.l]]) {
        if (!s.v) continue;
        const hi = s.args[0], n = hi.t === 'num' && +hi.n > 0 ? Num(+hi.n - 1) : hi.n === '+' && hi.args[1].n === '1' ? hi.args[0] : null;
        if (!n) { hint = hint || 'SumS is for a sum up to n + 1.'; continue; }
        const want = Fn('+', { ...s, args: [n, s.args[1]] }, substT(s.args[1], s.v, hi));
        if (polyEq(o, want)) return true;
        hint = `SumS takes off the last term: ${tm(s)} = ${tm(want)}.`;
      }
      return hint;
    } },
    Chain: { q: 1, lines: 1, f: (F, ls) => {
      if (ls.length < 2) return 'Chain joins two or more equations, like Chain 3-5.';
      const odd = ls.find(l => l.t !== 'eq');
      if (odd) return `${sh(odd)} is not an equation.`;
      for (let i = 1; i < ls.length; i++) if (!termEq(ls[i].l, ls[i - 1].r)) return `The links don’t join: one ends in ${tm(ls[i - 1].r)} and the next starts with ${tm(ls[i].l)}.`;
      const w = { t: 'eq', l: ls[0].l, r: ls[ls.length - 1].r };
      return same(F, w) || `Those lines chain together to ${sh(w)}.`;
    } },
    Ind: { l: 1, s: 1, n: 1, f: (F, [b], [x], ctx) => {
      if (F.t !== 'all') return 'Ind proves a formula that starts with ∀.';
      const at = t => subst(F.a, F.v, t);
      if (!same(b, at(Num(0)))) return `The base case should be ${sh(at(Num(0)))}.`;
      const i = instance(F.a, F.v, x.as);
      if (!i || !i.t || i.t.t !== 'const') return `The subproof should assume the claim for a new name, like ${sh(at({ t: 'const', n: 'k' }))}.`;
      if (consts(F).has(i.t.n) || usedIn(i.t.n, ctx)) return `${i.t.n} is already used. Pick a new name for the assumption.`;
      return same(x.end, at(plus1(i.t))) || `The subproof should end with ${sh(at(plus1(i.t)))}.`;
    } },
    R: { l: 1, s: 0, f: (F, [a]) => same(F, a) || 'R repeats a line exactly as it was.' },
    DS: { l: 2, s: 0, x: 1, f: (F, ls) => swap(ls, (a, b) => a.t === 'or' && b.t === 'not' && ((same(b.a, a.a) && same(F, a.b)) || (same(b.a, a.b) && same(F, a.a)))) || 'DS needs ϕ ∨ ψ and the negation of one side, and gives the other side.' },
    CQ: { l: 1, s: 0, q: 1, f: (F, [a]) => byLaw('QN', F, a) || 'CQ moves one ¬ past one quantifier and flips it.' },
  };
  const SUBSCRIPTED = ['∧E', '∨I', '↔E', 'NBD', 'DeM', 'CQ'];
  const plural = (n, w) => `${n === 0 ? 'no' : n === 1 ? 'one' : 'two'} ${w}${n === 1 ? '' : 's'}`;

  function checkND(text, { prem = null, goal = null, fol = false, num = false, extra = false, no = '' } = {}) {
    const raw = text.replace(/\t/g, '    ').split('\n');
    const mode = num ? 'num' : fol ? 'fol' : 'prop', L = [];
    const ind = s => s.match(/^ */)[0].length;
    const subs = [{ id: 0, ind: 0, parent: null, depth: 0 }];
    let stack = [subs[0]], above = null;
    raw.forEach((s, i) => {
      const n = i + 1, r = { n, depth: 0, blank: !s.trim() };
      L.push(r);
      if (r.blank) { r.depth = stack.length - 1; return; }
      const k = ind(s), top = () => stack[stack.length - 1];
      let popped = false;
      while (top().ind > k) { stack.pop(); popped = true; }
      if (/^\s*-{2,}\s*$/.test(s)) { r.sep = true; r.depth = stack.length - 1; return; }
      let opened = false;
      if (top().ind < k) {
        const nu = { id: subs.length, ind: k, parent: top().id, start: n, depth: stack.length };
        subs.push(nu); stack.push(nu);
        opened = true;
        if (popped) r.indent = true;
      }
      const cur = top(), up = above;
      above = r;
      cur.last = n;
      r.sub = cur.id; r.depth = stack.length - 1;
      let [ftxt, just] = splitJust(s);
      const more = mode !== 'prop' && /^\s*(?:…|\.\.\.)\s*=\s*(.*)$/.exec(ftxt); // "… = t" carries on from the line above
      if (more && !(up && up.f && up.f.t === 'eq')) r.err = 'A line that starts with … carries on from an equation on the line above.';
      else try { r.f = more ? parse(`${termStr(up.f.r, true)} = ${more[1]}`, mode) : parse(ftxt, mode); r.more = !!more; } catch (e) { r.err = errMsg(e); }
      if (opened) cur.as = r;
      if (r.err) return;
      if (freeVars(r.f).size) { r.err = `${[...freeVars(r.f)][0]} is a free variable. Give it a quantifier, or use a name such as a or x0.`; return; }
      if (!just) { r.err = 'Add a colon and a rule, for example :→E 1,2 (type ->E).'; return; }
      just = just.replace(/(\S)\s*\([^()]*\)$/, '$1').replace(/[₁₂]/g, '');
      const mm = just.match(/^(3[IEie]|A\/.*|[^\s\d]+)([\d\s,–-]*)$/);
      if (!mm) { r.err = `I can't read the reason “${just}”. Write the rule, then line numbers: ->I 2-4.`; return; }
      const nr = normRule(mm[1].replace(/_$/, ''));
      if (!nr.rule) { r.err = `“${mm[1]}” isn't a rule here. See the rules panel for the names.`; return; }
      r.rule = nr.rule;
      if (nr.alias) r.note = `Accepted. Your course calls this ${nr.rule}.`;
      let cites = mm[2].replace(/–/g, '-').replace(/\s*-\s*/g, '-').split(/[\s,]+/).filter(Boolean);
      const R = RULES[r.rule];
      // /\E1 3 means the first ∧E rule used on line 3
      if (SUBSCRIPTED.includes(r.rule) && /^[12]\s/.test(mm[2]) && cites.length === R.l + 1) { cites = cites.slice(1); r.note = `Accepted, but in Carnap the rule is just ${r.rule}, without the ${mm[2][0]}.`; }
      r.cites = cites;
      if (r.rule === 'AS') {
        if (cur.id === 0) r.err = 'Assumptions start a subproof, so indent this line. If it is given in the question, use :PR.';
        else if (!opened) r.err = 'Only the first line of a subproof can be an assumption. Indent further, or put -- between two subproofs.';
        else r.kind = 'as';
        return;
      }
      if (opened) { r.err = r.indent ? 'This indentation doesn’t line up with any line above.' : 'A more indented line starts a subproof, so it has to be an assumption (:AS).'; return; }
      if (r.rule === 'PR') {
        r.kind = 'pr';
        if (cur.id !== 0) r.err = 'Premises go at the left margin.';
        else if (prem && !prem.some(p => same(p, r.f))) r.err = prem.length ? `That isn't one of the premises: ${prem.map(sh).join(', ')}.` : 'This problem has no premises. Start with an assumption (:AS) in a subproof.';
        return;
      }
      if (r.rule === no) { r.err = `This question asks you to prove ${no} itself, so you can’t use it here.`; return; }
      if (R.x && !extra) { r.err = NOTLEC(r.rule, 'rules'); return; }
      if (R.q && mode === 'prop') { r.err = `${r.rule} is only for predicate logic.`; return; }
      if (R.n && !num) { r.err = `${r.rule} is only for questions about numbers.`; return; }
      let nums = [], rng = [];
      for (const c of cites) (c.includes('-') ? rng : nums).push(c);
      if (R.lines) { nums = cites.flatMap(c => { const [a, b] = c.split('-').map(Number); return b ? Array.from({ length: Math.max(0, Math.min(b, n) - a + 1) }, (_, j) => String(a + j)) : [c]; }); rng = []; }
      // The slides draw a box for ∀I and cite it like 3-5. Carnap only wants the last line.
      if (R.box && !nums.length && rng.length === 1) { const [a, b] = rng[0].split('-'); if (!subs.some(x => x.id && x.start === +a)) { nums = [b]; rng = []; r.note = `Accepted, as on the slides. Carnap has no box here, so cite just line ${b}.`; } }
      if (!R.lines && (nums.length !== R.l || rng.length !== R.s)) {
        r.err = `${r.rule} cites ${R.l || !R.s ? plural(R.l, 'line') : ''}${R.l && R.s ? ' and ' : ''}${R.s ? plural(R.s, 'subproof') + ' (like 2-4)' : ''}.`;
        return;
      }
      const path = stack.map(x => x.id), ls = [], ss = [];
      for (const c of nums) {
        const t = L[+c - 1];
        if (+c >= n || !t || t.blank || t.sep) { r.err = +c >= n ? `Line ${c} comes after this one or is this one. Cite earlier lines.` : `Line ${c} has no formula.`; return; }
        if (!path.includes(t.sub)) { r.err = `Line ${c} is inside a subproof that has already closed.`; return; }
        if (!t.f) { r.err = `Fix line ${c} first.`; return; }
        ls.push(t.f);
      }
      for (const c of rng) {
        const [a, b] = c.split('-').map(Number);
        const sp = subs.find(x => x.id && x.start === a);
        if (!sp) { r.err = `No subproof starts at line ${a}.`; return; }
        if (path.includes(sp.id)) { r.err = 'That subproof is still open. Go back to the outer indentation before citing it.'; return; }
        if (sp.last !== b) { r.err = `The subproof from line ${a} ends at line ${sp.last}, not ${b}.`; return; }
        if (!path.includes(sp.parent)) { r.err = `Subproof ${c} is inside another subproof that has closed.`; return; }
        const e = L[b - 1], s0 = L[a - 1];
        if (!e.f || !s0.f) { r.err = `Fix subproof ${c} first.`; return; }
        ss.push({ as: s0.f, end: e.f });
      }
      const open = L.filter(x => x.f && x !== r && ((x.kind === 'pr') || (x.kind === 'as' && path.includes(x.sub)))).map(x => x.f);
      const v = R.f(r.f, ls, ss, { open });
      if (v && v.note) r.note = v.note;
      else if (v !== true) r.err = v || 'That rule doesn’t give this line.';
    });
    L.forEach(r => { if (r.err) delete r.note; });
    while (L.length && L[L.length - 1].blank) L.pop();
    const used = L.filter(r => !r.blank && !r.sep), last = used[used.length - 1], bad = used.filter(r => r.err);
    let done = false, msg = '';
    if (!used.length) msg = prem && prem.length ? 'Start by writing each premise with :PR.' : num ? 'No premises here. For a proof by induction, start with the base case.' : 'No premises here: start with an indented assumption, :AS.';
    else if (bad.length) msg = `${bad.length === 1 ? 'One line has' : bad.length + ' lines have'} a mistake.`;
    else if (goal) {
      done = last.sub === 0 && same(last.f, goal);
      msg = done ? 'Proof complete.' : same(last.f, goal) ? 'You have the goal, but inside a subproof. Close it and reach the goal at the left margin.' : `Every line is right so far. Still to reach: ${show(goal)}.`;
    } else msg = 'Every line is right so far.';
    return { lines: L, done, msg };
  }

  const Logic = { Atom, Not, Bin, Q, BOT, TOP, parse, show, ascii, toks, termStr, same, size, subst, atoms, ev, rows, rowStr, propOnly, freeVars, consts, signature, sat, tuples, findModel, modelStr, difference, counter, LAWS, lawsFor, findLaw, step, neighbours, solveEq, checkEq, checkND, RULES, normRule, polyEq, isBin, isUn, isQ, SyntaxErr };
  if (typeof module !== 'undefined' && module.exports) module.exports = Logic; else root.Logic = Logic;
})(typeof window !== 'undefined' ? window : globalThis);
