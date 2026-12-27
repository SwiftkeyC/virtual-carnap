// Discrete maths engine: set literals, arithmetic answers, relations, graphs, seeded randomness.
(function (root) {
  'use strict';
  class ReadErr extends Error {}
  const fail = m => { throw new ReadErr(m); };

  /* ---------- seeded randomness, so a random question can be reopened ---------- */
  function rng(seed) {
    let a = seed >>> 0;
    const r = () => { a = (a + 0x6d2b79f5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
    const o = {
      f: r,
      int: (lo, hi) => lo + Math.floor(r() * (hi - lo + 1)),
      pick: xs => xs[Math.floor(r() * xs.length)],
      shuffle: xs => { const a = xs.slice(); for (let i = a.length - 1; i > 0; i--) { const j = Math.floor(r() * (i + 1)); [a[i], a[j]] = [a[j], a[i]]; } return a; },
      sample: (xs, k) => o.shuffle(xs).slice(0, k),
      chance: p => r() < p,
    };
    return o;
  }

  /* ---------- set literals: {1,2,{3}}, (a,b) ---------- */
  function parseVal(src) {
    let i = 0;
    const s = src.replace(/[⟨<]/g, '(').replace(/[⟩>]/g, ')').replace(/\[/g, '(').replace(/\]/g, ')');
    const ws = () => { while (/\s/.test(s[i] || '')) i++; };
    const list = close => {
      const xs = [];
      ws();
      if (s[i] === close) { i++; return xs; }
      for (;;) {
        xs.push(val()); ws();
        if (s[i] === ',' || s[i] === ';') { i++; continue; }
        if (s[i] === close) { i++; return xs; }
        fail(s[i] ? `Expected a comma or ${close} before “${s[i]}”.` : `A closing ${close} is missing.`);
      }
    };
    function val() {
      ws();
      if (s[i] === '{') { i++; return { set: list('}') }; }
      if (s[i] === '(') { i++; const t = list(')'); return t.length === 1 ? t[0] : { tup: t }; }
      if (s[i] === '∅') { i++; return { set: [] }; }
      const m = /^(-?\d+(\.\d+)?|[A-Za-z][A-Za-z0-9_]*)/.exec(s.slice(i));
      if (!m) fail(s[i] ? `I can't read “${s[i]}”.` : 'Something is missing at the end.');
      i += m[0].length;
      return m[0] === 'empty' ? { set: [] } : m[0];
    }
    ws();
    if (i >= s.length) fail('Type an answer first.');
    const v = val();
    ws();
    if (i < s.length) fail(s[i] === ',' ? 'Put curly brackets { } around the whole set.' : `Unexpected “${s[i]}”.`);
    return v;
  }
  // Canonical text: duplicates removed, order ignored. Equal sets give equal text.
  function canon(v) {
    if (typeof v !== 'object') return String(v);
    if (v.tup) return `(${v.tup.map(canon).join(',')})`;
    const xs = [...new Set(v.set.map(canon))].sort(cmp);
    return xs.length ? `{${xs.join(', ')}}` : '∅';
  }
  const cmp = (a, b) => a.length !== b.length && !(isFinite(a) && isFinite(b)) ? a.length - b.length : isFinite(a) && isFinite(b) ? a - b : a < b ? -1 : a > b ? 1 : 0;
  const setOf = xs => ({ set: xs });
  const elems = v => { if (!v || !v.set) fail('The answer should be a set, in curly brackets { }.'); return [...new Set(v.set.map(canon))]; };
  // What is missing from / extra in a set answer.
  function setDiff(got, want) {
    const g = new Set(elems(got)), w = new Set(elems(want));
    return { missing: [...w].filter(x => !g.has(x)), extra: [...g].filter(x => !w.has(x)) };
  }
  const powerset = xs => xs.reduce((a, x) => a.concat(a.map(s => s.concat([x]))), [[]]);

  /* ---------- arithmetic: 10!/(3!*7!), C(10,3), 2^n - 1, k(k+1)/2 ---------- */
  const fact = n => { if (n < 0 || n % 1) return NaN; let r = 1; for (let i = 2; i <= n; i++) r *= i; return r; };
  const perm = (n, k) => { if (n < 0 || k < 0 || n % 1 || k % 1) return NaN; if (k > n) return 0; let r = 1; for (let i = 0; i < k; i++) r *= n - i; return r; };
  const choose = (n, k) => { if (n < 0 || k < 0 || n % 1 || k % 1) return NaN; if (k > n) return 0; k = Math.min(k, n - k); let r = 1; for (let i = 1; i <= k; i++) r = (r * (n - k + i)) / i; return Math.round(r); };

  // Ways to give n things back so that nobody gets their own.
  const derange = n => { let a = 1, b = 0; for (let i = 2; i <= n; i++) [a, b] = [b, (i - 1) * (a + b)]; return n === 0 ? 1 : b; };

  function parseNum(src, vars = []) {
    const s = src.replace(/[×·⋅]/g, '*').replace(/÷/g, '/').replace(/−/g, '-').replace(/\*\*/g, '^').replace(/[²]/g, '^2').replace(/[³]/g, '^3').replace(/\[/g, '(').replace(/\]/g, ')').replace(/\{/g, '(').replace(/\}/g, ')');
    let i = 0;
    const ws = () => { while (/\s/.test(s[i] || '')) i++; return s[i]; };
    const add = () => {
      let a = mul();
      for (;;) {
        const c = ws();
        if (c === '+') { i++; const l = a, r = mul(); a = e => l(e) + r(e); }
        else if (c === '-') { i++; const l = a, r = mul(); a = e => l(e) - r(e); }
        else return a;
      }
    };
    const mul = () => {
      let a = una();
      for (;;) {
        const c = ws();
        if (c === '*') { i++; const l = a, r = una(); a = e => l(e) * r(e); }
        else if (c === '/') { i++; const l = a, r = una(); a = e => l(e) / r(e); }
        else if (c && /[A-Za-z(]/.test(c)) { const l = a, r = pow(); a = e => l(e) * r(e); }
        else return a;
      }
    };
    const una = () => { const c = ws(); if (c === '-') { i++; const r = una(); return e => -r(e); } if (c === '+') { i++; return una(); } return pow(); };
    const pow = () => {
      const b = post();
      if (ws() === '^') { i++; const x = una(); return e => Math.pow(b(e), x(e)); }
      return b;
    };
    const post = () => {
      let a = prim();
      for (;;) {
        const c = ws();
        if (c === '!' && s[i + 1] !== '=') { i++; const l = a; a = e => fact(l(e)); }
        else if ((c === 'C' || c === 'P') && /^[CP]\s*\d/.test(s.slice(i))) { i++; const l = a, r = prim(); a = e => (c === 'C' ? choose : perm)(l(e), r(e)); }
        else return a;
      }
    };
    const prim = () => {
      const c = ws();
      if (c === undefined) fail('The expression stops too early.');
      if (c === '(') { i++; const a = add(); if (ws() !== ')') fail('A closing bracket is missing.'); i++; return a; }
      const n = /^(\d+(\.\d+)?|\.\d+)/.exec(s.slice(i));
      if (n) { i += n[0].length; const v = parseFloat(n[0]); return () => v; }
      const f = /^(choose|C|P|nCr|nPr|binom)\s*\(/.exec(s.slice(i));
      if (f) {
        i += f[0].length;
        const a = add();
        if (ws() !== ',') fail(`${f[1]}( , ) needs two numbers, like ${f[1]}(10,3).`);
        i++;
        const b = add();
        if (ws() !== ')') fail('A closing bracket is missing.');
        i++;
        const g = /P/.test(f[1]) ? perm : choose;
        return e => g(a(e), b(e));
      }
      if (/[a-z]/i.test(c)) {
        if (!vars.includes(c)) fail(vars.length ? `“${c}” isn't used here. Write it in terms of ${vars.join(', ')}.` : `“${c}” isn't a number. You can type things like 10!, C(10,3) or 2^8.`);
        i++;
        return e => e[c];
      }
      fail(`I can't read “${c}” here.`);
    };
    if (ws() === undefined) fail('Type an answer first.');
    const a = add();
    if (ws() !== undefined) fail(s[i] === ')' ? 'There is one closing bracket too many.' : `I can't read “${s[i]}” here.`);
    return a;
  }
  const near = (a, b) => a === b || Math.abs(a - b) <= 1e-9 * Math.max(1, Math.abs(a), Math.abs(b));
  // Do two expressions in the given variables agree? Tested on enough integers to separate polynomials/exponentials used here.
  function sameExpr(f, g, vars, from = 1) {
    if (!vars.length) return near(f({}), g({}));
    for (let t = 0; t < 14; t++) {
      const e = {};
      vars.forEach((v, j) => { e[v] = from + ((t * (j + 1) + j * 3) % 14); });
      if (!near(f(e), g(e))) return false;
    }
    return true;
  }

  /* ---------- relations: arrays of [a,b] over a list of elements ---------- */
  const key = p => p[0] + ',' + p[1];
  const Rel = {
    has: (R, a, b) => R.some(p => p[0] === a && p[1] === b),
    uniq: R => [...new Map(R.map(p => [key(p), p])).values()],
    inv: R => R.map(([a, b]) => [b, a]),
    comp: (R, S) => Rel.uniq(R.flatMap(([a, b]) => S.filter(p => p[0] === b).map(p => [a, p[1]]))), // first R, then S
    refl: (R, X) => X.every(a => Rel.has(R, a, a)),
    irrefl: R => R.every(([a, b]) => a !== b),
    sym: R => R.every(([a, b]) => Rel.has(R, b, a)),
    anti: R => R.every(([a, b]) => a === b || !Rel.has(R, b, a)),
    trans: R => !Rel.transGap(R),
    transGap: R => { for (const [a, b] of R) for (const [c, d] of R) if (b === c && !Rel.has(R, a, d)) return [[a, b], [c, d], [a, d]]; return null; },
    total: (R, X) => X.every(a => X.every(b => a === b || Rel.has(R, a, b) || Rel.has(R, b, a))),
    not: (R, X, Y = X) => X.flatMap(a => Y.filter(b => !Rel.has(R, a, b)).map(b => [a, b])),
    pow: (R, n, X) => { let r = X.map(a => [a, a]); for (let i = 0; i < n; i++) r = Rel.comp(r, R); return r; },
    matrix: (R, X, Y = X) => X.map(a => Y.map(b => (Rel.has(R, a, b) ? 1 : 0))),
    rClose: (R, X) => Rel.uniq(R.concat(X.map(a => [a, a]))),
    sClose: R => Rel.uniq(R.concat(Rel.inv(R))),
    tClose: R => { let r = Rel.uniq(R); for (;;) { const n = Rel.uniq(r.concat(Rel.comp(r, r))); if (n.length === r.length) return n; r = n; } },
    isEquiv: (R, X) => Rel.refl(R, X) && Rel.sym(R) && Rel.trans(R),
    isPO: (R, X) => Rel.refl(R, X) && Rel.anti(R) && Rel.trans(R),
    classes: (R, X) => { const seen = new Set(), out = []; for (const a of X) if (!seen.has(a)) { const c = X.filter(b => Rel.has(R, a, b)); c.forEach(b => seen.add(b)); out.push(c); } return out; },
    hasse: R => { const s = R.filter(([a, b]) => a !== b); return s.filter(([a, b]) => !s.some(([c, d]) => c === a && d !== b && s.some(q => q[0] === d && q[1] === b))); },
    minimal: (R, X) => X.filter(a => !R.some(([b, c]) => c === a && b !== a)),
    maximal: (R, X) => X.filter(a => !R.some(([b, c]) => b === a && c !== a)),
    // As a relation from A to B
    functional: (R, A) => A.every(a => R.filter(p => p[0] === a).length <= 1),
    totalOn: (R, A) => A.every(a => R.some(p => p[0] === a)),
    injective: (R, B) => B.every(b => R.filter(p => p[1] === b).length <= 1),
    surjective: (R, B) => B.every(b => R.some(p => p[1] === b)),
    toVal: R => setOf(R.map(p => ({ tup: p.map(String) }))),
    show: R => (R.length ? `{${R.slice().sort((p, q) => cmp(String(p[0]), String(q[0])) || cmp(String(p[1]), String(q[1]))).map(p => `(${p[0]},${p[1]})`).join(', ')}}` : '∅'),
  };

  /* ---------- simple undirected graphs: n vertices 0..n-1, edges [i,j] with i<j ---------- */
  const E = (a, b) => (a < b ? [a, b] : [b, a]);
  const Graph = {
    adj: (n, es) => { const m = Array.from({ length: n }, () => new Set()); es.forEach(([a, b]) => { m[a].add(b); m[b].add(a); }); return m; },
    has: (es, a, b) => es.some(e => (e[0] === a && e[1] === b) || (e[0] === b && e[1] === a)),
    deg: (n, es) => Graph.adj(n, es).map(s => s.size),
    comps: (n, es) => { const A = Graph.adj(n, es), seen = Array(n).fill(false), out = []; for (let i = 0; i < n; i++) if (!seen[i]) { const c = [], st = [i]; seen[i] = true; while (st.length) { const v = st.pop(); c.push(v); A[v].forEach(w => { if (!seen[w]) { seen[w] = true; st.push(w); } }); } out.push(c.sort((a, b) => a - b)); } return out; },
    connected: (n, es) => Graph.comps(n, es).length === 1,
    odd: (n, es) => Graph.deg(n, es).map((d, i) => (d % 2 ? i : -1)).filter(i => i >= 0),
    // Hierholzer; returns a vertex walk using every edge once, or null
    euler: (n, es) => {
      const o = Graph.odd(n, es);
      if (es.length === 0 || o.length > 2 || Graph.comps(n, es).filter(c => c.length > 1).length > 1) return null;
      const A = Graph.adj(n, es), start = o.length ? o[0] : es[0][0], st = [start], out = [];
      while (st.length) { const v = st[st.length - 1]; if (A[v].size) { const w = [...A[v]][0]; A[v].delete(w); A[w].delete(v); st.push(w); } else out.push(st.pop()); }
      return out.reverse();
    },
    hamilton: (n, es) => { const A = Graph.adj(n, es), p = [0], used = new Set([0]); const go = () => { if (p.length === n) return A[p[n - 1]].has(0); for (const w of A[p[p.length - 1]]) if (!used.has(w)) { used.add(w); p.push(w); if (go()) return true; p.pop(); used.delete(w); } return false; }; return n > 2 && go() ? p.concat(0) : null; },
    colour: (n, es, k) => { const A = Graph.adj(n, es), c = Array(n).fill(-1); const go = v => { if (v === n) return true; for (let x = 0; x < k; x++) if (![...A[v]].some(w => c[w] === x)) { c[v] = x; if (go(v + 1)) return true; c[v] = -1; } return false; }; return go(0) ? c : null; },
    chromatic: (n, es) => { for (let k = 1; ; k++) if (Graph.colour(n, es, k)) return k; },
    dist: (n, es, a, b) => { const A = Graph.adj(n, es), d = Array(n).fill(-1), prev = []; d[a] = 0; const q = [a]; while (q.length) { const v = q.shift(); A[v].forEach(w => { if (d[w] < 0) { d[w] = d[v] + 1; prev[w] = v; q.push(w); } }); } if (d[b] < 0) return null; const path = [b]; while (path[0] !== a) path.unshift(prev[path[0]]); return { d: d[b], path }; },
    spanning: (n, es) => { const p = [...Array(n).keys()], f = x => (p[x] === x ? x : (p[x] = f(p[x]))); return es.filter(([a, b]) => { const x = f(a), y = f(b); if (x === y) return false; p[x] = y; return true; }); },
    isTree: (n, es) => es.length === n - 1 && Graph.connected(n, es),
    // Weighted: w[i] is the weight of es[i]. Shortest routes from a, as {d, path} for each vertex.
    dijkstra: (n, es, w, a) => {
      const d = Array(n).fill(Infinity), prev = [], done = new Set();
      d[a] = 0;
      for (;;) {
        let v = -1;
        for (let i = 0; i < n; i++) if (!done.has(i) && d[i] < Infinity && (v < 0 || d[i] < d[v])) v = i;
        if (v < 0) break;
        done.add(v);
        es.forEach(([x, y], i) => { const u = x === v ? y : y === v ? x : -1; if (u >= 0 && d[v] + w[i] < d[u]) { d[u] = d[v] + w[i]; prev[u] = v; } });
      }
      return d.map((x, i) => { const path = [i]; while (path[0] !== a && prev[path[0]] !== undefined) path.unshift(prev[path[0]]); return { d: x, path }; });
    },
    // Edge indexes of a minimum spanning tree.
    mst: (n, es, w) => { const o = es.map((_, i) => i).sort((a, b) => w[a] - w[b]); return Graph.spanning(n, o.map(i => es[i])).map(e => es.indexOf(e)); },
    diameter: (n, es) => { let m = 0; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) { const r = Graph.dist(n, es, i, j); m = Math.max(m, r ? r.d : Infinity); } return m; },
    // Directed: repeatedly take a vertex with nothing left pointing to it.
    topo: (n, es) => { const out = [], left = new Set(Array(n).keys()); while (left.size) { const v = [...left].find(x => !es.some(([a, b]) => b === x && left.has(a))); if (v === undefined) return null; left.delete(v); out.push(v); } return out; },
    // What kind of walk is this list of vertices? null when it uses a missing edge.
    kind: (es, w) => {
      const st = w.slice(1).map((b, i) => E(w[i], b));
      if (!st.every(e => Graph.has(es, ...e))) return null;
      const trail = new Set(st.map(String)).size === st.length, path = new Set(w).size === w.length, closed = w.length > 1 && w[0] === w[w.length - 1];
      return { walk: true, trail, path, circuit: trail && closed, cycle: closed && w.length > 3 && new Set(w).size === w.length - 1 };
    },
    // is the vertex map m (array) an isomorphism?
    isIso: (es, fs, m) => es.length === fs.length && new Set(m).size === m.length && es.every(([a, b]) => Graph.has(fs, m[a], m[b])),
    random: (r, n, m, connected = true) => {
      const all = []; for (let i = 0; i < n; i++) for (let j = i + 1; j < n; j++) all.push([i, j]);
      let es = [];
      if (connected) { const o = r.shuffle([...Array(n).keys()]); for (let i = 1; i < n; i++) es.push(E(o[i], o[r.int(0, i - 1)])); }
      for (const e of r.shuffle(all)) { if (es.length >= m) break; if (!Graph.has(es, ...e)) es.push(e); }
      return es;
    },
  };

  const Maths = { rng, parseVal, canon, cmp, setOf, elems, setDiff, powerset, fact, perm, choose, derange, parseNum, near, sameExpr, Rel, Graph, ReadErr };
  if (typeof module !== 'undefined' && module.exports) module.exports = Maths; else root.Maths = Maths;
})(typeof window !== 'undefined' ? window : globalThis);
