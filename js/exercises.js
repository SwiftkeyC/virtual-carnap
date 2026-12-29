// One builder per exercise type. Each returns {el, grade, solution?, hints?}.
// st is the saved working for this question; call ctx.save() after changing it. ctx.exam hides live marking.
const Ex = {};
{
  const L = Logic, P = Problems;
  const parse = (x, m) => L.parse(x, m);
  const clear = (el, ...kids) => { el.replaceChildren(...kids.flat(9).filter(Boolean)); return el; };

  /* ---------- truth tables ---------- */
  Ex.tt = (p, st, ctx) => {
    st.c = st.c || {};
    const prem = (p.prem || []).map(x => parse(x)), fs = [...prem, ...p.fs.map(x => parse(x))];
    const names = L.atoms(...fs), rows = L.rows(names), wit = /^(valid|equiv|sat|kk)$/.test(p.ask);
    const cols = fs.map((f, i) => L.toks(f).map(t => ({ ...t, key: `${i}.${t.i}`, live: t.n && t.k !== 'par', auto: t.k === 'atom' })));
    const live = cols.flat().filter(t => t.live && !t.auto), cells = {}, rowBtns = [];
    const truth = (t, r) => (L.ev(t.n, rows[r]) ? 'T' : 'F');
    const set = (b, v) => { st.c[b.dataset.k] = v; b.textContent = v || ''; b.classList.remove('x', 'k'); b.setAttribute('aria-label', `Row ${+b.dataset.r + 1}, ${b.dataset.s}: ${v || 'empty'}`); };
    const mk = (t, r, c) => {
      const b = h('button', { class: 'cell', type: 'button', 'data-k': `${t.key}.${r}`, 'data-r': r, 'data-c': c, 'data-s': t.s.trim(), onclick: () => { set(b, { T: 'F', F: '' }[st.c[b.dataset.k]] ?? 'T'); ctx.save(); } });
      set(b, st.c[b.dataset.k] || '');
      return (cells[`${t.key}.${r}`] = b);
    };
    const mark = r => { st.row = st.row === r ? null : r; rowBtns.forEach((b, i) => press(b, st.row === i)); ctx.save(); };
    const head = h('tr', null, h('th'), names.map((n, i) => h('th', { class: i === names.length - 1 ? 'in' : '' }, n)),
      cols.map((ts, i) => ts.map((t, j) => h('th', { class: j === 0 ? 'gap' : j === ts.length - 1 ? 'in' : '' }, (j === 0 && p.ask === 'valid' && i === prem.length ? '⊢ ' : '') + t.s))));
    const body = rows.map((v, r) => {
      const rb = h('button', { class: 'rowb', type: 'button', 'aria-pressed': 'false', 'aria-label': `Choose row ${r + 1}`, onclick: () => mark(r) }, String(r + 1));
      if (wit) { rowBtns.push(rb); press(rb, st.row === r); }
      return h('tr', null, h('td', null, wit ? rb : h('span', { class: 'rowb' }, String(r + 1))), names.map((n, i) => h('td', { class: 'g' + (i === names.length - 1 ? ' in' : '') }, v[n] ? 'T' : 'F')),
        cols.map(ts => ts.map((t, j) => h('td', { class: (j === 0 ? 'gap ' : '') + (t.auto ? 'v' : '') }, t.live ? (t.auto ? truth(t, r) : mk(t, r, live.indexOf(t))) : ''))));
    });
    const table = h('table', { class: 'tt', onkeydown: e => {
      const b = e.target.closest('.cell');
      if (!b) return;
      const r = +b.dataset.r, c = +b.dataset.c, go = (r, c) => { const t = live[c] && cells[`${live[c].key}.${r}`]; if (t) t.focus(); };
      const k = e.key.toLowerCase();
      if (k === 't' || k === '1') { set(b, 'T'); go(r + 1, c); } else if (k === 'f' || k === '0') { set(b, 'F'); go(r + 1, c); } else if (k === 'backspace' || k === 'delete') set(b, '');
      else if (k === 'arrowdown') go(r + 1, c); else if (k === 'arrowup') go(r - 1, c); else if (k === 'arrowleft') go(r, c - 1); else if (k === 'arrowright') go(r, c + 1); else return;
      e.preventDefault(); ctx.save();
    } }, h('thead', null, head), h('tbody', null, body));

    const main = fs.map(f => rows.map(v => L.ev(f, v)));
    const ASK = {
      class: ['This formula is', ['a tautology', 'a contradiction', 'a contingency'], main[0].every(Boolean) ? 0 : main[0].some(Boolean) ? 2 : 1],
      equiv: ['The two formulas are', ['equivalent', 'not equivalent'], rows.every((_, r) => main[0][r] === (main[1] || main[0])[r]) ? 0 : 1],
      valid: ['The argument is', ['valid', 'invalid'], rows.some((_, r) => prem.every((_, i) => main[i][r]) && !main[prem.length][r]) ? 1 : 0],
      sat: ['Together, the formulas are', ['satisfiable', 'not satisfiable'], rows.some((_, r) => main.every(m => m[r])) ? 0 : 1],
      kk: ['This puzzle has', ['one solution', 'more than one solution', 'no solution'], [2, 0, 1][Math.min(2, rows.filter((_, r) => main.every(m => m[r])).length)]],
    }[p.ask];
    const isWit = r => (p.ask === 'valid' ? prem.every((_, i) => main[i][r]) && !main[prem.length][r] : p.ask === 'equiv' ? main[0][r] !== main[1][r] : main.every(m => m[r]));
    const needWit = ASK && wit && (p.ask === 'kk' ? ASK[2] < 2 : { valid: 1, equiv: 1, sat: 0 }[p.ask] === ASK[2]);
    const id = uid(), radios = [];
    const ask = ASK && h('fieldset', null, h('legend', null, ASK[0]), h('div', { class: 'opts row' }, ASK[1].map((o, i) => h('label', null, radios[i] = h('input', { type: 'radio', name: id, checked: st.a === i, onchange: () => { st.a = i; ctx.save(); } }), o))));
    const witText = { valid: 'If it is invalid, click the number of a row that shows it.', equiv: 'If they are not equivalent, click the number of a row where they differ.', sat: 'If they are satisfiable, click the number of a row where all are true.', kk: 'If it has a solution, click the number of a row that is one.' }[p.ask];
    const statement = p.ask === 'valid' ? `${prem.map(f => L.show(f)).join(', ')} ⊢ ${L.show(fs[prem.length])}` : fs.map(f => L.show(f)).join(', ');
    return {
      el: [p.q && h('p', { class: 'q' }, p.q), h('p', { class: 'goal' }, statement), h('p', { class: 'dim' }, `Click a cell to switch T, F, blank, or use the T, F and arrow keys.${witText ? ' ' + witText : ''}`), h('div', { class: 'scroll' }, table), ask],
      hints: () => { const ord = [...new Map(live.map(t => [t.key, t])).values()].sort((a, b) => L.size(a.n) - L.size(b.n)); return [`Do the columns in this order: ${ord.map(t => `${t.s.trim()} in ${L.show(t.n)}`).join('; then ')}.`]; },
      solution: () => { rows.forEach((_, r) => live.forEach(t => set(cells[`${t.key}.${r}`], truth(t, r)))); if (ASK) { st.a = ASK[2]; radios[st.a].checked = true; } if (needWit) { st.row = null; mark(rows.findIndex((_, r) => isWit(r))); } ctx.save(); return h('p', null, ASK ? `${ASK[0]} ${ASK[1][ASK[2]]}. The table above is now filled in.` : 'The table above is now filled in.'); },
      grade: silent => {
        let right = 0, wrong = 0, blank = 0, rowOK = true;
        rows.forEach((_, r) => live.forEach(t => {
          const b = cells[`${t.key}.${r}`], v = st.c[`${t.key}.${r}`], good = v === truth(t, r);
          if (!v) blank++; else if (good) right++; else wrong++;
          if (r === st.row && !good) rowOK = false;
          if (!silent) { b.classList.toggle('x', !!v && !good); b.classList.toggle('k', !!v && good); }
        }));
        const n = rows.length * live.length, verdict = !ASK || st.a === ASK[2], w = !needWit || (st.row != null && isWit(st.row));
        const short = needWit && p.ask !== 'kk' && verdict && w && rowOK && !wrong; // a counterexample row alone is enough, as in Carnap
        const ok = short || (right === n && verdict && w), score = ok ? 1 : (right / n) * (ASK ? 0.6 : 1) + (ASK && verdict && right ? 0.4 : 0) * (w ? 1 : 0.5);
        const msg = ok ? (short && blank ? 'Correct. One row is enough to show it.' : 'Correct.') : wrong ? `${wrong} cell${wrong === 1 ? ' is' : 's are'} wrong, marked in red.` : ASK && st.a == null ? (blank ? 'Right so far. Fill in the rest, then answer the question under the table.' : 'The table is right. Now answer the question under it.') : ASK && !verdict ? 'The cells are right, but the answer under the table is not.' : needWit && !w ? (st.row == null ? 'Right answer. Now click the number of a row that shows it.' : `Row ${st.row + 1} doesn’t show it.`) : `Right so far. ${blank} cell${blank === 1 ? '' : 's'} still empty.`;
        return { ok, score, msg };
      },
    };
  };

  /* ---------- picking symbols ---------- */
  Ex.pick = (p, st, ctx) => {
    const mode = p.fol ? 'fol' : 'prop';
    let f = parse(p.f, mode), parts;
    if (p.ask === 'main') parts = L.toks(f, mode).map(t => ({ s: t.s, id: t.i, hot: t.k === 'op', want: t.k === 'op' && t.n === f, n: t.n }));
    else { // free occurrences get an invisible mark, then the text is cut into letters
      L.freeVars(f).forEach(v => { f = L.subst(f, v, { t: 'var', n: v + '\u200b' }); });
      const text = L.show(f), bound = new Set([...text.matchAll(/[∀∃]([a-z])/g)].map(m => m[1]));
      parts = [];
      for (const [x] of text.matchAll(/[∀∃][a-z]|[A-Z][A-Za-z]*|[a-z]\u200b?|[^A-Za-z∀∃]+/g)) {
        const want = x.includes('\u200b'), hot = want || bound.has(x), last = parts[parts.length - 1];
        if (!hot && !/^[∀∃]/.test(x) && last && last.plain) last.s += x; else parts.push({ s: x.replace('\u200b', ''), hot, want, plain: !hot && !/^[∀∃]/.test(x) });
      }
      parts.forEach((t, i) => { t.id = i; });
    }
    st.p = st.p || [];
    const btns = [];
    const el = h('div', { class: 'pick scroll' }, parts.map((t, k) => { if (!t.hot) return h('span', null, t.s); const i = t.id, b = h('button', { type: 'button', 'aria-label': `Symbol ${k + 1}: ${t.s.trim()}`, onclick: () => { st.p = p.ask === 'main' ? [i] : st.p.includes(i) ? st.p.filter(x => x !== i) : st.p.concat(i); btns.forEach(([b, j]) => press(b, st.p.includes(j))); ctx.save(); } }, t.s.trim()); press(b, st.p.includes(i)); btns.push([b, i]); return b; }));
    const want = parts.filter(t => t.want).map(t => t.id);
    return {
      el: [h('p', { class: 'q' }, p.ask === 'main' ? 'Click the main connective.' : 'Click every free occurrence of a variable.'), el],
      hints: () => [p.ask === 'main' ? 'Which connective would you work out last in a truth table? It is the one outside all the brackets.' : 'For each letter, look left for a quantifier with the same letter whose brackets still cover it. If there is one, the letter is bound.'],
      solution: () => { st.p = want; btns.forEach(([b, j]) => press(b, want.includes(j))); ctx.save(); return h('p', null, p.ask === 'main' ? 'The main connective is now selected.' : 'The free occurrences are now selected.'); },
      grade: () => { const g = st.p, ok = g.length === want.length && want.every(i => g.includes(i)); const miss = want.filter(i => !g.includes(i)).length, extra = g.length - (want.length - miss); return { ok, score: ok ? 1 : 0, msg: ok ? 'Correct.' : !g.length ? 'Nothing is selected yet.' : p.ask === 'main' ? `No. That connective only joins ${L.show(parts.find(t => t.id === g[0]).n)}, which is a part of the formula.` : [extra ? `${extra} selected letter${extra === 1 ? ' is' : 's are'} bound.` : '', miss ? `${miss} free occurrence${miss === 1 ? ' is' : 's are'} missing.` : ''].filter(Boolean).join(' ') }; },
    };
  };

  /* ---------- the proof editor ---------- */
  function editor(st, ctx, check, label) {
    const nums = h('pre', { 'aria-hidden': 'true' }), marks = h('pre', { 'aria-hidden': 'true' }), probs = h('div', { class: 'probs', 'aria-live': 'polite' }), view = h('div', { class: 'scroll' });
    const ta = h('textarea', { spellcheck: 'false', autocapitalize: 'off', autocomplete: 'off', wrap: 'off', 'aria-label': label, value: st.t });
    let last;
    const run = () => {
      st.t = ta.value;
      last = check(ta.value);
      const n = Math.max(ta.value.split('\n').length, 1), cur = ta.value.slice(0, ta.selectionStart).split('\n').length, typing = document.activeElement === ta;
      ta.style.height = Math.max(n + 1, 5) * 28 + 20 + 'px';
      clear(nums, Array.from({ length: n }, (_, i) => h('span', null, String(i + 1))));
      if (ctx.exam && !ctx.live) { clear(marks); clear(probs); } else {
        const raw = ta.value.split('\n');
        clear(marks, last.lines.map((r, i) => { const wait = r.err && typing && i + 1 === cur && !/:\s*\S/.test(raw[i]); return h('span', { class: wait ? '' : r.err ? 'x' : 'k' }, r.blank || r.sep ? '\u00a0' : wait ? '…' : r.err ? '✗' : '✓'); }));
        clear(probs, last.lines.map((r, i) => (r.err && !(typing && i + 1 === cur && !/:\s*\S/.test(raw[i])) ? h('p', null, h('b', null, `Line ${r.n}`), r.err) : r.note ? h('p', { class: 'n' }, h('b', null, `Line ${r.n}`), r.note) : null)));
      }
      clear(view, ctx.draw(last));
    };
    const put = (text, back = 0) => { ta.focus(); const a = ta.selectionStart, b = ta.selectionEnd; ta.setRangeText(text, a, b, 'end'); if (back) ta.selectionStart = ta.selectionEnd = ta.selectionStart - back; run(); ctx.save(); };
    const shift = d => { // indent or outdent the selected lines
      ta.focus();
      const v = ta.value, a = v.lastIndexOf('\n', ta.selectionStart - 1) + 1; let b = v.indexOf('\n', ta.selectionEnd); if (b < 0) b = v.length;
      const block = v.slice(a, b), out = block.split('\n').map(x => (d > 0 ? '  ' + x : x.replace(/^ {1,2}/, ''))).join('\n'), pos = ta.selectionStart;
      ta.setRangeText(out, a, b, 'preserve');
      if (!block.includes('\n')) ta.selectionStart = ta.selectionEnd = Math.max(a, pos + (out.length - block.length));
      run(); ctx.save();
    };
    ta.addEventListener('input', () => { run(); ctx.save(); });
    ta.addEventListener('blur', run);
    ta.addEventListener('focus', run);
    ta.addEventListener('keydown', e => {
      if (e.key === 'Enter' && !e.ctrlKey && !e.metaKey) { e.preventDefault(); const line = ta.value.slice(ta.value.lastIndexOf('\n', ta.selectionStart - 1) + 1, ta.selectionStart); put('\n' + (ctx.indent ? /^ */.exec(line)[0] : '')); }
      else if (e.key === 'Tab' && ctx.indent && !esc) { e.preventDefault(); shift(e.shiftKey ? -1 : 1); }
      esc = e.key === 'Escape'; // Escape, then Tab, leaves the editor
    });
    let esc = false;
    // Rule buttons finish the current line: add " :Rule " in place of any reason already there.
    const rule = r => {
      ta.focus();
      const v = ta.value, a = v.lastIndexOf('\n', ta.selectionStart - 1) + 1; let b = v.indexOf('\n', ta.selectionStart); if (b < 0) b = v.length;
      const line = v.slice(a, b), i = line.lastIndexOf(':'), out = (i < 0 ? line.trimEnd() : line.slice(0, i).trimEnd()) + ' :' + r;
      ta.setRangeText(out, a, b, 'end'); run(); ctx.save();
    };
    const set = t => { ta.value = t; run(); ctx.save(); };
    requestAnimationFrame(run); run();
    return { el: h('div', { class: 'ed' }, nums, ta, marks), probs, view, put, shift, rule, set, get last() { return last; }, ta };
  }
  const keybar = (ed, list) => h('div', { class: 'keys' }, list.map(([lab, txt, cls]) => h('button', { type: 'button', class: cls || '', onmousedown: e => e.preventDefault(), 'aria-label': `Insert ${lab}`, title: typeof txt === 'string' ? `Type ${txt.trim()}` : lab, onclick: () => (typeof txt === 'string' ? ed.put(txt) : txt(ed)) }, lab)));
  const PK = [['∧', '/\\'], ['∨', '\\/'], ['¬', '~'], ['→', '->'], ['↔', '<->'], ['⊥', '!?']], TOPK = ['⊤', '?!'], QK = [['∀', 'A'], ['∃', 'E']], SK = [['∩', '&'], ['∪', '|'], ['\\', '\\'], ['∁', "'"], ['∅', '{}'], ['𝕌', 'U']], BK = [['{x | }', ed => ed.put('{x | }', 1)], ['∈', ' in ']], NK = [['=', ' = '], ['*', '*'], ['²', '^2'], ['≠', ' != '], ['<', ' < '], ['∑', 'sum k<=n '], ['… =', '... = ']];
  Ex.keysFor = m => (m === 'set' ? SK : m === 'sb' ? [...SK, ...BK, ...PK.slice(0, 3)] : m === 'fol' ? [...PK, ...QK] : m === 'num' ? [...PK, ...QK, ...NK] : PK);
  const isSet = m => m === 'set' || m === 'sb', typed = id => id.replace('∩', '&').replace('∪', '|').replace('∁', "'").replace('𝕌', 'U').replace('∅', '{}').replace('∈', 'in');

  const eqView = (r, mode) => { const rows = r.lines.filter(l => !l.blank && l.f); return rows.length ? h('table', { class: 'nice' }, h('thead', null, h('tr', null, h('th'), h('th', null, isSet(mode) ? 'Set' : 'Formula'), h('th', null, 'Law'))), h('tbody', null, rows.map((l, i) => h('tr', { class: l.err ? 'x' : '' }, h('td', null, i ? (isSet(mode) ? '=' : '≡') : ''), h('td', null, L.show(l.f, mode)), h('td', null, i ? l.law || l.rule || '' : 'LHS'))))) : null; };
  const ndView = r => { const vis = r.lines.filter(l => !l.blank); return vis.some(l => l.f) ? h('div', { class: 'fitch' }, vis.map(l => { const bars = l.sep ? l.depth + 1 : l.depth + 1; return h('div', { class: (l.kind === 'as' ? 'as' : l.kind === 'pr' && !(r.lines[l.n] && r.lines[l.n].kind === 'pr') ? 'as' : '') + (l.err ? ' x' : '') }, h('span', { class: 'no' }, String(l.n)), h('span', { class: 'f' }, Array.from({ length: bars }, (_, i) => h('i', { class: 'bar' + (l.kind === 'as' && i === bars - 1 ? ' top' : '') })), h('span', { class: 'tx' }, l.f ? (l.more ? `… = ${L.termStr(l.f.r)}` : L.show(l.f)) : '\u00a0')), h('span', { class: 'ju' }, l.rule ? `${{ PR: 'premise', AS: 'assumption' }[l.rule] || l.rule} ${(l.cites || []).join(', ')}` : '')); })) : null; };

  Ex.eq = (p, st, ctx) => {
    const a = parse(p.a, p.mode), b = parse(p.b, p.mode), A = L.ascii(a, p.mode), sym = isSet(p.mode) ? '=' : '≡';
    if (st.t == null) st.t = `${A} :LHS\n`;
    const chk = t => L.checkEq(t, { start: a, goal: b, mode: p.mode, extra: !!p.allow || ctx.opts.extra });
    const ed = editor(st, { ...ctx, save: ctx.save, draw: r => eqView(r, p.mode) }, chk, 'Your proof');
    const next = () => { // a route from where the reader is now
      const r = ed.last, at = r.lines.filter(l => l.f && !l.err).pop(), from = at ? at.f : a, to = r.first && L.same(r.first, b) && !L.same(a, b) ? a : b;
      return { from, way: L.same(from, to) ? [] : L.solveEq(from, to, p.mode) };
    };
    ctx.all = !!p.allow; // the question itself allows the extra laws
    ctx.side = laws(p.mode, id => ed.rule(typed(id)), ctx);
    ctx.recheck = () => ed.set(ed.ta.value);
    return {
      el: [h('p', { class: 'goal' }, `Show ${L.show(a, p.mode)} ${sym} ${L.show(b, p.mode)}`), keybar(ed, isSet(p.mode) ? Ex.keysFor(p.mode) : [...PK, TOPK, ...(p.mode === 'fol' ? QK : [])]), ed.el, ed.probs, ed.view],
      hints: n => { const w = next(); if (!w.way) return [isSet(p.mode) ? 'Turn each part into {x | …} with the -def laws, use the logic laws inside the brackets, then turn it back.' : 'Get rid of → and ↔ with Cond and Bicond, push ¬ inwards with DeM, then look for LC, LT, Unit and Zero.']; if (!w.way.length) return ['You are already there.']; return n === 0 ? [`From ${L.show(w.from, p.mode)}, use ${w.way[0].law} next. About ${w.way.length} step${w.way.length === 1 ? '' : 's'} to go.`] : [`Next line: ${L.ascii(w.way[0].f, p.mode)} :${typed(w.way[0].law)}`]; },
      solution: () => { const t = P.eqSolution(p); return t ? [h('p', { class: 'dim' }, 'One way to do it. Other routes are fine too.'), h('div', { class: 'scroll' }, eqView(chk(t), p.mode)), h('div', { class: 'scroll' }, h('code', { style: 'white-space:pre;display:block' }, t))] : h('p', null, 'No short route was found automatically. Try the Hint button from your last correct line.'); },
      grade: () => { const r = ed.last, u = r.lines.filter(l => !l.blank), g = u.findIndex(l => l.err); return { ok: r.done, score: r.done ? 1 : Math.min(0.5, (g < 0 ? u.length - 1 : Math.max(0, g - 1)) * 0.12), msg: r.msg }; },
    };
  };

  function ndHint(goal, prem, num) {
    let core = goal; while (num && core.t === 'all') core = core.a;
    const neq = core.t === 'not' && core.a.t === 'eq', poly = num && (core.t === 'lt' || neq) && `${neq ? 'PolyNeq' : 'PolyLt'}, which cites no lines`;
    let deep = core; while (deep.t === 'ex') deep = deep.a;
    if (poly && prem.length && core === goal) return [`Get a line with ${neq ? '≠' : '<'} from ${poly}. Then use =E to swap in what the premise tells you.`];
    if (poly && !prem.length) return [core === goal ? `This is true by arithmetic alone. Use ${poly}.` : `Prove the claim for a new name, such as a, with ${poly}. Then use AI.`];
    if (num && goal.t === 'all' && (deep === core || (deep.t !== 'lt' && !(deep.t === 'not' && deep.a.t === 'eq')))) return [`Use Ind. The base case is ${L.show(L.subst(goal.a, goal.v, { t: 'num', n: '0' }))}. Then open a subproof that assumes the claim for k and ends with the claim for k + 1.`];
    const G = L.show(goal), out = [], sh = L.show;
    const from = { imp: () => `The goal is a conditional. Indent, assume ${sh(goal.a)} with :AS, derive ${sh(goal.b)}, then use ->I.`, and: () => `The goal is a conjunction. Prove ${sh(goal.a)} and ${sh(goal.b)} separately, then use /\\I.`, iff: () => `Make two subproofs, ${sh(goal.a)} to ${sh(goal.b)} and back again, then use <->I.`, not: () => `Assume ${sh(goal.a)}, reach ⊥ (type !?), then use ~I.`, or: () => `If you can prove one side of ${G}, use \\/I. If not, assume ¬(${G}) and aim for ⊥, then use PBC.`, all: () => `Prove the claim for a new name, such as a, then use AI.`, ex: () => `Find one named example, then use EI. If you can’t, assume ¬${G} and use PBC.` }[goal.t];
    if (prem.some(f => sh(f).includes('⊤'))) out.push('⊤ is always true, so write it on a line of its own with ?! :TI. Then see what the premise gives you with it.');
    if (prem.some(f => f.t === 'or')) out.push(`You have ${sh(prem.find(f => f.t === 'or'))}. Make one subproof for each side, both ending in the same formula, then use \\/E.`);
    if (prem.some(f => f.t === 'ex')) out.push(`You have ${sh(prem.find(f => f.t === 'ex'))}. Start a subproof that assumes it for a new name, and use EE at the end.`);
    out.push(from ? from() : goal.t === 'bot' ? 'Look for a formula and its negation, then use ~E.' : goal.t === 'top' ? '⊤ is always true. Type ?! :TI.' : `Look for a line with ${G} inside it that you can take apart. If there is none, assume ¬${G}, reach ⊥, and use PBC.`);
    return out;
  }
  Ex.nd = (p, st, ctx) => {
    const m = p.num ? 'num' : p.fol ? 'fol' : 'prop', prem = p.prem.map(x => parse(x, m)), goal = parse(p.goal, m);
    if (st.t == null) st.t = prem.map(f => `${L.ascii(f, m)} :PR\n`).join('');
    const chk = t => L.checkND(t, { prem, goal, fol: p.fol, num: p.num, no: p.no, extra: !!p.allow || ctx.opts.extra });
    const ed = editor(st, { ...ctx, indent: true, draw: ndView }, chk, 'Your proof');
    ctx.side = rules(m, id => ed.rule(id), ctx);
    ctx.recheck = () => ed.set(ed.ta.value);
    return {
      el: [h('p', { class: 'goal' }, `${prem.map(f => L.show(f)).join(', ')} ⊢ ${L.show(goal)}`.trim()), p.q && h('p', { class: 'dim' }, p.q), keybar(ed, [...PK, TOPK, ...(m === 'prop' ? [] : QK), ...(p.num ? NK : m === 'fol' ? [['=', ' = ']] : []), ['Indent', e => e.shift(1), 't'], ['Outdent', e => e.shift(-1), 't'], ['--', '--\n', 't']]), ed.el, ed.probs, ed.view],
      hints: n => { const hs = ndHint(goal, prem, p.num); if (p.sol) hs.push(`The rules used in one full proof, in order: ${[...p.sol.matchAll(/:(\S+)/g)].map(x => x[1]).filter(x => x !== 'PR').join(', ')}.`); return [hs[Math.min(n, hs.length - 1)]]; },
      solution: p.sol && (() => [h('p', { class: 'dim' }, 'One way to do it. Other proofs are fine too.'), h('div', { class: 'scroll' }, ndView(chk(p.sol))), h('div', { class: 'scroll' }, h('code', { style: 'white-space:pre;display:block' }, p.sol))]),
      grade: () => { const r = ed.last, u = r.lines.filter(l => !l.blank && !l.sep), good = u.filter(l => !l.err && l.rule !== 'PR').length; return { ok: r.done, score: r.done ? 1 : Math.min(0.5, good * 0.08), msg: r.msg }; },
    };
  };

  /* ---------- rule lists, also used on the rules page ---------- */
  Ex.ND = [
    ['∧I', '/\\I', 'ϕ, ψ ⊢ ϕ ∧ ψ', '1,2'], ['∧E', '/\\E', 'ϕ ∧ ψ ⊢ ϕ (or ψ)', '1'], ['∨I', '\\/I', 'ϕ ⊢ ϕ ∨ ψ (or ψ ∨ ϕ)', '1'], ['∨E', '\\/E', 'ϕ ∨ ψ, [ϕ … χ], [ψ … χ] ⊢ χ', '1,2-3,5-6'],
    ['→I', '->I', '[ϕ … ψ] ⊢ ϕ → ψ', '1-3'], ['→E', '->E', 'ϕ → ψ, ϕ ⊢ ψ', '1,2'], ['↔I', '<->I', '[ϕ … ψ], [ψ … ϕ] ⊢ ϕ ↔ ψ', '1-2,4-5'], ['↔E', '<->E', 'ϕ ↔ ψ, ϕ ⊢ ψ (and back)', '1,2'],
    ['¬I', '~I', '[ϕ … ⊥] ⊢ ¬ϕ', '1-3'], ['¬E', '~E', 'ϕ, ¬ϕ ⊢ ⊥', '1,2'], ['⊥E', '!?E', '⊥ ⊢ ϕ, for any ϕ (or type X)', '1'], ['⊤I', 'TI', '⊢ ⊤, with nothing to cite', ''], ['PBC', 'PBC', '[¬ϕ … ⊥] ⊢ ϕ', '1-3'], ['¬¬E', '~~E', '¬¬ϕ ⊢ ϕ', '1'], ['¬¬I', '~~I', 'ϕ ⊢ ¬¬ϕ', '1'], ['R', 'R', 'ϕ ⊢ ϕ', '1'],
  ];
  Ex.NDD = [['MT', 'MT', 'ϕ → ψ, ¬ψ ⊢ ¬ϕ', '1,2'], ['BMT', 'BMT', 'ϕ ↔ ψ, ¬ϕ ⊢ ¬ψ (and back)', '1,2'], ['NBD', 'NBD', '¬(ϕ ↔ ψ) ⊢ ¬ϕ ↔ ψ (or ϕ ↔ ¬ψ)', '1'], ['DeM', 'DeM', '¬(ϕ ∧ ψ) ⊢ ¬ϕ ∨ ¬ψ, and the other forms', '1'], ['LEM', 'LEM', '[ϕ … χ], [¬ϕ … χ] ⊢ χ', '1-2,4-5']];
  Ex.NDQ = [['∀E', 'AE', '∀x ϕ(x) ⊢ ϕ(a)', '1'], ['∀I', 'AI', 'ϕ(a) ⊢ ∀x ϕ(x), if a is arbitrary', '1'], ['∃I', 'EI', 'ϕ(a) ⊢ ∃x ϕ(x)', '1'], ['∃E', 'EE', '∃x ϕ(x), [ϕ(a) … χ] ⊢ χ, if a is new', '1,2-4'], ['=I', '=I', '⊢ a = a', ''], ['=E', '=E', 'a = b, ϕ(a) ⊢ ϕ(b)', '1,2'], ['CQ', 'CQ', '¬∀x ϕ ⊢ ∃x ¬ϕ, and the other forms', '1']];
  Ex.NDN = [['EQR', 'EQR', 't₁ = t₂ ⊢ f(t₁) = f(t₂)', '1'], ['Chain', 'Chain', 'a = b, … = c, … = d ⊢ a = d', '3-5'], ['PolyEq', 'PolyEq', 'any equation that holds by algebra (“arithmetic” on the slides)', ''], ['PolyNeq', 'PolyNeq', 'a line t₁ ≠ t₂ that is always true', ''], ['PolyLt', 'PolyLt', 'a line t₁ < t₂ that is always true', ''], ['SumZ', 'SumZ', '∑k≤0 t(k) = t(0)', ''], ['SumS', 'SumS', '∑k≤n+1 t(k) = ∑k≤n t(k) + t(n+1)', ''], ['Ind', 'Ind', 'ϕ(0), [ϕ(k) … ϕ(k+1)] ⊢ ∀n ϕ(n), if k is new', '1,2-6']];
  Ex.NDX = [['DS', 'DS', 'ϕ ∨ ψ, ¬ϕ ⊢ ψ', '1,2']];
  const rlist = (rs, use) => h('div', { class: rs.some(r => r[1].length > 7) ? 'rl wide' : 'rl' }, rs.map(([, a, d]) => h('button', { type: 'button', onmousedown: e => e.preventDefault(), onclick: () => use(a + ' ') }, h('b', null, a), h('span', null, d))));
  const allow = (what, ctx) => h('label', { style: 'display:flex;gap:10px;align-items:center;min-height:44px' }, h('input', { type: 'checkbox', checked: ctx.opts.extra, onchange: e => { ctx.opts.extra = e.target.checked; ctx.saveOpts(); if (ctx.recheck) ctx.recheck(); } }), `Allow extra ${what}`);
  function rules(mode, use, ctx) {
    return h('aside', { class: 'rules', 'aria-label': 'Rules' }, h('h2', null, 'Rules'), h('p', { class: 'dim' }, 'Click a rule to put it on the current line. [ϕ … ψ] is a subproof, cited like 2-4.'),
      h('div', { class: 'rl' }, [['PR', 'a premise, given in the question'], ['AS', 'an assumption, first line of a subproof']].map(([a, d]) => h('button', { type: 'button', onmousedown: e => e.preventDefault(), onclick: () => use(a) }, h('b', null, a), h('span', null, d)))),
      mode === 'num' && [rlist(Ex.NDN, use), h('p', { class: 'dim' }, 'Start a line with … = (type ... =) to carry on from the line above.')], mode !== 'prop' && rlist(Ex.NDQ, use), rlist(Ex.ND, use), rlist(Ex.NDD, use),
      h('details', { open: ctx.opts.extra }, h('summary', null, 'Not on your slides or sheets'), rlist(Ex.NDX, use), allow('rules', ctx)));
  }
  function laws(mode, use, ctx) {
    const row = l => h('button', { type: 'button', onmousedown: e => e.preventDefault(), title: [l.name, l.note].filter(Boolean).join('. '), onclick: () => use(l.id) }, h('b', null, l.id), (mode === 'set' || !l.form ? l.sform : l.form).map(f => h('span', null, f)));
    const all = L.lawsFor(mode), main = all.filter(l => !l.extra || ctx.all), more = all.filter(l => l.extra && !ctx.all), defs = main.filter(l => /-def$/.test(l.id));
    return h('aside', { class: 'rules', 'aria-label': 'Laws' }, h('h2', null, 'Laws'), h('p', { class: 'dim' }, `Click a law to put it on the current line. Each works in both directions, and on any part of the ${isSet(mode) ? 'expression' : 'formula'}.`),
      defs.length ? [h('div', { class: 'rl' }, defs.map(row)), h('p', { class: 'dim' }, 'Inside { x | … }, use the laws of logic:')] : null, h('div', { class: 'rl' }, main.filter(l => !defs.includes(l)).map(row)),
      more.length > 0 && h('details', { open: ctx.opts.extra }, h('summary', null, 'Not on your slides or sheets'), h('div', { class: 'rl' }, more.map(row)), allow('laws', ctx)));
  }

  /* ---------- translation ---------- */
  Ex.tr = (p, st, ctx) => {
    const see = h('p', { class: 'goal' }), id = uid();
    const upd = () => { let t = '\u00a0'; try { if (st.t) t = L.show(parse(st.t, p.mode), p.mode); } catch (e) { t = '…'; } see.textContent = t; };
    const inp = h('input', { class: 'in1', id, autocomplete: 'off', autocapitalize: 'off', spellcheck: 'false', value: st.t || '', placeholder: p.mode === 'fol' ? 'Ax(P(x) -> Q(x))' : 'P -> Q', oninput: () => { st.t = inp.value; upd(); ctx.save(); }, onkeydown: e => { if (e.key === 'Enter') { e.preventDefault(); ctx.check(); } } });
    const put = t => { inp.focus(); inp.setRangeText(t, inp.selectionStart, inp.selectionEnd, 'end'); st.t = inp.value; upd(); ctx.save(); };
    upd();
    return {
      el: [h('p', { class: 'q' }, `“${p.en}”`), h('dl', { class: 'key' }, Object.entries(p.key).map(([k, v]) => [h('dt', null, k), h('dd', null, v)])), keybar({ put }, Ex.keysFor(p.mode).filter(k => k[0] !== '⊥').concat(p.mode === 'fol' ? [['=', '=']] : [])), h('div', { class: 'fld' }, h('label', { for: id }, 'Your formula'), inp), see],
      hints: () => [p.mode === 'fol' ? '“Every” and “no” usually need → under ∀. “Some” and “there is” need ∧ under ∃. Say each part in words first, then add quantifiers from left to right.' : 'Find the connective words first. “Only if” points to the right-hand side, and “unless” means “if not”.'],
      solution: () => h('p', { class: 'goal' }, L.show(parse(p.a, p.mode), p.mode)),
      grade: () => { const g = P.gradeTr(p, st.t); return { ...g, score: g.ok ? 1 : 0 }; },
    };
  };

  /* ---------- countermodels ---------- */
  Ex.cm = (p, st, ctx) => {
    const T = p.t.map(x => parse(x, 'fol')), F = p.f.map(x => parse(x, 'fol')), sig = L.signature([...T, ...F]);
    st.v = st.v || {};
    const field = (k, lab, ph) => { const id = uid(), i = h('input', { class: 'in1', id, autocomplete: 'off', value: st.v[k] || '', placeholder: ph, oninput: () => { st.v[k] = i.value; ctx.save(); } }); return h('div', { class: 'fld' }, h('label', { for: id }, lab), i); };
    const read = () => {
      const bad = m => { throw new L.SyntaxErr(m); };
      const dom = [...new Set((st.v.dom || '').match(/\d+/g) || [])].map(Number);
      if (!dom.length) bad('The domain needs at least one number.');
      if (dom.length > 6) bad('Use at most 6 elements.');
      const m = { dom, preds: {}, consts: {} };
      for (const n in sig.preds) {
        const k = sig.preds[n], v = (st.v[n] || '').trim();
        let ts = k === 1 ? (v.match(/\d+/g) || []).map(x => [+x]) : (v.match(/[[(<][^\])>]*[\])>]/g) || []).map(x => (x.match(/\d+/g) || []).map(Number));
        if (v && !ts.length) bad(`Write ${n} as ${k === 1 ? 'a list like 0,1' : 'pairs like [0,1],[1,0]'}.`);
        ts.forEach(t => { if (t.length !== k) bad(`${n} takes ${k} elements at a time, but [${t}] has ${t.length}.`); t.forEach(x => { if (!dom.includes(x)) bad(`${x} is used for ${n} but isn’t in the domain.`); }); });
        m.preds[n] = new Set(ts.map(t => t.join(',')));
      }
      sig.consts.forEach(c => { const v = (st.v[c] || '').trim(); if (!/^\d+$/.test(v) || !dom.includes(+v)) bad(`Give ${c} a value from the domain.`); m.consts[c] = +v; });
      return m;
    };
    const xy = ['x', 'y', 'z'];
    return {
      el: [h('p', { class: 'goal' }, `${T.map(f => L.show(f, 'fol')).join(', ')} ⊬ ${F.map(f => L.show(f, 'fol')).join(', ')}`), h('p', { class: 'dim' }, `Make ${T.length === 1 ? 'the formula' : 'every formula'} on the left true and the one on the right false.`),
        h('div', { class: 'flds' }, field('dom', 'Domain', '0,1'), Object.keys(sig.preds).map(n => field(n, `${n}(${xy.slice(0, sig.preds[n])}) is true of`, sig.preds[n] === 1 ? 'for example 0 (blank means nothing)' : 'for example [0,1],[1,0]')), sig.consts.map(c => field(c, `${c} names`, 'one number')))],
      hints: () => ['Start small: one or two elements are usually enough. First make the right-hand formula false, then add only what the left-hand side needs.'],
      solution: () => { const m = L.findModel([...T, ...F], m => T.every(x => L.sat(x, m)) && F.every(x => !L.sat(x, m))); return h('p', null, `One that works: ${L.modelStr(m)}.`); },
      grade: () => { try { const m = read(), t = T.find(f => !L.sat(f, m)), f = F.find(f => L.sat(f, m)); return !t && !f ? { ok: true, score: 1, msg: 'Correct. This model shows that the argument is invalid.' } : { ok: false, score: 0, msg: [t && `${L.show(t, 'fol')} is false in your model, but it should be true.`, f && `${L.show(f, 'fol')} is true in your model, but it should be false.`].filter(Boolean).join(' ') }; } catch (e) { if (e instanceof L.SyntaxErr) return { ok: false, score: 0, msg: e.message }; throw e; } },
    };
  };

  /* ---------- typed answers ---------- */
  Ex.ans = (p, st, ctx) => {
    st.v = st.v || [];
    const rows = p.fields.map((f, i) => {
      const id = uid(), msg = h('small', { 'aria-live': 'polite' }), chain = f.kind === 'chain';
      const inp = h(chain ? 'textarea' : 'input', { id, class: chain ? '' : 'in1', rows: chain ? 5 : null, autocomplete: 'off', autocapitalize: 'off', spellcheck: 'false', value: st.v[i] || '', placeholder: { set: '{1, 2, 3}', seq: '4, 3, 2, 1', expr: `in terms of ${(f.vars || []).join(', ')}`, chain: `${f.start || ''}\n…` }[f.kind] || '', oninput: () => { st.v[i] = inp.value; row.className = 'fld'; msg.textContent = ''; ctx.save(); }, onkeydown: e => { if (e.key === 'Enter' && !chain) { e.preventDefault(); ctx.check(); } } });
      const row = h('div', { class: 'fld' }, h('label', { for: id }, f.label), inp, msg);
      return { row, msg };
    });
    return {
      el: [p.q ? h('p', { class: 'q' }, p.q) : null, beside(p, h('div', { class: 'flds' }, rows.map(r => r.row)))],
      solution: () => [h('p', null, p.sol), p.check ? null : h('p', { class: 'dim' }, p.fields.filter(f => f.kind !== 'chain').map(f => `${f.label.replace(/[:.]$/, '')}: ${f.a}`).join('\n'))],
      grade: silent => { const g = P.gradeAns(p, st.v); if (!silent) g.marks.forEach((m, i) => { rows[i].row.className = 'fld ' + (m.ok ? 'k' : m.empty ? '' : 'x'); rows[i].msg.textContent = m.msg; }); const n = g.marks.filter(m => !m.ok).length; return { ok: g.ok, score: g.score, msg: g.ok ? 'Correct.' : rows.length === 1 ? g.marks[0].msg : `${rows.length - n} of ${rows.length} right.` }; },
    };
  };
  const beside = (p, el) => (p.g || p.rel ? h('div', { class: 'split' }, p.g ? drawGraph(p.g) : drawRel(p.rel), el) : el);

  Ex.mc = (p, st, ctx) => {
    st.s = st.s || [];
    const id = uid(), want = [].concat(p.a), labs = p.opts.map((o, i) => h('label', null, h('input', { type: p.multi ? 'checkbox' : 'radio', name: id, checked: st.s.includes(i), onchange: e => { st.s = p.multi ? (e.target.checked ? st.s.concat(i) : st.s.filter(x => x !== i)) : [i]; if (st.s.length) { st.none = false; if (none) none.querySelector('input').checked = false; } plain(); ctx.save(); } }), h('span', null, o)));
    const none = p.multi && h('label', null, h('input', { type: 'checkbox', checked: st.none, onchange: e => { st.none = e.target.checked; if (st.none) { st.s = []; labs.forEach(l => { l.querySelector('input').checked = false; }); } plain(); ctx.save(); } }), h('span', null, 'None of these'));
    const plain = () => [...labs, none].forEach(l => { if (l) l.className = ''; }), blank = () => !st.s.length && !st.none;
    return {
      el: [h('p', { class: 'q' }, p.q), beside(p, h('div', { class: 'opts', role: p.multi ? 'group' : 'radiogroup', 'aria-label': 'Choices' }, labs, none))],
      solution: () => [h('p', null, `Answer: ${want.length ? want.map(i => p.opts[i]).join('; ') : 'none of them'}.`), h('p', null, p.why)],
      grade: silent => { if (blank()) return { ok: false, score: 0, msg: 'Choose an answer first.' }; const good = p.opts.map((_, i) => st.s.includes(i) === want.includes(i)), ok = good.every(Boolean), n = good.filter(x => !x).length; if (!silent) labs.forEach((l, i) => { l.className = p.multi ? (st.s.includes(i) ? (good[i] ? 'k' : 'x') : '') : st.s.includes(i) ? (good[i] ? 'k' : 'x') : ''; }); return { ok, score: ok ? 1 : p.multi ? Math.max(0, 1 - (2 * n) / p.opts.length) : 0, msg: ok ? `Correct. ${p.why}` : p.multi ? `${n} of the ${p.opts.length} choices ${n === 1 ? 'is' : 'are'} wrong. A box you should have ticked counts too.` : 'Not that one.' }; },
    };
  };

  Ex.order = (p, st, ctx) => {
    const n = p.lines.length;
    if (!st.o) { const r = Maths.rng([...p.id].reduce((a, c) => a * 31 + c.charCodeAt(0), 7)); do st.o = r.shuffle([...Array(n).keys()]); while (st.o.filter((x, i) => x === i).length > 1); }
    const ul = h('ol', { class: 'order' });
    let from = null;
    const move = (a, b) => { if (b < 0 || b >= n || a === b) return; const [x] = st.o.splice(a, 1); st.o.splice(b, 0, x); draw(); ctx.save(); };
    const draw = marks => clear(ul, st.o.map((k, i) => h('li', { draggable: 'true', class: marks ? (k === i ? 'k' : 'x') : '', ondragstart: e => { from = i; e.dataTransfer.effectAllowed = 'move'; e.currentTarget.classList.add('drag'); }, ondragend: () => draw(), ondragover: e => e.preventDefault(), ondrop: e => { e.preventDefault(); if (from != null) move(from, i); from = null; } },
      h('b', null, String(i + 1)), h('span', null, p.lines[k]), h('span', { style: 'white-space:nowrap' }, [[-1, '↑', 'up'], [1, '↓', 'down']].map(([d, t, w]) => h('button', { type: 'button', disabled: i + d < 0 || i + d >= n, 'aria-label': `Move line ${i + 1} ${w}`, onclick: () => { move(i, i + d); const b = ul.children[i + d]?.querySelectorAll('button')[d < 0 ? 0 : 1]; (b && !b.disabled ? b : ul.children[i + d]?.querySelector('button:not(:disabled)'))?.focus(); } }, t))))));
    draw();
    return {
      el: [h('p', { class: 'q' }, p.q), ul],
      hints: () => [`The proof starts with: “${p.lines[0]}”`],
      solution: () => h('ol', { class: 'order' }, p.lines.map((x, i) => h('li', { style: 'cursor:auto' }, h('b', null, String(i + 1)), h('span', null, x)))),
      grade: silent => { const good = st.o.filter((k, i) => k === i).length; if (!silent) draw(true); return { ok: good === n, score: good / n, msg: good === n ? 'Correct.' : `${good} of ${n} lines are in the right place.` }; },
    };
  };

  /* ---------- Venn diagrams ---------- */
  Ex.venn = (p, st, ctx) => {
    const f = parse(p.e, 'set'), N = L.atoms(f), n = N.length, three = n === 3, id = uid();
    const C = three ? [[165, 135], [275, 135], [220, 228]] : [[165, 170], [275, 170]], R = three ? 88 : 105, W = 440, H = 340;
    st.r = st.r || [];
    const regs = [...Array(1 << n).keys()], val = r => L.ev(f, Object.fromEntries(N.map((x, i) => [x, !!((r >> i) & 1)])));
    const name = r => { const a = N.filter((_, i) => (r >> i) & 1); return a.length ? (a.length === n ? (n === 2 ? 'Both' : 'All three') : a.join(' and ') + ' only') : 'Outside'; };
    const shapes = {}, chips = {};
    const upd = () => regs.forEach(r => { shapes[r].style.display = st.r.includes(r) ? '' : 'none'; press(chips[r], st.r.includes(r)); });
    const flip = r => { st.r = st.r.includes(r) ? st.r.filter(x => x !== r) : st.r.concat(r); upd(); ctx.save(); };
    const region = r => { let g = s('rect', { width: W, height: H, class: 'reg' }); C.forEach((_, i) => { g = s('g', (r >> i) & 1 ? { 'clip-path': `url(#${id}c${i})` } : { mask: `url(#${id}m${i})` }, g); }); return (shapes[r] = g); };
    const svg = s('svg', { class: 'g', viewBox: `0 0 ${W} ${H}`, role: 'img', 'aria-label': 'Venn diagram. Use the buttons below to shade regions.', style: 'cursor:pointer', onclick: e => { const b = svg.getBoundingClientRect(), x = ((e.clientX - b.left) / b.width) * W, y = ((e.clientY - b.top) / b.height) * H; flip(C.reduce((a, [cx, cy], i) => a | (Math.hypot(x - cx, y - cy) < R ? 1 << i : 0), 0)); } },
      s('defs', null, C.map(([x, y], i) => [s('clipPath', { id: `${id}c${i}` }, s('circle', { cx: x, cy: y, r: R })), s('mask', { id: `${id}m${i}` }, s('rect', { width: W, height: H, fill: '#fff' }), s('circle', { cx: x, cy: y, r: R, fill: '#000' }))])),
      regs.map(region), s('rect', { x: 1.5, y: 1.5, width: W - 3, height: H - 3, class: 'ring', rx: 4 }), C.map(([x, y]) => s('circle', { cx: x, cy: y, r: R, class: 'ring' })),
      N.map((x, i) => s('text', { class: 'lab', x: three ? [70, 370, 330][i] : [60, 380][i], y: three ? [70, 70, 300][i] : 80 }, x)), s('text', { class: 'lab', x: 22, y: 28 }, '𝕌'));
    const chipEl = h('div', { class: 'chips' }, regs.slice().reverse().map(r => (chips[r] = h('button', { type: 'button', onclick: () => flip(r) }, name(r)))));
    upd();
    return {
      el: [h('p', { class: 'goal' }, `Shade ${L.show(f, 'set')}`), svg, chipEl],
      hints: () => ['Take the regions one at a time. For each, decide whether something there is in A, in B and in C, then work out the expression as true or false.'],
      solution: () => { st.r = regs.filter(val); upd(); ctx.save(); return h('p', null, `The right regions are now shaded: ${st.r.map(name).join('; ') || 'none, because the set is always empty'}.`); },
      grade: () => { const bad = regs.filter(r => st.r.includes(r) !== val(r)); return { ok: !bad.length, score: bad.length ? 0 : 1, msg: !bad.length ? 'Correct.' : st.r.length ? `${bad.length} region${bad.length === 1 ? ' is' : 's are'} wrong. Check “${name(bad[0])}”.` : 'Nothing is shaded yet.' }; },
    };
  };

  Ex.matrix = (p, st, ctx) => {
    st.m = st.m || p.rows.map(() => p.cols.map(() => 0));
    const B = p.rows.map((a, i) => p.cols.map((b, j) => { const e = h('button', { type: 'button', class: 'cell', 'aria-label': `Row ${a}, column ${b}`, onclick: () => { st.m[i][j] ^= 1; show(); ctx.save(); } }); return e; }));
    const show = () => B.forEach((r, i) => r.forEach((e, j) => { e.textContent = st.m[i][j]; press(e, st.m[i][j]); e.className = 'cell'; }));
    show();
    return {
      el: [h('p', { class: 'q' }, p.q), beside(p, h('div', { class: 'scroll' }, h('table', { class: 'mx' }, h('tr', null, h('td'), p.cols.map(c => h('th', { scope: 'col' }, String(c)))), p.rows.map((a, i) => h('tr', null, h('th', { scope: 'row' }, String(a)), B[i].map(b => h('td', null, b)))))))],
      solution: () => { if (p.want) { st.m = p.want.map(r => r.slice()); show(); ctx.save(); return h('p', null, p.sol); } for (let b = 0; b < 512; b++) { const m = [0, 1, 2].map(i => [0, 1, 2].map(j => (b >> (3 * i + j)) & 1)); if (P.gradeMatrix(p, m).ok) { st.m = m; show(); ctx.save(); break; } } return h('p', null, 'The matrix above now shows one that works. ' + p.sol); },
      grade: silent => { const g = P.gradeMatrix(p, st.m); if (!silent && g.wrong) g.wrong.forEach((r, i) => r.forEach((w, j) => B[i][j].classList.toggle('x', w))); return g; },
    };
  };

  /* ---------- graphs ---------- */
  Ex.graph = (p, st, ctx) => {
    const G = Maths.Graph, host = h('div'), note = h('p', { class: 'dim', 'aria-live': 'polite' }), V = i => (p.labels ? p.labels[i] : letter(i));
    const Qs = { trail: `Trace an Eulerian ${p.closed ? 'circuit' : 'trail'}: use every edge exactly once${p.closed ? ' and end where you started' : ''}.`, ham: 'Trace a Hamiltonian cycle.', colour: 'Colour the vertices with as few colours as possible.', span: p.w ? 'Choose the edges of a minimum spanning tree.' : 'Choose the edges of a spanning tree.', topo: 'Click the vertices in a topological order: every edge must go from an earlier vertex to a later one.', iso: 'These two graphs are isomorphic. Match the vertices.' };
    const walk = /^(trail|ham|topo)$/.test(p.task);
    if (walk) st.walk = st.walk || [];
    if (p.task === 'colour') st.col = st.col || Array(p.n).fill(-1);
    if (p.task === 'span') st.pick = st.pick || [];
    if (p.task === 'build') st.es = st.es || [];
    if (p.task === 'iso') st.map = st.map || Array(p.n).fill(-1);
    let first = null;
    const E = (a, b) => (a < b ? [a, b] : [b, a]), usedBy = (a, b) => st.walk.some((v, i) => i && ((st.walk[i - 1] === a && v === b) || (st.walk[i - 1] === b && v === a)));
    const redraw = (msg, keep) => {
      const focus = keep ?? (host.contains(document.activeElement) ? document.activeElement.dataset.v : null);
      const o = { ...p, es: p.task === 'build' ? st.es : p.es };
      if (walk) { o.onv = step; o.cls = i => ((p.task === 'topo' ? st.walk.includes(i) : st.walk[st.walk.length - 1] === i) ? 'on' : ''); o.ecls = i => (p.task !== 'topo' && usedBy(...p.es[i]) ? 'on' : ''); note.textContent = msg || (st.walk.length ? `Your ${p.task === 'topo' ? 'order' : 'walk'}: ${st.walk.map(V).join(p.task === 'topo' ? ', ' : ' – ')}` : 'Click a vertex to start.'); }
      if (p.task === 'colour') { o.onv = i => { st.col[i] = st.col[i] >= 4 ? -1 : st.col[i] + 1; redraw(null, i); ctx.save(); }; o.cls = i => (st.col[i] >= 0 ? 'c' + st.col[i] : ''); o.ecls = () => ''; note.textContent = `Colours used: ${new Set(st.col.filter(c => c >= 0)).size}`; }
      if (p.task === 'span') { o.one = i => { st.pick = st.pick.includes(i) ? st.pick.filter(x => x !== i) : st.pick.concat(i); redraw(); ctx.save(); }; o.ecls = i => (st.pick.includes(i) ? 'on' : ''); note.textContent = `${st.pick.length} edge${st.pick.length === 1 ? '' : 's'} chosen${p.w ? `, total weight ${st.pick.reduce((a, i) => a + p.w[i], 0)}` : ''}.`; }
      if (p.task === 'build') { o.onv = join; o.cls = i => (first === i ? 'on' : ''); note.textContent = first != null ? `${V(first)} chosen. Click another ${p.hasse ? 'element' : 'vertex'}.` : p.hasse ? `${st.es.length} line${st.es.length === 1 ? '' : 's'} drawn.` : `Degrees now: ${G.deg(p.n, st.es).map((d, i) => `${V(i)} ${d}`).join(', ')}`; }
      clear(host, drawGraph(o));
      if (focus != null) host.querySelector(`[data-v="${focus}"]`)?.focus();
    };
    function step(i) {
      const w = st.walk, cur = w[w.length - 1];
      let m;
      if (!w.length) w.push(i);
      else if (p.task === 'topo') { if (w.includes(i)) m = `${V(i)} is already in your order. Use Undo to go back.`; else w.push(i); }
      else if (i === cur) m = 'You are already there. Use Undo to go back.';
      else if (!G.has(p.es, cur, i)) m = `There is no edge from ${V(cur)} to ${V(i)}.`;
      else if (p.task === 'trail' && usedBy(cur, i)) m = `You have already used the edge ${V(cur)}–${V(i)}.`;
      else if (p.task === 'ham' && w.includes(i) && !(i === w[0] && w.length === p.n)) m = `You have already visited ${V(i)}.`;
      else w.push(i);
      redraw(m, i); ctx.save();
    }
    function join(i) {
      if (first == null) first = i; else { if (first !== i) { const e = E(first, i); st.es = G.has(st.es, ...e) ? st.es.filter(x => x[0] !== e[0] || x[1] !== e[1]) : st.es.concat([e]); st.none = false; ctx.save(); } first = null; }
      redraw(null, i);
    }
    let extra = null;
    if (p.task === 'iso') {
      const sel = st.map.map((v, i) => { const id = uid(), e = h('select', { id, onchange: () => { st.map[i] = +e.value; ctx.save(); } }, h('option', { value: -1 }, 'choose'), st.map.map((_, j) => h('option', { value: j, selected: v === j }, String(j + 1)))); return h('label', { for: id, style: 'display:flex;gap:8px;align-items:center' }, V(i) + ' →', e); });
      clear(host, h('div', { class: 'pics' }, drawGraph(p), drawGraph({ n: p.n, es: p.fs, labels: p.es.length ? [...Array(p.n)].map((_, i) => String(i + 1)) : null, name: 'Second graph' })));
      extra = h('div', { class: 'acts' }, sel);
    } else redraw();
    if (walk) extra = h('div', { class: 'acts' }, h('button', { type: 'button', class: 'btn', onclick: () => { st.walk.pop(); redraw(); ctx.save(); } }, 'Undo'));
    const none = p.deg && h('div', { class: 'opts' }, h('label', null, h('input', { type: 'checkbox', checked: st.none, onchange: e => { st.none = e.target.checked; ctx.save(); } }), 'No such graph exists'));
    return {
      el: [h('p', { class: 'q' }, p.q || Qs[p.task]), host, note, extra, none],
      hints: () => [{ trail: p.closed ? 'Every degree is even, so you can start anywhere. Don’t cut yourself off from unused edges.' : `Start at a vertex of odd degree: ${G.odd(p.n, p.es).map(V).join(' or ')}.`, ham: 'A vertex of degree 2 forces both of its edges into the cycle. Start with those.', colour: 'Look for triangles first, because each needs three colours. If there are no odd cycles, two are enough.', span: p.w ? 'Prim’s algorithm: start at any vertex. Again and again, add the lightest edge that joins a new vertex to the ones you already have.' : 'Add edges one at a time, and skip any that would close a cycle.', topo: 'Start with a vertex that no arrow points to. Cross it out with its arrows, and repeat.', iso: 'Write down the degree of each vertex in both graphs. Matching vertices need the same degree, and neighbours with matching degrees.', build: p.deg ? 'Add up the degrees first. The total has to be even.' : p.hasse ? 'For each element, find the biggest elements below it that divide it, with nothing in between.' : p.leaves ? 'A leaf has degree 1. A tree with 6 vertices has 5 edges.' : 'Every degree must be even. Try two triangles that share a vertex.' }[p.task]],
      solution: () => {
        const say = t => h('p', null, t);
        if (p.task === 'trail') { st.walk = G.euler(p.n, p.es); redraw(); ctx.save(); return say(`One answer: ${st.walk.map(V).join(' – ')}.`); }
        if (p.task === 'ham') { st.walk = G.hamilton(p.n, p.es); redraw(); ctx.save(); return say(`One answer: ${st.walk.map(V).join(' – ')}.`); }
        if (p.task === 'colour') { st.col = G.colour(p.n, p.es, p.k); redraw(); ctx.save(); return say(`${p.k} colours are enough, as shown, and fewer are not.`); }
        if (p.task === 'span') { st.pick = p.w ? G.mst(p.n, p.es, p.w) : G.spanning(p.n, p.es).map(e => p.es.indexOf(e)); redraw(); ctx.save(); return say(p.w ? `One minimum spanning tree is now shown, with total weight ${st.pick.reduce((a, i) => a + p.w[i], 0)}.` : 'One spanning tree is now shown.'); }
        if (p.task === 'topo') { st.walk = G.topo(p.n, p.es); redraw(); ctx.save(); return say(`One answer: ${st.walk.map(V).join(', ')}.`); }
        if (p.task === 'iso') return say(`One matching: ${p.sol.map((v, i) => `${V(i)} → ${v + 1}`).join(', ')}.`);
        if (p.same) { st.es = p.same.slice(); redraw(); ctx.save(); return say(p.sol); }
        const all = []; for (let i = 0; i < p.n; i++) for (let j = i + 1; j < p.n; j++) all.push([i, j]);
        for (let b = 0; b < 1 << all.length; b++) { const es = all.filter((_, i) => (b >> i) & 1); if (P.gradeGraph(p, { es }).ok) { st.es = es; redraw(); ctx.save(); return say('One answer is now drawn.'); } }
        return say(P.gradeGraph(p, { es: [], none: true }).msg + ' So no such graph exists.');
      },
      grade: () => P.gradeGraph(p, st),
    };
  };
}
