// The parts of an exam paper. Ex.part draws one part and keeps the reader's work in st; PPapers.gradePart marks it.
{
  const PP = PPapers, L = PP.LET, roman = i => ['i', 'ii', 'iii', 'iv', 'v', 'vi', 'vii', 'viii', 'ix'][i];
  const SQ = [[105, 85], [335, 85], [335, 255], [105, 255]]; // A top left, then clockwise
  const SMALL = { 3: [[220, 60], [365, 275], [75, 275]], 4: [[80, 70], [360, 70], [360, 270], [80, 270]] };
  const grid = (rows, X, cell) => h('table', { class: 'mx small' }, X && h('tr', null, h('td'), X.map(c => h('th', { scope: 'col' }, String(c)))), rows.map((r, i) => h('tr', null, X && h('th', { scope: 'row' }, String(X[i])), r.map((v, j) => h('td', null, cell ? cell(v, i, j) : String(v))))));
  const mat = ([name, rows], X) => h('figure', { class: 'mat' }, h('figcaption', null, name), grid(rows, X));

  // What stands above the parts: the topic, the letters, the figure and the matrices.
  Ex.stem = q => h('div', { class: 'stem' }, h('p', { class: 'q' }, q.about), q.translate && h('p', { class: 'dim' }, q.translate),
    q.key && h('dl', { class: 'key' }, q.key.flatMap(([a, b]) => [h('dt', null, a), h('dd', null, b)])),
    q.fig && h('figure', { class: 'fig' }, drawGraph(q.fig), h('figcaption', null, 'Figure 1')),
    q.mats && h('div', { class: 'pics' }, q.mats.map(m => mat(m))), q.note && h('p', { class: 'dim' }, q.note));

  // o.mode: exam (no marks shown), practice (check each part), marked (read only, with the answers)
  const W = {};
  W.let = (p, q, st, o) => {
    st.s = st.s || [];
    const bs = q.opts.map((t, i) => h('button', { type: 'button', onclick: () => { st.s = st.s.includes(i) ? st.s.filter(x => x !== i) : q.multi ? st.s.concat(i).sort() : [i]; draw(); o.save(); } }, h('b', null, `(${L[i]})`), ' ', h('span', { class: 'math' }, t)));
    const draw = () => bs.forEach((b, i) => { b.className = ''; press(b, st.s.includes(i)); });
    draw();
    return { el: h('div', { class: 'chips', role: 'group', 'aria-label': q.multi ? 'Choose every letter that applies' : 'Choose one letter' }, bs), show: () => bs.forEach((b, i) => { b.className = st.s.includes(i) ? (p.a.includes(i) ? 'k' : 'x') : ''; }),
      answer: () => h('p', null, 'Answer: ', p.a.map((i, j) => [j ? ', ' : '', h('b', null, `(${L[i]}) `), h('span', { class: 'math' }, q.opts[i])]), '.') };
  };
  W.eq = (p, q, st, o) => {
    const ctx = { exam: o.mode === 'exam', live: o.live, opts: {}, save: o.save, saveOpts() {}, check() {} }, b = Ex.eq(p.p, st, ctx);
    return { el: [b.el, o.mode === 'marked' ? null : h('details', { class: 'lawbox' }, h('summary', null, 'Laws'), ctx.side)], show() {}, answer: b.solution, hints: b.hints };
  };
  W.ind = (p, q, st, o) => { const b = Ex.ans({ ...p.p, q: '' }, st, { save: o.save, check() {} }); return { el: b.el, show: () => b.grade(), answer: b.solution }; };
  const field = (st, i, label, ph, o) => {
    const id = uid(), msg = h('small', { 'aria-live': 'polite' }), inp = h('input', { id, class: 'in1', autocomplete: 'off', autocapitalize: 'off', spellcheck: 'false', placeholder: ph, value: st.v[i] || '', oninput: () => { st.v[i] = inp.value; row.className = 'fld'; msg.textContent = ''; o.save(); } }), row = h('div', { class: 'fld' }, h('label', { for: id }, label), inp, msg);
    return { row, mark: f => { row.className = 'fld ' + (f.ok ? 'k' : f.empty ? '' : 'x'); msg.textContent = f.msg; } };
  };
  W.work = (p, q, st, o) => {
    const box = { v: [st.v] }, f = field(box, 0, 'Your working and answer', '5*4 = 20', { save: () => { st.v = box.v[0]; o.save(); } });
    return { el: h('div', { class: 'flds' }, f.row), show: g => { f.row.className = 'fld ' + (g.ok ? 'k' : g.empty ? '' : 'x'); }, answer: () => null };
  };
  W.expr = (p, q, st, o) => {
    st.v = st.v || [];
    const fs = p.fields.map((f, i) => field(st, i, f.label, 'in terms of x, like (x+1)^2', o));
    return { el: h('div', { class: 'flds' }, fs.map(f => f.row)), show: g => g.fields.forEach((f, i) => fs[i].mark(f)), answer: () => p.fields.map(f => h('p', { class: 'math' }, `${f.label} ${f.how.split(' = ').pop()}`)) };
  };
  W.sketch = (p, q, st, o) => {
    st.gs = st.gs || [];
    const host = h('div', { class: 'pics' }), add = h('button', { type: 'button', class: 'btn', onclick: () => { st.gs.push([]); draw(); o.save(); } }), ro = o.mode === 'marked';
    let pick = null, marks = [];
    const draw = foc => {
      host.replaceChildren(...st.gs.map((es, k) => {
        const onv = ro ? null : i => {
          if (!pick || pick[0] !== k) pick = [k, i]; else { const a = Math.min(pick[1], i), b = Math.max(pick[1], i); pick = null; if (a !== b) { st.gs[k] = Maths.Graph.has(es, a, b) ? es.filter(e => e[0] !== a || e[1] !== b) : es.concat([[a, b]]); o.save(); } }
          marks = []; draw([k, i]);
        };
        return h('div', { class: 'mini' + (marks[k] ? ' x' : ''), 'data-k': k }, drawGraph({ n: p.n, es, pos: SMALL[p.n], onv, cls: i => (pick && pick[0] === k && pick[1] === i ? 'on' : ''), name: `Graph ${k + 1}` }),
          h('div', null, h('span', null, `Graph ${k + 1}`), ro ? null : h('button', { type: 'button', class: 'plain', 'aria-label': `Remove graph ${k + 1}`, onclick: () => { st.gs.splice(k, 1); pick = null; marks = []; draw(); o.save(); } }, 'Remove')), marks[k] ? h('small', null, marks[k]) : null);
      }));
      add.textContent = st.gs.length ? 'Add another graph' : 'Add a graph'; add.disabled = st.gs.length >= 12;
      if (foc) host.querySelector(`[data-k="${foc[0]}"] [data-v="${foc[1]}"]`)?.focus();
    };
    draw();
    return { el: [ro ? null : h('p', { class: 'dim' }, 'A new graph starts with no edges. Click two vertices to join them, and again to take the edge away.'), host, ro ? null : h('div', { class: 'acts' }, add)], show: g => { marks = g.marks || []; draw(); }, answer: () => [h('p', null, `There are ${p.a.length}:`), h('div', { class: 'pics' }, p.a.map((es, i) => h('div', { class: 'mini' }, drawGraph({ n: p.n, es, pos: SMALL[p.n], name: `Answer ${i + 1}` }))))] };
  };
  W.arrows = (p, q, st, o) => {
    st.es = st.es || [];
    const host = h('div'), note = h('p', { class: 'dim', 'aria-live': 'polite' }), ro = o.mode === 'marked';
    let from = null;
    const draw = foc => {
      host.replaceChildren(drawRel({ X: p.X, R: st.es, pos: SQ, mark: from ? [from] : [], onv: ro ? null : a => {
        if (!from) from = a; else { st.es = Maths.Rel.has(st.es, from, a) ? st.es.filter(e => e[0] !== from || e[1] !== a) : st.es.concat([[from, a]]); from = null; o.save(); }
        draw(a);
      } }));
      note.textContent = ro ? '' : from ? `From ${from}. Click where the arrow goes, or ${from} again for a loop.` : 'Click where an arrow starts, then where it ends. Repeat it to take the arrow away.';
      if (foc) host.querySelector(`[data-v="${foc}"]`)?.focus();
    };
    draw();
    return { el: [host, note], show() {}, answer: () => drawRel({ X: p.X, R: p.a, pos: SQ, hot: p.extra || [] }) };
  };
  W.mats = (p, q, st, o) => {
    st.ms = st.ms || p.fields.map(f => f.a.map(r => r.map(() => 0)));
    const cells = p.fields.map(() => []), one = (f, k) => h('figure', { class: 'mat' }, h('figcaption', null, f.label), grid(f.a, p.X, (_, i, j) => {
      const b = h('button', { type: 'button', class: 'cell', 'aria-label': `${f.label}, row ${p.X[i]}, column ${p.X[j]}: ${st.ms[k][i][j]}`, onclick: () => { st.ms[k][i][j] ^= 1; b.textContent = st.ms[k][i][j]; b.className = 'cell'; press(b, st.ms[k][i][j]); b.setAttribute('aria-label', `${f.label}, row ${p.X[i]}, column ${p.X[j]}: ${st.ms[k][i][j]}`); o.save(); } }, String(st.ms[k][i][j]));
      press(b, st.ms[k][i][j]); (cells[k][i] = cells[k][i] || [])[j] = b;
      return b;
    }));
    return { el: [o.mode === 'marked' ? null : h('p', { class: 'dim' }, 'Click a cell to switch it between 0 and 1.'), h('div', { class: 'pics' }, p.fields.map(one))], show: g => (g.wrong || []).forEach((w, k) => w.forEach((r, i) => r.forEach((x, j) => cells[k][i][j].classList.toggle('x', x)))), answer: () => h('div', { class: 'pics' }, p.fields.map(f => mat([f.label, f.a], p.X))) };
  };

  Ex.part = (p, i, q, st, o) => {
    const res = h('div', { class: 'pres', role: 'status', hidden: true }), ans = h('div', { class: 'sol', hidden: true });
    const w = W[p.k](p, q, st, { ...o, save: () => { res.hidden = true; o.save(i); } });
    const grade = () => PP.gradePart(p, st, Problems.gradeField);
    const reveal = () => { const a = [w.answer()].flat(9).filter(Boolean); ans.replaceChildren(h('h3', null, 'Worked answer'), ...a, ...(p.why ? [h('p', null, p.why)] : [])); ans.hidden = false; };
    const show = () => { const g = grade(); w.show(g); res.hidden = false; res.className = 'pres ' + (g.ok ? 'k' : 'x'); res.replaceChildren(h('b', null, `${g.m} of ${g.max}`), h('span', null, g.msg)); if (o.checked) o.checked(i, g); return g; };
    const work = o.mode === 'marked' ? h('fieldset', { disabled: true }, w.el) : h('div', { class: 'pwork' }, w.el);
    const el = h('section', { class: 'part', 'aria-label': `Part ${roman(i)}` },
      p.before && h('div', { class: 'before' }, h('p', { class: 'q' }, p.before.t), p.before.mats.map(m => mat(m, p.X))),
      h('div', { class: 'ask' }, h('b', null, `(${roman(i)})`), h('p', null, p.t), h('span', { class: 'mk' }, `${p.max} mark${p.max === 1 ? '' : 's'}`)), work,
      o.mode === 'practice' && h('div', { class: 'acts' }, h('button', { type: 'button', class: 'btn', onclick: show }, 'Check'), h('button', { type: 'button', class: 'btn', onclick: () => { if (ans.hidden) reveal(); else ans.hidden = true; } }, 'Worked answer')),
      res, ans);
    if (o.mode === 'marked') { show(); reveal(); }
    return { el, show };
  };
}
