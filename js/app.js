// Pages, navigation, saved progress, assessments, mock exam, playground and rules sheet.
{
  const L = Logic, P = Problems, PAPERS = PPapers.PAPERS, KEY = 'virtual-carnap-1';
  const $ = id => document.getElementById(id), main = $('main');
  const blank = () => ({ done: {}, tries: {}, work: {}, at: {}, opts: {}, hist: [], pg: {}, tests: {}, papers: {} });
  let S = blank();
  const load = o => { if (o && typeof o === 'object') S = Object.assign(blank(), o); };
  try { load(JSON.parse(localStorage.getItem(KEY))); } catch (e) { /* storage may be off: carry on without it */ }

  let timer, cloud = null;
  const write = () => { trim(); try { localStorage.setItem(KEY, JSON.stringify(S)); } catch (e) { /* full or blocked */ } };
  const save = () => { clearTimeout(timer); timer = setTimeout(write, 300); };
  addEventListener('pagehide', write);
  // Keep working for fixed questions, but only the latest few random ones.
  function trim() { const r = Object.keys(S.work).filter(k => k.includes('~')); r.slice(0, Math.max(0, r.length - 60)).forEach(k => delete S.work[k]); }

  /* ---------- one question on the page ---------- */
  // o: {exam, live, onDone, state}
  function mount(id, host, o = {}) {
    const p = typeof id === 'string' ? P.get(id) : id;
    const st = o.state || (S.work[p.id] = S.work[p.id] || {});
    const fb = h('div', { class: 'fb', role: 'status', hidden: true }), sol = h('div', { class: 'sol', hidden: true });
    let hints = 0;
    const say = (kind, msg) => { fb.hidden = false; fb.className = 'fb ' + kind; fb.textContent = msg; };
    const check = () => {
      if (o.exam) return;
      const g = body.grade();
      say(g.ok ? 'ok' : 'bad', g.msg);
      if (o.onDone) o.onDone(p, g);
    };
    const ctx = { exam: o.exam, live: o.live, opts: S.opts, save: () => { if (!o.exam) fb.hidden = true; if (o.changed) o.changed(); save(); }, saveOpts: save, check };
    const body = Ex[p.type](p, st, ctx);
    const again = () => { if (o.state) Object.keys(st).forEach(k => delete st[k]); else delete S.work[p.id]; save(); mount(id, host, o); };
    const ex = h('section', { class: 'ex' }, body.el,
      o.exam ? null : h('div', { class: 'acts' }, h('button', { class: 'btn go', type: 'button', onclick: check }, 'Check'),
        body.hints && h('button', { class: 'btn', type: 'button', onclick: () => { say('', body.hints(hints++).join(' ')); } }, 'Hint'),
        body.solution && h('button', { class: 'btn', type: 'button', onclick: () => { sol.replaceChildren(h('h3', null, 'Model answer'), ...[body.solution()].flat(9).filter(Boolean)); sol.hidden = false; } }, 'Show answer'),
        h('button', { class: 'btn', type: 'button', onclick: again }, 'Start again'), o.extra),
      o.exam ? null : fb, o.exam ? null : sol);
    host.className = 'side' + (ctx.side ? ' has' : '');
    host.replaceChildren(...[ex, ctx.side].filter(Boolean));
    return { p, body, st };
  }
  const record = (p, g) => {
    const t = (S.tries[p.set.id] = S.tries[p.set.id] || [0, 0]);
    t[0]++;
    if (g.ok) { t[1]++; if (!S.done[p.id]) S.done[p.id] = Date.now(); }
    save(); push(); rail();
  };

  /* ---------- topic list ---------- */
  const EXTRA = [['papers', 'Exam papers', PAPERS[0].past ? `Past paper and ${PAPERS.length - 1} like it` : `${PAPERS.length} full practice exams`], ['quiz', 'Mixed quiz', 'Every topic'], ['exam', 'Mock exam', 'Any topics, timed'], ['play', 'Playground', 'Your own formulas'], ['rules', 'Rules sheet', 'Symbols, rules, laws']];
  const best = id => { const r = S.hist.filter(x => x.k === id).map(x => +x.pc); return r.length ? Math.max(...r) : null; };
  const weekDone = w => { const ids = w.sets.flatMap(P.fixedIds); return [ids.filter(i => S.done[i]).length, ids.length]; };
  function rail() {
    const cur = PAPERS.some(p => p.id === route()) ? 'papers' : route();
    let a = 0, b = 0;
    P.WEEKS.forEach(w => { const [x, y] = weekDone(w); a += x; b += y; });
    $('total').textContent = `${a} of ${b} solved`;
    const link = (id, t, sub, n) => h('a', { href: '#' + id, 'aria-current': cur === id ? 'page' : null }, h('span', null, h('small', null, sub), h('b', null, t)), h('i', null, n || ''));
    const keep = $('weeks').scrollLeft;
    const test = t => { const b = best(t.id); return link(t.id, t.title, `${t.span}, ${t.mins} min`, S.tests[t.id] && !S.tests[t.id].end ? 'open' : b == null ? '' : b + '%'); };
    const [top, ...more] = EXTRA, papers = link(...top);
    papers.className = 'test';
    $('weeks').replaceChildren(papers, ...P.WEEKS.flatMap(w => [link(w.id, w.title, `${w.wk}, ${w.topic}`, weekDone(w).join('/')), ...P.TESTS.filter(t => t.after === w.id).map(t => { const a = test(t); a.className = 'test'; return a; })]), h('hr'), ...more.map(([id, t, s]) => link(id, t, s)));
    $('weeks').scrollLeft = keep;
  }
  const PAGES = {};
  const route = () => { const x = location.hash.slice(1); return PAGES[x] || P.WEEKS.some(w => w.id === x) ? x : S.at.page || 'w2'; };
  function show() {
    const r = route();
    S.at.page = r; save(); rail();
    clearInterval(tick);
    (PAGES[r] || (() => week(P.WEEKS.find(w => w.id === r))))();
    main.scrollTop = 0;
    const a = document.querySelector('#weeks [aria-current]');
    if (a && innerWidth <= 860) $('weeks').scrollLeft = a.offsetLeft - 16;
  }
  const page = (...kids) => main.replaceChildren(h('div', { class: 'wrap' }, ...kids));
  let tick;

  /* ---------- a week ---------- */
  function week(w) {
    let set = w.sets.find(x => x.id === S.at[w.id]) || w.sets[0];
    const tabs = h('div', { class: 'tabs', role: 'group', 'aria-label': 'Exercise types' }), about = h('p', { class: 'lead' }), nums = h('div', { class: 'nums', role: 'group', 'aria-label': 'Questions' }), host = h('div');
    const drawTabs = () => {
      tabs.replaceChildren(...w.sets.map(x => { const ids = P.fixedIds(x), n = ids.filter(i => S.done[i]).length; const b = h('button', { type: 'button', onclick: () => { set = x; S.at[w.id] = x.id; save(); drawTabs(); open(); } }, x.name, ids.length ? h('small', null, `${n}/${ids.length}`) : null); press(b, x === set); return b; }));
      const on = tabs.querySelector('[aria-pressed=true]');
      if (on) tabs.scrollLeft = on.offsetLeft - tabs.offsetLeft - 40;
    };
    const drawNums = id => {
      const ids = P.fixedIds(set);
      nums.replaceChildren(...ids.map((x, i) => { const b = h('button', { type: 'button', class: S.done[x] ? 'done' : '', 'aria-label': `Question ${i + 1}${S.done[x] ? ', solved' : ''}`, onclick: () => open(x) }, String(i + 1)); press(b, x === id); return b; }),
        set.gen ? (b => { press(b, !ids.includes(id)); return b; })(h('button', { type: 'button', class: 'rnd', onclick: () => open(P.randomId(set)) }, ids.includes(id) ? 'Random question' : 'New random question')) : '');
    };
    function open(id) {
      const ids = P.fixedIds(set), key = 'q-' + set.id;
      id = id || (S.at[key] && P.get(S.at[key]) ? S.at[key] : null) || ids.find(i => !S.done[i]) || ids[0] || P.randomId(set);
      S.at[key] = id; save();
      about.textContent = set.about;
      drawNums(id);
      const next = () => { const i = ids.indexOf(id); return i >= 0 && i + 1 < ids.length ? ids[i + 1] : set.gen ? P.randomId(set) : null; };
      const nb = h('button', { class: 'btn', type: 'button', onclick: () => { open(next()); main.scrollTop = 0; } }, 'Next question');
      nb.hidden = !next();
      mount(id, host, { extra: nb, onDone: (p, g) => { record(p, g); drawNums(id); drawTabs(); nb.classList.toggle('go', g.ok); } });
    }
    page(h('header', null, h('h1', null, w.title)), tabs, about, nums, host);
    drawTabs(); open();
  }

  /* ---------- mixed quiz ---------- */
  const allSets = weeks => P.WEEKS.filter(w => weeks.includes(w.id)).flatMap(w => w.sets);
  const allIds = P.WEEKS.map(w => w.id);
  const pickWeeks = (sel, change) => h('div', { class: 'opts row' }, P.WEEKS.map(w => h('label', null, h('input', { type: 'checkbox', checked: sel.includes(w.id), onchange: e => change(e.target.checked ? sel.concat(w.id) : sel.filter(x => x !== w.id)) }), w.title)));
  PAGES.quiz = () => {
    let sel = S.at.quiz || allIds;
    const host = h('div'), from = h('p', { class: 'dim' }), box = h('div');
    const drawBox = () => box.replaceChildren(pickWeeks(sel, x => { sel = x; S.at.quiz = x; save(); drawBox(); }));
    // Topics you get wrong, or haven't tried, come up more often.
    const pick = () => { const ss = allSets(sel.length ? sel : allIds), wt = ss.map(x => { const t = S.tries[x.id]; return !t ? 2 : 1 + 3 * (1 - t[1] / t[0]); }); let r = Math.random() * wt.reduce((a, b) => a + b, 0); return P.randomId(ss[wt.findIndex(w => (r -= w) < 0)] || ss[0]); };
    const open = id => { const p = P.get(id); S.at.quizq = id; save(); from.textContent = `${p.set.week.title}: ${p.set.name}`; const nb = h('button', { class: 'btn', type: 'button', onclick: () => { open(pick()); main.scrollTop = 0; } }, 'Next question'); mount(id, host, { extra: nb, onDone: (p, g) => { record(p, g); nb.classList.toggle('go', g.ok); } }); };
    page(h('h1', null, 'Mixed quiz'), h('p', { class: 'lead' }, 'Questions from every topic, in random order. The ones you find hard come up more often.'), h('details', null, h('summary', { style: 'min-height:36px;cursor:pointer;font-weight:600' }, 'Choose topics'), box), from, host);
    drawBox(); open(S.at.quizq && P.get(S.at.quizq) ? S.at.quizq : pick());
  };

  /* ---------- mock exam ---------- */
  // k is 'exam' for the mock exam, or the id of an assessment. Each keeps its own paper.
  const sitting = k => (k === 'exam' ? S.exam : S.tests[k]), setSitting = (k, x) => { if (k === 'exam') S.exam = x; else S.tests[k] = x; };
  PAGES.exam = () => (S.exam ? (S.exam.end ? results('exam') : sit('exam')) : setup());
  P.TESTS.forEach(t => { PAGES[t.id] = () => { const x = S.tests[t.id]; return x && x.ids.every(P.get) ? (x.end ? results(t.id) : sit(t.id)) : intro(t); }; });
  const past = (hist, all) => (hist.length ? h('div', { class: 'res' }, h('h2', null, 'Earlier results'), hist.map(x => h('div', null, h('span', null, `${new Date(+x.t).toLocaleDateString('en-GB', { day: 'numeric', month: 'short' })}${all ? `, ${+x.n} questions` : ''}`), h('span', { class: 'b' }, h('i', { style: `width:${+x.pc}%` })), h('b', null, `${+x.pc}%`)))) : null);
  const liveBox = (on, change) => h('label', { style: 'display:flex;gap:10px;align-items:center;min-height:44px' }, h('input', { type: 'checkbox', checked: on, onchange: e => change(e.target.checked) }), 'Mark proof lines as I type, as Carnap does');
  function intro(t) {
    const c = Object.assign({ live: false }, S.at.test), ws = P.WEEKS.filter(w => t.slots.some(([, ss]) => ss.some(x => P.SETS[x].week === w)));
    const start = () => { const ids = P.paper(t, S.done, S.at['last-' + t.id]); S.at['last-' + t.id] = ids; setSitting(t.id, { ids, work: ids.map(() => ({})), start: Date.now(), mins: t.mins, live: c.live, i: 0 }); save(); PAGES[t.id](); rail(); main.scrollTop = 0; };
    page(h('h1', null, t.title), h('p', { class: 'lead' }, `${t.slots.length} questions in ${t.mins} minutes, only on ${t.span.toLowerCase()}. There are no checks or hints until you hand in, and part marks count. You get a new paper each time.`),
      h('div', { class: 'form' }, h('div', null, h('h2', null, 'What it covers'), h('ol', { class: 'cover' }, t.slots.map(([x]) => h('li', null, x))), h('p', { class: 'dim' }, 'Practise first: ', ws.map((w, i) => [i ? ', ' : '', h('a', { href: '#' + w.id }, w.title.toLowerCase())]), '.')),
        liveBox(c.live, v => { c.live = v; S.at.test = c; save(); }), h('div', { class: 'acts' }, h('button', { class: 'btn go', type: 'button', onclick: start }, 'Start the assessment'))),
      past(S.hist.filter(x => x.k === t.id).slice(-8).reverse()));
  }
  function setup() {
    const c = Object.assign({ weeks: allIds, n: 10, mins: 60, live: false }, S.at.exam);
    const keep = () => { S.at.exam = c; save(); }, box = h('div'), err = h('p', { class: 'fb bad', hidden: true });
    const drawBox = () => box.replaceChildren(pickWeeks(c.weeks, x => { c.weeks = x; keep(); drawBox(); }));
    const radios = (name, k, opts) => h('fieldset', null, h('legend', null, name), h('div', { class: 'opts row' }, opts.map(([v, t]) => h('label', null, h('input', { type: 'radio', name: k, checked: c[k] === v, onchange: () => { c[k] = v; keep(); } }), t))));
    const start = () => {
      if (!c.weeks.length) { err.hidden = false; err.textContent = 'Choose at least one topic.'; return; }
      const ids = [], used = new Set(), ws = c.weeks.slice().sort(() => Math.random() - 0.5);
      for (let i = 0; ids.length < c.n && i < 400; i++) { const w = P.WEEKS.find(x => x.id === ws[i % ws.length]), pool = w.sets.filter(x => !used.has(x.id)); const st = (pool.length ? pool : w.sets)[Math.floor(Math.random() * (pool.length || w.sets.length))], id = P.randomId(st); if (!ids.includes(id)) { ids.push(id); used.add(st.id); } }
      ids.sort((a, b) => P.WEEKS.indexOf(P.get(a).set.week) - P.WEEKS.indexOf(P.get(b).set.week));
      S.exam = { ids, work: ids.map(() => ({})), start: Date.now(), mins: c.mins, live: c.live, i: 0 }; save(); PAGES.exam();
    };
    drawBox();
    page(h('h1', null, 'Mock exam'), h('p', { class: 'lead' }, 'No checking or hints until you hand in. Every question is worth the same, and part marks count.'),
      h('div', { class: 'form' }, h('fieldset', null, h('legend', null, 'Topics'), box), radios('Questions', 'n', [[6, '6'], [10, '10'], [15, '15'], [20, '20']]), radios('Time', 'mins', [[30, '30 min'], [60, '60 min'], [90, '90 min'], [120, '2 hours'], [0, 'No limit']]),
        liveBox(c.live, v => { c.live = v; keep(); }), err, h('div', { class: 'acts' }, h('button', { class: 'btn go', type: 'button', onclick: start }, 'Start the exam'))),
      past(S.hist.filter(x => !x.k).slice(-8).reverse(), true));
  }
  function sit(key) {
    const X = sitting(key), host = h('div'), clock = h('span', { class: 'clock', role: 'timer' }), nums = h('div', { class: 'nums' }), title = h('p', { class: 'dim' }), ask = h('div', { class: 'acts' });
    const mounted = {};
    const touched = i => Object.keys(X.work[i]).length > 0 && X.touched && X.touched[i];
    const drawNums = () => nums.replaceChildren(...X.ids.map((_, i) => { const b = h('button', { type: 'button', class: touched(i) ? 'done' : '', 'aria-label': `Question ${i + 1}${touched(i) ? ', started' : ''}`, onclick: () => open(i) }, String(i + 1)); press(b, i === X.i); return b; }));
    const open = i => { X.i = i; save(); const p = P.get(X.ids[i]); title.textContent = `Question ${i + 1} of ${X.ids.length}. ${p.set.week.title}: ${p.set.name}`; mounted[i] = mount(X.ids[i], host, { exam: true, live: X.live, state: X.work[i], changed: () => { X.touched = X.touched || {}; if (!X.touched[i]) { X.touched[i] = 1; drawNums(); } } }); drawNums(); foot(); main.scrollTop = 0; };
    const hand = () => {
      // Mark by rebuilding each question from its saved working.
      const tmp = h('div');
      X.marks = X.ids.map((id, i) => { try { const m = mount(id, tmp, { exam: true, live: true, state: X.work[i] }); return Math.max(0, Math.min(1, (X.touched || {})[i] ? m.body.grade(true).score : 0)); } catch (e) { console.error(e); return 0; } });
      X.end = Date.now();
      const pc = Math.round((100 * X.marks.reduce((a, b) => a + b, 0)) / X.ids.length);
      S.hist = S.hist.concat({ t: X.end, n: X.ids.length, pc, ...(key === 'exam' ? {} : { k: key }) }).slice(-60);
      X.ids.forEach((id, i) => { const p = P.get(id), t = (S.tries[p.set.id] = S.tries[p.set.id] || [0, 0]); t[0]++; if (X.marks[i] === 1) { t[1]++; if (!S.done[id]) S.done[id] = Date.now(); } });
      clearInterval(tick); write(); push(); rail(); PAGES[key](); main.scrollTop = 0;
    };
    let sure = false;
    function foot() {
      sure = false;
      const i = X.i, go = h('button', { class: 'btn', type: 'button', onclick: () => { if (!sure) { sure = true; const k = X.ids.filter((_, i) => !touched(i)).length; go.textContent = k ? `${k} not started. Hand in anyway?` : 'Hand in now?'; go.classList.add('go'); } else hand(); } }, 'Hand in');
      ask.replaceChildren(h('button', { class: 'btn', type: 'button', disabled: i === 0, onclick: () => open(i - 1) }, 'Previous'), h('button', { class: 'btn go', type: 'button', disabled: i === X.ids.length - 1, onclick: () => open(i + 1) }, 'Next'), go);
    }
    const beat = () => { const el = Math.floor((Date.now() - X.start) / 1000), left = X.mins ? X.mins * 60 - el : el; if (X.mins && left <= 0) return hand(); clock.textContent = `${Math.floor(left / 60)}:${String(left % 60).padStart(2, '0')}${X.mins ? ' left' : ''}`; };
    page(h('div', { class: 'exbar' }, h('h2', null, key === 'exam' ? 'Mock exam' : P.TESTS.find(t => t.id === key).title), nums, clock), title, host, ask);
    open(X.i || 0); beat();
    if (!X.end) tick = setInterval(beat, 1000);
  }
  function results(key) {
    const X = sitting(key), pc = Math.round((100 * X.marks.reduce((a, b) => a + b, 0)) / X.ids.length), by = new Map();
    X.ids.forEach((id, i) => { const w = P.get(id).set.week; by.set(w, (by.get(w) || []).concat(X.marks[i])); });
    const avg = a => Math.round((100 * a.reduce((x, y) => x + y, 0)) / a.length), rows = [...by].map(([w, m]) => [w, avg(m)]).sort((a, b) => a[1] - b[1]), host = h('div');
    const view = i => { nums.querySelectorAll('button').forEach((b, j) => press(b, i === j)); head.textContent = `Question ${i + 1}: ${Math.round(X.marks[i] * 100)}%. ${P.get(X.ids[i]).set.name}`; const m = mount(X.ids[i], host, { state: X.work[i] }); if ((X.touched || {})[i]) m.body.grade(); };
    const nums = h('div', { class: 'nums' }, X.ids.map((_, i) => h('button', { type: 'button', class: X.marks[i] === 1 ? 'done' : '', 'aria-label': `Question ${i + 1}, ${Math.round(X.marks[i] * 100)}%`, onclick: () => view(i) }, String(i + 1)))), head = h('h3');
    page(h('h1', null, key === 'exam' ? 'Your result' : `${P.TESTS.find(t => t.id === key).title}: your result`), h('p', { class: 'score' }, pc + '%'), h('p', { class: 'lead' }, rows[0][1] < 100 ? `Work on ${rows[0][0].title.toLowerCase()} next. It took ${Math.max(1, Math.round((X.end - X.start) / 60000))} min.` : `Full marks, in ${Math.max(1, Math.round((X.end - X.start) / 60000))} min.`),
      h('div', { class: 'res' }, rows.map(([w, a]) => h('div', null, h('a', { href: '#' + w.id, style: 'color:inherit' }, w.title), h('span', { class: 'b' }, h('i', { style: `width:${a}%` })), h('b', null, a + '%')))),
      h('div', { class: 'acts' }, h('button', { class: 'btn go', type: 'button', onclick: () => { setSitting(key, null); save(); PAGES[key](); main.scrollTop = 0; } }, key === 'exam' ? 'New exam' : 'New paper')), h('h2', null, 'Go through your answers'), nums, head, host);
    view(Math.max(0, X.marks.findIndex(m => m < 1)));
  }

  /* ---------- exam papers ---------- */
  PAGES.papers = () => page(h('h1', null, 'Exam papers'), h('p', { class: 'lead' }, PAPERS[0].past ? 'The 2024–25 past paper, and five more exams in the same shape: six questions, 86 marks, two hours.' : 'Five full practice exams. Each has six questions, 86 marks and a two-hour timer.'),
    h('div', { class: 'plist' }, PAPERS.map(p => { const b = best(p.id), x = S.papers[p.id]; return h('a', { href: '#' + p.id, class: p.past ? 'past' : null }, h('b', null, p.title), h('span', null, x && !x.end ? (x.practice ? 'Practising' : 'In progress') : b == null ? 'Not taken yet' : `Best ${b}%`)); })));
  PAPERS.forEach(p => { PAGES[p.id] = () => { const x = S.papers[p.id]; return !x ? paperIntro(p) : x.end ? paperMarked(p, x) : paperSit(p, x); }; });
  const back = () => h('p', null, h('a', { class: 'back', href: '#papers' }, 'All exam papers'));
  function paperIntro(p) {
    const c = Object.assign({ live: false }, S.at.test);
    const start = practice => { S.papers[p.id] = { work: p.qs.map(q => q.parts.map(() => ({}))), got: {}, touched: {}, start: Date.now(), mins: practice ? 0 : p.mins, practice, live: practice || c.live, i: 0 }; save(); PAGES[p.id](); rail(); main.scrollTop = 0; };
    page(back(), h('h1', null, p.title), h('p', { class: 'lead' }, `${p.about} Answer all six questions. Calculators are allowed.`),
      h('div', { class: 'form' }, h('div', null, h('h2', null, `${p.max} marks in two hours`), h('ol', { class: 'cover' }, p.qs.map(q => h('li', null, `${q.name}, ${q.max} marks`)))),
        liveBox(c.live, v => { c.live = v; S.at.test = c; save(); }), h('div', { class: 'acts' }, h('button', { class: 'btn go', type: 'button', onclick: () => start(false) }, 'Start the exam'), h('button', { class: 'btn', type: 'button', onclick: () => start(true) }, 'Practise without a timer')),
        h('p', { class: 'dim' }, 'In the exam, you see your marks when you hand in. In practice, you can check each part and see its worked answer as you go.')),
      past(S.hist.filter(x => x.k === p.id).slice(-8).reverse()));
  }
  const gradeAll = (p, X) => p.qs.map((q, i) => q.parts.map((x, j) => { try { return PPapers.gradePart(x, X.work[i][j], P.gradeField).m; } catch (e) { console.error(e); return 0; } }));
  const sum = a => a.reduce((x, y) => x + y, 0);
  function paperSit(p, X) {
    const host = h('div', { class: 'paper' }), clock = h('span', { class: 'clock', role: 'timer' }), nums = h('div', { class: 'nums' }), ask = h('div', { class: 'acts' }), n = p.qs.length;
    const begun = i => p.qs[i].parts.filter((_, j) => X.touched[`${i}.${j}`]).length;
    const drawNums = () => nums.replaceChildren(...p.qs.map((q, i) => { const b = h('button', { type: 'button', class: begun(i) === q.parts.length ? 'done' : '', 'aria-label': `Question ${i + 1}, ${begun(i)} of ${q.parts.length} parts started`, onclick: () => open(i) }, String(i + 1)); press(b, i === X.i); return b; }));
    const open = i => {
      X.i = i; save();
      const q = p.qs[i];
      host.replaceChildren(h('h2', null, `Question ${i + 1}: ${q.name} (${q.max} marks)`), Ex.stem(q), ...q.parts.map((x, j) => Ex.part(x, j, q, X.work[i][j], { mode: X.practice ? 'practice' : 'exam', live: X.live, save: () => { X.touched[`${i}.${j}`] = 1; drawNums(); save(); } }).el));
      drawNums(); foot(); main.scrollTop = 0;
    };
    const hand = () => {
      X.marks = gradeAll(p, X); X.end = Date.now();
      if (!X.practice) S.hist = S.hist.concat({ t: X.end, n, pc: Math.round((100 * sum(X.marks.map(sum))) / p.max), k: p.id }).slice(-60);
      clearInterval(tick); write(); push(); rail(); PAGES[p.id](); main.scrollTop = 0;
    };
    function foot() {
      let sure = false;
      const i = X.i, go = h('button', { class: 'btn', type: 'button', onclick: () => { if (sure) return hand(); sure = true; const k = sum(p.qs.map((q, i) => q.parts.length - begun(i))); go.textContent = k ? `${k} part${k === 1 ? '' : 's'} not started. ${X.practice ? 'Finish' : 'Hand in'} anyway?` : X.practice ? 'Finish now?' : 'Hand in now?'; go.classList.add('go'); } }, X.practice ? 'Finish and mark' : 'Hand in');
      ask.replaceChildren(h('button', { class: 'btn', type: 'button', disabled: i === 0, onclick: () => open(i - 1) }, 'Previous'), h('button', { class: 'btn go', type: 'button', disabled: i === n - 1, onclick: () => open(i + 1) }, 'Next question'), go);
    }
    const beat = () => { const left = X.mins * 60 - Math.floor((Date.now() - X.start) / 1000); if (left <= 0) return hand(); clock.textContent = `${left >= 3600 ? Math.floor(left / 3600) + ':' : ''}${String(Math.floor(left / 60) % 60).padStart(left >= 3600 ? 2 : 1, '0')}:${String(left % 60).padStart(2, '0')} left`; };
    page(back(), h('div', { class: 'exbar' }, h('h2', null, p.title), nums, X.practice ? h('span', { class: 'dim' }, 'Practice, no timer') : clock), host, ask);
    open(X.i || 0);
    if (!X.practice) { beat(); if (!X.end) tick = setInterval(beat, 1000); }
  }
  function paperMarked(p, X) {
    const tot = sum(X.marks.map(sum)), qm = X.marks.map(sum), host = h('div', { class: 'paper' }), low = p.qs.map((q, i) => i).sort((a, b) => qm[a] / p.qs[a].max - qm[b] / p.qs[b].max)[0], mins = Math.max(1, Math.round((X.end - X.start) / 60000));
    const nums = h('div', { class: 'nums' });
    const view = i => {
      const q = p.qs[i];
      nums.replaceChildren(...p.qs.map((q, j) => { const b = h('button', { type: 'button', class: qm[j] === q.max ? 'done' : '', 'aria-label': `Question ${j + 1}, ${qm[j]} of ${q.max} marks`, onclick: () => view(j) }, String(j + 1)); press(b, i === j); return b; }));
      host.replaceChildren(h('h2', null, `Question ${i + 1}: ${q.name} (${qm[i]} of ${q.max} marks)`), Ex.stem(q), ...q.parts.map((x, j) => Ex.part(x, j, q, X.work[i][j], { mode: 'marked', save() {} }).el));
    };
    page(back(), h('h1', null, `${p.title}: your result`), h('p', { class: 'score' }, String(tot), h('small', null, ` of ${p.max}`)),
      h('p', { class: 'lead' }, `That is ${Math.round((100 * tot) / p.max)}%${X.practice ? ', in practice mode' : `, in ${mins} min`}. ${tot < p.max ? `You lost the most on question ${low + 1}, ${p.qs[low].name.toLowerCase()}.` : 'Full marks.'}`),
      h('div', { class: 'res' }, p.qs.map((q, i) => h('div', null, h('span', null, `${i + 1}. ${q.name}`), h('span', { class: 'b' }, h('i', { style: `width:${(100 * qm[i]) / q.max}%` })), h('b', null, `${qm[i]}/${q.max}`)))),
      h('div', { class: 'acts' }, h('button', { class: 'btn go', type: 'button', onclick: () => { delete S.papers[p.id]; save(); PAGES[p.id](); rail(); main.scrollTop = 0; } }, 'Take it again')), h('h2', null, 'Go through your answers'), nums, host);
    view(low);
  }

  /* ---------- playground ---------- */
  // Split "P->Q, R(x,y)" on commas that are not inside brackets.
  const list = t => { const o = ['']; let d = 0; for (const c of t || '') { if ('([{'.includes(c)) d++; if (')]}'.includes(c)) d--; if ((c === ',' || c === '\n' || c === ';') && d === 0) o.push(''); else o[o.length - 1] += c; } return o.map(x => x.trim()).filter(Boolean); };
  const isNum = t => /∑|\bsum\b|[+*^]|\d/.test(t), isFol = t => /[∀∃=]|[A-Z][A-Za-z]*\s*\(\s*[a-z]\d?\s*[,)]|[AE]\s*[a-z]/.test(t);
  const TOOLS = {
    tt: { name: 'Truth table', f: [['a', 'Formulas, separated by commas', '(P -> Q) <-> (~Q -> ~P)'], ['b', 'Conclusion, if you are testing an argument (optional)', '']], go: v => {
      const prem = list(v.a), g = list(v.b); if (!prem.length) throw new L.SyntaxErr('Type at least one formula.'); if (g.length > 1) throw new L.SyntaxErr('Type one conclusion.');
      const all = [...prem, ...g].map(x => L.parse(x)); if (L.atoms(...all).length > 5) throw new L.SyntaxErr('Use at most 5 different letters.');
      return g.length ? { type: 'tt', prem, fs: g, ask: 'valid' } : { type: 'tt', fs: prem, ask: prem.length === 1 ? 'class' : prem.length === 2 && v.c !== 'sat' ? 'equiv' : 'sat' };
    } },
    eq: { name: 'Equational proof', f: [['a', 'Start from', '~(P -> (Q \\/ R))'], ['b', 'Reach', 'P /\\ (~Q /\\ ~R)']], go: v => {
      const mode = v.set ? (/\{\s*x|\bin\b|∈/.test(v.a + v.b) ? 'sb' : 'set') : isFol(v.a + v.b) ? 'fol' : 'prop', a = L.parse(v.a, mode), b = L.parse(v.b, mode), d = L.difference(a, b);
      if (d) throw new L.SyntaxErr(v.set ? 'These two sets are not always equal, so there is no proof.' : `These are not equivalent, so there is no proof. They differ when ${d.text}.`);
      return { type: 'eq', a: v.a, b: v.b, mode };
    } },
    nd: { name: 'Natural deduction', f: [['a', 'Premises, separated by commas (can be blank)', 'P -> Q, R -> S, P \\/ R'], ['b', 'Conclusion', 'Q \\/ S']], go: v => {
      const all = (v.a || '') + v.b, num = isNum(all.replace(/[a-z]\d/g, 'x')), fol = !num && isFol(all), m = num ? 'num' : fol ? 'fol' : 'prop', prem = list(v.a);
      if (num) { [...prem, v.b].forEach(x => L.parse(x, m)); return { type: 'nd', prem, goal: v.b, num }; }
      const c = L.counter(prem.map(x => L.parse(x, m)), L.parse(v.b, m));
      if (c) throw new L.SyntaxErr(`This argument is invalid, so it can’t be proved. Counterexample: ${c.text}.`);
      return { type: 'nd', prem, goal: v.b, fol };
    } },
    cm: { name: 'Countermodel', f: [['a', 'Premises, separated by commas', 'AxEy R(x,y), Ex P(x)'], ['b', 'Conclusion', 'Ex(P(x) /\\ R(x,x))']], go: v => {
      const t = list(v.a), f = list(v.b), all = [...t, ...f].map(x => L.parse(x, 'fol')); if (!f.length) throw new L.SyntaxErr('Type a conclusion.');
      const T = t.map(x => L.parse(x, 'fol')), F = f.map(x => L.parse(x, 'fol'));
      if (all.some(x => L.freeVars(x).size)) throw new L.SyntaxErr('Every variable needs a quantifier.');
      if (!L.findModel(all, m => T.every(x => L.sat(x, m)) && F.every(x => !L.sat(x, m)))) throw new L.SyntaxErr('No countermodel with up to 4 elements was found. The argument is probably valid.');
      return { type: 'cm', t, f };
    } },
  };
  PAGES.play = () => {
    let k = TOOLS[S.pg.tool] ? S.pg.tool : 'tt';
    const tabs = h('div', { class: 'tabs' }), form = h('form', { class: 'form' }), host = h('div'), err = h('div', { class: 'fb bad', hidden: true, role: 'alert' });
    const draw = () => {
      const T = TOOLS[k], v = (S.pg[k] = S.pg[k] || Object.fromEntries(T.f.map(([n, , d]) => [n, d])));
      tabs.replaceChildren(...Object.keys(TOOLS).map(x => { const b = h('button', { type: 'button', onclick: () => { k = S.pg.tool = x; save(); draw(); } }, TOOLS[x].name); press(b, x === k); return b; }));
      form.replaceChildren(...T.f.map(([n, lab]) => { const id = `pg-${k}-${n}`, i = h('input', { class: 'in1', id, autocomplete: 'off', autocapitalize: 'off', spellcheck: 'false', value: v[n] || '', oninput: () => { v[n] = i.value; save(); } }); return h('div', { class: 'fld' }, h('label', { for: id }, lab), i); }),
        k === 'eq' ? h('label', { style: 'display:flex;gap:10px;align-items:center;min-height:44px' }, h('input', { type: 'checkbox', checked: v.set, onchange: e => { v.set = e.target.checked; save(); } }), 'These are sets (use &, |, \\ and \')') : '', h('div', { class: 'acts' }, h('button', { class: 'btn go' }, 'Set it up')));
      set(false);
    };
    const set = fresh => {
      const v = S.pg[k];
      try { const p = TOOLS[k].go(v); err.hidden = true; const sig = JSON.stringify(p), w = (S.pg.work = S.pg.work || {}); if (fresh || !w[k] || w[k].sig !== sig) w[k] = { sig, st: {} }; save(); mount({ ...p, id: 'pg' }, host, { state: w[k].st }); }
      catch (e) { if (!(e instanceof L.SyntaxErr)) throw e; host.replaceChildren(); err.hidden = false; err.textContent = e.message; }
    };
    form.addEventListener('submit', e => { e.preventDefault(); set(false); });
    page(h('h1', null, 'Playground'), h('p', { class: 'lead' }, 'Type a question from your past papers or worksheets and work on it here, with the same checking.'), tabs, form, err, host);
    draw();
  };

  /* ---------- rules sheet ---------- */
  PAGES.rules = () => {
    const tbl = (head, rows) => h('div', { class: 'scroll' }, h('table', null, h('thead', null, h('tr', null, head.map(x => h('th', null, x)))), h('tbody', null, rows)));
    const code = t => h('code', null, t), nd = rs => tbl(['Rule', 'What it does', 'Example'], rs.map(([, a, d, c]) => h('tr', null, h('td', null, code(a)), h('td', { class: 'f' }, d), h('td', null, code(`:${a} ${c}`.trim())))));
    const two = (head, rows) => tbl(head, rows.map(([a, b]) => h('tr', null, h('td', null, a), h('td', null, code(b)))));
    const law = l => h('tr', null, h('td', null, code(l.id)), h('td', null, l.name, l.note && h('small', { class: 'dim', style: 'display:block' }, l.note)), h('td', { class: 'f', style: 'white-space:pre' }, (l.form || []).join('\n')), h('td', { class: 'f', style: 'white-space:pre' }, (l.sform || []).join('\n')));
    const steps = xs => h('ul', { style: 'padding-left:20px;margin:8px 0;display:grid;gap:8px' }, xs.map(x => h('li', null, x))), sample = t => h('pre', { class: 'scroll', style: 'margin:14px 0 0' }, code(t));
    const main = L.LAWS.filter(l => !l.extra && !/-def$/.test(l.id)), defs = L.LAWS.filter(l => /-def$/.test(l.id)), typed = { '∩': '&', '∪': '|', '\\': '\\', '∁': "'", '𝕌': 'U', '∅': '{}' };
    page(h('h1', null, 'Rules sheet'), h('p', { class: 'lead' }, 'The laws and rules from your lecture slides and the two MFCS reference sheets, with the same names, written the way you type them.'),
      h('div', { class: 'sheet' },
        h('div', { class: 'two' },
          h('section', null, h('h2', null, 'Typing symbols'), two(['Symbol', 'Type'], [['¬ not', '~'], ['∧ and', '/\\'], ['∨ or', '\\/'], ['→ if … then', '->'], ['↔ if and only if', '<->'], ['⊥ contradiction', '!?'], ['⊤ tautology', '?!'], ['∀x for all', 'Ax'], ['∃x there is', 'Ex'], ['∩ and ∪', '&  and  |'], ['\\ and ∁', "\\  and  '"], ['∅ and 𝕌', '{}  and  U'], ['{x | x ∈ A}', '{x | x in A}'], ['∑ with k from 0 to n', 'sum k<=n (2*k + 1)'], ['n²', 'n^2'], ['≠ not equal', '!='], ['< less than', '<']])),
          h('section', null, h('h2', null, 'Brackets'), h('p', null, 'You can leave brackets out when the order is clear. ¬, ∀ and ∃ come first, then ∧, ∨, → and ↔. So P ∧ Q → R means (P ∧ Q) → R, and P → Q → R means P → (Q → R).'),
            h('h2', { style: 'margin-top:30px' }, 'Writing a proof'), steps(['Put one formula on each line, then a colon, then the reason.', 'Premises use :PR and start at the left margin.', 'A subproof starts with an indented assumption, :AS. Step back out to end it.', 'Cite a subproof by its first and last line, like 2-4.', 'If two subproofs come one after the other, put -- between them. That line has a number too.']), sample('P \\/ Q :PR\n  P :AS\n  Q \\/ P :\\/I 2\n--\n  Q :AS\n  Q \\/ P :\\/I 5\nQ \\/ P :\\/E 1,2-3,5-6'))),
        h('section', null, h('h2', null, 'Laws for equational proofs'), h('p', { class: 'lead' }, 'Start with :LHS, then use one law on each line.'), tbl(['Law', 'Name', 'Logic', 'Sets'], main.map(law))),
        h('div', { class: 'two' },
          h('section', null, h('h2', null, 'Set-builder definitions'), tbl(['Type', 'What it does'], defs.map(l => h('tr', null, h('td', null, l.id === '∈-def' ? 'nothing' : code(typed[l.id.slice(0, -4)] + '-def')), h('td', { class: 'f', style: 'white-space:pre' }, l.sform.join('\n')))))),
          h('section', null, h('h2', null, 'A set-builder proof'), h('p', null, 'Inside { x | … } you use the laws of logic. The last step needs no reason, as on the slide.'), sample("A & U :LHS\n{x | x in A /\\ x in U} :&-def\n{x | x in A /\\ ?!} :U-def\n{x | x in A} :Unit\nA :"))),
        h('div', { class: 'two' },
          h('section', null, h('h2', null, 'Natural deduction'), nd(Ex.ND)),
          h('section', null, h('h2', null, 'Shortcut rules'), nd(Ex.NDD), h('h2', { style: 'margin-top:30px' }, 'Quantifiers and equality'), nd(Ex.NDQ))),
        h('div', { class: 'two' },
          h('section', null, h('h2', null, 'Equations and induction'), nd(Ex.NDN), steps(['Type * for times: 2*n, not 2n.', 'A line that starts with ... = carries on from the right-hand side above it.', 'Ind needs the claim for 0, then a subproof from the claim for k to the claim for k + 1, where k is new.'])),
          h('section', null, h('h2', null, 'An induction proof'), sample(P.get('indn.1').sol))),
        h('div', { class: 'two' },
          h('section', null, h('h2', null, 'Typing maths answers'), two(['You want', 'Type'], [['10 choose 3', 'C(10,3)  or  10!/(3!*7!)'], ['3-permutations of 10', 'P(10,3)  or  10*9*8'], ['Powers', '2^10'], ['A set, a set of sets', '{1,2,3}  and  {{1},{1,2}}'], ['The empty set', '{}'], ['A relation', '{(1,2),(2,3)}'], ['A degree sequence', '4, 3, 3, 2'], ['An expression in k', 'k(k+1)/2 + (k+1)']])),
          h('section', null, h('h2', null, 'Not on your slides or sheets'), h('p', null, 'These are switched off. You can allow them in the panel beside a proof, but don’t count on them in the exam.'), nd(Ex.NDX), tbl(['Law', 'Example'], L.LAWS.filter(l => l.extra).map(l => h('tr', null, h('td', null, code(l.id)), h('td', { class: 'f' }, l.form[0]))))))));
  };

  /* ---------- progress that follows you between devices, where the viewer offers it ---------- */
  let pushT;
  const snapshot = () => ({ done: S.done, tries: S.tries, hist: S.hist, t: Date.now() });
  function push() { if (!cloud) return; clearTimeout(pushT); pushT = setTimeout(() => cloud.set(snapshot()).catch(() => {}), 2500); }
  function merge(d) {
    const num = x => typeof x === 'number' && isFinite(x);
    for (const k in d.done || {}) if (num(d.done[k]) && P.get(k)) S.done[k] = Math.min(S.done[k] || Infinity, d.done[k]);
    for (const k in d.tries || {}) if (P.SETS[k] && Array.isArray(d.tries[k]) && d.tries[k].every(num) && d.tries[k][0] > (S.tries[k] || [0])[0]) S.tries[k] = d.tries[k].slice(0, 2);
    const seen = new Set(S.hist.map(x => x.t));
    S.hist = S.hist.concat((d.hist || []).filter(x => num(x.t) && num(x.n) && num(x.pc) && !seen.has(x.t)).map(x => ({ t: x.t, n: x.n, pc: x.pc, ...(P.TESTS.concat(PAPERS).some(t => t.id === x.k) ? { k: x.k } : {}) }))).sort((a, b) => a.t - b.t).slice(-60);
  }
  async function connect() {
    const C = window.claude;
    if (!C || !C.use) return;
    C.use('desktop').then(async d => {
      if (!d || !d.install) return;
      const b = $('install'), st = await d.install.state();
      if (st === 'available') { b.hidden = false; b.onclick = () => d.install.request(); }
    }).catch(() => {});
    try {
      const [db, user] = await Promise.all([C.use('db'), C.use('user')]);
      const id = db && user && (await user.id());
      if (!id) return;
      const ref = db.doc(`data/users/${id}/progress`), snap = await ref.get();
      if (snap.metadata && snap.metadata.fromCache && !snap.exists) return; // no real answer yet, so don't overwrite
      if (snap.exists) { merge(snap.data()); write(); rail(); }
      cloud = ref; push();
    } catch (e) { /* progress stays in this browser */ }
  }

  addEventListener('hashchange', show);
  const hot = window.claude && window.claude.hot;
  if (hot && hot.snapshot) hot.snapshot(() => S);
  const boot = d => { if (d && d.done) load(d); show(); connect(); };
  if (hot && hot.ready) hot.ready(boot); else boot(hot && hot.data);
}
