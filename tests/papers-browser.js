// Paste into the running app's console, or await runPapers(['x1']). Answers whole papers through the page itself and reads the result.
// It replaces any paper in progress, so save your own work first.
async function runPapers(ids = PPapers.PAPERS.map(p => p.id), wrong = false) {
  const wait = ms => new Promise(r => setTimeout(r, ms)), $$ = (s, e = document) => [...e.querySelectorAll(s)], btn = t => $$('main .btn').find(b => b.textContent.startsWith(t)), out = {};
  const type = (el, v) => { el.value = v; el.dispatchEvent(new Event('input', { bubbles: true })); };
  for (const id of ids) {
    const p = PPapers.PAPERS.find(x => x.id === id);
    location.hash = 'papers'; await wait(60); location.hash = id; await wait(60);
    if (btn('Take it again')) { btn('Take it again').click(); await wait(30); }
    if (btn('Start the exam')) { btn('Start the exam').click(); await wait(30); }
    for (let i = 0; i < p.qs.length; i++) {
      $$('.exbar .nums button')[i].click(); await wait(20);
      p.qs[i].parts.forEach((x, j) => {
        const el = $$('.part')[j], hit = s => el.querySelector(s).dispatchEvent(new MouseEvent('click', { bubbles: true }));
        if (wrong && j === 0) return;
        if (x.k === 'let') x.a.forEach(a => $$('.chips button', el)[a].click());
        if (x.k === 'eq') type(el.querySelector('textarea'), x.p.sol);
        if (x.k === 'ind') $$('input, textarea', el).forEach((f, n) => type(f, x.p.fields[n].kind === 'chain' ? x.p.chainSol.join('\n') : String(x.p.fields[n].a)));
        if (x.k === 'work') type(el.querySelector('input'), `${x.a}*1 = ${x.a}`);
        if (x.k === 'expr') $$('input', el).forEach((f, n) => type(f, x.fields[n].a));
        if (x.k === 'sketch') x.a.forEach((es, k) => { $$('.btn', el).pop().click(); es.forEach(([a, b]) => { hit(`[data-k="${k}"] [data-v="${b}"]`); hit(`[data-k="${k}"] [data-v="${a}"]`); }); });
        if (x.k === 'arrows') x.a.forEach(([a, b]) => { hit(`[data-v="${a}"]`); hit(`[data-v="${b}"]`); });
        if (x.k === 'mats') { const c = $$('.cell', el), want = x.fields.flatMap(f => f.a.flat()); c.forEach((b, n) => { if (want[n]) b.click(); }); }
      });
    }
    btn('Hand in').click(); await wait(20); btn(wrong ? '6 parts' : 'Hand in now').click(); await wait(80);
    out[id] = document.querySelector('.score').textContent + ' | ' + $$('.res b').slice(0, 6).map(b => b.textContent).join(' ');
    for (let i = 0; i < 6; i++) { $$('main .wrap > .nums button')[i].click(); await wait(20); const bad = $$('.pres.x').length; if (bad && !wrong) out[id] += ` Q${i + 1}: ${bad} parts not full`; }
  }
  return out;
}
