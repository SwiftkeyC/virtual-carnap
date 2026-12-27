// Paste into the console of the running app: builds every question, shows its answer, and checks that it is marked right.
(() => {
  const out = { n: 0, bad: [], byType: {} }, box = document.createElement('div'); document.body.append(box);
  const junk = /undefined|NaN|\[object/, quiet = () => ({ opts: {}, save() {}, saveOpts() {}, check() {} });
  const ids = Problems.WEEKS.flatMap(w => w.sets).flatMap(x => Problems.fixedIds(x).concat(x.gen ? Array.from({ length: 12 }, (_, i) => `${x.id}~${7000 + i}`) : []));
  for (const id of ids) try {
    const p = Problems.get(id), ctx = quiet(), e = Ex[p.type](p, {}, ctx);
    box.replaceChildren(...[e.el].flat(9).filter(Boolean), ...(ctx.side ? [ctx.side] : []));
    const g0 = e.grade();
    if (g0.ok) out.bad.push([id, 'blank marked right']);
    if (!(g0.score >= 0 && g0.score <= 1) || !g0.msg) out.bad.push([id, 'blank grade ' + JSON.stringify(g0)]);
    if (e.hints) for (let i = 0; i < 3; i++) { const t = e.hints(i).join(''); if (!t || junk.test(t)) out.bad.push([id, 'hint ' + t]); }
    box.append(...[e.solution()].flat(9).filter(Boolean));
    if (junk.test(box.textContent)) out.bad.push([id, 'junk ' + box.textContent.match(/.{0,30}(undefined|NaN|\[object).{0,20}/)[0]]);
    const typed = { eq: () => ({ t: Problems.eqSolution(p) }), nd: () => ({ t: p.sol }), tr: () => ({ t: p.a }), ans: () => ({ v: p.fields.map(f => (f.kind === 'chain' ? p.chainSol.join('\n') : String(f.a))) }), mc: () => ({ s: [].concat(p.a), none: p.multi && !p.a.length }), order: () => ({ o: p.lines.map((_, i) => i) }) }[p.type];
    const st = typed ? typed() : p.task === 'iso' ? { map: p.sol } : p.deg && !Problems.graphical(p.deg) ? { es: [], none: true } : null;
    const g = p.type === 'cm' ? null : (st ? Ex[p.type](p, st, quiet()) : e).grade();
    if (g && (!g.ok || g.score !== 1)) out.bad.push([id, 'right answer marked wrong: ' + g.msg]);
    out.n++; out.byType[p.type] = (out.byType[p.type] || 0) + 1;
  } catch (err) { out.bad.push([id, String(err), (err.stack || '').split('\n')[1]]); }
  box.remove(); return out;
})()
