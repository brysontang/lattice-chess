/**
 * The one-way controller (docs/PSPACE-PLAN.md, "The one-way controller"): a pair of White's
 * variables, a_i ("x_i set true") and b_i ("x_i set false"), that can never both be set.
 *
 *   node scripts/gadgets/paired.mjs     # check it with the JS engine
 *
 * Two white flip pawns stand diagonally below one black target on s. Setting a_i is the left pawn
 * taking it, setting b_i the right one; then the other pawn has nothing left to take. Each variable
 * keeps a merged controller (controller.mjs): a black queen Q with two exits and a white queen C
 * with one, both attacking a clock square E.
 * - Q's exit for "true" is the square its pawn guards from home besides s: safe once that pawn has
 *   gone. Q's exit for "false" is a square a pawn on s guards: safe only while neither pawn has
 *   moved. In `encode`'s terms a pair's negative literals only occur together ("x_i unset"), so
 *   that is all the false literal needs.
 * - C's exit is its pawn's home square, which the pawn leaves when it takes the target.
 * Black pawns right above the flip pawns (the lids) hold the target in place. Once a flip pawn has
 * gone, its lid may push into the empty square; C then leaves by taking it there.
 * The walls were found with z3 (scripts/design/paired_controller.py) and are symmetric.
 */
import { pathToFileURL } from 'node:url';
import { legal, variant } from './controller.mjs';
import { cleanCapture } from './crossing.mjs';

const key = ([x, y]) => `${x},${y}`;
const sqOf = (s) => s.split(',').map(Number);
const parseMove = (m) => {
  const mm = m.match(/^([A-Z])(\d+,\d+)([-x])(\d+,\d+)$/);
  return { from: mm[2], cap: mm[3] === 'x', to: mm[4] };
};

// The move a-b lands on, or slides through, one of the squares in sqs ("x,y" strings).
function via(a, b, sqs) {
  if (sqs.includes(b)) return true;
  const [ax, ay] = sqOf(a), [bx, by] = sqOf(b);
  const dx = bx - ax, dy = by - ay;
  if (dx && dy && Math.abs(dx) !== Math.abs(dy)) return false;
  const n = Math.max(Math.abs(dx), Math.abs(dy));
  for (let i = 1; i < n; i++) if (sqs.includes(`${ax + i * Math.sign(dx)},${ay + i * Math.sign(dy)}`)) return true;
  return false;
}

/**
 * Engine check of a one-way controller. `L` holds, as "x,y" strings: s (the target), and for each
 * variable v of 'a', 'b': p0 (its pawn's home), eT, eF (its Q's exits), h (Q's home), c (C's
 * home), E (the clock square) and lid (the black pawn above p0, if it may push), as L.a.p0 and so
 * on. With lids, the states "v set, lid in" are checked like "v set". Options as for checkMerged in
 * controller.mjs: `relaxed` lets other pieces move into or through squares the queens vacated,
 * `captures` lets a queen at home capture a wall piece if that loses it. A queen that strays must
 * be lost at once; with `clean: false` a capture the other side can answer is only noted.
 * Returns the list of failures, with `notes`.
 */
export function checkPaired(rows, L, { relaxed = true, captures = true, clean: needClean = false } = {}) {
  const errs = [];
  errs.notes = [];
  const fail = (m) => errs.push(m);
  const moves = (over, turn) => legal(variant(rows, over), turn).map(parseMove);
  const clean = (over, turn, sq) => cleanCapture(variant(rows, over), turn, sq);
  const capOn = (over, turn, sq) => moves(over, turn).some(m => m.cap && m.to === sq);
  const lost = (over, turn, sq, what) => {
    if (clean(over, turn, sq)) return;
    if (!needClean && capOn(over, turn, sq)) errs.notes.push(`${what}: captured, but the capture can be answered`);
    else fail(`${what} is not lost at once`);
  };
  const { s } = L;
  const vars = ['a', 'b'];
  const other = (v) => (v === 'a' ? 'b' : 'a');
  // name, overrides, the variable set, and the lid push Black may make there
  const states = [
    { name: 'unset', st: {}, setv: null },
    ...vars.map(v => ({ name: `${v} set`, st: { [L[v].p0]: '.', [s]: 'P' }, setv: v, push: L[v].lid ? `${L[v].lid}-${L[v].p0}` : null })),
    ...vars.filter(v => L[v].lid).map(v => ({ name: `${v} set, lid in`, st: { [L[v].p0]: 'p', [s]: 'P', [L[v].lid]: '.' }, setv: v })),
  ];
  const withQ = (st, v, q) => ({ ...st, [L[v].h]: '.', ...(q ? { [q]: 'q' } : {}) });
  const withC = (st, v, cc) => ({ ...st, [L[v].c]: '.', ...(cc ? { [cc]: 'Q' } : {}) });
  const pushOk = (S, m) => S.push && `${m.from}-${m.to}` === S.push && !m.cap;
  for (const S of states) {
    const { name, st, setv } = S;
    const pawns = [setv === 'a' ? s : L.a.p0, setv === 'b' ? s : L.b.p0];
    const flips = setv === null ? [`${L.a.p0}-${s}`, `${L.b.p0}-${s}`] : [];
    // home, Black to move: only the Q's move (and the lid's push)
    const bm = moves(st, 'b');
    for (const m of bm) {
      if (pushOk(S, m)) continue;
      const v = vars.find(u => L[u].h === m.from);
      if (!v || (m.cap && !captures)) { fail(`${name}, home: Black ${m.from}${m.cap ? 'x' : '-'}${m.to}`); continue; }
      const safe = setv === null ? L[v].eF : setv === v ? L[v].eT : null;
      if (m.to !== safe) lost(withQ(st, v, m.to), 'w', m.to, `${name}, home: Q${v} on ${m.to}`);
    }
    if (S.push && !bm.some(m => pushOk(S, m))) errs.notes.push(`${name}: the lid cannot push`);
    for (const v of vars) for (const t of [L[v].eT, L[v].eF, L[v].E]) if (!bm.some(m => m.from === L[v].h && m.to === t)) fail(`${name}, home: Q${v} cannot reach ${t}`);
    // home, White to move: only the C's, and the flips while unset
    const wm = moves(st, 'w');
    for (const m of wm) {
      if (pawns.includes(m.from)) { if (!flips.includes(`${m.from}-${m.to}`)) fail(`${name}, home: pawn ${m.from}${m.cap ? 'x' : '-'}${m.to}`); continue; }
      const v = vars.find(u => L[u].c === m.from);
      const exit = setv === v && m.to === L[v].p0;
      if (!v || (m.cap && !captures && !exit)) { fail(`${name}, home: White ${m.from}${m.cap ? 'x' : '-'}${m.to}`); continue; }
      if (!exit) lost(withC(st, v, m.to), 'b', m.to, `${name}, home: C${v} on ${m.to}`);
    }
    for (const f of flips) if (!wm.some(m => `${m.from}-${m.to}` === f)) fail(`${name}, home: no flip ${f}`);
    for (const v of vars) {
      if (!wm.some(m => m.from === L[v].c && m.to === L[v].E)) fail(`${name}, home: C${v} cannot reach E`);
      if (setv === v && !wm.some(m => m.from === L[v].c && m.to === L[v].p0)) fail(`${name}: C${v} cannot leave by its pawn's square`);
    }
    for (const v of vars) {
      const safe = setv === null ? [L[v].eF] : setv === v ? [L[v].eT] : [];
      // a queen on a guarded exit is lost
      for (const g of [L[v].eT, L[v].eF]) if (!safe.includes(g)) lost(withQ(st, v, g), 'w', g, `${name}: Q${v} on the guarded exit ${g}`);
      for (const e of safe) {
        // Q on its safe exit: White's only moves are C's, the other C's and the flips
        const o = withQ(st, v, e);
        if (capOn(o, 'w', e)) fail(`${name}: Q${v} on its safe exit ${e} can be taken`);
        const wm2 = moves(o, 'w');
        for (const m of wm2) {
          if (flips.includes(`${m.from}-${m.to}`)) continue;
          if (m.cap) {
            const losing = [L.a.c, L.b.c].includes(m.from) && (clean({ ...o, [m.from]: '.', [m.to]: 'Q' }, 'b', m.to) || (!needClean && capOn({ ...o, [m.from]: '.', [m.to]: 'Q' }, 'b', m.to)));
            if (!losing) fail(`${name}, Q${v} out: White ${m.from}x${m.to}`);
          } else if (![L.a.c, L.b.c, ...pawns].includes(m.from) && !(relaxed && via(m.from, m.to, [L[v].h]))) fail(`${name}, Q${v} out: White ${m.from}-${m.to}`);
        }
        if (!wm2.some(m => m.from === L[v].c && m.to === L[v].E)) fail(`${name}, Q${v} out: C${v} cannot take E`);
        // and with C on E, Black's moves are the departed queen's and the other Q's
        const o2 = withC(o, v, L[v].E);
        for (const m of moves(o2, 'b')) {
          if (pushOk(S, m)) continue;
          const from = [e, L[other(v)].h];
          if (m.cap) {
            const losing = from.includes(m.from) && (clean({ ...o2, [m.from]: '.', [m.to]: 'q' }, 'w', m.to) || (!needClean && capOn({ ...o2, [m.from]: '.', [m.to]: 'q' }, 'w', m.to)));
            if (!losing) fail(`${name}, Q${v} out, C${v} on E: Black ${m.from}x${m.to}`);
          } else if (!from.includes(m.from) && !(relaxed && via(m.from, m.to, [L[v].h, L[v].c]))) fail(`${name}, Q${v} out, C${v} on E: Black ${m.from}-${m.to}`);
        }
      }
      // C on E early: Q takes it
      lost(withC(st, v, L[v].E), 'b', L[v].E, `${name}: C${v} on E early`);
    }
  }
  // v set: C leaves by p0 (taking the lid there if it came in), which is safe; Q then takes E,
  // and nothing captures it there
  for (const S of states.filter(S2 => S2.setv)) {
    const { name, st, setv: v } = S;
    const o = withC(st, v, L[v].p0);
    if (capOn(o, 'b', L[v].p0)) fail(`${name}: C${v} on ${L[v].p0} can be taken`);
    const bm = moves(o, 'b');
    for (const m of bm) {
      const from = [L.a.h, L.b.h];
      if (m.cap) {
        const losing = from.includes(m.from) && (clean({ ...o, [m.from]: '.', [m.to]: 'q' }, 'w', m.to) || (!needClean && capOn({ ...o, [m.from]: '.', [m.to]: 'q' }, 'w', m.to)));
        if (!losing) fail(`${name}, C${v} on its exit: Black ${m.from}x${m.to}`);
      } else if (!from.includes(m.from) && !(relaxed && via(m.from, m.to, [L[v].c]))) fail(`${name}, C${v} on its exit: Black ${m.from}-${m.to}`);
    }
    if (!bm.some(m => m.from === L[v].h && m.to === L[v].E)) fail(`${name}, C${v} out: Q${v} cannot take E`);
    const o2 = withQ(withC({ ...st, [L[v].p0]: '.' }, v, null), v, L[v].E);
    if (capOn(o2, 'w', L[v].E)) fail(`${name}: Q${v} on E can be taken`);
  }
  return errs;
}

/** The layout of paired_controller.py on its N x N board, from (h, c, E) relative to p0a. */
export function layout(rel = { h: [-2, 0], c: [0, -2], E: [-1, -1] }, N = 15, { lids = true } = {}) {
  const X0 = Math.floor(N / 2) - 1, Y0 = Math.floor(N / 2);
  const at = ([dx, dy]) => [X0 + dx, Y0 + dy];
  const mir = ([x, y]) => [2 * (X0 + 1) - x, y];
  const a = { p0: at([0, 0]), eT: at([-1, 1]), eF: at([0, 2]), h: at(rel.h), c: at(rel.c), E: at(rel.E), ...(lids ? { lid: at([0, 1]) } : {}) };
  const b = Object.fromEntries(Object.entries(a).map(([k2, v]) => [k2, mir(v)]));
  const toKeys = (o) => Object.fromEntries(Object.entries(o).map(([k2, v]) => [k2, key(v)]));
  return { s: key(at([1, 1])), a: toKeys(a), b: toKeys(b) };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  // filled in once the walls are found
}
