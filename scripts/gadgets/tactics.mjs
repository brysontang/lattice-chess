/**
 * The controller's local tactics (docs/PSPACE-PLAN.md, item 11, "The controller's local tactics").
 * Found while prototyping `Rep`, the relation between race positions and board positions: near a
 * controller the board gives the loser more than the race model does.
 *
 * `scan` walks the controller's reference window (`checkWindows`'s, with both clock legs) through
 * the positions the race's moves give it: the flip pawn unset, set, or having taken Q on eT; each
 * queen at home, on an exit, on its first stop, gone along its route, on E, or one or two stations
 * along its clock. In each, for either side as the loser, it lists the loser's legal moves that are
 * no race move, and how the winner can answer each: by taking the piece that moved so that nothing
 * takes back (`clean`), with no new move for the loser afterwards (`inert`); by a capture the loser
 * can answer (`answerable`); or not at all (`free`).
 *
 * `tactics` checks six lines the race model has no move for, on the window (and the first on the
 * whole tiny instance), and returns what it found:
 * - harass: a queen on her own line next to the other queen at home takes it, and nothing takes back;
 * - tempo: with C gone by p0, the queen slides back from eT to (12,9), and from there takes her
 *   clock's first delay piece, (14,9), along the rank: back home, onto E and on, in two moves;
 * - early: from home to (12,7), then across E to (14,9): a clock that Q×E cannot punish;
 * - second: once the other queen's clock has moved on from E, a queen out on eF comes back and
 *   runs her own clock, which the race forbids (it keeps the clock queen on E);
 * - detour: while unset, a queen out by eF reaches the v corner through (14,14): v while unset;
 * - block: while unset, C on (12,11), taken by a black pawn that a white pawn takes back, leaves a
 *   white pawn on Q's line, which then reaches neither exit.
 *
 *   node scripts/gadgets/tactics.mjs            # the six tactics, and the scan's summary
 *   node scripts/gadgets/tactics.mjs --scan     # every uncovered loser move with its positions
 */
import { pathToFileURL } from 'node:url';
import { legal, variant, track } from './controller.mjs';
import { clockRouteBoard, controllerWindow } from './clockroute.mjs';
import { clockPieces, CONSTANT, buildInstance, TINY, frames } from './instance.mjs';
import { apply } from './altar.mjs';
import { useEngine } from './race.mjs';

const parse = (m) => { const mm = m.match(/^([A-Z])(\d+,\d+)([-x])(\d+,\d+)$/); return { piece: mm[1], from: mm[2], cap: mm[3] === 'x', to: mm[4] }; };
const sqOf = (s) => s.split(',').map(Number);

// the controller in its own frame (`CONTROLLER_PARTED_LAYOUT`): C, the flip pawn and E are White's
// side of it, Q Black's
export const SQ = {
  p0: '11,11', p1: '11,12', eT: '12,12', eF: '12,13', h: '12,8', c: '11,10', E: '13,8',
  stopF: '13,14', corner: '19,19', det: '14,14', turn: '7,7',
  bclk: ['14,9'], wclk: ['13,7', '14,6'],
};
const QPOS = { home: SQ.h, eT: SQ.eT, eF: SQ.eF, stopF: SQ.stopF, det: SQ.det, corner: SQ.corner, gone: null, E: SQ.E, clk1: SQ.bclk[0], clkGone: null };
const CPOS = { home: SQ.c, p0: SQ.p0, turn: SQ.turn, gone: null, E: SQ.E, clk1: SQ.wclk[0], clk2: SQ.wclk[1], clkGone: null };
const clocked = (x) => x === 'E' || x.startsWith('clk');

/** The reference window (`checkWindows`), or the unset constant's. */
export function window({ constant = false } = {}) {
  const { NB, NW } = clockPieces(3);
  const ref = controllerWindow(clockRouteBoard({ nb: NB, nw: NW }));
  return constant ? variant(ref, CONSTANT) : ref;
}

/** The positions the race's moves give the window: [name, cfg, rows]. */
export function configs({ constant = false } = {}) {
  const W0 = window({ constant }), out = [];
  for (const f of constant ? [0] : [0, 1, 2]) for (const q of Object.keys(QPOS)) for (const c of Object.keys(CPOS)) {
    if (f === 0 && (['p0', 'turn'].includes(c) || q === 'det')) continue;
    if (f === 2 && q !== 'gone') continue;
    if (clocked(q) && clocked(c)) continue;
    const over = { [SQ.h]: '.', [SQ.c]: '.' };
    if (f === 1) Object.assign(over, { [SQ.p0]: '.', [SQ.p1]: 'P' });
    if (f === 2) Object.assign(over, { [SQ.p0]: '.', [SQ.eT]: 'P' });
    if (QPOS[q]) over[QPOS[q]] = 'q';
    if (CPOS[c]) over[CPOS[c]] = 'Q';
    if (q === 'clkGone') over[SQ.bclk[0]] = '.';
    if (c === 'clk2') over[SQ.wclk[0]] = '.';
    if (c === 'clkGone') for (const s of SQ.wclk) over[s] = '.';
    out.push([`f${f} Q:${q} C:${c}`, { f, q, c }, variant(W0, over)]);
  }
  return out;
}

const up = (s, x, y0) => { const [a, b] = sqOf(s); return a === x && b > y0; };

/** Whether a move is one the race has: a queen's launch, step on, step back, clock, tick, Q×E; a push or p×Q. */
export function raceMove({ f, q, c }, p) {
  const { from, to } = p;
  if (p.piece === 'Q' && from === QPOS[q]) {
    // Black's queen (the window's own frame: Q is Black's, C White's)
    if (q === 'home') return [SQ.eT, SQ.eF].includes(to) || (to === SQ.E && !clocked(c)) || (to === SQ.E && p.cap && c === 'E');
    if (q === 'eT') return to === SQ.h || to === SQ.corner || (f === 1 && to === SQ.det);
    if (q === 'eF') return to === SQ.h || to === SQ.stopF;
    if (q === 'det') return to === SQ.eT || to === SQ.stopF;
    if (q === 'stopF') return to === SQ.eF || up(to, 13, 14);
    if (q === 'corner') return to === SQ.eT || up(to, 19, 19);
    if (q === 'E') return to === SQ.bclk[0];
    if (q === 'clk1') { const [x, y] = sqOf(to); return x - y === 5 && x > 14; }
  }
  if (p.piece === 'Q' && from === CPOS[c]) {
    if (c === 'home') return (f === 1 && to === SQ.p0) || (to === SQ.E && !clocked(q)) || (to === SQ.E && p.cap && q === 'E');
    if (c === 'p0') return to === SQ.c || to === SQ.turn;
    if (c === 'turn') { const [x, y] = sqOf(to); return to === SQ.p0 || (x === 7 && y < 7); }
    if (c === 'E') return to === SQ.wclk[0];
    if (c === 'clk1') return to === SQ.wclk[1];
    if (c === 'clk2') { const [x, y] = sqOf(to); return x + y === 20 && x > 14; }
  }
  if (p.piece === 'P' && from === SQ.p0 && f === 0) return to === SQ.p1 || (to === SQ.eT && q === 'eT');
  if (p.piece === 'P' && from === SQ.p1 && f === 1) return to === SQ.eF && q === 'eF';
  return false;
}

/**
 * The loser's moves that are no race move, in every position of `configs`, and the winner's best
 * answer to each: { tag, side, move, how: 'free' | 'answerable' | 'live' | 'inert', answer, fresh }.
 */
export function scan({ constant = false } = {}) {
  const out = [];
  for (const [tag, cfg, rows] of configs({ constant })) {
    for (const side of ['b', 'w']) {
      const win = side === 'b' ? 'w' : 'b';
      const moves = legal(rows, side);
      for (const m of moves) {
        const p = parse(m);
        if (raceMove(cfg, p)) continue;
        const before = new Set(moves.filter(x => parse(x).from !== p.from));
        const b2 = apply(rows, m);
        const caps = legal(b2, win).filter(x => { const r = parse(x); return r.cap && r.to === p.to; });
        let best = null;
        for (const cm of caps) {
          const b3 = apply(b2, cm), next = legal(b3, side);
          if (next.some(x => { const r = parse(x); return r.cap && r.to === p.to; })) continue;
          const fresh = next.filter(x => !before.has(x));
          if (!best || fresh.length < best.fresh.length) best = { answer: cm, fresh };
        }
        const how = best ? (best.fresh.length ? 'live' : 'inert') : caps.length ? 'answerable' : 'free';
        out.push({ tag, side, move: m, how, answer: best?.answer ?? caps.join(','), fresh: best?.fresh ?? [] });
      }
    }
  }
  return out;
}

/** The six lines of the module's comment, each with what the engine shows. */
export function tactics() {
  const W0 = window(), got = {};
  const set = { [SQ.p0]: '.', [SQ.p1]: 'P' };
  const free = (rows, side, sq) => !legal(rows, side === 'b' ? 'w' : 'b').some(x => { const r = parse(x); return r.cap && r.to === sq; });
  const takes = (rows, side, from, to) => legal(rows, side).find(x => { const r = parse(x); return r.from === from && r.to === to; });
  // harass: Q on her own line next to C at home, unset and set
  got.harass = [false, true].every(isSet => [SQ.h, SQ.eF].every(start => ['12,10', '12,11'].every(sq => {
    const b = variant(W0, { ...(isSet ? set : {}), [SQ.h]: '.', [start]: 'q' });
    const m = takes(b, 'b', start, sq);
    if (!m && !(isSet && start === SQ.eF)) return false; // set: eF is lost, Q leaves by eT
    if (!m) return true;
    const b2 = apply(b, m), x = takes(b2, 'b', sq, SQ.c);
    return !!x && free(apply(b2, x), 'b', SQ.c);
  })));
  // tempo: set, C gone by p0; Q on eT slides back to (12,9) and takes (14,9) across E
  {
    const b = variant(W0, { ...set, [SQ.h]: '.', [SQ.c]: '.', [SQ.eT]: 'q' });
    const m = takes(b, 'b', SQ.eT, '12,9');
    const b2 = m && apply(b, m), x = b2 && takes(b2, 'b', '12,9', SQ.bclk[0]);
    got.tempo = !!(m && free(b2, 'b', '12,9') && x && free(apply(b2, x), 'b', SQ.bclk[0]));
  }
  // early: Q from home to (12,7), only a pawn takes her there and Black takes back; from (12,7) she takes (14,9)
  {
    const b = W0, m = takes(b, 'b', SQ.h, '12,7'), b2 = m && apply(b, m);
    const caps = b2 ? legal(b2, 'w').filter(x => { const r = parse(x); return r.cap && r.to === '12,7'; }) : [];
    const answered = caps.length > 0 && caps.every(cm => legal(apply(b2, cm), 'b').some(x => { const r = parse(x); return r.cap && r.to === '12,7'; }));
    const x = b2 && takes(b2, 'b', '12,7', SQ.bclk[0]);
    got.early = !!(m && answered && x && free(apply(b2, x), 'b', SQ.bclk[0]));
  }
  // second: unset, White's clock queen on (14,6), (13,7) eaten; Q out on eF slides to (12,9) and takes (14,9)
  {
    const b = variant(W0, { [SQ.h]: '.', [SQ.c]: '.', [SQ.wclk[0]]: '.', [SQ.wclk[1]]: 'Q', [SQ.eF]: 'q' });
    const m = takes(b, 'b', SQ.eF, '12,9'), b2 = m && apply(b, m), x = b2 && takes(b2, 'b', '12,9', SQ.bclk[0]);
    got.second = !!(m && free(b2, 'b', '12,9') && x && free(apply(b2, x), 'b', SQ.bclk[0]));
  }
  // detour: unset, C at home; from eF the queen reaches (14,14) and the corner (19,19), safe on both
  {
    const b = variant(W0, { [SQ.h]: '.', [SQ.eF]: 'q' });
    const m1 = takes(b, 'b', SQ.eF, SQ.stopF), b1 = m1 && apply(b, m1);
    const m2 = b1 && takes(b1, 'b', SQ.stopF, SQ.det), b2 = m2 && apply(b1, m2);
    const m3 = b2 && takes(b2, 'b', SQ.det, SQ.corner);
    got.detour = !!(m1 && free(b1, 'b', SQ.stopF) && m2 && free(b2, 'b', SQ.det) && m3 && free(apply(b2, m3), 'b', SQ.corner));
  }
  // block: unset; C to (12,11); a black pawn takes it, a white pawn takes back; Q at home then reaches neither exit
  {
    const b = W0, m = takes(b, 'w', SQ.c, '12,11'), b2 = m && apply(b, m);
    const pc = b2 && legal(b2, 'b').find(x => { const r = parse(x); return r.piece === 'P' && r.cap && r.to === '12,11'; });
    const b3 = pc && apply(b2, pc), back = b3 && legal(b3, 'w').find(x => { const r = parse(x); return r.piece === 'P' && r.cap && r.to === '12,11'; });
    const b4 = back && apply(b3, back);
    got.block = !!(b4 && !takes(b4, 'b', SQ.h, SQ.eT) && !takes(b4, 'b', SQ.h, SQ.eF) && takes(b4, 'b', SQ.h, SQ.E));
  }
  return got;
}

/**
 * The first tactic on the whole tiny instance: White pushes a₀; Black's queen in z's controller
 * steps up her own line next to White's C at home. Returns White's moves that do not leave a
 * white queen to be taken for nothing.
 */
export function harassOnBoard() {
  const I = buildInstance(TINY), F = frames(I), S = F.b.S;
  const z = S.ctrls.find(c => c.name === 'z'), a = S.ctrls.find(c => c.name === 'a0');
  const at = (c, s) => { const [x, y] = sqOf(s); return `${c.X + x},${S.base + y}`; };
  let b = track(I.rows);
  const play = (side, m) => { if (!legal(b, side).includes(m)) throw new Error(`${side} ${m} is not legal`); b = apply(b, m); };
  play('w', `P${at(a, SQ.p0)}-${at(a, SQ.p1)}`);
  play('b', `Q${at(z, SQ.h)}-${at(z, '12,10')}`);
  const N = I.N, queen = (r, s) => { const [x, y] = sqOf(s); return r[N - 1 - y][x] === 'Q'; };
  const saving = [];
  for (const m of legal(b, 'w')) {
    const b2 = apply(b, m);
    const lost = legal(b2, 'b').some(x => {
      const r = parse(x);
      if (!r.cap || !queen(b2, r.to)) return false;
      return !legal(apply(b2, x), 'w').some(y => { const t = parse(y); return t.cap && t.to === r.to; });
    });
    if (!lost) saving.push(m);
  }
  return { saving, E: at(z, SQ.E) };
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  useEngine(process.env.LATTICE_ENGINE ?? 'fast');
  const got = tactics();
  for (const [k, v] of Object.entries(got)) console.log(`${v ? 'found' : 'not found'}: ${k}`);
  const h = harassOnBoard();
  console.log(`on the tiny instance, after 1. a₀ Q to (12,10) in z's controller, White keeps its queens only by ${h.saving.join(' ')} (E is ${h.E})`);
  for (const constant of [false, true]) {
    const r = scan({ constant });
    const by = (how) => r.filter(x => x.how === how);
    console.log(`${constant ? 'constant' : 'controller'}: ${r.length} loser moves that are no race move; inert ${by('inert').length}, live scar ${by('live').length}, answerable ${by('answerable').length}, free ${by('free').length}`);
    if (process.argv.includes('--scan')) {
      const groups = new Map();
      for (const x of r.filter(x => x.how !== 'inert')) {
        const k = `${x.side === 'b' ? 'Black' : 'White'} loses, ${x.move}: ${x.how}`;
        if (!groups.has(k)) groups.set(k, []);
        groups.get(k).push(`${x.tag}${x.answer ? ` (${x.answer}${x.fresh.length ? `; then ${x.fresh.join(' ')}` : ''})` : ''}`);
      }
      for (const [k, l] of [...groups].sort()) console.log(`  ${k}\n      ${l.join('\n      ')}`);
    }
  }
}
