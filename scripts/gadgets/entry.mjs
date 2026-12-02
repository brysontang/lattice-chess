/**
 * A controller's literal channels on their way to the crossing region (docs/PSPACE-PLAN.md, "A tiny
 * instance", join 3): CONTROLLER_PARTED_ROWS with its not-v channel going on up its file, and its v
 * channel going on up its diagonal to a corner (HOSTILE_TURN) and from there up a file too. A
 * literal cannot come into the region along its own diagonal, so each comes up a file, and the two
 * files here are six columns apart, two files of a region apart.
 *
 *   node scripts/gadgets/entry.mjs     # build it and check it with the JS engine
 *
 * Both routes take the same number of moves from home: the exit, one stop where the channel turns
 * (not-v's first stop, or v's corner), then up the file.
 */
import { pathToFileURL } from 'node:url';
import { CONTROLLER_PARTED_ROWS, CONTROLLER_PARTED_LAYOUT, CONTROLLER_PARTED_LEGS, checkMerged, legal, variant } from './controller.mjs';
import { HOSTILE_TURN } from './segment.mjs';
import { queenDistance } from './crossing.mjs';

const key = ([x, y]) => `${x},${y}`;
const sq = (s) => s.split(',').map(Number);

/** The squares where a gadget's board differs from its plain walls (kings left out). */
function diff(rows, background) {
  const N = rows.length, out = {};
  for (let y = 0; y < N; y++) {
    for (let x = 0; x < N; x++) {
      const c = rows[N - 1 - y][x];
      if ('Kk'.includes(c)) continue;
      if (c !== background(x, y)) out[key([x, y])] = c;
    }
  }
  return out;
}

/**
 * The controller in the bottom left corner of an N x N board of plain walls (White's above p0's
 * rank, Black's from there down, as on the controller's own board), the v diagonal on from its
 * leg to the corner at (corner, corner) and a file up from there, and the not-v file on up from
 * its leg. The files stop `top` rows below the top edge. By default the corner is twelve columns
 * right of the not-v file. Returns { rows, L, files: { notV, v }, corner, corridor, vRoute, tops }.
 */
export function buildEntry({ N = 48, corner = null, top = 3 } = {}) {
  const L = CONTROLLER_PARTED_LAYOUT, seam = L.p0[1] + 1;
  const plain = (x, y) => (y >= seam ? 'P' : 'p');
  const g = Array.from({ length: N }, (_, y) => Array.from({ length: N }, (_, x) => plain(x, y)));
  g[N - 1][N - 1] = 'K';
  g[0][0] = 'k';
  // the controller, as it differs from its own plain walls
  const C = CONTROLLER_PARTED_ROWS;
  for (const [k, v] of Object.entries(diff(C, plain))) {
    const [x, y] = sq(k);
    g[y][x] = v;
  }
  // the corridors beyond the controller's legs (cut in last, over whatever the gadgets put at
  // their own corridors' ends)
  const nLeg = CONTROLLER_PARTED_LEGS.notV.leg.map(sq), vLeg = CONTROLLER_PARTED_LEGS.v.leg.map(sq);
  const fx = nLeg[0][0], [vx, vy] = vLeg[vLeg.length - 1];
  corner ??= fx + 12;
  const notV = [], vdiag = [], vfile = [];
  for (let y = nLeg[nLeg.length - 1][1] + 1; y <= N - 1 - top; y++) notV.push([fx, y]);
  for (let t = 1; vx + t < corner; t++) vdiag.push([vx + t, vy + t]);
  for (let y = corner + (vy - vx) + 1; y <= N - 1 - top; y++) vfile.push([corner, y]);
  const corridor = [...notV, ...vdiag, [corner, corner], ...vfile];
  const cs = new Set(corridor.map(key));
  // the turn's walls around its corner
  const T = HOSTILE_TURN, TN = T.rows.length;
  const tc = sq(T.corner), d = [corner - tc[0], corner - tc[1]];
  const tcorr = new Set(T.corridor);
  const tbg = (x, y) => {
    if (tcorr.has(key([x, y]))) return '.';
    if (tcorr.has(key([x, y + 1]))) return 'B';
    return y >= 2 ? 'P' : 'p';
  };
  for (const [k, v] of Object.entries(diff(T.rows, tbg))) {
    const [x, y] = sq(k);
    const X = x + d[0], Y = y + d[1];
    if (X >= 0 && Y >= 0 && X < N && Y < N) g[Y][X] = v;
  }
  for (const [x, y] of corridor) g[y][x] = '.';
  for (const [x, y] of corridor) if (!cs.has(key([x, y - 1])) && g[y - 1][x] === 'P') g[y - 1][x] = 'B';
  const rows = [];
  for (let y = N - 1; y >= 0; y--) rows.push(g[y].join(''));
  return {
    rows, L: CONTROLLER_PARTED_LAYOUT, corner: key([corner, corner]),
    files: { notV: notV.map(key), v: vfile.map(key) },
    corridor: corridor.map(key),
    vRoute: [...CONTROLLER_PARTED_LEGS.v.leg, ...vdiag.map(key), key([corner, corner]), ...vfile.map(key)].filter((s, i, a) => a.indexOf(s) === i),
    tops: { notV: key(notV[notV.length - 1]), v: key(vfile[vfile.length - 1]) },
  };
}

/**
 * Engine check: the controller's scenarios hold in place; once Q has left (and C stands on the
 * clock square, as it does then) a black queen is lost at once on every square of its channel
 * beyond the controller but the corner; at the corner it is safe, White can only move C, and the
 * queen can only go on along its channel (up the file, or back down the diagonal, which only costs
 * it time and is what Fraenkel and Lichtenstein's one-way switch forbids) or capture where it is
 * taken at once; and from its exit each channel's queen reaches the top of its file in 2 moves (one
 * stop where the channel turns, then up the file), in the state that frees that exit.
 */
export function checkEntry(E = buildEntry()) {
  const { rows, L } = E;
  const errs = [];
  const r = checkMerged(rows, L, { relaxed: true, captures: true, clean: false, channels: false });
  errs.push(...r.map(e => `controller: ${e}`));
  const h = key(L.h), c = key(L.c), Ek = key(L.E);
  const SET = { [key(L.p0)]: '.', [key(L.p1)]: 'P' };
  const away = (st, s) => variant(rows, { ...st, [h]: '.', [c]: '.', [Ek]: 'Q', [s]: 'q' });
  const parse = (m) => { const mm = m.match(/^([A-Z])(\d+,\d+)([-x])(\d+,\d+)$/); return { from: mm[2], cap: mm[3] === 'x', to: mm[4] }; };
  const routes = { v: [SET, E.vRoute], notV: [{}, E.files.notV] };
  for (const [name, [st, sqs]] of Object.entries(routes)) {
    const line = new Set(sqs);
    for (const s of sqs) {
      const r1 = away(st, s);
      const takes = legal(r1, 'w').map(parse).filter(m => m.to === s);
      if (s !== E.corner) {
        if (!takes.length) errs.push(`${name}: a queen on ${s} is not lost`);
        continue;
      }
      if (takes.length) errs.push(`${name}: the corner ${s} is not safe`);
      for (const m of legal(r1, 'w').map(parse)) if (m.from !== Ek) errs.push(`${name}, queen on the corner: White ${m.from}-${m.to}`);
      for (const m of legal(r1, 'b').map(parse)) {
        if (m.from !== s) { errs.push(`${name}, queen on the corner: Black ${m.from}-${m.to}`); continue; }
        const [sx, sy] = sq(s), [tx, ty] = sq(m.to);
        const alongV = tx - sx === ty - sy;                          // back down the diagonal
        if ((line.has(m.to) || (alongV && tx < sx)) && !m.cap) continue;
        const r2 = variant(r1, { [s]: '.', [m.to]: 'q' });
        if (!legal(r2, 'w').map(parse).some(w => w.to === m.to)) errs.push(`${name}, queen on the corner: ${m.cap ? 'its capture on' : 'its move to'} ${m.to} does not lose it`);
      }
    }
  }
  // route lengths from the exits (White passes)
  const dv = queenDistance(variant(rows, { ...SET, [h]: '.' }), key(L.eT), [E.tops.v], 4);
  const dn = queenDistance(variant(rows, { [h]: '.' }), key(L.eF), [E.tops.notV], 4);
  if (dv !== 2) errs.push(`v: from eT to the top of its file takes ${dv} moves, not 2`);
  if (dn !== 2) errs.push(`not-v: from eF to the top of its file takes ${dn} moves, not 2`);
  return errs;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const E = buildEntry();
  if (process.argv[2] === '--show') console.log(E.rows.join('\n'));
  else {
    const errs = checkEntry(E);
    console.log(errs.length ? `FAIL entry\n  ${errs.join('\n  ')}` : 'OK   entry: the controller holds in place, both channels are lost but at the corner, and each reaches the top of its file in 2 moves from its exit');
    if (errs.length) process.exitCode = 1;
  }
}
