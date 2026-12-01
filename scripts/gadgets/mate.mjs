/**
 * The coup de grace (docs/PSPACE-PLAN.md, "Altars"): the last channel of Black's attack, which
 * ends at White's king. A black pawn guards J, the channel's square next to the king, so the king
 * can never step onto the channel.
 *
 *   node scripts/gadgets/mate.mjs     # check it with the JS engine
 *
 * The channel is a hostile diagonal through White's wall. A clause's exit corridor crosses it at
 * a junction X, the one square of the channel where White cannot take a queen. A queen that stops
 * there already sees the king down the channel, so the junction is where it mates; on any other
 * square of the channel its check is answered by taking it.
 */
import { pathToFileURL } from 'node:url';
import { load } from './race.mjs';
import { legal, variant } from './controller.mjs';
import { cleanCapture } from './crossing.mjs';

/**
 * Found with z3 (`scripts/design/mate.py --cdg 1,1 --exit 1,-1 --junction 3 --size 19`),
 * 19 x 19. White's king is on K = (15,15), the mating square J = (14,14), and the black pawn on
 * (13,15) guards it. The channel runs down the diagonal from J; the exit corridor crosses it at
 * the junction X = (11,11).
 */
export const MATE_ROWS = [
  'PPPPPPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPPPRPRBP',
  'PPPPPP.PPPPPRBRBB.P',
  'PPPPPPB.B.BRBpBKRBP',
  'PPPPPPPB.B.P.P.BBBP',
  'PPPPPPPPB.B.B.BRPRP',
  'PPPPPPPBPB.B.BPRRPP',
  'PPPPPPPRBPB.BPBRPPP',
  'PPPPPPPBPB.B.BPBPPP',
  'PPPPPPPPP.BPB.PRPPP',
  'PPPPPPPB.BPRPB.PPPP',
  'PPPPPPP.BPBRRPB.PPP',
  'PPPPPP.BPPPPPPPB.PP',
  'PPPPP.BPPPPPPPPPB.P',
  'PPPP.BPPPPPPPPPPPBP',
  'PPPPBPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPPPPPPPP',
  'ppppppppppppppppppp',
  'kpppppppppppppppppp',
];

export const MATE = {
  rows: MATE_ROWS,
  K: '15,15',
  J: '14,14',
  X: '11,11',
  channel: ['13,13', '12,12', '11,11', '10,10', '9,9', '8,8', '7,7', '6,6', '5,5', '4,4'],
  exitIn: ['10,12', '9,13', '8,14', '7,15', '6,16'],
  exitOn: ['12,10', '13,9', '14,8', '15,7', '16,6', '17,5', '18,4'],
};

const ray = ([x, y], [dx, dy], n) => Array.from({ length: n }, (_, t) => `${x + (t + 1) * dx},${y + (t + 1) * dy}`);

/**
 * One channel with two junctions, for two clauses' exits side by side
 * (`scripts/design/mate.py --junction 3,9 --exitlen 5 --size 25`), 25 x 25. White's king is on
 * K = (21,21), J = (20,20); the exits cross the channel at (17,17) and (11,11), 6 squares apart,
 * and run on 5 squares either side. The exits must not reach the edge of the board: a queen that
 * took the edge pawn past an exit's end could not be taken back.
 */
export const MATE2_ROWS = [
  'PPPPPPPPPPPPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPPPPPPPPPRPRPP',
  'PPPPPPPPPPPP.PPPPPRPRPP.P',
  'PPPPPPPPPPPPB.BRBRPpBKP.P',
  'PPPPPPPPPPPPPB.PPP.B.BP.P',
  'PPPPPPPPPPPPPPB.PRB.BRPBP',
  'PPPPPPPPPPPPPBPB.B.BPBPPP',
  'PPPPPPPPPPPPPRRPB.BPBRPPP',
  'PPPPPP.PPPPPBPRP.B.BPRPPP',
  'PPPPPPB.BPBPBPB.BPB.PRPPP',
  'PPPPPPPB.PPB.P.BPPPB.BPPP',
  'PPPPPPPPB.BRB.BPPRBPB.PPP',
  'PPPPPPPBPB.B.BPPBPPPPB.PP',
  'PPPPPPPRBPB.BPRRPPPPPPBPP',
  'PPPPPPPRPB.B.PPRPPPPPPPPP',
  'PPPPPPPPP.BPB.BPPPPPPPPPP',
  'PPPPPPPB.BPRPB.BPPPPPPPPP',
  'PPPPPPP.BPPPRPB.PPPPPPPPP',
  'PPPPPP.BPPPPPPPB.PPPPPPPP',
  'PPPPP.BPPPPPPPPPBPPPPPPPP',
  'PPPP.BPPPPPPPPPPPPPPPPPPP',
  'PPPPBPPPPPPPPPPPPPPPPPPPP',
  'PPPPPPPPPPPPPPPPPPPPPPPPP',
  'ppppppppppppppppppppppppp',
  'kpppppppppppppppppppppppp',
];

export const MATE2 = {
  rows: MATE2_ROWS,
  K: '21,21',
  J: '20,20',
  X: ['11,11', '17,17'],            // the far junction first
  channel: ray([20, 20], [-1, -1], 16),
  exitIn: [...ray([11, 11], [-1, 1], 5), ...ray([17, 17], [-1, 1], 5)],
  exitOn: [...ray([11, 11], [1, -1], 5), ...ray([17, 17], [1, -1], 5)],
};

/**
 * Engine check: with no queen nobody moves and White is not in check; every square of the channel
 * and the exit corridors but the junctions (`X`, one or several) is lost; and a queen at a
 * junction, or on J, is checkmate. Returns a list of errors.
 */
export function checkMate(spec) {
  const { rows, J, channel, exitIn, exitOn } = spec;
  const XS = [].concat(spec.X);
  const errs = [];
  for (const side of ['w', 'b']) {
    const ms = legal(rows, side);
    if (ms.length) errs.push(`with no queen, ${side === 'w' ? 'White' : 'Black'} moves ${ms.join(' ')}`);
  }
  if (load(rows, 'w').isInCheck('w')) errs.push('White is in check with no queen');
  for (const k of [...channel, ...exitIn, ...exitOn]) {
    if (!XS.includes(k) && !cleanCapture(variant(rows, { [k]: 'q' }), 'w', k)) errs.push(`a queen on ${k} is not lost`);
  }
  // a queen that stops at a junction already sees the king down the channel: mate there
  for (const k of [...XS, J]) {
    const st = load(variant(rows, { [k]: 'q' }), 'w').getStatus();
    if (st.outcome !== 'checkmate') errs.push(`a queen on ${k} is not mate (${st.outcome ?? 'game goes on'})`);
  }
  return errs;
}

export function check({ quiet = false } = {}) {
  let ok = true;
  for (const [name, spec] of [['coup de grace', MATE], ['coup de grace, two junctions', MATE2]]) {
    const errs = checkMate(spec);
    ok &&= errs.length === 0;
    if (!quiet || errs.length) console.log(errs.length ? `FAIL ${name}\n  ${errs.join('\n  ')}` : `OK   ${name}: a queen that reaches a junction mates`);
  }
  return ok;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (!check()) process.exitCode = 1;
}
