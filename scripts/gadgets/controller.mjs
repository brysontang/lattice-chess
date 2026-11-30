/**
 * The chooser's exit control (docs/PSPACE-PLAN.md, "The chooser"), first part of a variable gadget
 * in Fraenkel and Lichtenstein's style.
 *
 *   node scripts/gadgets/controller.mjs     # check every scenario with the JS engine
 *
 * A white "flip" pawn W stands on p0 = (5,5) and may push once to p1 = (5,6): that sets White's
 * variable. A black queen Q at home h = (6,8) carries the variable's literal to Black's attack. It
 * has two exits on the file below it:
 *   eT = (6,6), safe once W has pushed (W on p1 guards (4,7) and (6,7) instead),
 *   eF = (6,7), safe while W has not (W on p0 guards (4,6) and (6,6)).
 * Stopping on the guarded exit loses the queen to W. Every other piece is frozen. The walls were
 * found by scripts/design/exit_control.py (z3) and are checked here with the engine.
 */
import { pathToFileURL } from 'node:url';
import { load } from './race.mjs';

export const EXIT_ROWS = [
  'PPPPPPPPPPPK',
  'PP.PpPPpPPPP',
  'PP.prpprp.PP',
  'PP.pbpqpp.PP',
  'PP.p.n.pp.PP',
  'PPpp...prpPP',
  'ppprpPprprpp',
  'ppbrrbprnppp',
  'pp.nbbrrbnpp',
  'pppnrrrn.bpp',
  'pppppppppppp',
  'kppppppppppp',
];
export const P0 = [5, 5], P1 = [5, 6], ET = [6, 6], EF = [6, 7], HOME = [6, 8];

const key = ([x, y]) => `${x},${y}`;

/** The board with some squares changed: `over` maps "x,y" to a piece letter or '.'. */
export function variant(rows, over) {
  const N = rows.length;
  const g = rows.map(r => [...r]);
  for (const [k, v] of Object.entries(over)) {
    const [x, y] = k.split(',').map(Number);
    g[N - 1 - y][x] = v;
  }
  return g.map(r => r.join(''));
}

/** Sorted legal moves of the side to move, as "Pa,b-c,d" / "Pa,bxc,d". */
export function legal(rows, turn) {
  const N = rows.length;
  const g = load(rows, turn);
  const sq = (i) => `${i % N},${Math.floor(i / N)}`;
  return g.generateLegalMoves().map(m => `${m.piece.code}${sq(m.from)}${m.captured ? 'x' : '-'}${sq(m.to)}`).sort();
}

const S1 = { [key(P0)]: '.', [key(P1)]: 'P' };
const exitTo = (state, e) => ({ ...state, [key(HOME)]: '.', [key(e)]: 'q' });

/** Scenario -> [over, side to move, exact legal moves]. */
export const SCENARIOS = {
  'unset, Black to move': [{}, 'b', ['Q6,8-6,6', 'Q6,8-6,7']],
  'unset, White to move': [{}, 'w', ['P5,5-5,6']],
  'set, Black to move': [S1, 'b', ['Q6,8-6,6', 'Q6,8-6,7']],
  'set, White to move': [S1, 'w', []],
  'unset, queen on eT': [exitTo({}, ET), 'w', ['P5,5-5,6', 'P5,5x6,6']],
  'unset, queen on eF': [exitTo({}, EF), 'w', ['P5,5-5,6']],
  'set, queen on eT': [exitTo(S1, ET), 'w', []],
  'set, queen on eF': [exitTo(S1, EF), 'w', ['P5,6x6,7']],
};

export function check({ quiet = false } = {}) {
  let ok = true;
  for (const [name, [over, turn, want]] of Object.entries(SCENARIOS)) {
    const got = legal(variant(EXIT_ROWS, over), turn);
    const good = JSON.stringify(got) === JSON.stringify([...want].sort());
    ok &&= good;
    if (!quiet) console.log(`${good ? 'OK  ' : 'FAIL'} ${name}: ${got.join(' ') || '(none)'}`);
  }
  return ok;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (!check()) process.exitCode = 1;
}
