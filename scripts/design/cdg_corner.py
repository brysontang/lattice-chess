"""Find White's king's corner at the end of a crossing region's diagonal with z3
(docs/PSPACE-PLAN.md, "Clocks").

A clock crosses the region as a file, so the coup de grace must take files. Here it is a crossing
region of its own: one diagonal of the region's kind (White's wall above it, the checkerboard
below), files crossing it at islands, the junctions, and White's king K just past the diagonal's
top end. A queen that stops on a junction sees K up the diagonal: check, and it is mate if the king
cannot move, since a junction is a stop and nothing White has can move. J = K - (1,1), the
diagonal's square next to the king, must be attacked by Black, so that the king can never step onto
the diagonal. The diagonal's squares past K are wall.

    python3 scripts/design/cdg_corner.py region.json [margin] [--answerable] [--core]

region.json: {"rows": [...], "files": [...], "diags": [o], "K": [x, y]} (rows top first), with the
king already on K and the diagonal walled up past it. Free squares: the window of `margin` around
J and K, off the corridors. Requirements:
- with no queen, nobody moves, the king included (every square next to it holds a white piece or is
  attacked by Black once the king has left K), and White's king is not in check;
- every square of the diagonal in the window below J is lost: White takes a queen there at once
  (with --answerable, Black may take back);
- a queen on J is lost, or mate: nothing takes it, White has no move, and the king cannot move.
"""
import json
import os
import sys
sys.path.insert(0, os.path.dirname(__file__))
from z3 import And, Or, Not, Bool
from gadget_sat import Gadget, WHITE

spec = json.load(open(sys.argv[1]))
rows, files, (o,) = spec['rows'], spec['files'], spec['diags']
N = len(rows)
K = tuple(spec['K'])
J = (K[0] - 1, K[1] - 1)
M = int(sys.argv[2]) if len(sys.argv) > 2 and not sys.argv[2].startswith('--') else 2
ANS = '--answerable' in sys.argv
FINE = '--finecore' in sys.argv
bg = {(x, y): rows[N - 1 - y][x] for y in range(N) for x in range(N)}
corr = {s for s, c in bg.items() if c == '.' and (s[0] in files or s[1] - s[0] == o)}
diag = sorted(s for s in corr if s[1] - s[0] == o and s[0] < K[0])
free = sorted({(x, y) for (cx, cy) in (J, K) for x in range(cx - M, cx + M + 1) for y in range(cy - M, cy + M + 1)
               if 1 <= x <= N - 2 and 2 <= y <= N - 3 and (x, y) not in corr and (x, y) != K})
Gd = Gadget(N, bg, free, alpha='.PpBbRr')
S = Gd.solver
B2 = M + 3
region = [(x, y) for x in range(max(0, K[0] - B2 - 1), min(N, K[0] + B2 + 1))
          for y in range(max(0, K[1] - B2 - 1), min(N, K[1] + B2 + 1))]
GROUPS = {}


def add(name, c):
    GROUPS.setdefault(name, []).append(c)


def groups(over, side):
    g = {}
    for f, t, cond in Gd.moves(over, side, region):
        g.setdefault((f, t), []).append(cond)
    return {k: Or(v) for k, v in g.items()}


def stuck(over):
    """White's king on K has no legal move: every neighbour holds a white piece, or is attacked by
    Black with the king gone from K (the model has no king moves, so they are written out here)."""
    gone = {**over, K: '.'}
    out = []
    for dx in (-1, 0, 1):
        for dy in (-1, 0, 1):
            t = (K[0] + dx, K[1] + dy)
            if (dx, dy) != (0, 0) and Gd.on(t):
                out.append(Or(Gd.mk(Gd.is_(Gd.content(t, over), WHITE)), Gd.attacks(gone, 'b', t)))
    return And(out)


def frozen(over, side):
    return And([Not(e) for e in groups(over, side).values()])


taken = (lambda over, sq: Gd.attacks(over, 'w', sq)) if ANS else (lambda over, sq: Gd.clean_capture(over, 'w', sq))
# no queen: nobody moves, the king is stuck and not in check
add('empty: White frozen', frozen({}, 'w'))
add('empty: Black frozen', frozen({}, 'b'))
add('empty: king stuck', stuck({}))
add('empty: no check', Not(Gd.attacks({}, 'b', K)))
# the diagonal below J is lost
for s in diag:
    if s != J and abs(s[0] - J[0]) <= M + 1:
        add(f'{s} lost', taken({s: 'q'}, s))
# a queen on J: lost, or mate
onJ = {J: 'q'}
add('J lost or mate', Or(taken(onJ, J), And(Not(Gd.attacks(onJ, 'w', J)), frozen(onJ, 'w'), stuck(onJ))))

CORE = '--core' in sys.argv or FINE
for name, cs in GROUPS.items():
    if CORE:
        S.assert_and_track(And(cs), Bool(name))
    else:
        S.add(cs)
sol = Gd.solve()
if sol is None:
    print('unsat')
    if CORE:
        for x in sorted(str(x) for x in S.unsat_core()):
            print('  ' + x)
else:
    out = Gd.show(sol)
    json.dump({**spec, 'rows': out}, open(sys.argv[1].replace('.json', f'_corner_m{M}{"a" * ANS}.json'), 'w'))
    for y in range(min(N - 1, K[1] + M + 2), max(-1, J[1] - M - 3), -1):
        print(f'{y:2d} ' + out[N - 1 - y][max(0, J[0] - M - 2):K[0] + M + 3])
    print(f'K {K[0]},{K[1]}  J {J[0]},{J[1]}')
