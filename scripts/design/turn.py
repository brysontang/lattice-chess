"""Find the walls of a turn in a black queen's hostile corridor with z3 (docs/PSPACE-PLAN.md,
"A tiny instance"). The corridor runs through White's wall from a stop E0 up a diagonal (--first)
to a corner C, where the queen stops, and on along a file (--then). A literal channel needs one: it
leaves its controller on a diagonal, but it can only come into the crossing region up a file.

Requirements:
- with no queen, neither side has a move;
- every corridor square but E0 and C is lost: White takes a queen there at once, and Black cannot
  take back;
- E0 and C are stops: a queen there is safe and White has no move, and every move of the queen
  that leaves the corridor loses it at once.
The legs end inside the board (--legs L1,L2), not at its edge, where a queen that took the edge
pawn past a corridor's end could not be taken back.

With --local, E0 is no stop and z3 places pieces only near the corner and the file: the diagonal
below runs through plain wall, so that it can come from far away (a controller's channel). With
--open, the file also runs on through plain wall past its L2 squares, up to the top of the board,
so that it can go on as far as it needs to.

    python3 scripts/design/turn.py [--first 1,1] [--then 0,1] [--legs 4,5] [--size 17]
        [--margin 2] [--local] [--open] [--core | --finecore]
"""
import os
import sys
sys.path.insert(0, os.path.dirname(__file__))
from z3 import And, Or, Not, Implies, Bool
from gadget_sat import Gadget, CODE, WHITE, BLACK


def opt(name, default):
    return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else default


def vec(v):
    return tuple(int(t) for t in v.split(','))


FIRST = vec(opt('--first', '1,1'))
THEN = vec(opt('--then', '0,1'))
L1, L2 = vec(opt('--legs', '4,5'))
N = int(opt('--size', '17'))
M = int(opt('--margin', '2'))
SEAM = 2
FINE = '--finecore' in sys.argv
E0 = (N // 2 - L1 * FIRST[0] // 2 - 1, SEAM + 3)
C = (E0[0] + L1 * FIRST[0], E0[1] + L1 * FIRST[1])
leg1 = [(E0[0] + k * FIRST[0], E0[1] + k * FIRST[1]) for k in range(1, L1 + 1)]
leg2 = [(C[0] + k * THEN[0], C[1] + k * THEN[1]) for k in range(1, L2 + 1)]
OPEN = '--open' in sys.argv
tail = []
if OPEN:
    k = L2 + 1
    while 1 <= C[0] + k * THEN[0] <= N - 2 and C[1] + k * THEN[1] <= N - 3:
        tail.append((C[0] + k * THEN[0], C[1] + k * THEN[1]))
        k += 1
corr = [E0] + leg1 + leg2 + tail
assert all(1 <= x <= N - 2 and SEAM + 2 <= y <= N - 3 for x, y in corr), 'the corridor leaves the board'
LOCAL = '--local' in sys.argv
stops = [C] if LOCAL else [E0, C]
bg = {(x, y): ('P' if y >= SEAM else 'p') for y in range(N) for x in range(N)}
bg[(0, 0)] = 'k'
bg[(N - 1, N - 1)] = 'K'
cs = set(corr)
for s in corr:
    bg[s] = '.'
for s in corr:
    u = (s[0], s[1] - 1)
    if u not in cs and bg.get(u) == 'P':
        bg[u] = 'B'
near = ([C] + leg1[-2:] + leg2) if LOCAL else corr
free = sorted({(x, y) for (cx, cy) in near for x in range(cx - M, cx + M + 1) for y in range(cy - M, cy + M + 1)
               if 1 <= x <= N - 2 and SEAM + 1 <= y <= N - 2 and (x, y) not in cs})
Gd = Gadget(N, bg, free, alpha='.PpBbRr')
S = Gd.solver
region = [(x, y) for x in range(N) for y in range(N)]
GROUPS = {}


def add(name, c):
    GROUPS.setdefault(name, []).append(c)


def groups(over, side):
    g = {}
    for f, t, cond in Gd.moves(over, side, region):
        g.setdefault((f, t), []).append(cond)
    return {k: Or(v) for k, v in g.items()}


def frozen(name, over, side):
    for (f, t), e in groups(over, side).items():
        add(name + f' [{f}-{t}]' * FINE, Not(e))


def along(s):
    out = set()
    for d in ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)):
        t = (s[0] + d[0], s[1] + d[1])
        while t in cs:
            out.add((s, t))
            t = (t[0] + d[0], t[1] + d[1])
    return out


frozen('empty: White frozen', {}, 'w')
frozen('empty: Black frozen', {}, 'b')
for s in corr:
    if s not in stops:
        add(f'{s} lost', Gd.clean_capture({s: 'q'}, 'w', s))
for X in stops:
    add(f'stop {X}: safe', Not(Gd.attacks({X: 'q'}, 'w', X)))
    frozen(f'stop {X}: White frozen', {X: 'q'}, 'w')
    for (f, t), e in groups({X: 'q'}, 'b').items():
        if f == X and (f, t) not in along(X):
            add(f'stop {X}: strays lost' + f' [{t}]' * FINE, Implies(e, Gd.clean_capture({t: 'q'}, 'w', t)))
        elif f != X:
            add(f'stop {X}: Black frozen', Not(e))

CORE = '--core' in sys.argv or FINE
for name, cs_ in GROUPS.items():
    if CORE:
        S.assert_and_track(And(cs_), Bool(name))
    else:
        S.add(cs_)
sol = Gd.solve()
if sol is None:
    print('unsat')
    if CORE:
        for x in sorted(str(x) for x in S.unsat_core()):
            print('  ' + x)
else:
    print('\n'.join(Gd.show(sol)))
    print(f'E0 {E0[0]},{E0[1]}  corner {C[0]},{C[1]}  corridor ' + ' '.join(f'{x},{y}' for x, y in corr))
