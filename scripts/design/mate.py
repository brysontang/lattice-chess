"""Find the walls of the coup de grace with z3 (docs/PSPACE-PLAN.md, "Altars").

Fraenkel and Lichtenstein's queen that gets past an altar and its delay line rides a last
channel, the coup-de-grace channel, to the enemy king. Here that channel is a hostile diagonal
through White's wall that ends at White's king K (direction --cdg, towards K). A black piece
guards J = K - cdg, the channel's square next to the king, so the king can never step onto the
channel. Each clause's exit corridor (direction --exit) crosses the channel at a junction X, the
one square of the channel where White cannot take a queen. A queen that stops on X sees K down the
channel: check, and it is mate. On any other square of the channel its check is answered by
taking it.

Requirements:
- with no queen, neither side has a move, the king included (every square next to it holds a
  white piece or is attacked by Black), and White's king is not in check;
- the channel below J and the exit corridor are lost everywhere but at the junction: White takes
  a queen there at once, and Black cannot take back;
- --junction t: the junction lies t squares below J; a queen there is safe and White has no move
  (in the model, which has no checks: with the king, that is mate). Several distances, comma
  separated, give several junctions on the one channel, one per clause's exit, all parallel;
- a queen on J is mate too: nothing takes it (the king would step into the guard's attack),
  nothing comes between, and the king has nowhere to go.

The model (gadget_sat.py) has no king moves, so they are written out here: the king may step to
a neighbouring square that is empty or holds a black piece and that Black does not attack once
the king has left K.

    python3 scripts/design/mate.py [--cdg 1,1] [--exit 1,-1] [--junction 3[,9,...]] [--size 19]
        [--exitlen L] [--margin 2] [--core | --finecore]

--exitlen L ends each exit corridor L squares either side of its junction (by default it runs to
the edge of the board, and on a large board a queen that takes the edge pawn past its end cannot
be taken back).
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


CDG = vec(opt('--cdg', '1,1'))
EXIT = vec(opt('--exit', '1,-1'))
JTS = [int(t) for t in opt('--junction', '3').split(',')]   # each junction lies this many squares below J
JT = max(JTS)
N = int(opt('--size', '19'))
M = int(opt('--margin', '2'))
EXITLEN = int(opt('--exitlen', '0')) or None
SEAM = 2
FINE = '--finecore' in sys.argv
K = (N - 4, N - 4)
J = (K[0] - CDG[0], K[1] - CDG[1])
XS = [(J[0] - t * CDG[0], J[1] - t * CDG[1]) for t in JTS]
ok = lambda s: 1 <= s[0] <= N - 2 and SEAM + 2 <= s[1] <= N - 3


def ray(c, d, maxlen=None):
    out = []
    t = 1
    while ok((c[0] + t * d[0], c[1] + t * d[1])) and (maxlen is None or t <= maxlen):
        out.append((c[0] + t * d[0], c[1] + t * d[1]))
        t += 1
    return out


channel = ray(J, (-CDG[0], -CDG[1]))        # below J, through the junctions
exit_in = {X: ray(X, (-EXIT[0], -EXIT[1]), EXITLEN) for X in XS}   # where the queen comes from
exit_on = {X: ray(X, EXIT, EXITLEN) for X in XS}                   # the exit corridor goes on past X
corr = set(channel) | {J} | {s for X in XS for s in exit_in[X] + exit_on[X]}
bg = {(x, y): ('P' if y >= SEAM else 'p') for y in range(N) for x in range(N)}
bg[(0, 0)] = 'k'
bg[K] = 'K'
for s in corr:
    bg[s] = '.'
for s in corr:
    u = (s[0], s[1] - 1)
    if u not in corr and bg.get(u) == 'P':
        bg[u] = 'B'
core = [K, J] + XS + channel[:JT + 2] + [s for X in XS for s in exit_in[X][:2] + exit_on[X][:2]]
free = sorted({(x, y) for (cx, cy) in core for x in range(cx - M, cx + M + 1) for y in range(cy - M, cy + M + 1)
               if 1 <= x <= N - 2 and SEAM + 1 <= y <= N - 2 and (x, y) not in corr and (x, y) != K})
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


def king_stuck(name, over):
    """White's king on K has no legal move: every neighbour holds a white piece, or is attacked by
    Black with the king gone from K."""
    gone = {**over, K: '.'}
    for dx in (-1, 0, 1):
        for dy in (-1, 0, 1):
            t = (K[0] + dx, K[1] + dy)
            if (dx, dy) == (0, 0) or not Gd.on(t):
                continue
            c = Gd.content(t, over)
            add(name + f' [{t}]' * FINE, Or(Gd.mk(Gd.is_(c, WHITE)), Gd.attacks(gone, 'b', t)))


def frozen(name, over, side, allow=()):
    for (f, t), e in groups(over, side).items():
        if (f, t) not in allow:
            add(name + f' [{f}-{t}]' * FINE, Not(e))


def along(s):
    out = set()
    for d in ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)):
        t = (s[0] + d[0], s[1] + d[1])
        while t in corr:
            out.add((s, t))
            t = (t[0] + d[0], t[1] + d[1])
    return out


# no queen: nobody moves, and White's king is not in check
frozen('empty: White frozen', {}, 'w')
frozen('empty: Black frozen', {}, 'b')
king_stuck('empty: king stuck', {})
add('empty: no check', Not(Gd.attacks({}, 'b', K)))
# lost everywhere but at the junctions and J
for s in channel[:JT + M + 2] + [s for X in XS for s in exit_in[X][:M + 2] + exit_on[X][:M + 2]]:
    if s not in XS:
        add(f'{s} lost', Gd.clean_capture({s: 'q'}, 'w', s))
# each junction: a stop
for X in XS:
    add(f'junction {X}: safe', Not(Gd.attacks({X: 'q'}, 'w', X)))
    frozen(f'junction {X}: White frozen', {X: 'q'}, 'w')
    for (f, t), e in groups({X: 'q'}, 'b').items():
        if f == X and (f, t) not in along(X):
            add(f'junction {X}: strays lost' + f' [{t}]' * FINE, Implies(e, Gd.clean_capture({t: 'q'}, 'w', t)))
        elif f != X:
            add(f'junction {X}: Black frozen', Not(e))
# a queen on J: check, and mate
mate = {J: 'q'}
add('J: no white piece takes it', Not(Gd.attacks(mate, 'w', J)))
for (f, t), e in groups(mate, 'w').items():
    add('J: White has no other move' + f' [{f}-{t}]' * FINE, Not(e))
king_stuck('J: king stuck', mate)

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
    print('\n'.join(Gd.show(sol)))
    print(f'K {K[0]},{K[1]}  J {J[0]},{J[1]}  junction ' + ' '.join(f'{X[0]},{X[1]}' for X in XS))
