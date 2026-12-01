"""Find the walls of a channel crossing with z3 (docs/PSPACE-PLAN.md, "Crossings").

Two straight channels for black queens, A and B, cross at the square X inside Black's wall. Each
runs `arm` squares out from X on both sides. Requirements:
- a black queen on any channel square has exactly the moves along straight runs of channel
  squares (so from X it can turn), and White has no move at all;
- a white queen on any channel square but X is captured at once by Black (the channels are
  Black's; a white queen can only reach X by sliding along an arm from a guarded arm end);
- island: a black queen on X is safe; through: White captures a black queen on X at once, so
  queens pass X but cannot stop or turn there;
- a black queen is safe on the arm ends, where the crossing meets the next corners.
With --captures, a black queen may also capture a wall piece, if that loses it at once.
With --long, the corridors run on to the board's edge; outside the window the wall is the hostile
segment of segment.mjs, and only corridor squares inside the window are checked.
With --hops (and --hostile), only the turns are guarded: the centre of a through-crossing, and
every square of one corridor that a queen on the other can step onto in one move.
With --centre (and --hostile), only the centre is guarded, as in Fraenkel and Lichtenstein: a
queen that steps from one corridor onto the other beside the crossing has stopped first, so it
reaches the other corridor one move late, and a late literal makes the attack fail anyway.
With --hostile, the corridors run through White's wall instead, as in Fraenkel and Lichtenstein's
Figure 5: a black queen is lost on every corridor square except an island's centre, which is safe
for Black and where a white queen is lost.

    python3 scripts/design/crossing.py A B kind [arm] [--captures] [--hostile] [--core]
        e.g. 0,1 1,1 through 2 --hostile --captures
A and B are directions (dx,dy); kind is island or through.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(__file__))
from z3 import And, Or, Not, Implies
from gadget_sat import Gadget, WHITE


def parse(s):
    return tuple(int(v) for v in s.split(','))


A, B, KIND = parse(sys.argv[1]), parse(sys.argv[2]), sys.argv[3]
ARM = int(sys.argv[4]) if len(sys.argv) > 4 and not sys.argv[4].startswith('--') else 2
N = 15
HOSTILE = '--hostile' in sys.argv
if HOSTILE:
    # Fraenkel and Lichtenstein's corridors: Black's queens run through White's wall, where every
    # square is attacked by White except the designated stops (an island's centre)
    X, SEAM = (7, 8), 2   # White's wall from row 2 up; Black's king boxed below
else:
    X, SEAM = (7, 6), 12  # White's wall only from row 12 up: the crossing sits in Black's wall
LONG = '--long' in sys.argv
line = {X}
for d in (A, B):
    for k in range(1, (N if LONG else ARM + 1)):
        for s in (1, -1):
            t = (X[0] + s * k * d[0], X[1] + s * k * d[1])
            # (--long: the corridors run on through the hostile wall, as segment.mjs builds them)
            if 0 <= t[0] < N and SEAM + 2 <= t[1] < N - 1 if LONG else True:
                line.add(t)
bg = {(x, y): ('P' if y >= SEAM else 'p') for y in range(N) for x in range(N)}
bg[(N - 1, N - 1)] = 'K'
bg[(0, 0)] = 'k'
for s in line:
    bg[s] = '.'
if LONG:
    # outside the window: a white pawn that would push into a corridor becomes a bishop
    for (x, y) in line:
        if (x, y - 1) not in line and bg.get((x, y - 1)) == 'P':
            bg[(x, y - 1)] = 'B'
    near = [s for s in line if abs(s[0] - X[0]) <= ARM and abs(s[1] - X[1]) <= ARM]
    xs, ys = [s[0] for s in near], [s[1] for s in near]
else:
    xs, ys = [s[0] for s in line], [s[1] for s in line]
x0, x1 = max(1, min(xs) - 2), min(N - 2, max(xs) + 2)
y0, y1 = (max(SEAM + 1, min(ys) - 2), min(N - 3, max(ys) + 2)) if HOSTILE else \
    (max(2, min(ys) - 2), min(SEAM - 2, max(ys) + 2))
free = [(x, y) for x in range(x0, x1 + 1) for y in range(y0, y1 + 1) if (x, y) not in line]
Gd = Gadget(N, bg, free)
S = Gd.solver
region = [(x, y) for x in range(N) for y in range(N)]


def groups(over, side):
    g = {}
    for f, t, cond in Gd.moves(over, side, region):
        g.setdefault((f, t), []).append(cond)
    return {k: Or(v) for k, v in g.items()}


DIRS = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]


def along(s):
    out = set()
    for dx, dy in DIRS:
        t = (s[0] + dx, s[1] + dy)
        while t in line:
            out.add(t)
            t = (t[0] + dx, t[1] + dy)
    return out


from z3 import Bool
CORE = '--core' in sys.argv or '--finecore' in sys.argv
GROUPS = {}


def add(name, c):
    GROUPS.setdefault(name, []).append(c)


CAPTURES = '--captures' in sys.argv
HOPS = '--hops' in sys.argv
CENTRE = '--centre' in sys.argv
A_LINE = {t for t in line if (t[0] - X[0]) * A[1] == (t[1] - X[1]) * A[0]}
B_LINE = {t for t in line if (t[0] - X[0]) * B[1] == (t[1] - X[1]) * B[0]}
ENDS = {(X[0] + s * ARM * d[0], X[1] + s * ARM * d[1]) for d in (A, B) for s in (1, -1)}


def opp_white(over, t):
    return Gd.is_(Gd.content(t, over), WHITE)


# queens are placed on the corridor squares near the crossing (with --long, the corridors run on
# into the fixed wall outside the window, which is only partly modelled near its edges)
inside = sorted(near) if LONG else [s for s in sorted(line) if x0 <= s[0] <= x1 and y0 <= s[1] <= y1]
for s in inside:
    over = {s: 'q'}
    want = {(s, t) for t in along(s)}
    fine = (lambda f, t: f' [{f}-{t}]') if '--finecore' in sys.argv else (lambda f, t: '')
    for (f, t), e in groups(over, 'b').items():
        if (f, t) in want:
            add(f'black queen on {s}: exact moves' + fine(f, t), e)
        elif CAPTURES and f == s:
            # (--captures) the queen may take a wall piece only where it is lost at once
            after = {s: '.', t: 'q'}
            add(f'black queen on {s}: exact moves' + fine(f, t),
                Implies(e, And(opp_white(over, t), Gd.clean_capture(after, 'w', t))))
        else:
            add(f'black queen on {s}: exact moves' + fine(f, t), Not(e))
    if HOSTILE and not HOPS and not CENTRE:
        # every corridor square is hostile (White takes a black queen there, cleanly), except an
        # island's centre, which is safe for Black and defended against a white queen
        if not (KIND == 'island' and s == X):
            add(f'black queen on {s} lost', Gd.clean_capture(over, 'w', s))
    if HOPS and s != X:
        # (--hops) a queen may not turn except at the centre: wherever a queen on one corridor can
        # step onto the other corridor in one move, White takes it there
        mine = A_LINE if s in A_LINE else B_LINE
        for (f, t), e in groups(over, 'b').items():
            if f == s and t in line and t != X and t not in mine:
                add(f'hop {s}-{t} punished', Implies(e, Gd.clean_capture({t: 'q'}, 'w', t)))
    elif s in ENDS:
        # where queens stop (the arm ends, and an island's centre) they must be safe
        add(f'black queen on {s} safe', Not(Gd.attacks(over, 'w', s)))
    for (f, t), e in groups(over, 'w').items():
        # (in a hostile corridor White's only moves are captures of the queen itself)
        if not (HOSTILE and t == s):
            add(f'black queen on {s}: White frozen' + fine(f, t), Not(e))
    # a white queen that stops on the channel is captured, and White cannot recapture. The centre
    # is exempt: a white queen can only slide there along an arm, from a guarded arm end.
    if s != X and not HOSTILE:
        add(f'white queen on {s} captured', Gd.clean_capture({s: 'Q'}, 'b', s))
if HOSTILE and KIND == 'island':
    add('centre: a black queen there is safe', Not(Gd.attacks({X: 'q'}, 'w', X)))
    add('centre: a white queen there is lost', Gd.clean_capture({X: 'Q'}, 'b', X))
elif KIND == 'through':
    add('centre: a black queen there is lost', Gd.clean_capture({X: 'q'}, 'w', X))
else:
    add('centre: a black queen there is safe', Not(Gd.attacks({X: 'q'}, 'w', X)))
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
