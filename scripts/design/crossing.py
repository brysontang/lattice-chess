"""Find the walls of a channel crossing with z3 (docs/PSPACE-PLAN.md, "Crossings").

Two straight corridors for black queens, A and B, cross at the square X.

Own wall (default): the corridors run `arm` squares out from X through Black's wall, as channels
(segment.mjs). Requirements:
- a black queen on any corridor square has exactly the moves along straight runs of corridor
  squares (so from X it can turn), and White has no move at all;
- a white queen on any corridor square but X is captured at once by Black (a white queen can only
  reach X by sliding along an arm from a guarded arm end);
- island: a black queen on X is safe; through: White captures a black queen on X at once;
- a black queen is safe on the arm ends, where the crossing meets the next corners.

--hostile: the corridors run through White's wall, as in Fraenkel and Lichtenstein's Figure 5, and
on to the board's edge, where the fixed wall around them is segment.mjs's hostile wall. Each
corridor square within `arm` of X is either lost (White captures a black queen there at once, and
Black cannot recapture) or a stop (safe, with exactly the corridor moves, and White frozen); z3
chooses which. A queen slides past lost squares from stop to stop, so its moves from a lost square
do not matter. X is lost in a through-crossing and a stop in an island. In a through-crossing no
stop has a move onto the other corridor, so a queen can change corridors nowhere; with --late,
such steps are allowed, as in Fraenkel and Lichtenstein's timing: a queen that steps across beside
the crossing has stopped twice, so it reaches the other corridor one move late, like a false
literal. Only the diagonal square and the file square just below X may do so (nothing can stop it
there), or with --anystep any stop: with the centre lost, changing corridors takes three moves
anyway. With the corridors empty, neither side has a move.
--seam d: (with --hostile) White's wall starts d rows above X's row and Black's lies below it, so
the corridors run on into Black's wall.
--checker: (with --hostile) below the diagonal corridor the fixed wall is the pawn checkerboard,
with black pawns on the squares right under the diagonal, down to Black's wall; above it, White's
wall. The diagonal is then the boundary of White's wall and the checkerboard.
--offset dx,dy: (with --hostile, kind through) B runs through X + (dx,dy) instead of X. Two
diagonals of opposite colours cross without a common square, so neither needs a lost centre (but
the four squares where they cross form a block, and no frozen piece fits under it).

With --captures, a black queen on a stop may also move off the corridors, onto an empty square or
taking a wall piece, if that loses it at once (an empty square there is a dead square White
attacks).

    python3 scripts/design/crossing.py A B kind [arm] [--captures] [--hostile] [--seam d]
        [--offset dx,dy] [--margin m] [--late [--anystep]] [--checker] [--core]
        e.g. 0,1 1,1 through 2 --hostile --captures --checker --late
A and B are directions (dx,dy); kind is island or through.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(__file__))
from z3 import And, Or, Not, Implies, Bool
from gadget_sat import Gadget


def parse(s):
    return tuple(int(v) for v in s.split(','))


A, B, KIND = parse(sys.argv[1]), parse(sys.argv[2]), sys.argv[3]
ARM = int(sys.argv[4]) if len(sys.argv) > 4 and not sys.argv[4].startswith('--') else 2

N = 15
HOSTILE = '--hostile' in sys.argv
SEAMED = '--seam' in sys.argv
CHECKER = '--checker' in sys.argv
if HOSTILE:
    # Fraenkel and Lichtenstein's corridors: Black's queens run through White's wall
    X, SEAM = (7, 8), 2   # White's wall from row 2 up; Black's king boxed below
    if SEAMED:
        SEAM = X[1] + int(sys.argv[sys.argv.index('--seam') + 1])
else:
    X, SEAM = (7, 6), 12  # White's wall only from row 12 up: the crossing sits in Black's wall
OFFSET = parse(sys.argv[sys.argv.index('--offset') + 1]) if '--offset' in sys.argv else (0, 0)
XB = (X[0] + OFFSET[0], X[1] + OFFSET[1])   # B's line runs through XB
line = {X, XB}
for d, c in ((A, X), (B, XB)):
    for k in range(1, (N if HOSTILE else ARM + 1)):
        for s in (1, -1):
            t = (c[0] + s * k * d[0], c[1] + s * k * d[1])
            # (--hostile: the corridors run on to the edge of the board, clear of the kings' boxes)
            lo = 2 if SEAMED else SEAM if (CHECKER or '--allchecker' in sys.argv) else SEAM + 2
            if not HOSTILE or (0 <= t[0] < N and lo <= t[1] < N - 1):
                line.add(t)
bg = {(x, y): ('P' if y >= SEAM else 'p') for y in range(N) for x in range(N)}
ALLCHECKER = '--allchecker' in sys.argv
if CHECKER or ALLCHECKER:
    # under the diagonal corridor (through c, direction d): the checkerboard, black under the line
    # (--allchecker: on both sides, with black bishops right above the line, where black pawns
    # would push into it)
    d, c = (A, X) if A[0] and A[1] else (B, XB)
    for (x, y) in list(bg):
        if y >= SEAM and (ALLCHECKER or y - c[1] < (x - c[0]) * d[1] * d[0]):
            bg[(x, y)] = 'p' if (x + y) % 2 == (c[0] + c[1] - 1) % 2 else 'P'
        if ALLCHECKER and y - c[1] == (x - c[0]) * d[1] * d[0] + 1:
            bg[(x, y)] = 'b'
bg[(0, N - 1) if CHECKER else (N - 1, N - 1)] = 'K'   # (in White's wall)
if ALLCHECKER:
    bg[(N - 1, N - 1)] = bg[(0, N - 1)]
    bg[(0, N - 1)] = 'K'   # the top row is checkerboard too (White's king: top left)
bg[(0, 0)] = 'k'
for s in line:
    bg[s] = '.'
if HOSTILE:
    # outside the window: a pawn that would push into a corridor becomes a bishop of its colour
    for (x, y) in line:
        if (x, y - 1) not in line and bg.get((x, y - 1)) == 'P':
            bg[(x, y - 1)] = 'B'
        if (x, y + 1) not in line and bg.get((x, y + 1)) == 'p':
            bg[(x, y + 1)] = 'b'
    near = [s for s in line if abs(s[0] - X[0]) <= ARM and abs(s[1] - X[1]) <= ARM]
    xs, ys = [s[0] for s in near], [s[1] for s in near]
else:
    xs, ys = [s[0] for s in line], [s[1] for s in line]
# the free window: `--margin m` squares (default 2) around the corridor squares checked
M = int(sys.argv[sys.argv.index('--margin') + 1]) if '--margin' in sys.argv else 2
x0, x1 = max(1, min(xs) - M), min(N - 2, max(xs) + M)
y0, y1 = (max(2 if SEAMED else SEAM + 1, min(ys) - M), min(N - 3, max(ys) + M)) if HOSTILE else \
    (max(2, min(ys) - M), min(SEAM - 2, max(ys) + M))
free = [(x, y) for x in range(x0, x1 + 1) for y in range(y0, y1 + 1) if (x, y) not in line]
if '--showbg' in sys.argv:
    # the fixed background, with the free window marked '?'
    for y in range(N - 1, -1, -1):
        print(''.join('?' if (x, y) in free else bg[(x, y)] for x in range(N)))
    sys.exit()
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


CORE = '--core' in sys.argv or '--finecore' in sys.argv
FINE = '--finecore' in sys.argv
CAPTURES = '--captures' in sys.argv
GROUPS = {}


def add(name, c):
    GROUPS.setdefault(name, []).append(c)


def fine(f, t):
    return f' [{f}-{t}]' if FINE else ''


def exact_moves(s, when=True):
    """A black queen on s has exactly the moves along straight runs of corridor squares (and,
    with --captures, other moves that lose it at once); White has no move at all."""
    over = {s: 'q'}
    want = {(s, t) for t in along(s)}
    for (f, t), e in groups(over, 'b').items():
        if (f, t) in want:
            add(f'black queen on {s}: exact moves' + fine(f, t), Implies(when, e))
        elif CAPTURES and f == s:
            add(f'black queen on {s}: exact moves' + fine(f, t),
                Implies(when, Implies(e, Gd.clean_capture({s: '.', t: 'q'}, 'w', t))))
        else:
            add(f'black queen on {s}: exact moves' + fine(f, t), Implies(when, Not(e)))
    for (f, t), e in groups(over, 'w').items():
        add(f'black queen on {s}: White frozen' + fine(f, t), Implies(when, Not(e)))


if HOSTILE:
    A_LINE = {t for t in line if (t[0] - X[0]) * A[1] == (t[1] - X[1]) * A[0]}
    # the diagonal square and the file square just below X: no wall stops a queen stepping across
    # between them (docs/PSPACE-PLAN.md, "Crossings"), so --late allows it
    LATE = '--late' in sys.argv
    D = A if A[0] else B
    BESIDE = {(X[0] - D[0], X[1] - D[1]) if D[1] > 0 else (X[0] + D[0], X[1] + D[1]), (X[0], X[1] - 1)}
    if OFFSET != (0, 0):
        assert KIND == 'through' and X not in {t for t in line if (t[0] - XB[0]) * B[1] == (t[1] - XB[1]) * B[0]}
    lost = {s: Bool(f'lost_{s[0]}_{s[1]}') for s in near}
    for s in sorted(near):
        # lost: White takes a black queen there at once, cleanly; stop: safe, exact moves
        S.add(Implies(lost[s], Gd.clean_capture({s: 'q'}, 'w', s)))
        add(f'black queen on {s}: stop safe', Implies(Not(lost[s]), Not(Gd.attacks({s: 'q'}, 'w', s))))
        exact_moves(s, Not(lost[s]))
        if KIND == 'through' and (s != X or OFFSET != (0, 0)):
            # no stop has a move onto the other corridor (the moves through X stay on one corridor),
            # except, with --late, between the two squares just below X
            for t in along(s):
                if (t != X or OFFSET != (0, 0)) and t in lost and (t in A_LINE) != (s in A_LINE) \
                        and not (LATE and ({s, t} == BESIDE or '--anystep' in sys.argv)):
                    add(f'no turn {s}-{t}', Or(lost[s], lost[t]))
    if OFFSET == (0, 0):
        add('centre', lost[X] if KIND == 'through' else Not(lost[X]))
    # with the corridors empty, neither side has a move
    for side in 'wb':
        for (f, t), e in groups({}, side).items():
            add(f'empty corridors: {"White" if side == "w" else "Black"} frozen' + fine(f, t), Not(e))
else:
    ENDS = {(X[0] + s * ARM * d[0], X[1] + s * ARM * d[1]) for d in (A, B) for s in (1, -1)}
    for s in [s for s in sorted(line) if x0 <= s[0] <= x1 and y0 <= s[1] <= y1]:
        exact_moves(s)
        if s in ENDS:
            # the arm ends meet the next corners, where queens stop: they must be safe
            add(f'black queen on {s} safe', Not(Gd.attacks({s: 'q'}, 'w', s)))
        if s != X:
            # a white queen that stops on the channel is captured, and White cannot recapture (a
            # white queen can only slide to the centre along an arm, from a guarded arm end)
            add(f'white queen on {s} captured', Gd.clean_capture({s: 'Q'}, 'b', s))
    if KIND == 'through':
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
    if HOSTILE:
        m = S.model()
        print('stops: ' + ' '.join(str(s) for s in sorted(near) if not m.eval(lost[s], model_completion=True)))
