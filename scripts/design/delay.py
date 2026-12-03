"""Find the walls of a delay line with z3 (docs/PSPACE-PLAN.md, "Altars").

A delay line holds a black queen back by k moves: k white pieces stand on k consecutive squares
D_1..D_k of a hostile corridor through White's wall (direction --dir, default (1,1)), and the
queen eats them one by one. Fraenkel and Lichtenstein's delay lines are pawns. On a diagonal
going down, a pawn on D_i would attack the queen standing on D_{i-1}, so z3 chooses the pieces
among pawns, bishops and rooks.

Requirements:
- with no queen, neither side has a move;
- the corridor before and after the delay line is lost: White takes a queen there at once and
  Black cannot take back (a queen slides past those squares);
- a queen that has eaten D_i stands safe on it, White has no move, and its moves off the corridor
  lose it at once (with D_1..D_{i-1} eaten too);
- once the queen has passed, White has no move;
- --period: the walls repeat along the corridor, so that the line can be made any length. Every
  free square s in the middle band (next to D_2..D_{k-1}) holds what s + dir holds.

    python3 scripts/design/delay.py [--dir 1,1] [--k 4] [--size 19] [--margin 2] [--period]
        [--checker] [--spacing 1] [--core | --finecore]

--checker puts the checkerboard below the corridor instead of White's wall, as under the
controller's v channel (a corridor up and to the right only). --spacing s puts a delay piece on
every s-th square only; a queen slides past the squares between, which are lost.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(__file__))
from z3 import And, Or, Not, Implies, Bool
from gadget_sat import Gadget, CODE


def opt(name, default):
    return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else default


D = tuple(int(t) for t in opt('--dir', '1,1').split(','))
K = int(opt('--k', '4'))
N = int(opt('--size', '19'))
M = int(opt('--margin', '2'))
SEAM = 2
FINE = '--finecore' in sys.argv
# the corridor: a line through the board's middle, D_1..D_k in its middle
c = (N // 2, N // 2)
line = []
for t in range(-N, N):
    s = (c[0] + t * D[0], c[1] + t * D[1])
    if 1 <= s[0] <= N - 2 and SEAM + 2 <= s[1] <= N - 3:
        line.append(s)
SP = int(opt('--spacing', '1'))
mid = len(line) // 2 - (SP * (K - 1) + 1) // 2
DEL = line[mid:mid + SP * (K - 1) + 1:SP]
before, after = line[:mid], line[mid + SP * (K - 1) + 1:]
# (--spacing s) a delay piece on every s-th square, the squares between them lost
between = [q for q in line[mid:mid + SP * (K - 1) + 1] if q not in DEL]
corr = set(line)
bg = {(x, y): ('P' if y >= SEAM else 'p') for y in range(N) for x in range(N)}
bg[(0, N - 1)] = 'K'
bg[(0, 0)] = 'k'
for s in corr:
    bg[s] = '.'
CHECKER = '--checker' in sys.argv
if CHECKER:
    # (--checker) the corridor of the checkerboard's kind, like the controller's v channel and the
    # region's diagonals: below and to the right of it the checkerboard, black pawns under its
    # squares and white pawns that take on them, down to Black's wall
    assert D == (1, 1), '--checker is for a corridor up and to the right'
    c0 = c[0] - c[1]
    for (x, y) in list(bg):
        k = x - y - c0
        if k > 0 and y >= SEAM:
            bg[(x, y)] = 'p' if k % 2 else 'P'
for s in corr:
    u = (s[0], s[1] - 1)
    if u not in corr and bg.get(u) == 'P':
        bg[u] = 'B'
core = DEL + between + before[-2:] + after[:2]
free = sorted({(x, y) for (cx, cy) in core for x in range(cx - M, cx + M + 1) for y in range(cy - M, cy + M + 1)
               if 1 <= x <= N - 2 and SEAM + 1 <= y <= N - 3 and (x, y) not in corr} | set(DEL))
Gd = Gadget(N, bg, free, alpha='.PpBbRr')
S = Gd.solver
for s in DEL:
    S.add(Or([Gd.var[s] == CODE[p] for p in 'PBR']))
if '--period' in sys.argv:
    band = {(x, y) for (cx, cy) in DEL[1:-1] for x in range(cx - M, cx + M + 1) for y in range(cy - M, cy + M + 1)}
    for s in free:
        t = (s[0] + SP * D[0], s[1] + SP * D[1])
        if s in band and t in band and t in Gd.var:
            S.add(Gd.var[s] == Gd.var[t])
region = [(x, y) for x in range(N) for y in range(N)]
GROUPS = {}


def add(name, cond):
    GROUPS.setdefault(name, []).append(cond)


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
        while t in corr:
            out.add((s, t))
            t = (t[0] + d[0], t[1] + d[1])
    return out


frozen('empty: White frozen', {}, 'w')
frozen('empty: Black frozen', {}, 'b')
eaten = {}
for s in before[-M - 2:]:
    add(f'before {s} lost', Gd.clean_capture({s: 'q'}, 'w', s))
for i, s in enumerate(DEL):
    for b in between:
        if line.index(DEL[i - 1]) < line.index(b) < line.index(s) if i else False:
            add(f'{b} lost', Gd.clean_capture({**eaten, b: 'q'}, 'w', b))
    over = {**eaten, s: 'q'}
    add(f'D{i + 1}: queen safe', Not(Gd.attacks(over, 'w', s)))
    frozen(f'D{i + 1}: White frozen', over, 'w')
    for (f, t), e in groups(over, 'b').items():
        if f == s and (f, t) not in along(s):
            add(f'D{i + 1}: strays lost' + f' [{t}]' * FINE, Implies(e, Gd.clean_capture({**eaten, t: 'q'}, 'w', t)))
        elif f != s:
            add(f'D{i + 1}: Black frozen', Not(e))
    eaten[s] = '.'
for s in after[:M + 2]:
    add(f'after {s} lost', Gd.clean_capture({**eaten, s: 'q'}, 'w', s))
frozen('passed: White frozen', eaten, 'w')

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
    print('delay: ' + ' '.join(f'{s[0]},{s[1]}' for s in DEL))
