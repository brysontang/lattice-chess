"""A record of a failed design: the chooser's black half with a strict clock (z3).

Every layout tried is unsat, for a reason that holds for all of them. Once Q has left, the clock
queen C on G can always step towards Q's empty home, so "C on G has only its clock move" (scenario
E below) cannot hold. merged_controller.py replaces this design (see docs/PSPACE-PLAN.md).

White flip pawn F on p0 (pushes once to p1). Black literal queen Q at home h, exits eT / eF as in
exit_control.py. White clock queen C at home c0. The clock's entry square G lies two squares from
h along one of Q's lines, through the square m:
- with Q at home, Q guards G: C stepping onto G is captured by Q;
- Q's extra moves, to m or to G, are each captured at once by White;
- once Q has left through a safe exit, C can pass G and continue to g1, the next square of the
  clock channel, and cannot reach Q.

    python3 scripts/design/half_controller.py G c0 g1     e.g.  6,10 7,10 5,11
"""
import os
import sys
sys.path.insert(0, os.path.dirname(__file__))
from gadget_sat import Gadget


def parse(s):
    return tuple(int(v) for v in s.split(','))


N = 14
p0, p1, eT, eF, h = (5, 5), (5, 6), (6, 6), (6, 7), (6, 8)
G, c0, g1 = (parse(a) for a in sys.argv[1:4])
m = ((h[0] + G[0]) // 2, (h[1] + G[1]) // 2)
assert (h[0] + G[0]) % 2 == 0 and (h[1] + G[1]) % 2 == 0, 'G must be two squares from h on a line'
WHITE_PIECES = 'PNBRQK'

bg = {(x, y): ('P' if y >= 7 else 'p') for y in range(N) for x in range(N)}
bg[(N - 1, N - 1)] = 'K'
bg[(0, 0)] = 'k'
core = {p0: 'P', p1: '.', eT: '.', eF: '.', h: 'q', G: '.', m: '.', c0: 'Q', g1: '.'}
bg.update(core)
x0, y0, w, hgt = 1, 2, 12, 11
free = [(x, y) for x in range(x0, x0 + w) for y in range(y0, y0 + hgt) if (x, y) not in core]
Gd = Gadget(N, bg, free)
region = [(x, y) for x in range(x0 - 2, x0 + w + 2) for y in range(y0 - 2, y0 + hgt + 2)]

UNSET, SET = {}, {p0: '.', p1: 'P'}


def place(state, q=None, c=None):
    o = dict(state)
    if q is not None:
        o[h] = '.'
        o[q] = 'q'
    if c is not None:
        o[c0] = '.'
        o[c] = 'Q'
    return o


def white_takes(over, sq):
    """Some white piece can capture on sq in this scenario."""
    from z3 import Or
    conds = [cond for f, t, cond in Gd.moves(over, 'w', region) if t == sq]
    Gd.solver.add(Or(conds) if conds else False)


for state, flip, safe, guarded, guard_from in (
        (UNSET, {(p0, p1)}, eF, eT, p0),
        (SET, set(), eT, eF, p1)):
    # A. queen at home, clock at home: Q may also step to m or G, but is taken there at once
    Gd.require(state, 'b', region, {(h, eT), (h, eF), (h, m), (h, G)})
    Gd.require(state, 'w', region, flip | {(c0, G)})
    white_takes(place(state, q=m), m)
    white_takes(place(state, q=G), G)
    # B. clock queen stepped onto its entry early: the literal queen takes it
    Gd.require(place(state, c=G), 'b', region, {(h, G), (h, m), (h, eT), (h, eF)})
    # C. queen on the guarded exit: the flip pawn takes it
    white_takes(place(state, q=guarded), guarded)
    # D. queen on the safe exit: the clock is released, nothing takes the queen
    Gd.require(place(state, q=safe), 'w', region, flip | {(c0, G)})
    # E. queen on the safe exit, clock on its entry: the clock runs on to g1 (or back home)
    Gd.require(place(state, q=safe, c=G), 'w', region, flip | {(G, g1), (G, c0)})
    Gd.forbid(place(state, q=safe, c=G), 'b', region, lambda f, t: t == G)

sol = Gd.solve()
if sol is None:
    print('unsat')
else:
    print('\n'.join(Gd.show(sol)))
