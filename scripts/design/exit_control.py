"""Find the walls around the chooser's exit control (scripts/gadgets/controller.mjs) with z3.

A white "flip" pawn W on p0 may push once to p1: that sets its variable. A black queen Q at home h
has two exits: eT, safe once W has pushed (W on p1 no longer guards it), and eF, safe while W has
not (W on p0 does not yet guard it). Every other piece must stay frozen.

    python3 scripts/design/exit_control.py
"""
import os
import sys
sys.path.insert(0, os.path.dirname(__file__))
from gadget_sat import Gadget

N = 12
p0, p1, eT, eF, h = (5, 5), (5, 6), (6, 6), (6, 7), (6, 8)
bg = {(x, y): ('P' if y >= N // 2 else 'p') for y in range(N) for x in range(N)}
bg[(N - 1, N - 1)] = 'K'
bg[(0, 0)] = 'k'
core = {p0: 'P', p1: '.', eT: '.', eF: '.', h: 'q'}
bg.update(core)
x0, y0, w, hgt = 2, 2, 8, 9
free = [(x, y) for x in range(x0, x0 + w) for y in range(y0, y0 + hgt) if (x, y) not in core]
G = Gadget(N, bg, free)
region = [(x, y) for x in range(x0 - 2, x0 + w + 2) for y in range(y0 - 2, y0 + hgt + 2)]

s0 = {}
s1 = {p0: '.', p1: 'P'}


def after(state, e):
    o = dict(state)
    o[h] = '.'
    o[e] = 'q'
    return o


G.require(s0, 'b', region, {(h, eT), (h, eF)})
G.require(s1, 'b', region, {(h, eT), (h, eF)})
G.require(s0, 'w', region, {(p0, p1)})
G.require(s1, 'w', region, set())
G.require(after(s0, eT), 'w', region, {(p0, p1), (p0, eT)})
G.require(after(s0, eF), 'w', region, {(p0, p1)})
G.require(after(s1, eT), 'w', region, set())
G.require(after(s1, eF), 'w', region, {(p1, eF)})
sol = G.solve()
if sol is None:
    print('unsat')
else:
    print('\n'.join(G.show(sol)))
