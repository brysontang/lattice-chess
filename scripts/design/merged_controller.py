"""Find the walls of a full Boolean controller for a White variable with z3.

A white flip pawn F on p0 sets the variable by pushing once to p1. Two queens sit beside it:
- Q (black) carries the variable's literal into Black's attack. Its exits eT / eF are controlled
  by F guarding them, as in exit_control.py.
- C (white) carries the literal "set" into White's attack. Its exit is p0 itself, uncovered when
  F pushes (same-coloured control: F blocks the exit until then).
Both queens attack one shared clock square E. Whichever queen leaves home first frees E for the
other, which then runs its side's clock from E. A queen that steps onto E early is captured there
by the other queen, which then runs its own clock instead.

Requirements, in both states (unset: F on p0; set: F on p1). With --relaxed, once a queen has
left, other pieces may also make quiet moves into or through the squares the queens vacated:
- home, Black to move: only Q moves, without capturing, and every square it can reach except its
  safe exit is capturable at once by White;
- home, White to move: only C and F move (F only pushes), without capturing, and every square C
  can reach except its uncovered exit is capturable at once by Black;
- Q on its guarded exit is captured; Q on its safe exit is not, and then C can step onto E, where
  Black cannot capture it;
- (set only) C on its exit is not capturable, Q can then step onto E, and nothing captures it there.

With --channels, also leave room for the channels and clocks to leave the controller (see the
second pass at the end).

    python3 scripts/design/merged_controller.py h c E [--relaxed] [--channels] [--margin m]
    e.g.  python3 scripts/design/merged_controller.py 1,-3 0,-1 2,-3 --channels --margin 3
"""
import os
import sys
sys.path.insert(0, os.path.dirname(__file__))
from z3 import And, Or, Not, Implies
from gadget_sat import Gadget, CODE, WHITE, BLACK


def parse(s):
    return tuple(int(v) for v in s.split(','))


# A layout is given relative to the flip pawn's square p0 = (0,0), as listed by
# controller_layouts.py: Q's home h, C's home c and the clock square E. The exits are on the file
# beside the pawn: eT = (dx,1), eF = (dx,2) with dx = +1 or -1, taken from h's side.
args = [a for i, a in enumerate(sys.argv[1:], 1) if not a.startswith('--') and sys.argv[i - 1] != '--margin']
RELAXED = '--relaxed' in sys.argv
rel_h, rel_c, rel_E = (parse(a) for a in args[:3])
dx = 1 if rel_h[0] > 0 else -1
N = 15
P0 = (7, 7)
at = lambda r: (P0[0] + r[0], P0[1] + r[1])
p0, p1 = P0, at((0, 1))
eT, eF, h, c, E = at((dx, 1)), at((dx, 2)), at(rel_h), at(rel_c), at(rel_E)

bg = {(x, y): ('P' if y >= P0[1] + 1 else 'p') for y in range(N) for x in range(N)}
bg[(N - 1, N - 1)] = 'K'
bg[(0, 0)] = 'k'
core = {p0: 'P', p1: '.', eT: '.', eF: '.', h: 'q', E: '.', c: 'Q'}
bg.update(core)
x0, y0, w, hgt = 1, 2, N - 2, N - 4  # window: off the first and last two ranks
if '--margin' in sys.argv:  # or only the core's bounding box plus a margin
    mg = int(sys.argv[sys.argv.index('--margin') + 1])
    xs, ys = [q[0] for q in core], [q[1] for q in core]
    x0, y0 = max(1, min(xs) - mg), max(2, min(ys) - mg)
    w, hgt = min(N - 2, max(xs) + mg) - x0 + 1, min(N - 3, max(ys) + mg) - y0 + 1
free = [(x, y) for x in range(x0, x0 + w) for y in range(y0, y0 + hgt) if (x, y) not in core]
Gd = Gadget(N, bg, free)
S = Gd.solver
region = [(x, y) for x in range(x0 - 2, x0 + w + 2) for y in range(y0 - 2, y0 + hgt + 2)
          if 0 <= x < N and 0 <= y < N]

UNSET, SET = {}, {p0: '.', p1: 'P'}


def with_(state, **moves):
    """state plus queens moved: q=square or None (removed), c=square or None."""
    o = dict(state)
    if 'q' in moves:
        o[h] = '.'
        if moves['q'] is not None:
            o[moves['q']] = 'q'
    if 'c' in moves:
        o[c] = '.'
        if moves['c'] is not None:
            o[moves['c']] = 'Q'
    return o


def groups(over, side):
    g = {}
    for f, t, cond in Gd.moves(over, side, region):
        g.setdefault((f, t), []).append(cond)
    return {k: Or(v) for k, v in g.items()}


def is_opp(over, side, t):
    return Gd.is_(Gd.content(t, over), BLACK if side == 'w' else WHITE)


def can_capture(over, side, sq):
    """`side` can capture on sq, which holds an enemy piece in `over`."""
    return Gd.attacks(over, side, sq)


def only_from(over, side, allowed):
    for (f, t), e in groups(over, side).items():
        if f not in allowed:
            S.add(Not(e))


def no_captures(over, side, exempt=()):
    for (f, t), e in groups(over, side).items():
        if t not in exempt:
            S.add(Not(And(e, is_opp(over, side, t))))


def can(over, side, f, t):
    e = groups(over, side).get((f, t))
    S.add(e if e is not None else False)


def cannot_capture(over, side, sq):
    S.add(Not(can_capture(over, side, sq)))


def via(f, t, sqs):
    """The move f-t lands on, or slides through, one of the squares sqs."""
    if t in sqs:
        return True
    dx, dy = t[0] - f[0], t[1] - f[1]
    if dx and dy and abs(dx) != abs(dy):
        return False
    n = max(abs(dx), abs(dy))
    sx, sy = (dx > 0) - (dx < 0), (dy > 0) - (dy < 0)
    return any((f[0] + i * sx, f[1] + i * sy) in sqs for i in range(1, n))


def quiet_only(over, side, allowed, vacated):
    """No captures; moves only from `allowed`, or (relaxed) into or through vacated squares."""
    no_captures(over, side)
    for (f, t), e in groups(over, side).items():
        if f not in allowed and not (RELAXED and via(f, t, vacated)):
            S.add(Not(e))


for state, F, safe, guarded in ((UNSET, p0, eF, eT), (SET, p1, eT, eF)):
    # home, Black to move
    only_from(state, 'b', {h})
    no_captures(state, 'b')
    for t in (eT, eF, E):
        can(state, 'b', h, t)
    for (f, t), e in groups(state, 'b').items():
        if f == h and t != safe:
            S.add(Implies(e, can_capture(with_(state, q=t), 'w', t)))
    # home, White to move
    only_from(state, 'w', {c, F})
    no_captures(state, 'w')
    can(state, 'w', c, E)
    exit_ = p0 if state is SET else None
    for (f, t), e in groups(state, 'w').items():
        if f == F:
            S.add(e if (state is UNSET and t == p1) else Not(e))
        elif f == c and t != exit_:
            S.add(Implies(e, can_capture(with_(state, c=t), 'b', t)))
    if state is SET:
        can(state, 'w', c, p0)
    # Q on the guarded exit is captured; on the safe exit it is not, and C may take E
    S.add(can_capture(with_(state, q=guarded), 'w', guarded))
    o = with_(state, q=safe)
    quiet_only(o, 'w', {c, F}, {h})
    can(o, 'w', c, E)
    o2 = with_(state, q=safe, c=E)
    quiet_only(o2, 'b', {safe}, {h, c})
    # C on E early (Q at home): Q takes it
    S.add(can_capture(with_(state, c=E), 'b', E))

# set state: C on its exit p0 is safe, Q can take E, and nothing takes Q there
o = with_(SET, c=p0)
quiet_only(o, 'b', {h}, {c})
can(o, 'b', h, E)
o2 = with_(SET, c=None, q=E)
quiet_only(o2, 'w', set(), {h, c})

if '--channels' in sys.argv:
    # Second pass: room for the channels and clocks to leave the controller. Each first square is
    # one of the eight neighbours of its exit, chosen by z3 through selector variables.
    from z3 import Bool
    core_sqs = {p0, p1, eT, eF, h, c, E}

    def nbrs(sq):
        return [(sq[0] + a, sq[1] + b) for a in (-1, 0, 1) for b in (-1, 0, 1)
                if (a, b) != (0, 0) and (sq[0] + a, sq[1] + b) in Gd.var]

    def reach(over, side, f, t):
        e = groups(over, side).get((f, t))
        return e if e is not None else False

    def pick(name, cands, cond):
        sel = {t: Bool(f'{name}_{t[0]}_{t[1]}') for t in cands if t not in core_sqs}
        S.add(Or(list(sel.values())))
        for t, b in sel.items():
            S.add(Implies(b, cond(t)))
        return sel

    def not_from(states_sqs, t, side):
        return And([Not(reach(st, side, f, t)) for st, f in states_sqs])

    # Q's not-v channel leaves eF; Q cannot get there from home or from eT in one move
    oU, oS = with_(UNSET, q=eF), with_(SET, q=eT)
    n1 = pick('n1', nbrs(eF), lambda t: And(
        reach(oU, 'b', eF, t), Not(can_capture(with_(UNSET, q=t), 'w', t)),
        not_from([(UNSET, h), (SET, h), (oS, eT)], t, 'b')))
    # the detour: from eT one step to x, then on to the same first square, one move late
    for t, b in n1.items():
        S.add(Implies(b, Or([And(reach(oS, 'b', eT, x), Not(can_capture(with_(SET, q=x), 'w', x)),
                                 reach(with_(SET, q=x), 'b', x, t),
                                 Not(can_capture(with_(SET, q=t), 'w', t)))
                             for x in nbrs(eT) if x not in core_sqs and x != t])))
    # Q's v channel leaves eT; not reachable from home or from eF in one move
    pick('m1', nbrs(eT), lambda t: And(
        reach(oS, 'b', eT, t), Not(can_capture(with_(SET, q=t), 'w', t)),
        not_from([(UNSET, h), (SET, h), (oU, eF)], t, 'b')))
    # C's channel leaves p0 once the pawn has pushed; not reachable from home
    pick('k1', nbrs(p0), lambda t: And(
        reach(with_(SET, c=p0), 'w', p0, t), Not(can_capture(with_(SET, c=t), 'b', t)),
        not_from([(UNSET, c), (SET, c)], t, 'w')))
    # the clocks leave E: White's when Q has gone, Black's when C has gone, in both states
    for st in (UNSET, SET):
        pick(f'g1{len(st)}', nbrs(E), lambda t, st=st: And(
            reach(with_(st, q=None, c=E), 'w', E, t),
            Not(can_capture(with_(st, q=None, c=t), 'b', t))))
        pick(f'h1{len(st)}', nbrs(E), lambda t, st=st: And(
            reach(with_(st, c=None, q=E), 'b', E, t),
            Not(can_capture(with_(st, c=None, q=t), 'w', t))))

sol = Gd.solve()
if sol is None:
    print('unsat')
else:
    print('\n'.join(Gd.show(sol)))
