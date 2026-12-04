"""Find the walls of a one-way Boolean controller for a pair of White variables with z3
(docs/PSPACE-PLAN.md, "The one-way controller").

`encode`'s variables come in pairs: a_i ("x_i set true") and b_i ("x_i set false"). `G3Pairs.lean`
proves that taking away the moves that set both keeps the game's value, so the board should make
setting both impossible. Here two white flip pawns Fa and Fb stand diagonally below one black
target T, on p0a and p0b; setting a_i is Fa taking T, setting b_i is Fb taking T. Once one pawn
stands on T's square s, the other has nothing left to take.

Each variable keeps a merged controller (merged_controller.py): a black queen Q with two exits and
a white queen C with one, both attacking a clock square E. For a_i:
- eTa (Q's exit for "a_i true") is the square Fa guards from home besides s: safe once Fa has gone;
- eFa (Q's exit for "a_i false") is a square a pawn on s guards: safe only while neither pawn has
  moved. The negative literals of a pair only ever occur together in `encode`'s terms ("x_i
  unset"), so a queen for "a_i false" need not be free once b_i is set;
- C's exit is p0a, which Fa leaves when it takes T.
The pair's walls are symmetric about s's file, so the requirements are written for a_i alone, in
the three states unset, a_i set and b_i set; b_i's follow by symmetry.

Layout, relative to p0a = (0,0): s = (1,1), p0b = (2,0), eTa = (-1,1), eFa = (0,2); Q's home h,
C's home c and E are the arguments.

Requirements in each state (as in merged_controller.py; --relaxed and --captures likewise):
- home, Black to move: only the Q's move; Qa reaches eTa, eFa and E, and every other square it can
  reach than its safe exit loses it at once;
- home, White to move: only the C's and the pawns move, the pawns only by taking T and only while
  unset; Ca reaches E, and p0a once a_i is set; every other square loses it at once;
- Qa on a guarded exit is captured; on its safe exit it is not, Ca then steps onto E, and with Ca
  there Black's only moves are Qa's (and Qb's at home);
- Ca on E early is captured by Qa;
- a_i set: Ca on p0a is safe, Qa then takes E, and nothing captures it there.

The black pieces right above the flip pawns (the lids) hold the target in place. With `--lids
pawn` they are black pawns: once a flip pawn has gone, its lid may push into the empty square, so
the states "a_i set, lid in" and "b_i set, lid in" join the others, with every requirement of
a_i set or b_i set; there Ca leaves by taking the lid on p0a.

    python3 scripts/design/paired_controller.py h c E [--relaxed] [--captures] [--clean]
        [--lids pawn] [--size n] [--margin m] [--core | --finecore] [--show]
    e.g. python3 scripts/design/paired_controller.py -2,0 0,-2 -1,-1 --relaxed --captures
"""
import os
import sys
sys.path.insert(0, os.path.dirname(__file__))
from z3 import And, Or, Not, Implies, Bool
from gadget_sat import Gadget, CODE, WHITE, BLACK


def parse(v):
    return tuple(int(t) for t in v.split(','))


def opt(name, default):
    return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else default


args = [a for i, a in enumerate(sys.argv[1:], 1) if not a.startswith('--') and sys.argv[i - 1] not in ('--margin', '--size', '--lids')]
rel_h, rel_c, rel_E = (parse(a) for a in args[:3])
RELAXED = '--relaxed' in sys.argv
CAPTURES = '--captures' in sys.argv
CLEAN = '--clean' in sys.argv
FINE = '--finecore' in sys.argv
LIDS = opt('--lids', None)
N = int(opt('--size', '15'))
M = int(opt('--margin', '2'))
X0 = N // 2 - 1                      # p0a's file; s's file X0 + 1 is the axis of symmetry
Y0 = N // 2
at = lambda r: (X0 + r[0], Y0 + r[1])
mir = lambda q: (2 * (X0 + 1) - q[0], q[1])
p0a, s, p0b = at((0, 0)), at((1, 1)), at((2, 0))
eTa, eFa = at((-1, 1)), at((0, 2))
ha, ca, Ea = at(rel_h), at(rel_c), at(rel_E)
eTb, eFb, hb, cb, Eb = mir(eTa), mir(eFa), mir(ha), mir(ca), mir(Ea)
lidA, lidB = at((0, 1)), at((2, 1))

# White's wall above the pawns' row, Black's below (outside the window only)
bg = {(x, y): ('P' if y >= Y0 + 1 else 'p') for y in range(N) for x in range(N)}
bg[(N - 1, N - 1)] = 'K'
bg[(0, 0)] = 'k'
core = {p0a: 'P', p0b: 'P', s: 'r', eTa: '.', eFa: '.', eTb: '.', eFb: '.', ha: 'q', hb: 'q', ca: 'Q', cb: 'Q',
        Ea: '.', Eb: '.'}
if LIDS:
    core.update({lidA: 'p', lidB: 'p'})
assert len(core) == (15 if LIDS else 13), 'layout squares overlap'
bg.update(core)
xs, ys = [q[0] for q in core], [q[1] for q in core]
x0, x1 = max(1, min(xs) - M), min(N - 2, max(xs) + M)
y0, y1 = max(2, min(ys) - M), min(N - 3, max(ys) + M)
free = [(x, y) for x in range(x0, x1 + 1) for y in range(y0, y1 + 1) if (x, y) not in core]
if '--show' in sys.argv:
    for y in range(N - 1, -1, -1):
        print(''.join('?' if (x, y) in free else bg[(x, y)] for x in range(N)))
    sys.exit()
Gd = Gadget(N, bg, free, alpha='.PpNnBbRr' if N < 16 else '.PpBbRr')
S = Gd.solver
# the walls are symmetric about s's file
for q in free:
    m = mir(q)
    if m in Gd.var and q < m:
        S.add(Gd.var[q] == Gd.var[m])
region = [(x, y) for x in range(x0 - 2, x1 + 3) for y in range(y0 - 2, y1 + 3) if 0 <= x < N and 0 <= y < N]

U = {}
A = {p0a: '.', s: 'P'}
B = {p0b: '.', s: 'P'}
A2 = {p0a: 'p', s: 'P', lidA: '.'}       # a set, and the lid has pushed into p0a
B2 = {p0b: 'p', s: 'P', lidB: '.'}
# (name, state, which variable is set, the lid push Black may make there)
STATES = [('unset', U, None, set()), ('a set', A, 'a', {(lidA, p0a)} if LIDS else set()),
          ('b set', B, 'b', {(lidB, p0b)} if LIDS else set())]
if LIDS:
    STATES += [('a set, lid in', A2, 'a', set()), ('b set, lid in', B2, 'b', set())]


def with_(state, qa='home', ca_='home'):
    """The state with Qa moved (to a square, or None: removed) and Ca likewise."""
    o = dict(state)
    if qa != 'home':
        o[ha] = '.'
        if qa is not None:
            o[qa] = 'q'
    if ca_ != 'home':
        o[ca] = '.'
        if ca_ is not None:
            o[ca_] = 'Q'
    return o


def groups(over, side):
    g = {}
    for f, t, cond in Gd.moves(over, side, region):
        g.setdefault((f, t), []).append(cond)
    return {k: Or(v) for k, v in g.items()}


GROUPS, GROUP = {}, ['setup']


def add(cond, tag=None):
    name = f'{GROUP[0]} [{tag}]' if FINE and tag else GROUP[0]
    GROUPS.setdefault(name, []).append(cond)


def is_opp(over, side, t):
    return Gd.is_(Gd.content(t, over), BLACK if side == 'w' else WHITE)


def takes(over, side, sq):
    return Gd.clean_capture(over, side, sq) if CLEAN else Gd.attacks(over, side, sq)


def can(over, side, f, t):
    e = groups(over, side).get((f, t))
    add(e if e is not None else False, f'{f}-{t}')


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


def quiet_only(over, side, allowed, vacated, lose_ok=None, extra=()):
    """Moves only from `allowed` (or, relaxed, into or through vacated squares), and no captures,
    except `extra` moves, and except that the piece on a square of `lose_ok` (square -> letter) may
    capture where the other side takes it back at once."""
    lose_ok = lose_ok or {}
    other = 'b' if side == 'w' else 'w'
    for (f, t), e in groups(over, side).items():
        if (f, t) in extra:
            continue
        if f in lose_ok:
            after = dict(over)
            after[f], after[t] = '.', lose_ok[f]
            add(Implies(And(e, is_opp(over, side, t)), Gd.attacks(after, other, t)), f'{f}x{t}')
        else:
            add(Not(And(e, is_opp(over, side, t))), f'{f}x{t}')
        if f not in allowed and not (RELAXED and via(f, t, vacated)):
            add(Not(e), f'{f} moves')


for name, st, setv, pushes in STATES:
    pa = s if setv == 'a' else p0a           # where the pawns stand
    pb = s if setv == 'b' else p0b
    safe = {eFa} if setv is None else ({eTa} if setv == 'a' else set())
    guarded = {eTa, eFa} - safe
    flips = {(p0a, s), (p0b, s)} if setv is None else set()
    # home, Black to move: only the Q's (and a lid's push); Qa's strays lose it
    GROUP[0] = f'{name}: home, only the queens move (Black)'
    for (f, t), e in groups(st, 'b').items():
        if (f, t) in pushes:
            continue
        if f not in (ha, hb):
            add(Not(e), f'{f} moves')
        elif not CAPTURES:
            add(Not(And(e, is_opp(st, 'b', t))), f'{f}x{t}')
    GROUP[0] = f'{name}: home, Qa reaches its exits and E'
    for t in (eTa, eFa, Ea):
        can(st, 'b', ha, t)
    GROUP[0] = f'{name}: home, a stray Qa is captured'
    for (f, t), e in groups(st, 'b').items():
        if f == ha and t not in safe:
            add(Implies(e, takes(with_(st, qa=t), 'w', t)), f'Qa on {t}')
    # home, White to move: only the C's and the flips
    GROUP[0] = f'{name}: home, only the C\'s and the flips (White)'
    exit_ = p0a if setv == 'a' else None
    for (f, t), e in groups(st, 'w').items():
        if (f, t) in flips:
            add(e, f'flip {f}')
        elif f in (pa, pb):
            add(Not(e), f'pawn {f}-{t}')
        elif f not in (ca, cb):
            add(Not(e), f'{f} moves')
        elif f == ca and t != exit_:
            add(Implies(e, takes(with_(st, ca_=t), 'b', t)), f'Ca on {t}')
        if f in (ca, cb) and not CAPTURES and (f, t) != (ca, exit_):
            add(Not(And(e, is_opp(st, 'w', t))), f'{f}x{t}')
    GROUP[0] = f'{name}: home, Ca reaches E' + (' and its exit' if setv == 'a' else '')
    can(st, 'w', ca, Ea)
    if setv == 'a':
        can(st, 'w', ca, p0a)
    # Qa's exits
    GROUP[0] = f'{name}: Qa on a guarded exit is captured'
    for g in sorted(guarded):
        add(takes(with_(st, qa=g), 'w', g), f'{g}')
    for e_ in sorted(safe):
        GROUP[0] = f'{name}: Qa on its safe exit, White to move'
        o = with_(st, qa=e_)
        quiet_only(o, 'w', {ca, cb, pa, pb}, {ha}, lose_ok={ca: 'Q', cb: 'Q'}, extra=flips)
        can(o, 'w', ca, Ea)
        GROUP[0] = f'{name}: Qa out, Ca on E, Black to move'
        o2 = with_(st, qa=e_, ca_=Ea)
        quiet_only(o2, 'b', {e_, hb}, {ha, ca}, lose_ok={e_: 'q', hb: 'q'}, extra=pushes)
    GROUP[0] = f'{name}: Ca on E early is captured'
    add(takes(with_(st, ca_=Ea), 'b', Ea))

# a_i set: Ca leaves by p0a (taking the lid there if it came in), which is safe; Qa then takes E,
# and nothing captures it there
for name, st, gone in [('a set', A, A)] + ([('a set, lid in', A2, {**A2, p0a: '.'})] if LIDS else []):
    GROUP[0] = f'{name}: Ca on p0a is safe'
    o = with_(st, ca_=p0a)
    add(Not(Gd.attacks(o, 'b', p0a)))
    GROUP[0] = f'{name}: Ca on p0a, Black to move'
    quiet_only(o, 'b', {ha, hb}, {ca}, lose_ok={ha: 'q', hb: 'q'})
    can(o, 'b', ha, Ea)
    GROUP[0] = f'{name}: Ca gone, Qa on E, White to move'
    o2 = with_(gone, ca_=None, qa=Ea)
    add(Not(Gd.attacks(o2, 'w', Ea)))
    quiet_only(o2, 'w', {cb, p0b}, {ha, ca}, lose_ok={cb: 'Q'})

CORE = '--core' in sys.argv or FINE
for nm, cs in GROUPS.items():
    if CORE:
        S.assert_and_track(And(cs), Bool(nm))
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
    print(f'p0a {p0a}  s {s}  p0b {p0b}  eTa {eTa}  eFa {eFa}  ha {ha}  ca {ca}  Ea {Ea}')
