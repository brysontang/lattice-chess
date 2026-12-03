"""Find the walls of a full Boolean controller for a White variable with z3.

A white flip pawn F on p0 sets the variable by pushing once to p1. Two queens sit beside it:
- Q (black) carries the variable's literal into Black's attack. Its exits eT / eF are controlled
  by F guarding them, as in exit_control.py.
- C (white) carries the literal "set" into White's attack. Its exit is p0 itself, uncovered when
  F pushes (same-coloured control: F blocks the exit until then).
Both queens attack one shared clock square E. Whichever queen leaves home first frees E for the
other, which then runs its side's clock from E. A queen that steps onto E early is captured there
by the other queen, which then runs its own clock instead. Given four squares, C's clock starts on
G and Q's on H instead (each guarded by the other queen at home).

Requirements, in both states (unset: F on p0; set: F on p1). With --relaxed, once a queen has
left, other pieces may also make quiet moves into or through the squares the queens vacated:
- home, Black to move: only Q moves, without capturing, and every square it can reach except its
  safe exit is capturable at once by White (with --clean, by a capture Black cannot answer by
  recapturing);
- home, White to move: only C and F move (F only pushes), without capturing, and every square C
  can reach except its uncovered exit is capturable at once by Black (likewise);
- Q on its guarded exit is captured; Q on its safe exit is not, and then C can step onto E, where
  Black cannot capture it;
- (set only) C on its exit is not capturable, Q can then step onto E, and nothing captures it there.
Once a queen has left, a queen may still capture, but only where it is taken back at once.

With --channels, also leave room for the channels and clocks to leave the controller (see the
second pass at the end); --fix name=x,y pins one of their first stops (n1, x, m1, k1, g1u, g1s,
h1u, h1s). With --core, an unsat answer names the conflicting requirements; --finecore names them square by
square.
With --captures, a queen at home may also capture a wall piece, if the
other side can then capture it at once (the stray queen is lost, as on any other square).

    python3 scripts/design/merged_controller.py h c E [--relaxed] [--captures] [--clean] [--channels]
        [--runs K [--global] [--vdir dx,dy] [--ndir dx,dy] [--part dx,dy:L]] [--ownline] [--size n]
        [--margin m] [--core]

--part dx,dy:L makes Q's two channels part after their first stops: the not-v channel goes on from
its first stop in direction (dx,dy) for L squares, and the v channel straight on for L squares,
every one of them empty and lost for a black queen (in plain wall the two channels cannot run
side by side, docs/PSPACE-PLAN.md, "A tiny instance").
--partopen nx,ny:dx,dy;vx,vy fixes the two first stops (relative to p0) and runs both legs on
through plain wall to the edge of the board, so that z3 puts no cap at their ends: every leg square
in the window must be empty and lost. White's king then stands in the top left corner.
--base FILE --window x0,y0,x1,y1 repairs a board found before (FILE holds its rows, as printed):
every square outside the window keeps its piece, and z3 only fills the window.
--vturn K (with --partopen): the v leg runs K squares on along its diagonal to a corner, where the
queen stops, and from there up a file to the edge of the board. The corner must be safe, every
other square of the leg lost, and from the corner the queen can only go on along the corridor
(or back down it, into the controller) or lose itself; there White can only move C, and Black
only the queen. With --vgate the corner is also a gate against C following Q: once Q has gone, a
white queen on the corner is lost, and one on the leg can leave the diagonal only where it is lost.
--cfile dx,dy (with --runs): C's channel makes its first stop at p0 + (dx,dy) and turns there down a
file to the bottom of the board. Every square of the file must be empty and lost for a white
queen, with Q at home or on the clock square; at the stop only C and Q move, and C only along its
corridor (down the file, or back up the diagonal through p0) or where it is lost. With --cguard, Q
cannot follow C: once C has gone, a black queen on the turn is lost, and the diagonal stops there.
--p0 x,y puts the flip pawn's square elsewhere than the middle of the board.
--bclock d:K:D and --wclock d:K:D give Black's and White's clock a leg from the clock square in
direction d: K squares the clock queen slides past (empty, and lost for it), then D pieces of the
other side, the first pieces of its delay line, and then the rest of the line, empty and
lost, out through plain wall to the edge of the board (outside the window the pawn that would push
into it becomes a bishop). Segments separated by '/' make the leg turn: the next segment runs on
from the last square of the one before, its last delay piece or (D = 0) an empty corner where the
queen stops. With the other queen gone, the clock queen is safe on the clock square and on each
delay piece and corner, also from the other queen on its exit or on a stop of its route; the other
side's walls stay still; and the clock queen can go on to the next piece or corner, go back to one
it has passed, to the clock square or home, or move only where it is lost. Black's clock is
checked set only (C can only leave a set controller). --bgap and --wgap list squares x,y;x,y
(in order) whose pieces the clock queen may take for free, one after the other: the gap a
controller cannot close (docs/PSPACE-PLAN.md, "Clocks"). The leg is checked with each prefix of
them eaten, and the queen on each eaten one is safe and can only go back, take the next one, or
move where it is lost. --window takes several rectangles separated by ';'.
    python3 scripts/design/merged_controller.py h c G H ...   (separate clock squares)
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
args = [a for i, a in enumerate(sys.argv[1:], 1) if not a.startswith('--') and sys.argv[i - 1] not in ('--margin', '--fix', '--size', '--runs', '--vdir', '--ndir', '--part', '--partopen', '--base', '--window', '--vturn', '--p0', '--cfile', '--bclock', '--wclock', '--bgap', '--wgap')]
RELAXED = '--relaxed' in sys.argv
CAPTURES = '--captures' in sys.argv
CLEAN = '--clean' in sys.argv
FINE = '--finecore' in sys.argv
rel_h, rel_c, rel_G = (parse(a) for a in args[:3])
# one clock square E for both queens, or (four squares given) G for C's clock and H for Q's
rel_H = parse(args[3]) if len(args) > 3 else rel_G
dx = 1 if rel_h[0] > 0 else -1
# (--size n: a bigger board, without knights, which are adaptive on boards of 16 and more)
N = int(sys.argv[sys.argv.index('--size') + 1]) if '--size' in sys.argv else 15
P0 = parse(sys.argv[sys.argv.index('--p0') + 1]) if '--p0' in sys.argv else (N // 2, N // 2)
at = lambda r: (P0[0] + r[0], P0[1] + r[1])
p0, p1 = P0, at((0, 1))
eT, eF, h, c, G, H = at((dx, 1)), at((dx, 2)), at(rel_h), at(rel_c), at(rel_G), at(rel_H)

bg = {(x, y): ('P' if y >= P0[1] + 1 else 'p') for y in range(N) for x in range(N)}
bg[(N - 1, N - 1)] = 'K'
bg[(0, 0)] = 'k'
BASE = None
if '--base' in sys.argv:
    import re as _re
    _rows = [l.strip() for l in open(sys.argv[sys.argv.index('--base') + 1]) if _re.fullmatch(r'[.PpNnBbRrQqKk]+', l.strip()) and len(l.strip()) == N]
    assert len(_rows) == N, 'the base board must be N x N'
    BASE = {(x, y): _rows[N - 1 - y][x] for y in range(N) for x in range(N)}
    bg.update(BASE)
OPENLEGS = None
if '--partopen' in sys.argv:
    # (--partopen) the two first stops are fixed, and both legs run on through plain wall
    spec_n, spec_v = sys.argv[sys.argv.index('--partopen') + 1].split(';')
    sn, dn_ = spec_n.split(':')
    NSTOP, NLEGDIR = at(parse(sn)), parse(dn_)
    VSTOP = at(parse(spec_v))
    VLEGDIR = ((VSTOP[0] > eT[0]) - (VSTOP[0] < eT[0]), (VSTOP[1] > eT[1]) - (VSTOP[1] < eT[1]))

    def ray_to_edge(t, d):
        out, k = [], 1
        while 1 <= t[0] + k * d[0] <= N - 2 and 2 <= t[1] + k * d[1] <= N - 3:
            out.append((t[0] + k * d[0], t[1] + k * d[1]))
            k += 1
        return out
    VCORNER = None
    if '--vturn' in sys.argv:
        # the v leg runs K squares on to a corner, then up a file to the edge of the board
        K_ = int(sys.argv[sys.argv.index('--vturn') + 1])
        vdiag = [(VSTOP[0] + k * VLEGDIR[0], VSTOP[1] + k * VLEGDIR[1]) for k in range(1, K_ + 1)]
        VCORNER = vdiag[-1]
        OPENLEGS = {'n': (NSTOP, ray_to_edge(NSTOP, NLEGDIR)), 'v': (VSTOP, vdiag + ray_to_edge(VCORNER, (0, 1)))}
    else:
        OPENLEGS = {'n': (NSTOP, ray_to_edge(NSTOP, NLEGDIR)), 'v': (VSTOP, ray_to_edge(VSTOP, VLEGDIR))}
    if BASE is None:
        bg[(N - 1, N - 1)] = 'P'
        bg[(0, N - 1)] = 'K'
    legsq = {q for _, sqs in OPENLEGS.values() for q in sqs}
    for q in legsq:
        bg[q] = '.'
    for q in legsq:
        u = (q[0], q[1] - 1)
        if u not in legsq and bg.get(u) == 'P':
            bg[u] = 'B'
CSTOP, CFILE = None, []
if '--cfile' in sys.argv:
    # (--cfile) C's channel stops first at p0 + (dx,dy) and turns down a file to the bottom
    CSTOP = at(parse(sys.argv[sys.argv.index('--cfile') + 1]))
    k_ = 1
    while CSTOP[1] - k_ >= 2:
        CFILE.append((CSTOP[0], CSTOP[1] - k_))
        k_ += 1
    for q in CFILE:
        bg[q] = '.'
core = {p0: 'P', p1: '.', eT: '.', eF: '.', h: 'q', G: '.', H: '.', c: 'Q'}
bg.update(core)
x0, y0, w, hgt = 1, 2, N - 2, N - 4  # window: off the first and last two ranks
if '--margin' in sys.argv:  # or only the core's bounding box plus a margin
    mg = int(sys.argv[sys.argv.index('--margin') + 1])
    xs, ys = [q[0] for q in core], [q[1] for q in core]
    x0, y0 = max(1, min(xs) - mg), max(2, min(ys) - mg)
    w, hgt = min(N - 2, max(xs) + mg) - x0 + 1, min(N - 3, max(ys) + mg) - y0 + 1
free = [(x, y) for x in range(x0, x0 + w) for y in range(y0, y0 + hgt) if (x, y) not in core]
in_window = lambda q: x0 <= q[0] < x0 + w and y0 <= q[1] < y0 + hgt
if '--window' in sys.argv:
    # one rectangle x0,y0,x1,y1, or several separated by ';'
    rects = [tuple(int(t) for t in r_.split(',')) for r_ in sys.argv[sys.argv.index('--window') + 1].split(';')]
    free = [s_ for s_ in free if any(a <= s_[0] <= b and c_ <= s_[1] <= d for a, c_, b, d in rects)]
CLOCKS = {}
for opt, side in (('--bclock', 'b'), ('--wclock', 'w')):
    if opt in sys.argv:
        # (--bclock / --wclock d:K:D[/d:K:D...]) a clock's leg from the clock square, in segments.
        # Each runs on from the end of the one before in direction d: K squares the clock queen
        # slides past (empty, and lost for it), then D pieces of the other side that it eats one by
        # one (the first pieces of its delay line). Where a segment ends and the next one starts,
        # the leg turns, on the segment's last square: its last delay piece, or (D = 0) an empty
        # corner where the queen stops. The last segment runs on, empty and lost, out through
        # plain wall to the edge of the board.
        segs = [s_.split(':') for s_ in sys.argv[sys.argv.index(opt) + 1].split('/')]
        start = H if side == 'b' else G
        pos, passes, stations, rest = start, [], [], []
        for j, (d_, k_, n_) in enumerate(segs):
            d_, K_, D_ = parse(d_), int(k_), int(n_)
            line, t_ = [], (pos[0] + d_[0], pos[1] + d_[1])
            while 0 <= t_[0] < N and 0 <= t_[1] < N:
                line.append(t_)
                t_ = (t_[0] + d_[0], t_[1] + d_[1])
            if j == len(segs) - 1:
                passes += line[:K_]
                stations += [(q, 'del') for q in line[K_:K_ + D_]]
                rest = line[K_ + D_:]
            else:
                assert K_ + D_ >= 1, 'a segment that turns needs a square to turn on'
                if D_:
                    passes += line[:K_]
                    stations += [(q, 'del') for q in line[K_:K_ + D_]]
                else:
                    passes += line[:K_ - 1]
                    stations.append((line[K_ - 1], 'corner'))
                pos = line[K_ + D_ - 1]
        # (the rest stops at the edge of the area a window can cover, two ranks from the top and
        # bottom of the board; past that the clock queen just runs on)
        cut = next((k for k, q in enumerate(rest) if not in_window(q)), len(rest))
        CLOCKS[side] = {'start': start, 'pass': passes, 'stations': stations, 'rest': rest[:cut],
                        'beyond': rest[cut:],
                        'dels': [q for q, k_ in stations if k_ == 'del'],
                        'corners': [q for q, k_ in stations if k_ == 'corner']}
# (--bgap / --wgap) squares whose pieces the clock queen may take for free, in order
GAPS = {side: [parse(t) for t in sys.argv[sys.argv.index(opt) + 1].split(';')]
        for opt, side in (('--bgap', 'b'), ('--wgap', 'w')) if opt in sys.argv}
fset = set(free)
for side, L in CLOCKS.items():
    for q in L['pass'] + L['corners'] + L['rest']:
        if q not in core and q not in fset:
            bg[q] = '.'
    for q in L['dels']:
        if q not in fset:
            bg[q] = 'P' if side == 'b' else 'p'
    # outside the window the rest runs through plain wall: a pawn that would push into it becomes a
    # bishop (under a black queen's line in White's wall, over a white queen's line in Black's)
    pawn, step = ('P', -1) if side == 'b' else ('p', 1)
    for q in L['rest']:
        u = (q[0], q[1] + step)
        if u not in fset and u not in core and u not in L['rest'] and bg.get(u) == pawn:
            bg[u] = 'B' if side == 'b' else 'b'
Gd = Gadget(N, bg, free, alpha='.PpNnBbRr' if N < 16 else '.PpBbRr')
S = Gd.solver
region = [(x, y) for x in range(x0 - 2, x0 + w + 2) for y in range(y0 - 2, y0 + hgt + 2)
          if 0 <= x < N and 0 <= y < N]

UNSET, SET = {}, {p0: '.', p1: 'P'}


def between(a, b):
    """Squares strictly between a and b on a queen line (empty list if not on one)."""
    dx, dy = b[0] - a[0], b[1] - a[1]
    if (dx and dy and abs(dx) != abs(dy)) or (dx, dy) == (0, 0):
        return []
    n = max(abs(dx), abs(dy))
    sx, sy = (dx > 0) - (dx < 0), (dy > 0) - (dy < 0)
    return [(a[0] + i * sx, a[1] + i * sy) for i in range(1, n)]


# (--ownline) a queen may stop on its own line to its exits: it only wastes tempo, as long as from
# there it can move only along that line (or lose itself) and the other queen is free to start
# its clock
OWNLINE = '--ownline' in sys.argv
OWN_Q = set(between(h, eT) + between(h, eF)) if OWNLINE else set()
OWN_C = set(between(c, p0)) if OWNLINE else set()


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


_GROUPS_CACHE = {}


def groups(over, side):
    key_ = (side, frozenset(over.items()))
    if key_ not in _GROUPS_CACHE:
        g = {}
        for f, t, cond in Gd.moves(over, side, region):
            g.setdefault((f, t), []).append(cond)
        _GROUPS_CACHE[key_] = {k: Or(v) for k, v in g.items()}
    return _GROUPS_CACHE[key_]


GROUPS, GROUP = {}, ['setup']


GUARD = []


def add(c, tag=None):
    """Record a requirement under the current group (with --finecore, split by `tag`), only where
    the conditions in GUARD hold (a position that is reached only if they do)."""
    name = f'{GROUP[0]} [{tag}]' if FINE and tag else GROUP[0]
    GROUPS.setdefault(name, []).append(Implies(And(GUARD), c) if GUARD else c)


def is_opp(over, side, t):
    return Gd.is_(Gd.content(t, over), BLACK if side == 'w' else WHITE)


def can_capture(over, side, sq):
    """`side` can capture on sq, which holds an enemy piece in `over`."""
    return Gd.attacks(over, side, sq)


def takes_clean(over, side, sq):
    """`side` can capture on sq; with --clean, so that the other side cannot recapture there."""
    return Gd.clean_capture(over, side, sq) if CLEAN else Gd.attacks(over, side, sq)


def only_from(over, side, allowed):
    for (f, t), e in groups(over, side).items():
        if f not in allowed:
            add(Not(e), f'{f} moves')


def no_captures(over, side, exempt=()):
    for (f, t), e in groups(over, side).items():
        if t not in exempt:
            add(Not(And(e, is_opp(over, side, t))), f'{f}x{t}')


def can(over, side, f, t):
    e = groups(over, side).get((f, t))
    add(e if e is not None else False, f'{f}-{t}')


def cannot_capture(over, side, sq):
    add(Not(can_capture(over, side, sq)))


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


def quiet_only(over, side, allowed, vacated, exempt=(), lose_ok=None, pawns_only=False):
    """Moves only from `allowed`, or (relaxed) into or through vacated squares (with `pawns_only`,
    only a pawn's: a piece could go back and forth, waiting as long as it likes). No captures,
    except on `exempt`, and except that the piece on a square of `lose_ok` (a dict square ->
    letter) may capture where the other side can take it back at once (it is lost)."""
    lose_ok = lose_ok or {}
    other = 'b' if side == 'w' else 'w'
    for (f, t), e in groups(over, side).items():
        if t in exempt:
            continue
        if f in lose_ok:
            after = dict(over)
            after[f], after[t] = '.', lose_ok[f]
            add(Implies(And(e, is_opp(over, side, t)), can_capture(after, other, t)), f'{f}x{t}')
        else:
            add(Not(And(e, is_opp(over, side, t))), f'{f}x{t}')
    for (f, t), e in groups(over, side).items():
        if f not in allowed and not (RELAXED and via(f, t, vacated)):
            add(Not(e), f'{f} moves')
        elif f not in allowed and pawns_only:
            add(Implies(e, Gd.is_(Gd.content(f, over), [CODE['P'], CODE['p']])), f'{f} waits')


for state, F, safe, guarded in ((UNSET, p0, eF, eT), (SET, p1, eT, eF)):
    st = 'unset' if state is UNSET else 'set'
    # home, Black to move (with --captures, Q may take a wall piece if that loses it at once)
    GROUP[0] = f'{st}: home, only Q moves'
    only_from(state, 'b', {h})
    if not CAPTURES:
        no_captures(state, 'b')
    GROUP[0] = f'{st}: home, Q reaches its exits and its clock square'
    for t in (eT, eF, H):
        can(state, 'b', h, t)
    GROUP[0] = f'{st}: home, a stray Q is captured'
    for (f, t), e in groups(state, 'b').items():
        if f == h and t != safe and t not in OWN_Q:
            add(Implies(e, takes_clean(with_(state, q=t), 'w', t)), f'Q on {t}')
    for t in sorted(OWN_Q):
        GROUP[0] = f'{st}: Q on its own line'
        o = with_(state, q=t)
        line_q = OWN_Q | {eT, eF, h}
        for (f, u), e in groups(o, 'b').items():
            if f == t and u not in line_q:
                add(Implies(e, takes_clean(with_(state, q=u), 'w', u)), f'Q {t}-{u}')
            elif f != t:
                add(Not(e), f'{f} moves')
        add(Not(Gd.attacks(o, 'b', G)), f'Q on {t} lets C onto its clock square')
    # home, White to move
    GROUP[0] = f'{st}: home, only C and the pawn move'
    only_from(state, 'w', {c, F})
    if not CAPTURES:
        no_captures(state, 'w')
    else:
        for (f, t), e in groups(state, 'w').items():
            if f != c:
                add(Not(And(e, is_opp(state, 'w', t))))
    can(state, 'w', c, G)
    GROUP[0] = f'{st}: home, a stray C is captured'
    exit_ = p0 if state is SET else None
    for (f, t), e in groups(state, 'w').items():
        if f == F:
            add(e if (state is UNSET and t == p1) else Not(e))
        elif f == c and t != exit_ and t not in OWN_C:
            add(Implies(e, takes_clean(with_(state, c=t), 'b', t)), f'C on {t}')
    for t in sorted(OWN_C):
        GROUP[0] = f'{st}: C on its own line'
        o = with_(state, c=t)
        line_c = OWN_C | {c} | ({p0} if state is SET else set())
        for (f, u), e in groups(o, 'w').items():
            if f == t and u not in line_c and not (state is SET and via(t, u, [p0])):
                add(Implies(e, takes_clean(with_(state, c=u), 'b', u)), f'C {t}-{u}')
            elif f != t and f != F:
                add(Not(e), f'{f} moves')
        add(Not(Gd.attacks(o, 'w', H)), f'C on {t} lets Q onto its clock square')
    if state is SET:
        can(state, 'w', c, p0)
    # Q on the guarded exit is captured; on the safe exit it is not, and C may take E
    GROUP[0] = f'{st}: Q on the guarded exit is captured'
    add(takes_clean(with_(state, q=guarded), 'w', guarded))
    GROUP[0] = f'{st}: Q on the safe exit, White to move'
    o = with_(state, q=safe)
    quiet_only(o, 'w', {c, F}, {h}, lose_ok={c: 'Q'})
    can(o, 'w', c, G)
    GROUP[0] = f'{st}: Q on the safe exit, C on its clock square, Black to move'
    o2 = with_(state, q=safe, c=G)
    # in the set state Q on eT stands next to the pushed pawn and may take it: that only costs
    # Black a tempo in its own attack, since nothing else uses the pawn by then
    quiet_only(o2, 'b', {safe}, {h, c}, exempt={p1} if state is SET else (), lose_ok={safe: 'q'})
    # C on E early (Q at home): Q takes it
    GROUP[0] = f'{st}: C on its clock square early is captured'
    add(takes_clean(with_(state, c=G), 'b', G))

# set state: C on its exit p0 is safe, Q can take E, and nothing takes Q there
GROUP[0] = 'set: C on its exit, Black to move'
o = with_(SET, c=p0)
quiet_only(o, 'b', {h}, {c}, lose_ok={h: 'q'})
can(o, 'b', h, H)
GROUP[0] = 'set: C gone, Q on its clock square, White to move'
o2 = with_(SET, c=None, q=H)
quiet_only(o2, 'w', set(), {h, c})

if '--channels' in sys.argv:
    # Second pass: room for the channels and clocks to leave the controller. Each first stop is a
    # square on one of the lines from its exit, chosen by z3 through selector variables.
    from z3 import Bool
    core_sqs = {p0, p1, eT, eF, h, c, G, H}

    def nbrs(sq):
        """Free squares on the eight lines from sq: a queen's first stop may be anywhere along
        them (the path being clear is part of `reach`)."""
        out = []
        for a in (-1, 0, 1):
            for b in (-1, 0, 1):
                if (a, b) == (0, 0):
                    continue
                k = 1
                while (sq[0] + k * a, sq[1] + k * b) in Gd.var or (sq[0] + k * a, sq[1] + k * b) in core:
                    t = (sq[0] + k * a, sq[1] + k * b)
                    if t in Gd.var:
                        out.append(t)
                    k += 1
        return out

    def reach(over, side, f, t):
        e = groups(over, side).get((f, t))
        return e if e is not None else False

    # --fix name=x,y pins a first stop (names: n1, x for the detour, m1, k1, g1u, g1s, h1u, h1s)
    FIX = {}
    for i, a in enumerate(sys.argv):
        if a == '--fix':
            k_, v_ = sys.argv[i + 1].split('=')
            FIX[k_] = parse(v_)

    def pick(name, cands, cond):
        # each first square is an empty square, entered by a quiet move
        if name in FIX:
            cands = [FIX[name]]
        sel = {t: Bool(f'{name}_{t[0]}_{t[1]}') for t in cands if t not in core_sqs}
        add(Or(list(sel.values())))
        for t, b in sel.items():
            add(Implies(b, And(Gd.empty(t, {}), cond(t))))
        return sel

    def not_from(states_sqs, t, side):
        return And([Not(reach(st, side, f, t)) for st, f in states_sqs])

    # Q's not-v channel leaves eF; Q cannot get there from home or from eT in one move
    oU, oS = with_(UNSET, q=eF), with_(SET, q=eT)
    # (every channel square must also be safe once the other queen has been released onto its
    # clock square)
    GROUP[0] = 'channels: not-v leaves eF'
    n1 = pick('n1', nbrs(eF), lambda t: And(
        reach(oU, 'b', eF, t), Not(can_capture(with_(UNSET, q=t), 'w', t)),
        Not(can_capture(with_(UNSET, q=t, c=G), 'w', t)),
        not_from([(UNSET, h), (SET, h), (oS, eT)], t, 'b')))
    # the detour: from eT one step to x, then on to the same first square, one move late
    GROUP[0] = 'channels: the detour'
    for t, b in n1.items():
        add(Implies(b, Or([And(Gd.empty(x, {}), reach(oS, 'b', eT, x), Not(can_capture(with_(SET, q=x), 'w', x)),
                                 Not(can_capture(with_(SET, q=x, c=G), 'w', x)),
                                 reach(with_(SET, q=x), 'b', x, t),
                                 Not(can_capture(with_(SET, q=t), 'w', t)),
                                 Not(can_capture(with_(SET, q=t, c=G), 'w', t)))
                             for x in ([FIX['x']] if 'x' in FIX else nbrs(eT)) if x not in core_sqs and x != t])))
    # Q's v channel leaves eT; not reachable from home or from eF in one move
    GROUP[0] = 'channels: v leaves eT'
    pick('m1', nbrs(eT), lambda t: And(
        reach(oS, 'b', eT, t), Not(can_capture(with_(SET, q=t), 'w', t)),
        Not(can_capture(with_(SET, q=t, c=G), 'w', t)),
        not_from([(UNSET, h), (SET, h), (oU, eF)], t, 'b')))
    # C's channel leaves p0 once the pawn has pushed; not reachable from home
    GROUP[0] = "channels: C's channel leaves p0"
    pick('k1', nbrs(p0), lambda t: And(
        reach(with_(SET, c=p0), 'w', p0, t), Not(can_capture(with_(SET, c=t), 'b', t)),
        Not(can_capture(with_(SET, c=t, q=H), 'b', t)),
        not_from([(UNSET, c), (SET, c)], t, 'w')))
    # the clocks leave E: White's when Q has gone, Black's when C has gone, in both states
    GROUP[0] = 'channels: the clocks leave E'
    for st in (UNSET, SET):
        sf = eF if st is UNSET else eT
        pick('g1u' if st is UNSET else 'g1s', nbrs(G), lambda t, st=st, sf=sf: And(
            reach(with_(st, q=None, c=G), 'w', G, t),
            Not(can_capture(with_(st, q=None, c=t), 'b', t)),
            Not(can_capture(with_(st, q=sf, c=t), 'b', t))))
        pick('h1u' if st is UNSET else 'h1s', nbrs(H), lambda t, st=st: And(
            reach(with_(st, c=None, q=H), 'b', H, t),
            Not(can_capture(with_(st, c=None, q=t), 'w', t))))

if '--runs' in sys.argv:
    # Channels as runs (docs/PSPACE-PLAN.md, "Crossings": a queen slides past lost squares from stop
    # to stop): each channel leaves its exit in a straight line of empty squares and makes its first
    # stop k squares on (k <= K). Only that stop must be safe, also from the other queen once it has
    # been released onto the clock square; the queen cannot reach it from home or from the other
    # exit in one move. C's channel goes on in the line from c through p0. The clocks leave E
    # likewise.
    from z3 import Bool
    K = int(sys.argv[sys.argv.index('--runs') + 1])
    DIRS8 = [(a, b) for a in (-1, 0, 1) for b in (-1, 0, 1) if (a, b) != (0, 0)]
    # (--global) the directions of the global layout in the plan: Black's crossing region and the
    # white king lie above, White's region and the black king below
    UP = [d for d in DIRS8 if d[1] > 0] if '--global' in sys.argv else DIRS8
    DOWN = [d for d in DIRS8 if d[1] < 0] if '--global' in sys.argv else DIRS8
    # (--vdir, --ndir) fix the direction of the v and not-v channels, so that they part at once
    dir_of = lambda name: [tuple(int(t) for t in sys.argv[sys.argv.index(name) + 1].split(','))] if name in sys.argv else UP
    VDIR, NDIR = dir_of('--vdir'), dir_of('--ndir')
    core_sqs = {p0, p1, eT, eF, h, c, G, H}

    def reach(over, side, f, t):
        e = groups(over, side).get((f, t))
        return e if e is not None else False

    def runs(start, dirs):
        """(stop, squares on the way) for runs from start along dirs, inside the window."""
        out = []
        for d in dirs:
            way = []
            for k in range(1, K + 1):
                t = (start[0] + k * d[0], start[1] + k * d[1])
                if not in_window(t) or t in core:
                    break
                out.append((t, list(way)))
                way.append(t)
        return out

    def pick(name, options, cond):
        sel = [Bool(f'{name}_{i}') for i in range(len(options))]
        add(Or(sel) if sel else False)
        for b, (t, way) in zip(sel, options):
            add(Implies(b, And([Gd.empty(q, {}) for q in way + [t]] + [cond(t)])))
        return dict(zip(sel, options))

    oU, oS = with_(UNSET, q=eF), with_(SET, q=eT)
    PART = None
    if '--part' in sys.argv:
        d_, l_ = sys.argv[sys.argv.index('--part') + 1].split(':')
        PART = (tuple(int(t) for t in d_.split(',')), int(l_))

    def leg(t, d, st):
        """The L squares on from the stop t in direction d: empty, and lost for a black queen."""
        sq = [(t[0] + i * d[0], t[1] + i * d[1]) for i in range(1, PART[1] + 1)]
        if any(not in_window(q) for q in sq):
            return False
        return And([Gd.empty(q, {}) for q in sq] + [can_capture(with_(st, q=q), 'w', q) for q in sq])

    GROUP[0] = 'runs: not-v leaves eF'
    nsel = pick('n', runs(eF, NDIR), lambda t: And(
        Not(can_capture(with_(UNSET, q=t), 'w', t)), Not(can_capture(with_(UNSET, q=t, c=G), 'w', t)),
        Not(reach(UNSET, 'b', h, t)), Not(reach(SET, 'b', h, t)), Not(reach(oS, 'b', eT, t))))
    GROUP[0] = 'runs: v leaves eT'
    vsel = pick('v', runs(eT, VDIR), lambda t: And(
        Not(can_capture(with_(SET, q=t), 'w', t)), Not(can_capture(with_(SET, q=t, c=G), 'w', t)),
        Not(reach(UNSET, 'b', h, t)), Not(reach(SET, 'b', h, t)), Not(reach(oU, 'b', eF, t))))
    if OPENLEGS:
        def openleg(key_, st):
            t, sqs = OPENLEGS[key_]
            inwin = [q for q in sqs if in_window(q)]
            return And([Gd.empty(q, {}) for q in inwin] + [can_capture(with_(st, q=q), 'w', q) for q in inwin if q != VCORNER])
        GROUP[0] = 'partopen: the not-v channel stops first where it turns'
        add(Or([b for b, (t, way) in nsel.items() if t == OPENLEGS['n'][0]] or [False]))
        add(openleg('n', UNSET))
        GROUP[0] = 'partopen: the v channel stops first where it goes on'
        add(Or([b for b, (t, way) in vsel.items() if t == OPENLEGS['v'][0]] or [False]))
        add(openleg('v', SET))
        if VCORNER:
            # the corner: a stop, where only the queen and C move, and the queen only along its
            # corridor (on up the file, or back down the diagonal) or where it is lost. Back down
            # the diagonal runs on past eT through p0 (empty once set) into the controller, as it
            # does from the first stop already
            GROUP[0] = 'vturn: the corner is a stop'
            back, t_ = [], (eT[0] - VLEGDIR[0], eT[1] - VLEGDIR[1])
            while 0 <= t_[0] < N and 0 <= t_[1] < N:
                back.append(t_)
                t_ = (t_[0] - VLEGDIR[0], t_[1] - VLEGDIR[1])
            route = set(OPENLEGS['v'][1]) | set(between(eT, VSTOP)) | {VSTOP, eT} | set(back)
            for cpos in (c, G):
                o = with_(SET, q=VCORNER, c=cpos)
                add(Not(can_capture(o, 'w', VCORNER)), f'C on {cpos}, the corner safe')
                for (f, t), e in groups(o, 'w').items():
                    if f != cpos:
                        add(Not(e), f'C on {cpos}, White {f}-{t}')
                for (f, t), e in groups(o, 'b').items():
                    if f != VCORNER:
                        add(Not(e), f'C on {cpos}, Black {f}-{t}')
                    elif t not in route:
                        after = with_(SET, q=t, c=cpos)
                        add(Implies(e, can_capture(after, 'w', t)), f'C on {cpos}, Q-{t} lost')
            if '--vgate' in sys.argv:
                # (--vgate) the corner is a gate against a white queen that follows Q up its channel
                # (docs/PSPACE-PLAN.md, "Backlash, measured"): once Q has gone, a white queen on the
                # corner is lost, and one on the leg below it leaves the diagonal only where it is lost
                GROUP[0] = 'vgate: the corner is lost for C'
                add(can_capture(with_(SET, q=None, c=VCORNER), 'b', VCORNER))
                GROUP[0] = 'vgate: the leg leads C nowhere'
                diag = set(vdiag) | set(between(eT, VSTOP)) | {VSTOP, eT} | set(back)
                for sq_ in vdiag[:-1]:
                    if not in_window(sq_):
                        continue
                    for (f, t), e in groups(with_(SET, q=None, c=sq_), 'w').items():
                        if f == sq_ and t not in diag:
                            add(Implies(e, can_capture(with_(SET, q=None, c=t), 'b', t)))
    if PART:
        unit = lambda a, b: ((b[0] > a[0]) - (b[0] < a[0]), (b[1] > a[1]) - (b[1] < a[1]))
        GROUP[0] = 'part: the not-v channel turns after its first stop'
        for b, (t, way) in nsel.items():
            add(Implies(b, leg(t, PART[0], UNSET)))
        GROUP[0] = 'part: the v channel runs straight on'
        for b, (t, way) in vsel.items():
            add(Implies(b, leg(t, unit(eT, t), SET)))
    GROUP[0] = "runs: C's channel leaves p0"
    # C stops on p0 (its exit) and leaves it in any direction; the stop cannot be reached from home
    # (in the line from c through p0 it would only bypass p0 once the pawn has pushed)
    csel = pick('C', runs(p0, DOWN), lambda t: And(
        Not(can_capture(with_(SET, c=t), 'b', t)), Not(can_capture(with_(SET, c=t, q=H), 'b', t)),
        Not(reach(UNSET, 'w', c, t)), Not(reach(SET, 'w', c, t))))
    if CSTOP:
        GROUP[0] = "cfile: C's channel stops first where it turns"
        add(Or([b for b, (t, way) in csel.items() if t == CSTOP] or [False]))
        GROUP[0] = "cfile: the file is lost for C"
        for q in CFILE:
            if not in_window(q):
                continue
            add(Gd.empty(q, {}))
            for qpos in (h, H):
                add(can_capture(with_(SET, c=q, q=qpos), 'b', q))
        GROUP[0] = "cfile: the turn is a stop"
        CDIR = ((CSTOP[0] > p0[0]) - (CSTOP[0] < p0[0]), (CSTOP[1] > p0[1]) - (CSTOP[1] < p0[1]))
        back, t_ = [], (CSTOP[0] - CDIR[0], CSTOP[1] - CDIR[1])
        while 0 <= t_[0] < N and 0 <= t_[1] < N:
            back.append(t_)
            t_ = (t_[0] - CDIR[0], t_[1] - CDIR[1])
        croute = set(CFILE) | set(back)
        for qpos in (h, H):
            o = with_(SET, c=CSTOP, q=qpos)
            for (f, t), e in groups(o, 'b').items():
                if f != qpos:
                    add(Not(e))
            for (f, t), e in groups(o, 'w').items():
                if f != CSTOP:
                    add(Not(e))
                elif t not in croute:
                    add(Implies(e, can_capture(with_(SET, c=t, q=qpos), 'b', t)))
        if '--cguard' in sys.argv:
            # (--cguard) Q cannot follow C down its channel: once C has gone, a black queen on the
            # turn is lost, and the diagonal does not run on past the turn
            GROUP[0] = "cguard: the turn is lost for Q"
            add(can_capture(with_(SET, c=None, q=CSTOP), 'w', CSTOP))
            beyond = (CSTOP[0] + CDIR[0], CSTOP[1] + CDIR[1])
            if in_window(beyond):
                add(Not(Gd.empty(beyond, {})))
    GROUP[0] = 'runs: the clocks leave E'
    for st in (UNSET, SET):
        sf = eF if st is UNSET else eT
        if 'w' not in CLOCKS:
            pick('W' + ('u' if st is UNSET else 's'), runs(G, DOWN), lambda t, st=st, sf=sf: And(
                Not(can_capture(with_(st, q=None, c=t), 'b', t)), Not(can_capture(with_(st, q=sf, c=t), 'b', t))))
        if 'b' not in CLOCKS:
            pick('B' + ('u' if st is UNSET else 's'), runs(H, UP), lambda t, st=st: And(
                Not(can_capture(with_(st, c=None, q=t), 'w', t))))

def far_rest(L, t):
    """A square of the leg's run-on with no free square next to it: plain wall decides it; or one
    past the area a window can cover, where the clock queen just runs on."""
    return t in L['beyond'] or (
        t in L['rest'] and t not in fset and not any((t[0] + a, t[1] + b) in fset for a in (-1, 0, 1) for b in (-1, 0, 1)))


for side, L in CLOCKS.items():
    # The clock legs (--bclock, --wclock). Once the other queen has gone, the clock queen leaves
    # its clock square along the leg: it slides past the empty squares, eats the delay pieces one
    # by one, stops on the empty corners, and slides on into the rest of the line. On the clock
    # square and on each station (a delay piece or a corner) it is safe, also from the other queen
    # standing on one of the stops of its own route; the other side's walls stay still (relaxed:
    # but for quiet moves into squares the queens have left); and the clock queen goes on to the
    # next station, or back to one it has passed, the clock square or home, or moves where it is
    # lost (a capture must be taken back at once).
    me, other = side, ('w' if side == 'b' else 'b')
    qch = 'q' if side == 'b' else 'Q'
    start, stations = L['start'], L['stations']
    name = "Black's clock" if side == 'b' else "White's clock"
    ohome = c if side == 'b' else h
    for q in L['pass'] + L['corners'] + L['rest']:
        if q in fset:
            GROUP[0] = f'{name}: the leg, {q} empty'
            add(Gd.empty(q, {}))
    gaps = GAPS.get(side, [])
    for q in L['dels'] + gaps:
        if q in fset:
            GROUP[0] = f'{name}: the leg, {q} holds a piece to eat'
            add(Gd.is_(Gd.content(q, {}), WHITE if side == 'b' else BLACK))
    # (C only leaves a set controller, so Black's clock only runs in one)
    for st in ((SET,) if side == 'b' else (UNSET, SET)):
        stn = 'unset' if st is UNSET else 'set'
        # where the other queen may stand once it has left: its exit and the stops of its routes
        if side == 'b':
            watchers = ([p0] + ([CSTOP] if CSTOP else [])) if st is SET else []
        else:
            watchers = [eF] if st is UNSET else [eT]
            if OPENLEGS:
                watchers += [NSTOP] if st is UNSET else [VSTOP] + ([VCORNER] if VCORNER else [])

        def place(qsq, eaten, wsq=None, st=st):
            if side == 'b':
                o = with_(st, c=wsq, q=qsq)
            else:
                o = with_(st, q=wsq, c=qsq)
            for s_ in eaten:
                o[s_] = '.'
            o[qsq] = qch
            return o

        def pushers(d, gone, qsq):
            """The pawns that can push into the emptied square d: (square, letter), either side's."""
            out = []
            for ch, dy in (('P', 1), ('p', -1)):
                u = (d[0], d[1] - dy)
                if 0 <= u[1] < N and u not in gone and u not in (qsq, h, c, start) and u not in core \
                        and (u in fset or bg.get(u) == ch):
                    out.append((u, ch))
            return out

        def pawn_hits(d, ch):
            dy = 1 if ch == 'P' else -1
            return {(d[0] - 1, d[1] + dy), (d[0] + 1, d[1] + dy)}

        # Each position of the queen, once it has gone furthest to station i (-1: still on the
        # clock square) with a prefix of the gap eaten: on that station, or back on a square it has
        # stood on. Then once a pawn has pushed into a square that has been emptied (a waiting
        # move, which the clock queen can answer with its own), and once the queen has taken that
        # pawn, and once a second pawn has pushed in. A push that attacks the queen must be
        # answered at once: then only the position after it takes the pawn back counts.
        # (`exploreClock` follows every position.)
        todo = []
        for k in range(len(gaps) + 1):
            gap = gaps[:k]
            for i in range(-1, len(stations)):
                reached = [q for q, _ in stations[:i + 1]]
                eaten = list(dict.fromkeys([q for q, k_ in stations[:i + 1] if k_ == 'del'] + list(gap)))
                for qsq in dict.fromkeys([start] + reached + list(gap)):
                    todo.append(dict(qsq=qsq, i=i, gap=gap, front=qsq == (stations[i][0] if i >= 0 else start),
                                     gone=[q for q in eaten if q != qsq] + ([start] if qsq != start else []),
                                     extra={}, guard=[], tag='', depth=0))
        seen_pos = set()
        while todo:
            T = todo.pop(0)
            qsq, i, gap, gone, extra = T['qsq'], T['i'], T['gap'], T['gone'], T['extra']
            key_ = (qsq, i, tuple(gap), tuple(sorted(gone)), tuple(sorted(extra.items())))
            if key_ in seen_pos:
                continue
            seen_pos.add(key_)
            o = place(qsq, [q for q in gone if q not in extra])
            o.update(extra)
            empty_now = {q for q in gone if q not in extra}
            # (a pawn may push into a square that has been emptied; nothing else may move into one)
            vacated = {h, c} | empty_now
            nxt, nkind = (None, None) if i + 1 >= len(stations) else stations[i + 1]
            stood = {start} | {q for q, _ in stations[:i + 1]} | set(gaps)
            ok = stood | {h if side == 'b' else c}
            tg = (f' (the gap {";".join(f"{a},{b}" for a, b in gap)} eaten)' if gap else '') + \
                (f' (back from {stations[i][0]})' if not T['front'] else '') + T['tag']
            GUARD.extend(T['guard'])
            # a pushed pawn that attacks the queen: its side answers at once
            hit = any(v == ('P' if side == 'b' else 'p') and qsq in pawn_hits(d, v) for d, v in extra.items())
            if not hit:
                GROUP[0] = f'{name}, {stn}: the queen on {qsq} is safe{tg}'
                add(Not(can_capture(o, other, qsq)))
                for wsq in watchers:
                    ow = dict(o)
                    ow[wsq] = 'Q' if side == 'b' else 'q'
                    add(Not(can_capture(ow, other, qsq)), f'watched from {wsq}')
                GROUP[0] = f'{name}, {stn}: the queen on {qsq}, the other side still{tg}'
                quiet_only(o, other, {p0} if (other == 'w' and st is UNSET) else set(), vacated, pawns_only=True)
            GROUP[0] = f'{name}, {stn}: the queen on {qsq} runs on or is lost{tg}'
            # (unset, White's flip pawn may still push; the queen may take a piece on the gap, or one
            # that has pushed in)
            ex = ({nxt} if nkind == 'del' else set()) | set(gaps) | {d for d, v in extra.items() if v != '.'} \
                | set(L['beyond'])
            quiet_only(o, me, {qsq} | ({p0} if (me == 'w' and st is UNSET) else set()), vacated,
                       exempt=ex, lose_ok={qsq: qch}, pawns_only=True)
            for (f, t), e in groups(o, me).items():
                if t in ex and f != qsq:
                    add(Not(And(e, is_opp(o, me, t))), f'{f}x{t}')
            if nxt and T['front'] and not hit:
                can(o, me, qsq, nxt)
            # a quiet move off the leg loses the queen, unless it goes to the other queen's home or
            # to a square the other queen guards from home: a square that only the other queen's
            # leaving has made safe, inside the controller (a released queen's extra moves)
            guarded_ = groups(st, other)
            for (f, t), e in groups(o, me).items():
                # (rest squares away from the window stand for the line's run on through plain wall,
                # where it is lost by construction; at the board's edge it is not. Next to the
                # window, the pawns that would take there may be z3's to place, so those count)
                if f == qsq and t not in ok and t != nxt and t != ohome and not far_rest(L, t):
                    after = dict(o)
                    after[qsq], after[t] = '.', qch
                    freed = guarded_.get((ohome, t), False)
                    add(Implies(And(e, Gd.mk(Gd.empty(t, o))), Or(can_capture(after, other, t), freed)), f'{qsq}-{t}')
            for _ in T['guard']:
                GUARD.pop()
            # the next positions: a pawn pushes into an emptied square, or the queen takes it
            if T['depth'] < 2:
                for d in sorted(empty_now):
                    for u, ch in pushers(d, gone, qsq):
                        if u in extra:
                            continue
                        g = T['guard'] + [Gd.is_(Gd.content(u, {}), [CODE[ch]])]
                        todo.append(dict(T, gone=gone + [u], extra={**extra, d: ch}, guard=g,
                                         tag=T['tag'] + f' (a pawn pushed {u}-{d})', depth=T['depth'] + 1))
            for d, v in extra.items():
                if v == '.' or (v == 'P') == (side == 'w'):
                    continue
                # (the queen takes back a pawn of the other side; it can if it attacks d)
                mv = groups(o, me).get((qsq, d))
                if mv is None:
                    continue
                g = T['guard'] + ([] if hit else [mv])
                rest_extra = {a: b for a, b in extra.items() if a != d}
                todo.append(dict(T, qsq=d, front=False, gone=[q for q in gone if q != d] + [qsq],
                                 extra=rest_extra, guard=g, tag=T['tag'] + f' (taken back on {d})'))

from z3 import Bool as _Bool
if FINE:
    S.set('core.minimize', True)
for name, cs in GROUPS.items():
    if '--core' in sys.argv or FINE:
        S.assert_and_track(And(cs), _Bool(name))
    else:
        S.add(cs)
sol = Gd.solve()
if sol is None:
    print('unsat' if str(Gd.status) == 'unsat' else f'unknown ({S.reason_unknown()})')
    if '--core' in sys.argv or FINE:
        print('conflicting requirements:')
        for x in sorted(str(x) for x in S.unsat_core()):
            print('  ' + x)
else:
    print('\n'.join(Gd.show(sol)))
