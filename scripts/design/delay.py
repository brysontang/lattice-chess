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
        [--checker | --vband [--rev [--revband PpP.BP]]] [--spacing 1] [--ends [entry|exit]] [--base FILE]
        [--clock [--pushes 2] [--loose] [--stops]] [--near R]
        [--core | --finecore]

--checker puts the checkerboard below the corridor instead of White's wall (a corridor up and to
the right only); --vband puts the band of the controller's v channel there instead, six diagonals
deep, with White's wall below it, as under the clocks' legs. --spacing s puts a delay piece on
every s-th square only; a queen slides past the squares between, which are lost.

--clock asks for what a clock's leg needs (merged_controller.py --bclock, clock.mjs) instead of
the strict rule that White has no move at all once the queen has eaten: White may push pawns into
the squares that have been emptied, and those positions are followed --pushes deep. A push that
attacks the queen must be answered by her next move on. In every position the queen is safe and
can go on, and every other move of hers is lost (--loose: taken; by default taken so that Black
cannot take back), unless it goes back to a square she has stood on.

--rev (with --vband, spacing 1) puts under the line the band the other way round, white pawns under
the delay squares and black pawns beside them, which the engine finds sound along the middle of a
line; --revband gives that band for k = 1..6 (default PpP.BP; .pP.BP leaves the squares under the
delay squares empty). --ends then has z3 place pieces only around the line's two ends (or only
one: --ends entry, --ends exit), and --base FILE starts from a board, e.g. with one end found.

--stops lets the corridor squares just before and just after the line be stops instead of lost
squares (with --clock): a queen may wait there, which only costs Black a tempo.

--near R generates moves only for pieces within margin + R squares of the corridor's core: the
plain walls further out are frozen by construction (faster; the engine checks the result).
"""
import os
import sys
sys.path.insert(0, os.path.dirname(__file__))
from z3 import And, Or, Not, Implies, Bool
from gadget_sat import Gadget, CODE, WHITE, BLACK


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
VBAND = '--vband' in sys.argv
# the v channel's band in CONTROLLER_V_ROWS, by k = x - y - c0 and the parity of x (odd, even)
V_BAND = {1: 'pp', 2: 'PP', 3: '.p', 4: 'BP', 5: '.P', 6: 'BP'}
if CHECKER or VBAND:
    # (--checker) the corridor of the checkerboard's kind, like the controller's v channel and the
    # region's diagonals: below and to the right of it the checkerboard, black pawns under its
    # squares and white pawns that take on them, down to Black's wall; (--vband) only the v
    # channel's band of six diagonals, then White's wall
    assert D == (1, 1), '--checker and --vband are for a corridor up and to the right'
    c0 = c[0] - c[1]
    for (x, y) in list(bg):
        k = x - y - c0
        if k > 0 and y >= SEAM:
            if CHECKER:
                bg[(x, y)] = 'p' if k % 2 else 'P'
            elif k in V_BAND:
                bg[(x, y)] = V_BAND[k][0 if x % 2 else 1]
for s in corr:
    u = (s[0], s[1] - 1)
    if u not in corr and bg.get(u) == 'P':
        bg[u] = 'B'
REV = '--rev' in sys.argv
if REV:
    # (--rev, with --vband and spacing 1) under the delay line, the band the other way round: a
    # white pawn under each delay square, which pushes into it once the queen has gone on, black
    # pawns beside them, white pawns under those, then empty squares over a row of bishops
    assert VBAND and SP == 1
    # (--revband) another band for k = 1..6, e.g. '.pP.BP': nothing under the delay squares
    REV_BAND = dict(enumerate(opt('--revband', 'PpP.BP'), 1))
    for (x, y) in list(bg):
        k = x - y - c0
        if k in REV_BAND and y >= SEAM and DEL[0][0] - DEL[0][1] == c0 and DEL[0][0] <= -(-(x + y + c0) // 2) <= DEL[-1][0]:
            bg[(x, y)] = REV_BAND[k]
if '--base' in sys.argv:
    # (--base FILE) the board to start from, N rows top first: e.g. one end of a line already found
    rows = [r.strip() for r in open(opt('--base', '')) if r.strip() and set(r.strip()) <= set('.KkPpBbRrNnQq')]
    assert len(rows) == N, f'--base must be {N} x {N}'
    for (x, y) in list(bg):
        bg[(x, y)] = rows[N - 1 - y][x]
core = DEL + between + before[-2:] + after[:2]
if '--ends' in sys.argv:
    # (--ends [entry|exit]) z3 places pieces only around the two ends of the line, or one of them;
    # the middle is given
    which = opt('--ends', '')
    core = (before[-2:] + DEL[:2] if which != 'exit' else []) + (DEL[-2:] + after[:2] if which != 'entry' else [])
free = sorted({(x, y) for (cx, cy) in core for x in range(cx - M, cx + M + 1) for y in range(cy - M, cy + M + 1)
               if 1 <= x <= N - 2 and SEAM + 1 <= y <= N - 3 and (x, y) not in corr} | (set(DEL) & set(core)))
Gd = Gadget(N, bg, free, alpha='.PpBbRr')
S = Gd.solver
for s in DEL:
    if s in Gd.var:
        S.add(Or([Gd.var[s] == CODE[p] for p in 'PBR']))
    else:
        bg[s] = 'P'
if '--period' in sys.argv:
    band = {(x, y) for (cx, cy) in DEL[1:-1] for x in range(cx - M, cx + M + 1) for y in range(cy - M, cy + M + 1)}
    # (the v band repeats every two squares along the corridor)
    shift = SP * (2 if VBAND and SP % 2 else 1)
    for s in free:
        t = (s[0] + shift * D[0], s[1] + shift * D[1])
        if s in band and t in band and t in Gd.var:
            S.add(Gd.var[s] == Gd.var[t])
region = [(x, y) for x in range(N) for y in range(N)]
if '--near' in sys.argv:
    # (--near) moves only of pieces near the window: the plain walls further out are frozen, and
    # their sliders are blocked right next to them
    R = M + int(opt('--near', '3'))
    region = sorted({(x, y) for (cx, cy) in core for x in range(cx - R, cx + R + 1) for y in range(cy - R, cy + R + 1)
                     if 0 <= x < N and 0 <= y < N})
GROUPS = {}


SINK = [None]


def add(name, cond):
    """Record a requirement under a name (or, while SINK collects a position's requirements, there)."""
    if SINK[0] is not None:
        SINK[0].append(cond)
    else:
        GROUPS.setdefault(name, []).append(cond)


_CACHE = {}


def groups(over, side):
    key = (side, frozenset(over.items()))
    if key not in _CACHE:
        g = {}
        for f, t, cond in Gd.moves(over, side, region):
            g.setdefault((f, t), []).append(cond)
        _CACHE[key] = {k: Or(v) for k, v in g.items()}
    return _CACHE[key]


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
CLOCK = '--clock' in sys.argv
STOPS = '--stops' in sys.argv
SB, SA = before[-1], after[0]
for s in before[-M - 2:]:
    if not (STOPS and s == SB):
        add(f'before {s} lost', Gd.clean_capture({s: 'q'}, 'w', s))
PUSHES = int(opt('--pushes', '2'))
lost = (lambda over, t: Gd.attacks(over, 'w', t)) if '--loose' in sys.argv else (
    lambda over, t: Gd.clean_capture(over, 'w', t))
PAWNS = [CODE['P'], CODE['p']]


def quiet_only(name, over, side, allowed, vacated, guard, exempt=(), lose_ok=None):
    """Only the pieces on `allowed` move, and pawns into squares that have been emptied (a piece
    could go back and forth, waiting as long as it likes). No captures but on `exempt`, and the
    piece on a square of `lose_ok` may capture where it is lost."""
    lose_ok = lose_ok or {}
    g = (lambda e: Implies(And(guard), e)) if guard else (lambda e: e)
    for (f, t), e in groups(over, side).items():
        if t in exempt:
            continue
        opp = Gd.is_(Gd.content(t, over), BLACK if side == 'w' else WHITE)
        if f in lose_ok:
            after = dict(over)
            after[f], after[t] = '.', lose_ok[f]
            add(name + ': strays lost' + f' [{f}x{t}]' * FINE, g(Implies(And(e, opp), lost(after, t))))
        elif f not in allowed:
            add(name + ': no captures' + f' [{f}x{t}]' * FINE, g(Not(And(e, opp))))
    for (f, t), e in groups(over, side).items():
        if f in allowed:
            continue
        if t in vacated:
            add(name + ': only pawns fill emptied squares' + f' [{f}-{t}]' * FINE, g(Implies(e, Gd.is_(Gd.content(f, over), PAWNS))))
        else:
            add(name + ': still' + f' [{f}-{t}]' * FINE, g(Not(e)))


if CLOCK:
    # The clock's progress: the queen on each delay square in turn, having eaten the ones before
    # it, then gone on. White may push pawns into the squares emptied so far; those positions are
    # followed --pushes deep. Black's own moves off the line only cost it tempo and are not followed.
    # (--stops) The corridor squares just before and just after the line may each be lost or a
    # stop: a queen may wait there, which only costs Black a tempo, as long as nothing else changes.
    far = set(before[:-M - 2]) | set(after[M + 2:])
    stations = ([(SB, 'stop')] if STOPS else []) + [(d, 'del') for d in DEL] + ([(SA, 'stop')] if STOPS else [])
    runon = after[1:] if STOPS else after
    todo = [dict(j=j, extra={}, gone=[q for q, k_ in stations[:j] if k_ == 'del'], guard=[], tag='', depth=0)
            for j in range(len(stations) + 1)]
    seen = set()
    while todo:
        T = todo.pop(0)
        j, gone, extra, guard, tg = T['j'], T['gone'], T['extra'], T['guard'], T['tag']
        key = (j, tuple(sorted(gone)), tuple(sorted(extra.items())))
        if key in seen:
            continue
        seen.add(key)
        qsq, kind = stations[j] if j < len(stations) else (None, None)
        o = {q: '.' for q in gone}
        o.update(extra)
        if qsq:
            o[qsq] = 'q'
        vacated = set(gone) - set(extra)
        where = (f'D{DEL.index(qsq) + 1}' if kind == 'del' else f'stop {qsq[0]},{qsq[1]}') if qsq else 'passed'
        g = (lambda e: Implies(And(guard), e)) if guard else (lambda e: e)
        nxt, nkind = stations[j + 1] if j + 1 < len(stations) else (runon[0], 'run')
        if kind == 'stop':
            SINK[0] = []
        if qsq:
            hit = any(v == 'P' and qsq in {(d[0] - 1, d[1] + 1), (d[0] + 1, d[1] + 1)} for d, v in extra.items())
            if not hit:
                add(f'{where}{tg}: queen safe', g(Not(Gd.attacks(o, 'w', qsq))))
            e = groups(o, 'b').get((qsq, nxt))
            add(f'{where}{tg}: queen goes on', g(e if e is not None else False))
        quiet_only(f'{where}{tg}: White', o, 'w', set(), vacated, guard)
        stood = {q for q, _ in stations[:j + 1]}
        ex = ({nxt} if qsq and nkind == 'del' else set()) | {d for d in extra if d in stood and d != qsq}
        quiet_only(f'{where}{tg}: Black', o, 'b', {qsq} if qsq else set(), vacated, guard, exempt=ex,
                   lose_ok={qsq: 'q'} if qsq else {})
        if qsq:
            for (f, t), e in groups(o, 'b').items():
                if t in ex and f != qsq:
                    add(f'{where}{tg}: Black: no captures', g(Not(And(e, Gd.is_(Gd.content(t, o), WHITE)))))
                # every other quiet move of the queen loses her, unless it goes back to a square
                # she has stood on (or to an optional stop)
                if f == qsq and t not in stood and t != nxt and t not in far and not (STOPS and t in (SB, SA)):
                    after_ = dict(o)
                    after_[qsq], after_[t] = '.', 'q'
                    add(f'{where}{tg}: strays lost' + f' [{t}]' * FINE, g(Implies(And(e, Gd.empty(t, o)), lost(after_, t))))
        if kind == 'stop':
            # whether the square is a stop is decided where the queen arrives, before any push: a
            # push that attacks her there does not make it lost (she moves next)
            reqs, SINK[0] = SINK[0], None
            arrive = {q: '.' for q, k_ in stations[:j] if k_ == 'del'}
            arrive[qsq] = 'q'
            add(f'{where}{tg}: lost or a stop', g(Or(lost(arrive, qsq), And(reqs))))
        if T['depth'] < PUSHES:
            for d in sorted(vacated):
                u = (d[0], d[1] - 1)
                if u in gone or u == qsq or u in corr or u in extra or d in extra or not Gd.on(u):
                    continue
                pg = Gd.is_(Gd.content(u, {}), [CODE['P']])
                if pg is False:
                    continue
                todo.append(dict(j=j, gone=gone + [u], extra={**extra, d: 'P'}, guard=guard + [pg],
                                 tag=tg + f' (pushed {u[0]},{u[1]}-{d[0]},{d[1]})', depth=T['depth'] + 1))
    print(f'{len(seen)} positions', file=sys.stderr)
for i, s in enumerate(DEL if not CLOCK else []):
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
if not CLOCK:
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
