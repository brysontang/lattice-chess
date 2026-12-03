"""Find the walls of an altar with z3 (docs/PSPACE-PLAN.md, "Altars").

Black's clause corridor is a hostile line through White's wall, as in crossing.py, and its queens
arrive at the altar square A travelling in direction --in. A white pawn on A blocks it, backed by
a battery of b white pieces on the squares A + i * --bat (rooks on a file or rank, bishops on a
diagonal). Each queen that takes on A is taken back by the next piece of the battery, so it takes
b + 1 queens to clear the altar. The queen that gets through leaves A in direction --out, eats the
d white pieces of a delay line one by one, and runs on.

Requirements (the intended line; altar.mjs re-checks the whole fight by solving its game):
- with no queen in the gadget, neither side has a move;
- the corridor below A, and the corridor past the delay line, are lost: White takes a queen there
  at once and Black cannot take back;
- --queue K: K stops on the corridor below A where queens wait their turn (every --qgap-th square
  from the --qstart-th): safe, White has no move, and the queen's moves off the corridor lose it;
- the j-th capture on A (j <= b): White's only moves are the j-th battery piece's moves along
  the battery's line, the capture on A among them; no other piece can take on A;
- after White's j-th recapture: White's only moves are the battery's moves along its line;
- the (b+1)-th capture on A: White has no move, the queen on A is safe, and its moves off the
  corridor lose it;
- the battery attacks no square of the delay line, whichever of its pieces are still at home: if
  White does not take back on A, the queen runs on;
- the delay line: a queen that has eaten its i-th piece is safe there, White has no move, and its
  moves off the corridor lose it;
- --final: once the queen has passed, White has no move.

Options: --pawnbat (with --in 0,1): the queens come up a file that ends at A, and the pawns beside
the file just below A take back (--b 3 adds a bishop diagonally above A, away from the exit, or
with --bdelay on the exit's first square, as its first delay piece); with --loose, only the pawn
below an emptied battery square may step into it (any other piece there would guard A and the exit
beyond it), and nothing may step onto the file below A; --holes H lets the pawns under each battery
pawn push up, H rows deep, and asks that wherever the empty squares stand no piece moves (--refill
adds the pawn under the first delay piece, which z3 shows cannot be closed); --checker puts the pawn checkerboard below the incoming diagonal, as in the crossing
region (a clause diagonal cannot leave it, see the plan); --delaypieces lets z3 choose the delay pieces among white pawns, bishops and rooks (by
default pawns); --dgap g leaves the exit's first g squares lost, before the delay line;
--robust k asks for k white attackers on every square where a queen is lost (a queen
sacrificed there lures one defender away); --loose drops the rules on White's moves once Black
has taken on A, keeping only that no other piece can take on A or step into the battery's line
(the engine then decides); --backlash lets a bishop on A slide down the corridor.

What the searches found (docs/PSPACE-PLAN.md): a bishop on A sees down the corridor, and a line of
rooks works only if the corridor turns at A. The layout that works has the rooks above A and the
exit leaving down and to the right, with rooks as the delay pieces. The altar in altar.mjs is

    python3 scripts/design/altar.py --in 1,1 --out 1,-1 --bat 0,1 --b 1 --delay 2 --size 19 \
        --at 10,11 --queue 2 --qstart 0 --delaypieces --final

    python3 scripts/design/altar.py [--in 1,1] [--out 1,1] [--bat 0,1] [--b 2] [--delay 2]
        [--size 15] [--at 7,7] [--margin 2] [--queue K [--qstart 2] [--qgap 2]] [--delaypieces]
        [--dgap g] [--robust k] [--final] [--loose] [--backlash] [--pawnbat [--bdelay]
        [--holes H [--refill]]] [--checker] [--core | --finecore] [--show]
"""
import os
import sys
sys.path.insert(0, os.path.dirname(__file__))
from z3 import And, Or, Not, Implies, Bool, If, Sum
from gadget_sat import Gadget, CODE


def opt(name, default):
    return sys.argv[sys.argv.index(name) + 1] if name in sys.argv else default


def vec(v):
    return tuple(int(t) for t in v.split(','))


IN = vec(opt('--in', '1,1'))      # queens arrive at A travelling in this direction
OUT = vec(opt('--out', ','.join(map(str, IN))))   # the delay line and exit leave A this way
BAT_DIR = vec(opt('--bat', '0,1'))  # the battery lies on A + i * BAT_DIR
NB = int(opt('--b', '2'))
ND = int(opt('--delay', '2'))
M = int(opt('--margin', '2'))
N = int(opt('--size', '15'))
SEAM = 2                      # White's wall from row 2 up, Black's king boxed below
A = tuple(vec(opt('--at', '7,7')))
PIECE = 'R' if 0 in BAT_DIR else 'B'
PAWNBAT = '--pawnbat' in sys.argv
if PAWNBAT:
    # --pawnbat (with --in 0,1): the queens come up a file that ends at A, and the battery is the
    # pawns beside the file just below A, which attack A diagonally (b = 1 or 2)
    assert IN == (0, 1)
    PIECE = 'P'
else:
    assert BAT_DIR not in (OUT, (-IN[0], -IN[1]))
assert OUT != (-IN[0], -IN[1])


def ray(d, n=N):
    out = []
    for t in range(1, n + 1):
        s = (A[0] + t * d[0], A[1] + t * d[1])
        if not (1 <= s[0] <= N - 2 and SEAM + 2 <= s[1] <= N - 3):
            break
        out.append(s)
    return out


DG = int(opt('--dgap', '0'))      # lost squares of the exit before the delay line starts
GAP = ray(OUT)[:DG]
DEL = ray(OUT)[DG:DG + ND]
# a pawn battery: the two pawns beside the file, then (b = 3) a bishop diagonally above A on the
# side away from the exit: it touches A, and sees neither the file nor the exit. With --bdelay the
# bishop is the first delay piece instead, on the exit's first square: it is used up either way
# (taken on A, or eaten by the queen that runs), so it can never wait at home and step onto an
# emptied A, from where a bishop sees the whole exit
BDELAY = '--bdelay' in sys.argv
assert not BDELAY or (PAWNBAT and NB == 3 and DG == 0 and ND >= 1), '--bdelay: --pawnbat --b 3, no --dgap'
BAT = [(A[0] + OUT[0], A[1] - 1), (A[0] - OUT[0], A[1] - 1), DEL[0] if BDELAY else (A[0] - OUT[0], A[1] + 1)][:NB] \
    if PAWNBAT else ray(BAT_DIR, NB)
BATP = ['P', 'P', 'B'][:NB] if PAWNBAT else [PIECE] * NB
below = ray((-IN[0], -IN[1]))
beyond = ray(OUT)[DG + ND:]
assert len(BAT) == NB and len(DEL) == ND and below and beyond, 'no room on the board'
corr = set(below) | {A} | set(GAP) | set(DEL) | set(beyond)

bg = {(x, y): ('P' if y >= SEAM else 'p') for y in range(N) for x in range(N)}
bg[(0, N - 1)] = 'K'
bg[(0, 0)] = 'k'
for s in corr:
    bg[s] = '.'
for s in corr:
    # outside the window: a pawn that would push into the corridor becomes a bishop
    u = (s[0], s[1] - 1)
    if u not in corr and bg.get(u) == 'P':
        bg[u] = 'B'
CHECKER = '--checker' in sys.argv
if CHECKER:
    # --checker: below the incoming diagonal through A lies the pawn checkerboard (black right under
    # the diagonal), as in the crossing region, where the clause diagonals are the boundary of
    # White's wall and the checkerboard; a black pawn above a corridor square there would push into
    # it, so it becomes a black bishop
    blk = (A[0] + A[1] - 1) % 2
    for (x, y) in list(bg):
        if y >= SEAM and (y - A[1]) * IN[0] < (x - A[0]) * IN[1]:
            bg[(x, y)] = '.' if (x, y) in corr else ('p' if (x + y) % 2 == blk else 'P')
    for s in corr:
        u = (s[0], s[1] + 1)
        if u not in corr and bg.get(u) == 'p':
            bg[u] = 'b'
bg[A] = 'P'
for s, p in zip(BAT, BATP):
    bg[s] = p
DELPIECES = '--delaypieces' in sys.argv
for s in DEL:
    if s not in BAT:
        bg[s] = 'P'
fixed = {A} | set(BAT) | (set() if DELPIECES else set(DEL))
# --queue K: K stops on the corridor below A, where queens wait their turn (every --qgap-th square
# from the --qstart-th; the squares between stay lost)
NQ, QS, QG = int(opt('--queue', '0')), int(opt('--qstart', '2')), int(opt('--qgap', '2'))
QUEUE = [below[QS + k * QG] for k in range(NQ)]
assert len(set(QUEUE)) == NQ
core = [A] + BAT + GAP + DEL + below[:2] + beyond[:2] + QUEUE
# the free window: every square within `--margin` (king's moves) of a core square
free = sorted({(x, y) for (cx, cy) in core for x in range(cx - M, cx + M + 1) for y in range(cy - M, cy + M + 1)
               if 1 <= x <= N - 2 and SEAM + 1 <= y <= N - 3 and (x, y) not in corr and (x, y) not in fixed}
              | ({s for s in DEL if s not in BAT} if DELPIECES else set()))
if '--show' in sys.argv:
    for y in range(N - 1, -1, -1):
        print(''.join('?' if (x, y) in free else bg[(x, y)] for x in range(N)))
    sys.exit()

Gd = Gadget(N, bg, free, alpha='.PpBbRr')
S = Gd.solver
if DELPIECES:
    # --delaypieces: the delay line is any white pieces (z3 chooses), not only pawns
    from gadget_sat import CODE
    for s in DEL:
        if s not in BAT:
            S.add(Or([Gd.var[s] == CODE[c] for c in 'PBR']))
region = [(x, y) for x in range(N) for y in range(N)]
GROUPS = {}
FINE = '--finecore' in sys.argv
LOOSE = '--loose' in sys.argv


def add(name, c):
    GROUPS.setdefault(name, []).append(c)


def groups(over, side):
    g = {}
    for f, t, cond in Gd.moves(over, side, region):
        g.setdefault((f, t), []).append(cond)
    return {k: Or(v) for k, v in g.items()}


def only(name, over, side, allowed):
    """`side`'s moves in the scenario are among `allowed`."""
    for (f, t), e in groups(over, side).items():
        if (f, t) not in allowed:
            add(name + f' [{f}-{t}]' * FINE, Not(e))


ROBUST = int(opt('--robust', '1'))


def guarded(over, s):
    """A black queen on s is lost at once, and (with --robust k) k white pieces attack s, so that
    luring k - 1 of them away with sacrificed queens still leaves it lost."""
    c = Gd.clean_capture(over, 'w', s)
    if ROBUST > 1:
        c = And(c, Sum([If(cond, 1, 0) for f, cond in Gd.attackers(over, 'w', s)]) >= ROBUST)
    return c


def slide(f, t):
    """A battery bishop's move along its own diagonal towards A (it still only attacks A), or the
    piece on A stepping back: that only gives the altar up."""
    if PAWNBAT and f == A:
        return True
    if not PAWNBAT or f not in BAT[2:]:
        return False
    dx, dy = A[0] - f[0], A[1] - f[1]
    return abs(dx) == abs(dy) and (t[0] - f[0]) * dy == (t[1] - f[1]) * dx and \
        0 < abs(t[0] - f[0]) < abs(dx)


def lost(name, over, s):
    add(name, guarded({**over, s: 'q'}, s))


def corridor_moves(s):
    """A queen's moves from s along straight runs of corridor squares."""
    out = set()
    for d in ((1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)):
        t = (s[0] + d[0], s[1] + d[1])
        while t in corr:
            out.add((s, t))
            t = (t[0] + d[0], t[1] + d[1])
    return out


def queen_strays_lost(name, over, s, allowed):
    """A black queen on s: every move outside `allowed` loses it at once."""
    for (f, t), e in groups({**over, s: 'q'}, 'b').items():
        if f == s and (f, t) not in allowed:
            add(name + f' [{t}]' * FINE, Implies(e, guarded({**over, s: '.', t: 'q'}, t)))
        elif f != s:
            add(name + ': Black frozen', Not(e))


# empty: nobody moves
only('empty: White frozen', {}, 'w', set())
only('empty: Black frozen', {}, 'b', set())
# the corridor below A and beyond the delay line is lost, except at the queue's stops
for s in below:
    if s not in QUEUE:
        lost(f'below {s} lost', {}, s)
# a queen waiting at a stop is safe, moves only along the corridor (or loses itself), and White
# has no move
for s in QUEUE:
    add(f'stop {s}: safe', Not(Gd.attacks({s: 'q'}, 'w', s)))
    only(f'stop {s}: White frozen', {s: 'q'}, 'w', set())
    queen_strays_lost(f'stop {s}: strays lost', {}, s, corridor_moves(s))
for s in beyond[:M + 2]:
    lost(f'beyond {s} lost', {**{d: '.' for d in DEL}, A: '.', **{b: '.' for b in BAT}}, s)
for s in GAP:
    # the exit's first squares: a queen slides past them to the delay line
    lost(f'gap {s} lost', {A: '.', **{b: '.' for b in BAT}}, s)
# the battle
for j in range(1, NB + 2):
    over = {A: 'q', **{BAT[i]: '.' for i in range(j - 1)}}
    if j <= NB:
        src = BAT[j - 1]
        allowed = {(src, A)} | {(src, BAT[i]) for i in range(j - 1)}
        if PAWNBAT:
            # the pawns beside the file take back in either order
            allowed |= {(BAT[i], A) for i in range(j - 1, NB)}
        if LOOSE:
            # no other white piece can take on A
            for f, cond in Gd.attackers(over, 'w', A):
                if f != src and not (PAWNBAT and f in BAT):
                    add(f'capture {j}: no other recapture' + f' [{f}]' * FINE, Not(cond))
            if PAWNBAT:
                near = set(BAT) | {(A[0], A[1] - t) for t in (1, 2)}
                for (f, t), e in groups(over, 'w').items():
                    if t in near and t != f and not slide(f, t):
                        pawn = Gd.is_(Gd.content(f, over), [CODE['P']]) if f == (t[0], t[1] - 1) else False
                        add(f'capture {j}: only pawns reload' + f' [{f}-{t}]' * FINE, Implies(e, pawn))
        else:
            only(f'capture {j}: White only recaptures', over, 'w', allowed)
        add(f'capture {j}: White can recapture', groups(over, 'w')[(src, A)])
        # after the recapture: quiet battery moves only
        after = {**over, A: BATP[j - 1], src: '.'}
        quiet = {(A, BAT[i]) for i in range(j)}
        if '--backlash' in sys.argv:
            # a bishop on A sees down the corridor (lost squares for Black, safe for White)
            quiet |= {(A, s) for s in below}
        if j < NB:
            quiet |= {(BAT[j], BAT[i]) for i in range(j)}
        if not LOOSE:
            only(f'recapture {j}: White quiet', after, 'w', quiet)
        elif not PAWNBAT:
            # no other piece may step into the battery line, where it would join the battery
            line = set(BAT) | {A}
            for (f, t), e in groups(after, 'w').items():
                if t in line and f not in line:
                    add(f'recapture {j}: nothing joins the battery' + f' [{f}-{t}]' * FINE, Not(e))
        else:
            # a pawn battery may reload: the pawn below an emptied battery square pushes up, which
            # costs White a move while the queen on A runs on, and a pawn there sees nothing of the
            # exit. No other piece may step into the battery's squares or onto the file below A,
            # where it would guard A and, through A, the exit
            near = set(BAT) | {(A[0], A[1] - t) for t in (1, 2)}
            for (f, t), e in groups(after, 'w').items():
                if t in near and t != f and not slide(f, t):
                    pawn = Gd.is_(Gd.content(f, after), [CODE['P']]) if f == (t[0], t[1] - 1) else False
                    add(f'recapture {j}: only pawns reload' + f' [{f}-{t}]' * FINE, Implies(e, pawn))
        only(f'recapture {j}: Black frozen', after, 'b', set())
    else:
        if not LOOSE:
            only('last capture: White frozen', over, 'w', set())
        add('last capture: queen safe', Not(Gd.attacks(over, 'w', A)))
        rest = {k: v for k, v in over.items() if k != A}
        queen_strays_lost('last capture: strays lost', rest, A, corridor_moves(A))
# a queen that White does not take back on A runs on: the battery pieces still at home attack
# no square of the delay line
for j in range(1, NB + 1):
    for i, s in enumerate(DEL):
        over = {A: '.', **{BAT[k]: '.' for k in range(j - 1)}, **{DEL[k]: '.' for k in range(i)}, s: 'q'}
        add(f'escape {j}, delay {i + 1}: queen safe', Not(Gd.attacks(over, 'w', s)))
# the delay line
spent = {A: '.', **{b: '.' for b in BAT}}
for i, s in enumerate(DEL):
    over = {**spent, **{DEL[k]: '.' for k in range(i)}}
    if not LOOSE:
        only(f'delay {i + 1}: White frozen', {**over, s: 'q'}, 'w', set())
    add(f'delay {i + 1}: queen safe', Not(Gd.attacks({**over, s: 'q'}, 'w', s)))
    queen_strays_lost(f'delay {i + 1}: strays lost', over, s, corridor_moves(s))
if '--final' in sys.argv:
    gone = {**spent, **{d: '.' for d in DEL}}
    only('final: White frozen', gone, 'w', set())

HOLES = int(opt('--holes', '0'))
if PAWNBAT and HOLES:
    # --holes H: once a pawn of the battery has taken back, the pawns below it may push up one by
    # one, each a move of White's, so that the empty square moves down the column (H rows at
    # most). Wherever the holes stand, White's only moves are pawn pushes and the battery's
    # captures on A: no piece moves, so none can reach A, the file below it or the exit, and the
    # queen that runs on stays safe on the delay line
    import itertools
    for b in BAT[:2]:
        for m in range(1, HOLES + 1):
            t = (b[0], b[1] - m)
            if t in Gd.var:
                S.add(Gd.var[t] == CODE['P'])
            else:
                assert bg[t] == 'P', f'the column below {b} must be pawns'
    # with --bdelay the square under the bishop, beside A and above the battery pawn on the exit's
    # side, is a pawn too (nothing else works). Once the bishop has left the delay line, that pawn
    # may push up into its square: a refill, a move of White's that costs the queen that runs a
    # capture, so neither side gains. Then the pawns under it may follow it up, and its empty
    # square moves down the same column, above the battery pawn's. --refill asks that no piece
    # moves then either. z3 finds no walls, and cannot: the square beyond, two left of A, must
    # hold a rook (a pawn or bishop there would see the first delay square, and the bishop at home
    # would take anything else there), which the refill lets onto A. It is harmless: White can
    # refill only while a queen of Black's stands on A, and that queen runs on before the rook can
    # take it, so the engine's count of the fight (`forcesPasses`) is what checks it
    fill = (DEL[0][0], DEL[0][1] - 1) if BDELAY and '--refill' in sys.argv else None
    if fill:
        assert fill == (BAT[0][0], A[1])
        if fill in Gd.var:
            S.add(Gd.var[fill] == CODE['P'])
        else:
            assert bg[fill] == 'P', 'the square under the first delay piece must be a pawn'
    rows = [[None] + [b[1] - m for m in range(HOLES)] for b in BAT[:2]]
    fills = [None] + ([fill[1] - m for m in range(HOLES + 1)] if fill else [])
    for fr, hs in itertools.product(fills, itertools.product(*rows)):
        if fr is None and all(h is None for h in hs):
            continue
        if fr is not None and hs[0] is not None and hs[0] >= fr:
            continue
        base = {(b[0], h): '.' for b, h in zip(BAT[:2], hs) if h is not None}
        if fr is not None:
            base[(fill[0], fr)] = '.'
        takers = [b for b in BAT[:2] if b not in base]
        name = 'holes ' + ','.join('-' if h is None else str(b[1] - h) for b, h in zip(BAT[:2], hs)) \
            + ('' if fr is None else f', refill {fill[1] - fr}')
        # the first delay square once the bishop has gone: empty, or refilled by a pawn
        d1s = ['.'] if fr is None else ['.', 'P']

        def pushes_only(tag, over, allowed):
            # White's moves: the battery's captures on A, and pawn pushes (each a move of White's
            # that opens nothing here, by the other scenarios); no piece moves
            for (f, t), e in groups(over, 'w').items():
                if (f, t) in allowed:
                    continue
                push = Gd.is_(Gd.content(f, over), [CODE['P']]) if f == (t[0], t[1] - 1) and t not in below else False
                add(f'{name}, {tag}: pawns push only' + f' [{f}-{t}]' * FINE, Implies(e, push))
        # a queen on A, the third piece of the battery at home or gone (not home once refilled)
        for home in ([True, False] if NB == 3 and fr is None else [False]):
            for d1 in (['.'] if home or NB < 3 else d1s):
                over = {**base, A: 'q'}
                allowed = {(t, A) for t in takers}
                if NB == 3:
                    if home:
                        allowed.add((BAT[2], A))
                    else:
                        over[BAT[2]] = d1
                pushes_only(f'queen on A{", bishop home" if home else ""}{", refilled" if d1 == "P" else ""}', over, allowed)
        # the queen that runs on, on each delay square, and the altar once it has passed; a refill
        # behind the queen comes after it has left the second delay square, which the refilled pawn sees
        spent = {**base, A: '.', **({BAT[2]: '.'} if NB == 3 else {})}
        for i, d in enumerate(DEL):
            for d1 in (d1s if BDELAY and i >= 2 else ['.']):
                over = {**spent, **{DEL[k]: '.' for k in range(i)}, d: 'q'}
                if BDELAY and i >= 2:
                    over[DEL[0]] = d1
                tag = f'delay {i + 1}{", refilled" if d1 == "P" else ""}'
                pushes_only(tag, over, set())
                add(f'{name}, {tag}: queen safe', Not(Gd.attacks(over, 'w', d)))
        for d1 in (d1s if BDELAY else ['.']):
            pushes_only(f'passed{", refilled" if d1 == "P" else ""}', {**spent, **{d: '.' for d in DEL}, **({DEL[0]: d1} if BDELAY else {})}, set())

CORE = '--core' in sys.argv or '--finecore' in sys.argv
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
