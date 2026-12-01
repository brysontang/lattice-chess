"""List the core layouts a merged Boolean controller can have (no z3 needed).

The flip pawn F stands on p0 and pushes once to p1 = p0 + (0,1); the square above p1 holds a
blocker, so that F cannot push twice. The black carrier Q at home h has exits eT (guarded by F on
p0, safe once F is on p1) and eF (the reverse). The white carrier C at home c has its exit on p0,
which F uncovers by pushing. Both carriers attack the clock square E (mode E), or Q guards C's
clock entry G and C guards Q's clock entry H (mode GH). Each carrier reaches each of its squares
along a line with at most `--stops` empty squares on the way (extra stops).

A layout is rejected when some requirement fails for every filling of the walls. A line counts as
open when every square strictly between its ends must be empty:
- the carriers never see each other or the flip pawn, and C never sees Q's safe exit;
- Q on its safe exit sees neither C's clock square nor C (its home now empty);
- in the set state, Q does not see C's exit p0, and C there does not see Q's clock square;
- closure: at home neither carrier may capture, so a square both see must stay empty. That opens
  more lines, so repeat until stable; reject if the blocker, F or a home must empty;
- the capture rule: every empty square a carrier sees at home, except its safe exit, must be
  capturable at once by the other side. Any other piece that attacks an empty square could also
  move there, so the capturer must be the other carrier or an enemy pawn (the flip pawn counts)
  whose push square is filled and which the carrier does not see;
- the blocking rule: the first piece on each of a carrier's lines must be of its own colour (no
  captures at home) and frozen, so some pawn, knight, bishop or rook must fit there without a
  move into a square that must stay empty and without attacking the other carrier or the pawn.

Coordinates are relative to p0 = (0,0); merged_controller.py takes them as they are printed.

    python3 scripts/design/controller_layouts.py [--stops 3] [--box 5] [--kinds qq] [--mode E] [--captures]
        [--down]

`--kinds` gives the black and white carriers' pieces: q (queen), r (rook) or b (bishop).
"""
import argparse
import itertools

ap = argparse.ArgumentParser()
ap.add_argument('--stops', type=int, default=3)
ap.add_argument('--box', type=int, default=5)
ap.add_argument('--kinds', default='qq')
ap.add_argument('--mode', default='E', choices=['E', 'GH'])
ap.add_argument('--captures', action='store_true',
                help='a carrier at home may capture a wall piece if that loses it at once')
ap.add_argument('--down', action='store_true',
                help="C's channel leaves downward: C sits on a diagonal above p0 and slides through it")
ap.add_argument('--side', action='store_true',
                help="C comes along p0's rank from the side away from Q's exits")
ap.add_argument('--ownline', action='store_true',
                help='a carrier may stop on its own line to its exits unpunished (it only wastes tempo, '
                     'and leaving home has started the other side\'s clock)')
A = ap.parse_args()

DIRS = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]
KIND = {'q': DIRS, 'r': DIRS[:4], 'b': DIRS[4:]}
QD, CD = KIND[A.kinds[0]], KIND[A.kinds[1]]
P0, P1, BLK = (0, 0), (0, 1), (0, 2)
R = A.box
BOX = set(itertools.product(range(-R - 1, R + 2), range(-R - 1, R + 4)))


def sign(v):
    return (v > 0) - (v < 0)


def line(a, b, dirs):
    """Squares strictly between a and b if b lies on one of a's lines in `dirs`, else None."""
    dx, dy = b[0] - a[0], b[1] - a[1]
    if (dx, dy) == (0, 0) or (dx and dy and abs(dx) != abs(dy)) or (sign(dx), sign(dy)) not in dirs:
        return None
    n = max(abs(dx), abs(dy))
    return [(a[0] + i * sign(dx), a[1] + i * sign(dy)) for i in range(1, n)]


def sees(a, b, empty, dirs):
    m = line(a, b, dirs)
    return m is not None and all(x in empty for x in m)


def attacked(q, empty, dirs):
    out = set()
    for dx, dy in dirs:
        s = (q[0] + dx, q[1] + dy)
        while s in BOX:
            out.add(s)
            if s not in empty:
                break
            s = (s[0] + dx, s[1] + dy)
    return out


def closure(h, c, empty, keep):
    empty = set(empty)
    while True:
        both = (attacked(h, empty, QD) & attacked(c, empty, CD)) - empty
        if both & keep:
            return None
        if not both:
            return empty
        empty |= both


def pawn_guard(t, white, empty, enemy, enemy_dirs, f, homes):
    """A pawn (white: from below, black: from above) can take on t, frozen, and unseen by `enemy`
    unless captures are allowed (then the queen may take the pawn, which the wall recaptures)."""
    dy = -1 if white else 1
    for dx in (-1, 1):
        w = (t[0] + dx, t[1] + dy)
        if white and w == f:
            return True
        if w in empty or w in (P0, P1, BLK) or w in homes:
            continue
        if (w[0], w[1] - dy) in empty:
            continue
        # unseen by the queen, or (with --captures) seen: the queen may take it and lose itself
        if w in attacked(enemy, empty, enemy_dirs) and not A.captures:
            continue
        return True
    return False


KN = [(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]


def frozen_options(t, white, empty, enemies):
    """Piece kinds that could stand on t, of the given colour, with no move into a square that
    must be empty and no attack on a known enemy piece (`enemies`)."""
    bad = lambda q: q in empty or q in enemies
    fwd = 1 if white else -1
    out = []
    push = (t[0], t[1] + fwd)
    if push not in empty and push not in enemies and not any((t[0] + d, t[1] + fwd) in enemies for d in (-1, 1)):
        out.append('p')
    if not any(bad((t[0] + a, t[1] + b)) for a, b in KN):
        out.append('n')
    if not any(bad((t[0] + a, t[1] + b)) for a, b in DIRS[4:]):
        out.append('b')
    if not any(bad((t[0] + a, t[1] + b)) for a, b in DIRS[:4]):
        out.append('r')
    return out


def blockers(q, empty, dirs):
    """The first non-empty square on each of q's lines."""
    out = set()
    for dx, dy in dirs:
        s = (q[0] + dx, q[1] + dy)
        while s in BOX and s in empty:
            s = (s[0] + dx, s[1] + dy)
        if s in BOX:
            out.add(s)
    return out


def problems(eT, eF, h, c, clk, stops, own=frozenset()):
    why = []
    for st in ('unset', 'set'):
        f, other = (P0, P1) if st == 'unset' else (P1, P0)
        safe = eF if st == 'unset' else eT
        empty = closure(h, c, {eT, eF, other} | set(clk.values()) | stops, {BLK, f, h, c})
        if empty is None:
            return [f'{st}: a square both carriers see cannot be left empty']
        if sees(h, c, empty, QD) or sees(c, h, empty, CD): why.append(f'{st}: carriers see each other')
        if sees(h, f, empty, QD): why.append(f'{st}: Q sees the flip pawn')
        if sees(c, safe, empty, CD): why.append(f'{st}: C sees the safe exit')
        for t in attacked(h, empty, QD) & empty:
            if t != safe and t not in own and t not in attacked(c, empty, CD) and \
                    not pawn_guard(t, True, empty, h, QD, f, (h, c)):
                why.append(f'{st}: Q can stop on {t} unpunished'); break
        for t in attacked(c, empty, CD) & empty:
            if not (st == 'set' and t == P0) and t not in own and t not in attacked(h, empty, QD) and \
                    not pawn_guard(t, False, empty, c, CD, None, (h, c)):
                why.append(f'{st}: C can stop on {t} unpunished'); break
        # every square that ends one of Q's lines needs a frozen black piece, and C's a white one
        # (with --captures the blocker may instead be a frozen enemy piece the carrier can take)
        for t in blockers(h, empty, QD) - {BLK, f, c}:
            if not frozen_options(t, False, empty, {c, f}) and \
                    not (A.captures and frozen_options(t, True, empty, {h})):
                why.append(f'{st}: nothing frozen can block Q at {t}'); break
        for t in blockers(c, empty, CD) - {BLK, f, h}:
            if not frozen_options(t, True, empty, {h}) and \
                    not (A.captures and frozen_options(t, False, empty, {c, f})):
                why.append(f'{st}: nothing frozen can block C at {t}'); break
        ce = clk.get('E', clk.get('G'))
        if sees(safe, ce, empty | {h}, QD): why.append(f'{st}: Q on its exit sees C\'s clock square')
        if sees(safe, c, empty | {h}, QD) or sees(c, safe, empty | {h}, CD): why.append(f'{st}: Q on its exit sees C')
        if st == 'set':
            qe = clk.get('E', clk.get('H'))
            if sees(h, P0, empty | {c}, QD): why.append('set: Q sees C\'s exit')
            if sees(P0, qe, (empty | {c}) - {P0}, CD): why.append('set: C on its exit sees Q\'s clock square')
    return why


def short(m):
    return m is not None and len(m) <= A.stops


def layouts():
    rng = list(itertools.product(range(-R, R + 1), range(-R, R + 3)))
    for eT, eF in [((1, 1), (1, 2)), ((-1, 1), (-1, 2)), ((1, 1), (-1, 2)), ((-1, 1), (1, 2))]:
        for h in rng:
            if h in (P0, P1, BLK, (1, 1), (-1, 1), (1, 2), (-1, 2)):
                continue
            mT, mF = line(h, eT, QD), line(h, eF, QD)
            if mT is None or mF is None:
                continue
            sQ = (set(mT) | set(mF)) - {eT, eF}
            if len(sQ) > A.stops or sQ & {P0, P1, BLK}:
                continue
            for c in rng:
                mX = line(c, P0, CD)
                if c in (P0, P1, BLK, eT, eF, h) or c in sQ or not short(mX) or set(mX) & {P1, BLK, h, eT, eF}:
                    continue
                # (--down) C comes down a diagonal onto p0, so its channel goes on down into Black's wall;
                # (--side) C comes along p0's rank and goes on sideways, to turn down further on
                if A.down and not (c[1] >= 1 and abs(c[0]) == c[1]):
                    continue
                if A.side and not (c[1] == 0 and c[0] * (eT[0]) < 0):
                    continue
                base = sQ | set(mX)
                if A.mode == 'E':
                    for E in rng:
                        a, b = line(h, E, QD), line(c, E, CD)
                        if E in (P0, P1, BLK, eT, eF, h, c) or E in base or not short(a) or not short(b):
                            continue
                        st = base | set(a) | set(b)
                        if not st & {P0, P1, BLK, h, c}:
                            yield eT, eF, h, c, {'E': E}, st
                else:
                    for G in rng:
                        a, b = line(h, G, QD), line(c, G, CD)
                        if G in (P0, P1, BLK, eT, eF, h, c) or G in base or not short(a) or not short(b):
                            continue
                        for H in rng:
                            a2, b2 = line(c, H, CD), line(h, H, QD)
                            if H in (P0, P1, BLK, eT, eF, h, c, G) or H in base or not short(a2) or not short(b2):
                                continue
                            st = base | set(a) | set(b) | set(a2) | set(b2)
                            if not st & {P0, P1, BLK, h, c, G, H}:
                                yield eT, eF, h, c, {'G': G, 'H': H}, st


if __name__ == '__main__':
    n, good = 0, []
    for eT, eF, h, c, clk, st in layouts():
        n += 1
        own = frozenset()
        if A.ownline:
            own = frozenset((line(h, eT, QD) or []) + (line(h, eF, QD) or []) + (line(c, P0, CD) or []))
        if not problems(eT, eF, h, c, clk, st, own):
            good.append((eT, eF, h, c, clk, sorted(st)))
    print(f'{n} layouts, {len(good)} survive')
    for eT, eF, h, c, clk, st in good:
        print(f'  h={h} c={c} ' + ' '.join(f'{k}={v}' for k, v in clk.items()) + f'  (eT={eT} eF={eF}, stops {st})')
