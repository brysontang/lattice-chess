"""List the layouts a one-way controller can have (paired_controller.py), by necessary conditions
alone (no z3), like controller_layouts.py for the single controller.

Relative to p0a = (0,0): s = (1,1), p0b = (2,0), eTa = (-1,1), eFa = (0,2), and the black pieces
that hold the target in place on (0,1), (2,1), (1,2) and (1,0), with what they need in turn (see
OCC below). C and E avoid the squares the black pawn below the target attacks. A layout gives Qa's home h, Ca's
home c and the clock square E; the b side is its mirror image about s's file. Squares a queen must
cross on its way to an exit or to E have to stay empty. Rejected when, along a line of squares that
have to stay empty:
- two enemy queens see each other (Qa or Qb against Ca or Cb);
- a C sees a Q's exit, or a Q sees a C's exit square p0a / p0b;
- a queen of the other pair's side sees E (it would take the queen that stands there);
- Qa on one of its exits sees E (where Ca stands once Qa has left) or Cb's home.
Also, every move it needs must be a straight line that does not cross an occupied core square.

With `--lids pawn` (paired_controller.py's option) the lids are black pawns: they need no
further black pieces, but they attack (-1,0) and (3,0), where C and E cannot stand.

    python3 scripts/design/paired_layouts.py [--box k] [--lids pawn]
"""
import sys

K = int(sys.argv[sys.argv.index('--box') + 1]) if '--box' in sys.argv else 5
LIDS = sys.argv[sys.argv.index('--lids') + 1] if '--lids' in sys.argv else None
mir = lambda q: (2 - q[0], q[1])
P0A, S_, P0B = (0, 0), (1, 1), (2, 0)
ETA, EFA = (-1, 1), (0, 2)
CLUSTER = {(0, 1), (2, 1), (1, 2), (1, 0)}
# The target is a black rook (a pawn, bishop or queen there would attack the flip pawns), so its
# four neighbours hold black pieces. Below it, between the flip pawns, only a black pawn fits (a
# rook or bishop there would take a flip pawn or move), and it attacks (0,-1) and (2,-1). Above a
# flip pawn only a black bishop fits (a pawn would push into p0a once the flip pawn has gone, a
# rook would take it), and the bishop needs black pieces on (-1,0) and (-1,2).
OCC = {P0A, S_, P0B} | CLUSTER | {(-1, 0), (-1, 2), (3, 0), (3, 2)}
BLACK_ATTACKS = {(0, -1), (2, -1)}
if LIDS == 'pawn':
    OCC = {P0A, S_, P0B} | CLUSTER
    BLACK_ATTACKS = {(0, -1), (2, -1), (-1, 0), (3, 0)}


def line(a, b):
    """Squares strictly between a and b on a queen line, or None if they are not on one."""
    dx, dy = b[0] - a[0], b[1] - a[1]
    if (dx, dy) == (0, 0) or (dx and dy and abs(dx) != abs(dy)):
        return None
    n = max(abs(dx), abs(dy))
    sx, sy = (dx > 0) - (dx < 0), (dy > 0) - (dy < 0)
    return [(a[0] + i * sx, a[1] + i * sy) for i in range(1, n)]


def layouts():
    sqs = [(x, y) for x in range(-K, 2) for y in range(-K, K + 1)]
    for h in sqs:
        for c in sqs:
            for E in sqs:
                if len({h, c, E}) < 3:
                    continue
                core_a = {ETA, EFA, h, c, E}
                core_b = {mir(q) for q in core_a}
                if core_a & core_b or (core_a | core_b) & OCC or {c, E} & BLACK_ATTACKS:
                    continue
                need = {}
                ok = True
                # the moves each queen needs: Qa to eTa, eFa, E; Ca to E and up to p0a
                for a, b in ((h, ETA), (h, EFA), (h, E), (c, E), (c, P0A)):
                    ln = line(a, b)
                    if ln is None or any(q in OCC for q in ln):
                        ok = False
                        break
                    for q in ln:
                        need[q] = True
                if not ok:
                    continue
                empty = set(need) | {mir(q) for q in need} | {ETA, EFA, E, mir(ETA), mir(EFA), mir(E)}
                hb, cb, Eb = mir(h), mir(c), mir(E)

                def sees(a, b):
                    ln = line(a, b)
                    return ln is not None and all(q in empty for q in ln)
                bad = (sees(h, c) or sees(h, cb) or sees(hb, c)
                       or any(sees(cc, e) for cc in (c, cb) for e in (ETA, EFA, mir(ETA), mir(EFA)))
                       or any(sees(hh, p) for hh in (h, hb) for p in (P0A, P0B))
                       or sees(cb, E) or sees(hb, E)
                       # Qa on an exit must not see Ca once Ca stands on E, nor the other C
                       or any(sees(e, E) or sees(e, cb) for e in (ETA, EFA)))
                if not bad:
                    yield h, c, E


if __name__ == '__main__':
    out = list(layouts())
    for h, c, E in out:
        print(f'{h[0]},{h[1]} {c[0]},{c[1]} {E[0]},{E[1]}')
    print(f'{len(out)} layouts', file=sys.stderr)
