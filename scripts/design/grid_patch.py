"""Search a local patch of walls around one crossing of a corridor grid (z3; docs/PSPACE-PLAN.md,
"Crossings").
    python3 scripts/design/grid_patch.py region.json X kind [margin] [--answerable] [--strict] [--gate] [--start] [--core]
region.json: {"rows": [...], "files": [...], "diags": [...]} (rows top first). X is "x,y"; kind is
island or through, or none for a patch with no crossing at X (such as where a diagonal leaves the
region). Free squares: the window of `margin` around X (no knights: big boards have
adaptive knights). Requirements near X: every corridor square lost or a stop (exact corridor moves,
White frozen); X a stop (island) or lost (through); with the corridors empty nobody moves (checked
in the window and a band around it; the rest of the region is fixed and engine-checked).
With --gate, X also keeps out a white queen coming up the file below it: a white queen on X is
lost, and one on the file leaves it only where it is lost. With --start, X's diagonal starts at X:
the window's squares of it below and to the left of X become wall.
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(__file__))
from z3 import And, Or, Not, Implies, Bool
from gadget_sat import Gadget

spec = json.load(open(sys.argv[1]))
rows, files, diags = spec['rows'], spec['files'], spec['diags']
N = len(rows)
X = tuple(int(v) for v in sys.argv[2].split(','))
KIND = sys.argv[3]
M = int(sys.argv[4]) if len(sys.argv) > 4 and not sys.argv[4].startswith('--') else 3
ANS = '--answerable' in sys.argv
# (--strict) no step across: the file square just below X, X+(0,-1), the one square a queen on the
# diagonal can step to from X+(-1,-1), is lost too, if only to a capture Black can answer (it can
# never be lost cleanly). So no queen changes corridors at X, as where a clock's file crosses a
# literal diagonal (docs/PSPACE-PLAN.md, "Clocks")
STRICT = '--strict' in sys.argv
BX = (X[0], X[1] - 1)
bg = {(x, y): rows[N - 1 - y][x] for y in range(N) for x in range(N)}
corr = {s for s, c in bg.items() if c == '.' and (s[0] in files or (s[1] - s[0]) in diags)}
if '--start' in sys.argv:
    # (--start) X's diagonal starts at X: its squares below and to the left of X, as far as the
    # window reaches, are wall for z3 to fill
    for k in range(1, M + 1):
        corr.discard((X[0] - k, X[1] - k))
free = [(x, y) for x in range(max(1, X[0] - M), min(N - 2, X[0] + M) + 1)
        for y in range(max(2, X[1] - M), min(N - 3, X[1] + M) + 1) if (x, y) not in corr]
Gd = Gadget(N, bg, free, alpha='.PpBbRr')
S = Gd.solver
B2 = M + 3
region = [(x, y) for x in range(max(0, X[0] - B2), min(N, X[0] + B2 + 1)) for y in range(max(0, X[1] - B2), min(N, X[1] + B2 + 1))]
def groups(over, side):
    g = {}
    for f, t, c in Gd.moves(over, side, region): g.setdefault((f, t), []).append(c)
    return {k: Or(v) for k, v in g.items()}
DIRS = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]
def along(s):
    out = set()
    for dx, dy in DIRS:
        t = (s[0] + dx, s[1] + dy)
        while t in corr: out.add(t); t = (t[0] + dx, t[1] + dy)
    return out
taken = (lambda over, sq: Gd.attacks(over, 'w', sq) if ANS or (STRICT and sq == BX) else Gd.clean_capture(over, 'w', sq))
GR = {}
def add(n, c): GR.setdefault(n, []).append(c)
near = sorted(s for s in corr if abs(s[0] - X[0]) <= M and abs(s[1] - X[1]) <= M)
lost = {s: Bool(f'lost_{s[0]}_{s[1]}') for s in near}
for s in near:
    S.add(Implies(lost[s], taken({s: 'q'}, s)))
    add(f'{s} stop safe', Implies(Not(lost[s]), Not(Gd.attacks({s: 'q'}, 'w', s))))
    want = {(s, t) for t in along(s)}
    for (f, t), e in groups({s: 'q'}, 'b').items():
        if (f, t) in want: add(f'{s} exact', Implies(Not(lost[s]), e))
        elif f == s: add(f'{s} exact', Implies(Not(lost[s]), Implies(e, taken({s: '.', t: 'q'}, t))))
        else: add(f'{s} exact', Implies(Not(lost[s]), Not(e)))
    for (f, t), e in groups({s: 'q'}, 'w').items():
        add(f'{s} White frozen', Implies(Not(lost[s]), Not(e)))
if KIND in ('island', 'through'):
    add(f'crossing {KIND}', lost[X] if KIND == 'through' else Not(lost[X]))
if STRICT:
    add('strict: no step across', lost[BX])
if '--gate' in sys.argv:
    # (--gate) X is also a gate against a white queen that follows a black one up the file below X
    # (docs/PSPACE-PLAN.md, "Backlash, measured"): a white queen on X is lost, and one on the file
    # below X leaves the file only where it is lost
    add('gate: X lost for a white queen', Gd.attacks({X: 'Q'}, 'b', X))
    fileline = {s for s in corr if s[0] == X[0]}
    for s in near:
        if s[0] != X[0] or s[1] >= X[1]:
            continue
        for (f, t), e in groups({s: 'Q'}, 'w').items():
            if f == s and t not in fileline:
                add('gate: the file leads a white queen nowhere', Implies(e, Gd.attacks({s: '.', t: 'Q'}, 'b', t)))
for side in 'wb':
    for (f, t), e in groups({}, side).items(): add(f'empty: {side} frozen', Not(e))
for n, cs in GR.items():
    if '--core' in sys.argv: S.assert_and_track(And(cs), Bool(n))
    else: S.add(cs)
sol = Gd.solve()
if sol is None:
    print('unsat')
    if '--core' in sys.argv:
        for x in sorted(str(x) for x in S.unsat_core()): print('  ' + x)
else:
    out = Gd.show(sol)
    tag = ''.join(f'_{o[2:]}' for o in ('--gate', '--start', '--strict') if o in sys.argv)
    json.dump({'rows': out, 'files': files, 'diags': diags}, open(sys.argv[1].replace('.json', f'_{KIND}_{X[0]}_{X[1]}{tag}_m{M}.json'), 'w'))
    for y in range(min(N - 1, X[1] + M + 1), max(-1, X[1] - M - 2), -1):
        print(f'{y:2d} ' + out[N - 1 - y][max(0, X[0] - M - 1):X[0] + M + 2])
    m = S.model()
    print('stops: ' + ' '.join(str(s) for s in near if not m.eval(lost[s], model_completion=True)))
