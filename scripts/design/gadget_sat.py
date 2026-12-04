"""Gadget design with z3 (pip install z3-solver).

Choose pieces for the free squares of a window so that, in each of several scenarios (some core
squares overridden), the side to move has exactly the intended moves among the pieces of a region.

Pieces: '.', P/p pawns, N/n knights, B/b bishops, R/r rooks; queens and kings appear only as fixed
squares. The model is pseudo-legal moves, so keep kings far from the gadget, keep the window off
the first two and last two ranks (no double pushes, no promotions), and use N < 16 (knights make
a single leap). Every result is then re-checked with the JS engine, which is the ground truth.
"""
import sys
from z3 import Int, Solver, And, Or, Not, sat, If, Sum, Optimize

ALPHA = ['.', 'P', 'p', 'N', 'n', 'B', 'b', 'R', 'r', 'Q', 'q', 'K', 'k']
CODE = {c: i for i, c in enumerate(ALPHA)}
WHITE = [CODE[c] for c in 'PNBRQK']
BLACK = [CODE[c] for c in 'pnbrqk']
KN = [(1, 2), (2, 1), (-1, 2), (-2, 1), (1, -2), (2, -1), (-1, -2), (-2, -1)]
ORTH = [(1, 0), (-1, 0), (0, 1), (0, -1)]
DIAG = [(1, 1), (1, -1), (-1, 1), (-1, -1)]


class Gadget:
    def __init__(self, N, background, free, alpha='.PpNnBbRr'):
        self.N = N
        self.bg = background            # dict (x,y) -> char for every square
        self.free = set(free)
        self.alpha = [CODE[c] for c in alpha]
        self.var = {}
        for s in sorted(self.free):
            v = Int(f'c_{s[0]}_{s[1]}')
            self.var[s] = v
        self.solver = Solver()
        for s, v in self.var.items():
            self.solver.add(Or([v == a for a in self.alpha]))

    def content(self, s, over):
        """z3 term or int code for square s in a scenario with overrides."""
        if s in over:
            return CODE[over[s]]
        if s in self.var:
            return self.var[s]
        return CODE[self.bg[s]]

    @staticmethod
    def is_(term, codes):
        if isinstance(term, int):
            return term in codes
        return Or([term == c for c in codes])

    def empty(self, s, over):
        t = self.content(s, over)
        return (t == 0) if not isinstance(t, int) else (t == 0)

    def on(self, s):
        return 0 <= s[0] < self.N and 0 <= s[1] < self.N

    def moves(self, over, side, region):
        """List of (from, to, condition) for pieces of `side` on squares of `region`."""
        out = []
        own = WHITE if side == 'w' else BLACK
        opp = BLACK if side == 'w' else WHITE
        for s in region:
            if not self.on(s):
                continue
            c = self.content(s, over)
            if isinstance(c, int) and c not in own:
                continue  # a fixed square without a piece of `side`: it has no moves
            def has(ch):
                return self.is_(c, [CODE[ch]])
            x, y = s
            P, Nn, Bb, Rr, Qq = ('P', 'N', 'B', 'R', 'Q') if side == 'w' else ('p', 'n', 'b', 'r', 'q')
            fwd = 1 if side == 'w' else -1
            # pawn
            t = (x, y + fwd)
            if self.on(t):
                out.append((s, t, And(has(P), self.mk(self.empty(t, over)))))
                for dx in (-1, 1):
                    t2 = (x + dx, y + fwd)
                    if self.on(t2):
                        out.append((s, t2, And(has(P), self.mk(self.is_(self.content(t2, over), opp)))))
            # knight
            for dx, dy in KN:
                t = (x + dx, y + dy)
                if self.on(t):
                    tc = self.content(t, over)
                    out.append((s, t, And(has(Nn), Or(self.mk(self.is_(tc, [0])), self.mk(self.is_(tc, opp))))))
            # sliders
            for dirs, kinds in ((ORTH, (Rr, Qq)), (DIAG, (Bb, Qq))):
                for dx, dy in dirs:
                    path = []
                    k = 1
                    while True:
                        t = (x + k * dx, y + k * dy)
                        if not self.on(t):
                            break
                        tc = self.content(t, over)
                        clear = And([self.mk(self.empty(p, over)) for p in path]) if path else True
                        target_ok = Or(self.mk(self.is_(tc, [0])), self.mk(self.is_(tc, opp)))
                        out.append((s, t, And(Or([has(kk) for kk in kinds]), clear, target_ok)))
                        if isinstance(tc, int) and tc != 0:
                            break  # a fixed piece ends the line, as in `attackers`
                        path.append(t)
                        k += 1
        return out

    def attacks(self, over, side, sq):
        """Condition: some piece of `side` attacks sq (a pawn diagonally forward). The same as
        `side` capturing on sq when sq holds an enemy piece, with much smaller formulas."""
        conds = [c for f, c in self.attackers(over, side, sq)]
        return Or(conds) if conds else False

    def clean_capture(self, over, side, sq):
        """Condition: `side` can capture on sq (which holds an enemy piece) with some piece after
        which the other side cannot recapture on sq."""
        other = 'b' if side == 'w' else 'w'
        opts = []
        for f, cond in self.attackers(over, side, sq):
            after = dict(over)
            after[f] = '.'
            opts.append(And(cond, Not(self.attacks(after, other, sq))))
        return Or(opts) if opts else False

    def attackers(self, over, side, sq):
        """(square, condition) for each square from which a piece of `side` may attack sq."""
        P, Nn, Bb, Rr, Qq = ('P', 'N', 'B', 'R', 'Q') if side == 'w' else ('p', 'n', 'b', 'r', 'q')
        conds = []
        back = -1 if side == 'w' else 1
        for dx in (-1, 1):
            s = (sq[0] + dx, sq[1] + back)
            if self.on(s):
                conds.append((s, self.mk(self.is_(self.content(s, over), [CODE[P]]))))
        for dx, dy in KN:
            s = (sq[0] + dx, sq[1] + dy)
            if self.on(s):
                conds.append((s, self.mk(self.is_(self.content(s, over), [CODE[Nn]]))))
        for dirs, kinds in ((ORTH, (Rr, Qq)), (DIAG, (Bb, Qq))):
            for dx, dy in dirs:
                path, k = [], 1
                while True:
                    s = (sq[0] + k * dx, sq[1] + k * dy)
                    if not self.on(s):
                        break
                    tc = self.content(s, over)
                    clear = And([self.mk(self.empty(q, over)) for q in path]) if path else True
                    conds.append((s, And(clear, self.mk(self.is_(tc, [CODE[x] for x in kinds])))))
                    if isinstance(tc, int) and tc != 0:
                        break  # a fixed piece blocks the rest of the line
                    path.append(s)
                    k += 1
        return [(f, c) for f, c in conds if c is not False]

    @staticmethod
    def mk(b):
        return b if not isinstance(b, bool) else (True if b else False)

    def require(self, over, side, region, intended):
        """Exactly the moves in `intended` (set of (from,to)) among pieces of `side` in region."""
        ms = self.moves(over, side, region)
        groups = {}
        for f, t, cond in ms:
            groups.setdefault((f, t), []).append(cond)
        for key, conds in groups.items():
            e = Or(conds)
            if key in intended:
                self.solver.add(e)
            else:
                self.solver.add(Not(e))
        for key in intended:
            if key not in groups:
                raise ValueError(f'intended move {key} impossible')

    def forbid(self, over, side, region, pred):
        """Forbid moves whose (from,to) satisfies pred."""
        for f, t, cond in self.moves(over, side, region):
            if pred(f, t):
                self.solver.add(Not(cond))

    def solve(self):
        r = self.solver.check()
        self.status = r
        if r != sat:
            return None
        m = self.solver.model()
        sol = dict(self.bg)
        for s, v in self.var.items():
            sol[s] = ALPHA[m.eval(v).as_long()]
        return sol

    def show(self, sol, over=None):
        over = over or {}
        rows = []
        for y in range(self.N - 1, -1, -1):
            rows.append(''.join(over.get((x, y), sol[(x, y)]) for x in range(self.N)))
        return rows
