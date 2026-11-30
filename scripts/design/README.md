# Gadget design tools

These scripts find wall fillings for hardness gadgets with the z3 SMT solver. They are optional
and need Python 3 with `pip install z3-solver`. The JS engine and `npm test` do not use them.

- `gadget_sat.py`: the model. One variable per free square of a window. Each scenario's pseudo-legal
  moves are written as formulas over those variables, and the solver must make them exactly the
  intended moves.
- `exit_control.py`: the chooser's exit control (`scripts/gadgets/controller.mjs`).

The model leaves out kings, double pushes, promotions and adaptive knights, so keep gadgets away
from all of these. The JS engine is the ground truth: every board found here is re-checked by its
gadget script and by `npm test`.
