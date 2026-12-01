# Gadget design tools

These scripts find wall fillings for hardness gadgets with the z3 SMT solver. They are optional
and need Python 3 with `pip install z3-solver`. The JS engine and `npm test` do not use them.

- `gadget_sat.py`: the model. One variable per free square of a window. Each scenario's pseudo-legal
  moves are written as formulas over those variables, and the solver must make them exactly the
  intended moves.
- `exit_control.py`: the chooser's exit control (`scripts/gadgets/controller.mjs`).
- `controller_layouts.py`: lists the core layouts a merged Boolean controller can have, by
  necessary conditions alone (no z3). It is fast; run it before spending solver time.
- `merged_controller.py`: the walls of a merged controller for one of those layouts; `--channels`
  also leaves room for the literal channels, the detour and both clocks to leave it.
- `half_controller.py`: a record of a failed design, a clock queen with only its clock move.
- `crossing.py`: the walls of a channel crossing, an island or a through-crossing, in Black's own
  wall or (`--hostile`) in White's wall as Fraenkel and Lichtenstein's corridors run
  (`scripts/gadgets/crossing.mjs`).
- `grid_patch.py`: a local patch of walls around one crossing of a whole crossing region (the
  island patch of `buildGrid` in `crossing.mjs`); the region is read from a JSON file of rows.
- `altar.py`: the walls of an altar, where a clause's queens take a white pawn and are taken back
  by a line of white pieces, for any directions of the corridor, its exit and the line
  (`scripts/gadgets/altar.mjs`).
- `delay.py`: the walls of a delay line, white pieces on a corridor that a queen eats one by one,
  optionally repeating so that it can be made any length.
- `mate.py`: the coup-de-grace channel, which ends at White's king; a queen that reaches one of its
  junctions mates (`scripts/gadgets/mate.mjs`). The model has no king moves, so this script
  writes them out.

The model leaves out kings, double pushes, promotions and adaptive knights, so keep gadgets away
from all of these. The JS engine is the ground truth: every board found here is re-checked by its
gadget script and by `npm test`.
