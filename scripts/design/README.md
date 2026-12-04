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
  also leaves room for the literal channels, the detour and both clocks to leave it, and
  `--runs K --global` makes each channel leave in a straight run (`--vdir`, `--ndir` fix the
  directions of Q's two channels). `--bclock` and `--wclock` give a clock a leg from the clock
  square, with the first pieces of its delay line, and `--bgap`, `--wgap` list the pieces its
  queen may take for free. The other side's pawn pushes into emptied squares are followed
  `--pushes` deep (2 by default); `scripts/gadgets/clock.mjs` explores them all with the engine.
- `half_controller.py`: a record of a failed design, a clock queen with only its clock move.
- `crossing.py`: the walls of a channel crossing, an island or a through-crossing, in Black's own
  wall or (`--hostile`) in White's wall as Fraenkel and Lichtenstein's corridors run
  (`scripts/gadgets/crossing.mjs`).
- `grid_patch.py`: a local patch of walls around one crossing of a whole crossing region (the
  island patch of `buildGrid` in `crossing.mjs`); the region is read from a JSON file of rows.
  `--gate` also keeps a white queen coming up the file from passing the island (`ISLAND_GATE` in
  `entry.mjs`, found with `--gate --answerable` on the staircase layout). `--strict` asks for a
  through-crossing where no queen can step across, for a clock's file (`STRICT` in `crossing.mjs`).
- `altar.py`: the walls of an altar, where a clause's queens take a white pawn and are taken back
  by a line of white pieces, for any directions of the corridor, its exit and the line
  (`scripts/gadgets/altar.mjs`).
- `delay.py`: the walls of a delay line, white pieces on a corridor that a queen eats one by one,
  optionally repeating so that it can be made any length. `--checker` puts the checkerboard's band
  under the corridor instead of solid wall (as under the controller's v channel), `--vband` the v
  channel's band of six diagonals, and `--spacing s` puts a delay piece on every s-th square only.
  `--clock` asks for what a clock's leg needs instead of the strict rule: White may push pawns into
  emptied squares (`--pushes` deep), `--loose` lets a lost square be one where Black can take back,
  and `--stops` lets the squares just before and after the line be stops. `--rev` (`--revband`)
  gives the band under the delay pieces, and `--ends` has z3 place pieces only around the line's two
  ends (`--ends entry` or `--ends exit`: one of them, the rest from a board given with `--base`);
  `--near R` freezes the walls further out. The clocks' delay line came from `--k 8 --spacing 1
  --margin 3 --size 27 --vband --rev --revband .pP.BP --ends --clock --loose --stops --pushes 1
  --near 3`, and its start for SB on an even x from the same with `--k 13 --size 33`
  (`CLOCK_LINE` in `scripts/gadgets/clockroute.mjs`).
- `mate.py`: the coup-de-grace channel, which ends at White's king; a queen that reaches one of its
  junctions mates (`scripts/gadgets/mate.mjs`). The model has no king moves, so this script
  writes them out. `--junction` takes several distances, one junction per clause's exit on the
  one channel, and `--exitlen` ends the exits a few squares past their junctions.
- `cdg_corner.py`: White's king at the top end of one diagonal of a crossing region, so that the
  coup de grace can take files (`CDG_CORNER` in `scripts/gadgets/cdg.mjs`); the region is read
  from a JSON file of rows, with the king already placed.
- `turn.py`: a turn in a black queen's corridor through White's wall, up a diagonal to a corner
  stop and on up a file (`HOSTILE_TURN` in `scripts/gadgets/segment.mjs`); `--local` keeps the
  diagonal below the corner in plain wall. `--then -1,1` turns a diagonal into the other diagonal
  (`ZIGZAG_TURN`); a file into a diagonal is unsat.
- `paired_controller.py`, `paired_layouts.py`: the one-way controller, a pair of variables that
  share one target so that only one of them can be set, and the filter of its layouts. z3 finds
  no walls for any layout that passes the filter (docs/PSPACE-PLAN.md, "Two-literal terms");
  `scripts/gadgets/paired.mjs` would check a solution with the engine.

The model leaves out kings, double pushes, promotions and adaptive knights, so keep gadgets away
from all of these. The JS engine is the ground truth: every board found here is re-checked by its
gadget script and by `npm test` (the largest composed boards by `npm run test:slow`).
