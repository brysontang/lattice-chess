# Plan: a machine-checked PSPACE-hardness proof

This is the working plan for turning Theorem D of [`COMPLEXITY.md`](COMPLEXITY.md) (lattice chess with the fifty-move rule is PSPACE-hard) into a proof checked end to end in Lean. It records the design decisions and what we learned while making them, so the work can continue across sessions.

## Where we are

Machine-checked already:

| Piece | File |
|---|---|
| QBF → short $G_3$ games (Theorem D, step 1) | `lean/LatticeChess/G3.lean` |
| Ruling out "set a variable both ways" keeps the value; every term then has three literals or more | `lean/LatticeChess/G3Pairs.lean` |
| Clause terms with White's falsifiers negative keep the value; every term then needs at most two set variables | `lean/LatticeChess/G3Neg.lean` |
| Copying each universal variable keeps the QBF's value and leaves one of Black's literals a clause; so every QBF has an encoding with two set variables a term | `lean/LatticeChess/G3Copy.lean` |
| Fifty-move padding (Theorem D, step 4) | `lean/LatticeChess/ForcedWins.lean` |
| Walls are stuck, at every size | `Walls.lean`, `RaceFamily.lean` |
| Queen races of every length (timing) | `RaceFamily.lean` |
| One-way switch, shut forever, every size | `Switch.lean`, `SwitchForever.lean` |
| Padding: a gadget checked on a small board works on every bigger one | `Frame.lean` |
| Long forced races under the fifty-move rule (knight snake) | `KnightSnake.lean` |
| The whole game as races: the QBF's side wins them for every QBF, with an explicit strategy | `Race.lean` … `RaceQBF.lean` (`race_wins`) |

Missing: **step 2**, a chess position that plays out the formula game, together with the proof that every deviation from the intended play loses. That is the bulk of the work. Its gadgets exist so far only in JavaScript, with walls found by z3 and every board checked with the engine (below). For any QBF they stand together as one position (see "A tiny instance"). For three QBFs, every gadget is checked in place and the intended lines play out to mate: the smallest, a two-round one, and one with a clause of three literals. For every QBF with one variable a side, a search of the whole game as races finds that the QBF's side wins. An explicit strategy for that side beats every deviation there and on hundreds of random QBFs of up to three rounds, and a count of moves on paper shows why it wins for every QBF. The race game and the strategy are written in Lean too (`lean/LatticeChess/Race.lean`), agree with the search's on every position compared, and the strategy is proved to win the races for every QBF (`race_wins` in `lean/LatticeChess/RaceQBF.lean`).

## Why step 2 is hard

Fraenkel and Lichtenstein's construction (J. Combin. Theory A 31, 1981) builds, for every $G_3$ instance, a position made of Boolean controllers (a rook whose position is a variable's value), literal channels, one-way switches, channel crossings, altars, delay lines and clock channels. Normal play simulates $G_3$. The proof that nothing else helps is an informal case analysis of "illegal moves" and "backlash" (their §4). A formal proof has to cover every one of those cases, for every formula size. Most of the difficulty is not the gadgets but the **forcing**: making each player choose at the right time, in the right order, without stalling (stalling into a fifty-move draw is a real option for the losing side).

## Approach: make the choice phase completely forced

Instead of transcribing their figures, we design our own construction around one principle:

> Until every variable is set, the side to move has **only** the intended moves: either a single forced move, or, at a choice point, exactly two moves (the two values).

Then the choice phase needs no deviation analysis at all: its game tree *is* the QBF's tree. The values are recorded on the board (which piece was captured, where a pawn landed). After the last choice, the game is decided by one race whose outcome depends only on the recorded values.

**Phase 1 (choices).** A chain of choice gadgets, $x_1, y_1, x_2, \ldots, y_n$, linked by forced moves.

**Phase 2 (evaluation).** There are two candidates. The first is the walk-based one under "Reading the records" below, which keeps everything forced. The second, the first plan, is Fraenkel and Lichtenstein's: one literal queen per variable, frozen until phase 2, then released through the exit that phase 1 chose (the literal made *false*). Black wins if some clause has all its literals false:
- each literal queen may head for any clause containing its literal (Fraenkel and Lichtenstein's way around fan-out: Black needs only one clause);
- a clause with $m$ literals has an **altar**: $m$ queens arrive, $m - 1$ are captured, the last passes and mates White (as in their Fig. 5; here a tree of altars that each take two queens, see "Altars");
- literal channels cross at **guarded intersections**, where a queen may pass but not stop;
- White's counter-threat is a slow forced mate, which wins exactly when Black cannot assemble a clause.

Pawns are the natural material for phase 1: they move one way only, so choices are irreversible; their moves reset the fifty-move clock; and their moves are easy to block.

## The check walk (found)

The forced transport now exists: [`scripts/gadgets/walk.mjs`](../scripts/gadgets/walk.mjs). A black king walks up a diagonal through frozen pawn walls, and both sides have exactly one legal move at every ply:

- the king's path holds white pawns ("food"), and below every path square stands a white "release" pawn, held back first by the food and then by the king;
- when the king steps off a square, that square's release pawn pushes into it and checks the king's new square diagonally;
- the king's only legal reply is to eat the next food; the square it left stays attacked by the pawn two steps back, so it can never return;
- around the path, everything is frozen: a solid white pawn wall above-left, the release pawns, and a pawn checkerboard below-right (black where $x + y$ is even), which also defends the release pawns.

Every move is a pawn move or a capture, so the fifty-move counter never runs. Ending the food one square early turns the last release push into mate. The engine confirms a forced mate in $N - 3 - k_0$ moves at every size tried (8 to 32), with no other legal move anywhere. The same walk with colours swapped and the board turned over drives the white king *down*.

## Walls: which pawn patterns are frozen

Pawn walls stay frozen only in a fixed vertical order. Write W for a solid white pawn wall, B for a solid black one and C for the pawn checkerboard. Then:

- W above C above B, and W directly above B, are frozen;
- C above W, B above C and B above W are not: some pawn always has a capture.

For walls whose colour is constant along each diagonal, the colour may change only once on each parity class of diagonals, white above black. The walk fits this: W above the path, C below it. The cost is that **every change of direction puts C above W** on the inside of the turn, and a pawn-only wall cannot do that. With other pieces it can: a two-row seam works, with an empty square on each black square of the top row and a white bishop under it (row patterns `B P` / `. P`), much like the race gadget's channels. With the seam in place, a turn gets furthest when two of its corner squares are changed: the square diagonally ahead of the corner becomes a defended white pawn, and the seam square next to the corner becomes a white rook. The king then gets round the corner and two squares beyond, all forced. It fails on the next White move, for a reason that holds for every turn. When the king takes its first step after the corner, the release pawn under that step's square pushes up, and the square it leaves lies directly above the last square of the incoming path. That square already holds a white pawn, which can now push again: White has a second move. Exhaustive searches over five to seven corner squares, with every piece type, found no way round this. A turn therefore needs a different release mechanism at its first step, not just a different fill.

## Choices on the walk

- **Black's choice** is a fork: the king can eat either of two foods. Food on a branch that is not taken stays on the board as the record. A small diamond (fork, then merge two squares higher) fails, because a food pawn left on the branch not taken attacks the merge square. Rook food on the branch tips fixes that. Any fork or merge contains a change of direction, though, so it waits on a working turn.
- **White's choice** cannot come from the walk alone. A king step frees one square, so it releases at most one new White move: the pawn below that square. White's own previous move can release at most one more, such as a second push of the same pawn, the pawn below the square it left, or a new capture. So White has two options only when both of these are fresh. The option not taken must then be disabled by the king's reply, by stepping onto its target square or by capturing its pawn; otherwise it can still be played later. A candidate that satisfies this is a zigzag of the walk with the square above the last release pawn left empty: White may push the next release pawn (check) or push the last one again (no check). In either branch the king's forced reply steps onto the other move's target square. A zigzag is two turns, so this too waits on a working turn.
- **Handing over to the other king works one way.** When the black king's walk ends, the square it left stays attacked, so it parks safely. If the white king's only exit was guarded by the black king alone, White's only move is then to step out, and the black release pawn behind it starts the mirror-image walk down. A walk only moves one way, though, so the kings cannot meet again for a second hand-over.

## Reading the records

The walk only goes up, so anything recorded in phase 1 lies below the phase-2 walk. There are three ways to read it:

1. **Rays:** a slider whose line is opened or closed by the record. An open line lets its slider move, so this gives up total forcing, unless each slider is pinned, and a king has only eight lines.
2. **Two walkers:** the white king walks *down* through phase 1, making White's choices as forks of its own walk, and the black king walks *up* through phase 2 to the records. Black's choices in phase 1 are then release choices in the white king's walk, the mirror of White's choice above.
3. **Fan-out by the walk itself:** each branch of a choice passes through one record cell per occurrence of the literal it falsifies. Phase 2 is then $\forall C$: Black picks a clause, and the black king walks through its literals' cells. A cell is mate unless its literal is false, so White wins exactly when every clause has a true literal. White needs no phase-2 choice at all.

Options 2 and 3 together need crossings of two walks, one of which may already have been walked. That is one more gadget.

## Milestones

1. **The choice chain** (phase 1). One tile, a White choice and a Black choice joined by forced moves, that repeats: at every step exactly the intended moves are legal. Prove it in Lean for any number of tiles. *Status: forced walks exist (king and pawn), but a fully forced design stops short (see "Where the fully forced design stops"). In the second design, a full controller with both clocks is found and engine-checked, with relaxations (see "The chooser, second design"). With channels as straight runs to a first stop, its channels are isolated from the released queen and point in the directions of the global layout (`CONTROLLER_GLOBAL_ROWS`, see "Next steps").*
2. **Freezing and release** of the literal queens.
3. **Crossings and altars**, each proved at every size (the padding theorem carries them to every board). *Status: crossings done as a whole region (`buildGrid`): every crossing a through-crossing, islands as one local patch, all engine-checked, including the timing at each crossing. The concessions are one forced step across beside each through-crossing (a move late) and one answerable square where a seam meets a file (a queen for a pawn). Where a clock's file crosses, a strict patch makes that step lose the queen (see "Clocks"). See "Crossings". Altars: one with a single rook (two queens in, one out) is found and engine-checked, including sacrifices and backlash, together with delay lines of any length and the channel that ends in mate; see "Altars".*
4. **Phase 2**: Black mates first if and only if some clause is false.
5. **Assembly**: for every QBF, White wins the constructed position if and only if the QBF is true; then the fifty-move padding of step 4. *Status: `specOf` builds the position for any QBF, with terms of three literals or four (items 5 to 7 of "A tiny instance"). Three instances are checked in place, every gadget with the engine and the intended lines played to mate: the tiny one (1422 × 1422), a two-round one (2334 × 2334), and one with a clause of three literals, whose terms have four (2644 × 2644). The whole game as races (item 8) is searched exhaustively for the tiny instance and for every QBF with one variable a side, and the QBF's side wins each. The winner's explicit strategy (item 9) beats every deviation on those, on the two-round and four-literal QBFs, and on hundreds of random QBFs of up to three rounds, and item 9 proves, on paper and in Lean, that it wins for every QBF (`race_wins`). Left: the gadgets' checks for every board size (that the races are all the board allows), and the padding.*

## Earlier design notes

Constraints found while designing milestone 1, before the check walk, so they are not rediscovered:

- **A recorder works.** A white pawn $P$ at $(0,0)$ with black rooks at $(\pm 1, 1)$ and a black pawn rammed at $(0,1)$ has exactly the two captures. Black queens at $(\pm 2, 0)$, walled in, are released one at a time: after $P \times (1,1)$ only the right queen can capture $P$ and leave. A queen *adjacent to both* exits cannot work, because a pawn on either exit attacks the squares diagonally ahead of it. The square $(0,2)$ must stay empty, with a black bishop above it (a pawn would push in, and no white piece can stand there without attacking something).
- **Opposite pawns diagonally adjacent attack each other.** A chooser pawn's capture targets must therefore be non-pawns that do not attack it (rooks and knights work; bishops do not).
- **Capture chains stay put.** Alternating captures on one square consume the four pawns around it and then stop, and the final position no longer shows who chose what. A chain needs pushes to move on.
- **Pushes create extra options.** After a pawn pushes into a vacated square, the square it left is empty, so the capturer behind it can often push again. Every relay needs a blocker for that.
- **Free pieces break the forcing.** A literal queen released during phase 1 gives Black waiting moves, and waiting lets Black see White's next choice before making its own. Queens must stay frozen until phase 2.
- **Racers as clocks are subtle.** A racer blocked by a player's own chooser forces that player to choose, but whoever can make the other wait gains tempo. Delays have to cost the delayer, which is what Fraenkel and Lichtenstein's two clocks per controller are for.
- **Checks force replies.** A discovered check that can be answered only by one of two interpositions makes a choice forced and irreversible: the interposer is then pinned. Each check uses up a line to a king, and a king has only eight directions. A long chain would need the kings to walk to fresh ground, round by round.

## Where the fully forced design stops

Three results, together, make a fully forced design out of pawn walls look like a dead end.

**Black never sits above white.** Exhaustive search finds no seam of one to three rows, with any pieces, that lets a solid black pawn wall sit directly above a solid white one. A checkerboard can sit above white, with the bishop seam above.

**A walk that never folds back cannot encode a formula.** A walk is the boundary between a white wall above it and black or checkerboard below it. A walk that came back over its own earlier part would need black or checkerboard above white in between. The king walk only goes up, and the pawn walk (below) only moves one way sideways. Moves are local, so everything ahead of the walker is untouched by earlier choices. The rest of the game then depends only on where the walker is, and working backwards along the walk solves it in polynomial time. Such a construction cannot be PSPACE-hard unless P = PSPACE. It needs either long-range pieces or folds.

**Folds need turns, and turns have a spare move.** At every turn tried, the first square after the corner lies next to a square the walk emptied just before:
- in the king walk, directly above the incoming path;
- in the pawn walk, directly below the first outgoing square.

So the white pawn already there gets a spare push. For the king walk, a case analysis of the two squares by the inner corner shows that no fill works:
- whatever stands on the second square either guards a path square, or later slides into a square the walk empties;
- removing a release to absorb the spare push moves the problem onto those seam squares.

Letting White keep the spare move ("White may have extra moves that cannot help it") does not work either. Once White skips a release, the king can step back out of the walk, and a search of every White move finds Black with real choices within two moves.

**The pawn walk.** A black pawn can be the walker. It walks down an anti-diagonal capturing white rooks, and the white pawn under each square it leaves pushes in. No checks are needed, because Black has no other movable piece. Both sides have exactly one legal move until the rooks run out ([`walk.mjs`](../scripts/gadgets/walk.mjs), checked at sizes 8 to 32). Its forks come for free, since a pawn can capture either way. A black walker can also hand over to a white pawn waiting diagonally below its last square, which then walks up. But all of its walks keep the white wall above, so the path still never folds back.

## The chooser, second design

The plan now follows Fraenkel and Lichtenstein: chess simulates the game G₃, and `G3.lean` already reduces QBF to short G₃ games. In their construction, each variable has a Boolean controller:
- a rook whose two positions are the variable's two values;
- a queen of each colour, which carries the variable's literals to the terms of the LOSE formulas when a player attacks;
- clock channels that punish a player who does anything but flip a variable.

**Variables as flip pawns.** Here a variable is a pawn that may push once; the push sets the variable. In the G₃ games built by `encode`, every flip other than the intended one loses on the spot. So forbidding flips back to false cannot change who wins. `G3.lean` proves this as `encodeS_correct`: in the set-only game, `encode`'s instances still have exactly the QBF's value, and the loser still loses within n+1 turns. A pawn has only its two positions, so the rook's illegal stops in Fraenkel and Lichtenstein's analysis never arise. Its push also resets the fifty-move counter.

**Exit control, found and checked.** A literal queen has two exits, one per value of its variable, and the flip pawn makes exactly one of them safe:
- for an opposite-coloured queen, the pawn guards the other exit;
- for a same-coloured queen, it would block the other exit (not yet built).

[`controller.mjs`](../scripts/gadgets/controller.mjs) holds the first case: a white flip pawn and a black queen on a 12×12 board. The walls were found with z3 ([`scripts/design/`](../scripts/design/)), and the engine checks all eight scenarios exactly:
- queen at home: Black's only moves are the two exits, and White's only move is the flip (none once the variable is set);
- queen on an exit: White can capture it on the guarded exit and only there.

**Deviations so far.** While the queen is at home, every legal move is listed above. Stopping on the guarded exit loses the queen. After a safe exit, Black has started an attack, and these extra Black moves appear:
- the queen can return home or step to the other exit;
- it can step in front of the unpushed flip pawn, or capture the pushed one;
- the pawn above its home can push into it.

In Fraenkel and Lichtenstein's design such moves only matter inside an attack, where the clocks decide the outcome. So they wait on the clock.

**A released clock queen always has extra moves.** Fraenkel and Lichtenstein's opponent queen guards the clock queen's entry square G from its home h. Either G is next to h, or the guarding queen sees G across empty squares. Once the guard has left, a clock queen on G can step onto h in the first case, or onto the empty square next to G in the second. So no design leaves a released clock queen with only its clock move. z3 confirmed this on eight layouts ([`half_controller.py`](../scripts/design/half_controller.py)) before the reason was clear. Fraenkel and Lichtenstein accept these moves: a released queen that wanders only costs its own side tempo, and channel corners guarded by the other side's pawns stop it from following the attacker.

**The merged controller.** As in their design, each queen of a controller has two jobs. For a White variable v:
- the black queen Q carries v's literal into Black's attack on W-LOSE, with exits by guarding (above);
- the white queen C carries "v is set" into White's attack on B-LOSE. Its exit is the flip pawn's square p0, uncovered when the pawn pushes: same-coloured exit control by blocking;
- both queens attack one clock square E. When one queen leaves to attack, the other steps onto E and runs its side's clock from there. A queen that steps onto E early is captured by the other, which then runs its own clock with a head start; a clock is never slower than an attack, so that race is won.

**Which exits `encode` needs.**

| formula (attacker) | literals of White's variables | literals of Black's variables |
|---|---|---|
| W-LOSE (Black) | both signs: Q, exits by guarding | positive only: Black's same-coloured queen, one exit by blocking |
| B-LOSE (White) | positive only: C, one exit by blocking | both signs: White's queen in Black's controller, by guarding |

So no same-coloured queen needs a second exit. W-LOSE used to end with "White ended before Black's last choice" (z ∧ ¬c_{n−1} ∧ ¬d_{n−1}), a negative literal of Black's own variables. It now reads "White ended before choosing x_{n−1}" (z ∧ ¬a_{n−1} ∧ ¬b_{n−1}). White only moves right after Black has chosen, so the two terms differ only after a move that already lost, and `G3.lean` proves every theorem with the new term.

**The detour.** In the set-only game White can still falsify a negative literal (v, false) during Black's attack, by pushing v's pawn before that queen has left. Fraenkel and Lichtenstein's detour route lets the queen reach the old value's channel one move later, which costs Black exactly the tempo White spent. Here the detour can branch off the v-exit: from eT one step into the first segment of the not-v channel. Positive literals need no detour, because a variable cannot be unset.

**Layouts.** [`controller_layouts.py`](../scripts/design/controller_layouts.py) enumerates the core squares and rejects layouts that fail for every filling of the walls. Here Q's exits are the pawn's two guarded squares, C's exit is p0, and E is seen by both queens. Three rules do most of the work:
- **closure:** a square both queens see at home must stay empty, since any piece there could be captured by one of them;
- **capture rule:** every square a queen can reach at home, except its safe exit, must be capturable at once by the other side. Any other piece attacking an empty square could also move there, so the capturer must be the other queen or a frozen enemy pawn;
- **blocking rule:** the first piece on each of a queen's lines must be frozen and of the queen's own colour. Some pawn, knight, bishop or rook must fit there without a move into a square that must stay empty.

With all three rules, no layout survives: none up to five extra stops per line, with either clock design (one shared square, or each queen guarding the other's entry). With a black rook in place of the queen a layout exists, but rook channels cannot run sideways through pawn walls. So queens stay, and the rules relax instead.

A pawn cannot release the clock either, by stepping into the queen's empty home. With one flip pawn, the exits must lie on the file beside the pawn. Any other placement puts the pawn's push square next to the home, where the queen attacks the pawn.

**Relaxations.** Fraenkel and Lichtenstein's queens may stray and be lost, and so may ours:
- a queen at home may capture a wall piece if the capture loses it at once. Black is then down its literal queen, and the other queen's clock runs with a head start;
- once a queen has left, pieces next to the empty homes may step in;
- a queen that has left may capture, but only where it is lost at once. The one exception: in the set state, Q on eT stands next to the pushed pawn and may take it. That only costs Black a tempo in its own attack, since nothing else uses the pawn by then.

z3's unsat cores ([`merged_controller.py`](../scripts/design/merged_controller.py) `--core`) found each of these. For example, the square above p1 must hold a piece, so the pawn cannot push twice. A black piece there would move at home, and a white one is captured by Q standing on eF. So it is a white pawn, defended.

**Status.** With these relaxations, z3 finds walls for the layout with three stops: `CONTROLLER_ROWS` in [`controller.mjs`](../scripts/gadgets/controller.mjs), 15×15. `checkController` confirms every requirement with the engine. It also confirms room for the literal channels, the detour and both clocks to leave the controller. Two problems remain:
- **Answerable captures.** A queen that strays onto one square (one per queen) is captured by a pawn that the other side can take back. The straying side still ends a queen down for a pawn. Demanding a clean capture everywhere is unsat for all nine layouts tried.
- **Channel isolation.** The first stops of Q's two channels and of the detour lie on an open file that C, once released onto E, sees down. So C could capture Q there. Requiring those squares to be safe from the released queen is unsat for this layout, whether the first stops are next to the exits or pinned to the best squares by hand (`--fix`). The unsat cores show why. E sits right below the exit area, so the file above it must be blocked. But the squares that could block it touch empty channel squares, so no frozen piece fits there. C's diagonal through Q's top stop causes the same trouble.

  Isolation therefore needs a layout whose clock square lies away from the exit area. Of the 16 layouts with four stops, `1,-4 2,-2 0,-4` puts E on the far side of Q's file, where the released queen sees nothing of the exit area. Its walls exist, but with many more answerable captures. With the first stops picked by hand it is still unsat. C, at home, sees up its file toward the exits. Blocking that file needs a black pawn that C may capture and Black recaptures, and no frozen piece fits on the square the recapturing pawn needs. The layout `1,-4 0,-2 -1,-2` has walls too. Searches that let z3 choose the first stops freely run for hours without an answer; two timed out after about two hours.

  On the first layout, three more hand-picked choices of first stops are unsat, and the cores point at one tension. Near Q's home, the capture rule leaves C as the only possible guard of Q's stops on the file below the exits. So C's lines run through those stops and continue into the region beside the exits, exactly where Q's channels must start. Blocking them needs frozen pieces next to squares that must stay empty, and none fit. Layouts with Q directly above its exits have no stops, but the squares around Q's home then have no possible guard.

  Fraenkel and Lichtenstein's controller is much larger. Their clock entry lies far from the literal exits, and their long lines are channel segments guarded by rows of pawns along them, not by the other queen. Far from a queen's home, a row of pawns diagonally beside a line can guard every square on it without the queen seeing the pawns. The next attempt should do the same: a larger controller, built from such guarded segments, with the clock square well away from the exits.

## Guarded segments

[`segment.mjs`](../scripts/gadgets/segment.mjs) builds straight runs of empty squares inside solid pawn walls and checks them with the engine. There are two kinds:
- **channel:** the run lies in the queen's own wall. The queen moves only along it, and a pawn of the wall attacks every square of it. An enemy queen that stops there is therefore captured, as at Fraenkel and Lichtenstein's corners defended by the owner's pawns.
- **hostile:** the run starts at the queen's home inside the enemy's wall. Every move the queen can make, along the run or capturing a wall piece, loses it to a capture its side cannot answer. So a long line guards its own squares, without help from the other queen.

Two substitutions keep the walls frozen:
- a pawn that would push into the run becomes a bishop, as under the race gadget's staircases;
- in a hostile wall, the two squares diagonally behind the queen's home hold rooks, since a pawn or bishop there would attack the queen.

The engine checks 35 families, each for a black queen and for its white mirror. They cover straight runs of both kinds along a file and both diagonals, of lengths 1 to 5, and five turning channels. Channels can turn between diagonals, or from a diagonal into a file. A file cannot turn into a diagonal beyond it: the bishop over the diagonal's first square would touch the file, and no other piece fits there.

**What this changes for the controller.** In the compact controllers only C could guard Q's stops, and that is what broke channel isolation. Inside a white wall, the wall's own pawns guard every square of Q's file, so C can stand anywhere. What remains are junctions:
- the core around the flip pawn and the exits;
- the clock square, where Q's line and C's meet.

**The clock square.** Where a white wall sits on a black one, the two rows along the seam are attacked by no pawn. White pawns attack upward from the white rows, and black pawns downward from the black rows. A clock square on the seam is therefore safe for whichever queen reaches it once the other has left. But one of the two lines into it then has an unguarded square next to it, the one just across the seam from that line's own wall. That square needs a small junction gadget.

## Crossings

In Fraenkel and Lichtenstein's construction, the literal channels (files) cross every clause channel (diagonals), and the clock channels cross them too. Where the literal is in the clause, the crossing is an **island**: a queen may stop there and turn onto the clause channel. Elsewhere it is a **through-intersection**: a queen that stops there is captured, so it can only pass. [`crossing.py`](../scripts/design/crossing.py) searches for walls with z3, and [`crossing.mjs`](../scripts/gadgets/crossing.mjs) checks them with the engine.

As in their Figure 5, Black's corridors are hostile lines through White's wall. Every corridor square is either:
- **lost:** White captures a queen there at once, and Black cannot recapture;
- **a stop:** safe, and the queen can move only along the corridors.

A queen slides past lost squares from stop to stop, so its moves from a lost square do not matter. With the corridors empty, neither side has a move. (The first searches also demanded exact moves on lost squares, and that made every through-crossing unsat.)

What the searches found:
- **Islands of two diagonals** exist inside White's wall.
- **Two diagonals cannot cross through.** A white pawn could attack the centre only from a corridor square. Any other piece that attacks the empty centre could also move there.
- **Diagonals of opposite colours** share no square, so there is no centre to guard. A queen changes diagonals only by stopping and stepping across the block of four corridor squares where they cross: three moves. Inside a solid White's wall no frozen piece fits under the block's lower two squares. With White's wall above both diagonals, Black's wall below both and checkerboards in the two side wedges, the crossing is frozen and made of pawns, plus two white rooks above the block. `buildOpposite` builds it, and the engine checks it at 16, 20 and 24 squares.
- **A file can cross a diagonal, but not inside a solid White's wall.** Take the diagonal (1,1) through X. The squares under it on either side of the file, X+(1,0) and X+(−1,−2), touch the file, so no white piece fits there, frozen. A black pawn does, but it needs non-white squares diagonally below it. In a solid White's wall that spreads without end: z3 finds no walls even five squares out.

  The fix: the diagonal runs along the boundary between White's wall (above it) and the pawn checkerboard (below it, black right under the diagonal), and the checkerboard sits on Black's wall. Those black pawns are the line of black pawns along Fraenkel and Lichtenstein's clause channels. Then:
  - a white pawn of the checkerboard attacks every square of the diagonal;
  - White's wall attacks the file above the diagonal;
  - the checkerboard attacks every other square of the file below it.

  `buildBoundary` builds this crossing from pawns alone, and the engine checks it at 16, 20 and 24 squares, both ways round. z3 also finds walls when the crossing lies two or three rows above a seam of White's wall on Black's.
- **One step across is forced.** The diagonal square X+(−1,−1) is never lost: a white pawn could attack it only from X+(−2,−2) or X+(0,−2), which are corridor squares. The file square beside it, X+(0,−1), is never lost cleanly. Its only possible attacker is a white pawn on X+(1,−2), and the black pawn on X+(1,0), forced as above, recaptures. So a queen can stop on one of these squares and step to the other.

  Fraenkel and Lichtenstein's timing makes this harmless. The queen has stopped beside the crossing first, so it reaches the other corridor one move late, like a false literal, and the attack fails. `--late` allows this one step and no other (`--anystep` any step across, and so does `late` in the checker). More is not needed for timing: with the centre lost, a queen can reach the other corridor only by stopping first on its own. The engine measures it (`switchDistances`): from an end of one corridor to an end of the other takes a queen 2 moves at an island and 3 at a through-crossing. For the whole machine the timing proof needs the same fact at scale, a distance lemma: the fastest route from a literal's exit to a clause passes through an island of that clause, and every other route is slower.
- **Islands of a file and a diagonal** fail inside a solid White's wall and on the boundary above. z3 finds them two or three rows above a seam of White's wall on Black's.

**Beside a file.** Only pawns fit in the two columns beside a file corridor, apart from empty dead squares. Any other piece there attacks a square of the file and could move to it. A dead square cannot have a white pawn right below it or a black pawn right above it. A file square is lost cleanly or a stop unless a white pawn diagonally below it faces a black pawn diagonally above it.

So a white pawn beside the file bars black pawns from both sides two rows higher. Through every white pawn there, the bar climbs on two rows at a time. It stops only at a row with no white pawn on either side: two dead squares facing each other, or, at a crossing, a dead square facing the diagonal's square. Each through-crossing has a white pawn diagonally below its centre, and every crossing needs black pawns beside the file just under the diagonal. So several crossings on one file need dead squares placed to stop these bars.

**What this means for the layout.** Each kind of crossing fixes the walls around it:
- a file through a diagonal: White's wall above the diagonal, the checkerboard below;
- two diagonals of opposite colours: White's wall above both, Black's wall below both, checkerboards in the side wedges;
- an island of a file and a diagonal: Black's wall a few rows below.

Pawn walls keep White above. White's wall can sit over the checkerboard, and the checkerboard over Black's wall, along rows or along diagonals. The checkerboard over White's wall needs a seam of bishops; Black's wall never sits directly over White's. A file separates any two walls side by side. So between two clause diagonals, the checkerboard under the upper one must give way to the White's wall over the lower one, through a seam, and every file crosses that seam. Beside the file the bar argument then forces one answerable square: White takes a queen there, and Black takes back with a pawn. The searches for two crossings on one file with clean captures only all fail; a 15 × 15 board has no room for the seam anyway.

An answerable square still costs the queen. A queen is in a corridor only after leaving its controller, which has started the other side's clock. So losing it, even for a pawn, only matters inside a race. The pawn moves it frees stay inside Black's own corridors there, where they only slow Black down.

**The crossing region.** `buildGrid` lays out files (literal channels) six squares apart and (1,1) diagonals (clause channels) far apart. Between two files, each strip is a stack of walls:
- White's wall above each diagonal and the checkerboard below it;
- halfway down to the next diagonal, a seam of bishops where the checkerboard sits on White's wall;
- below the last diagonal, the checkerboard down to Black's wall.

Every crossing is then a through-crossing: the boundary crossing above. Because the seams lie halfway between the diagonals, every crossing has the same surroundings. So one island patch fits them all. z3 found it inside the grid ([`grid_patch.py`](../scripts/design/grid_patch.py)), and it changes just seven squares around the crossing:
- a black pawn replaces the white pawn that attacked the centre;
- three white rooks stand beside the file above the diagonal;
- three squares are left empty.

The engine checks whole grids (`checkGrid`): with the corridors empty nobody moves, every corridor square near a crossing is lost or a proper stop, and the timing holds at every crossing (2 moves to change corridors at an island, at least 3 at a through-crossing). In a 59 × 59 grid with three diagonals, nine files and six islands, all thirteen interior crossings pass. That includes two islands on one file and islands on neighbouring files of one diagonal. The board edges are not part of the design, since in the machine corridors end in other gadgets; at the top edge two corridor ends still leave a capture that is not lost.

**A global layout this allows.** The mirror image of a grid (rotate the board and swap colours) is a crossing region for White's queens, and it also has White's wall on top and Black's at the bottom. The grid can also end in White's wall instead of Black's: a seam of bishops below its last diagonal. So the board can be stacked as follows, top to bottom:
1. the white king in White's wall;
2. Black's crossing region, its clause diagonals leading up to the altars and the white king;
3. the controllers, along a seam of White's wall on Black's. Each black queen Q sits in White's wall, with its literal channels running up into the region above. Each white queen C sits in Black's wall, with its channels running down;
4. White's crossing region, the mirror of Black's;
5. the black king in Black's wall.

## Altars

In Fraenkel and Lichtenstein's design a clause channel ends at an altar: a white pawn on the channel, backed by a line of l − 1 white bishops. Each black queen that takes on the altar square A is taken back by the next bishop, so only the l-th queen of the clause gets past, on to a delay line and the king. [`altar.py`](../scripts/design/altar.py) searches for walls with z3, and [`altar.mjs`](../scripts/gadgets/altar.mjs) checks the fight with the engine. It does not go scenario by scenario: it solves the game the fight is part of, with both sides allowed to pass at any time, since in the machine each has other moves. Two bounds pin the fight down:
- Black, moving queens only along the corridor, forces a queen through in a given number of moves against every White defence;
- White, taking a queen whenever it can and passing otherwise, holds Black to that number or stops it for ever, against every Black move, sacrifices included.

What the searches found:
- **A bishop on A sees the corridor.** A bishop that has taken back on A stands on the clause diagonal and can slide down it into Black's crossing region. At an island it can take the patch's black pawn and wreck the island. z3 finds walls for a line of bishops only when this backlash is allowed (`--backlash`).
- **A line of rooks needs the corridor to turn at A.** A rook on A does not see the diagonal. But if the corridor runs straight on, the first rook, next to A, also guards the corridor's next square. White then need not take back at all: the queen on A can neither move on nor escape, and is taken later. The engine's game search found this, two rooks holding off three queens. So the corridor turns at A, and no rook still at home may attack a square after the turn.

  One layout allows this: the rooks above A, and the exit leaving A down and to the right. With the pieces we allow, a rank cannot be a corridor through White's wall: a pawn under it would push in, a rook would move up, and a bishop would see the squares beside it. Every other exit puts its first square on a line of the first rook. Rooks beside A fail too, on the square under the first rook. The delay line cannot be pawns, because a pawn on the exit's first square attacks A, so z3 makes it rooks.
- **Strict rules hold there.** In that layout z3 finds walls where, during the whole fight, White's only moves are the rooks' moves along their line (`--delaypieces --final`). With looser rules, letting White have other moves once Black has taken on A, White could bring pieces next to the line of rooks; the engine found White holding off three queens that way.
- **Sacrifices.** With two queens in the corridor, Black can sacrifice one on a lost square to lure away the pawn that takes it. The second queen then slips out of the corridor where that pawn stood guard. The engine found two queens getting past two rooks this way, in 4 moves. With b rooks, every square a queen could slip through would need b defenders, and in this layout z3 finds no walls where each lost square of the corridor has even two attackers: a square of a diagonal corridor is guarded only by the pawn below it. With one rook, slipping past takes the sacrificed queen and a second one, as many as the altar asks for.

So **an altar has one rook: two queens in, one out.** A clause with more literals uses a tree of altars.

`ALTAR_ROWS` in `altar.mjs` is such an altar, 19 × 19. The corridor comes up a diagonal to the pawn on A, the rook stands above A, and the exit leaves down the other diagonal through two delay rooks. Queens wait their turn at two stops, one right below A. The engine (`checkAltar`, in `npm test`) confirms:
- with no queen, nobody moves;
- a queen at a stop is safe and can only move along the corridor or lose itself, and every other corridor square is lost;
- two queens, at any stops, force a queen through the delay line in exactly 4 moves (White's one move is the recapture), and no sacrifice makes it faster;
- one queen, at either stop, is held off for ever;
- however the fight ends, White's pieces can never reach the corridor below A, so there is no backlash into the crossing region.

**Delay lines.** Fraenkel and Lichtenstein even out the timing of different clauses with delay lines: white pawns on the channel, which the queen eats one by one. [`delay.py`](../scripts/design/delay.py) finds them with walls that repeat along the corridor (`--period`), and [`delay.mjs`](../scripts/gadgets/delay.mjs) repeats that period to make a line of any length (`stretch`). The engine checks lines of 3 to 9 pieces both ways, and one of 12, in `npm test`:
- with no queen nobody moves;
- before and after the line a queen is lost;
- a queen that has eaten a piece is safe there, White has no move, and the queen's moves off the corridor lose it;
- once the queen has passed, White still has no move.

On a diagonal going up the pieces are pawns, as in their design. Going down, a pawn would attack the queen on the square behind it, so the pieces are rooks. A file cannot hold a delay line at all: the pawns beside a file would attack the queen on every square. Lines of one or two pieces would put the walls of the first piece next to those of the last, which z3 never put together; the altar's own delay line covers those.

**The coup de grace.** The queen that gets through rides a last channel to White's king ([`mate.py`](../scripts/design/mate.py), [`mate.mjs`](../scripts/gadgets/mate.mjs)). The channel is a hostile diagonal through White's wall that ends at the king, and each clause's exit crosses it at a junction, the one square of the channel where White cannot take a queen. A queen that stops at the junction sees the king down the channel: check, and it is mate. The king cannot step onto the channel, because a black pawn in White's wall guards the channel's square next to it; that also keeps the king from walking out in phase 1. `MATE_ROWS`, 19 × 19, is such a channel with one junction. The engine (`checkMate`, in `npm test`) confirms:
- with no queen nobody moves, and White is not in check;
- every square of the channel and the exit but the junction is lost;
- a queen at the junction is checkmate.

**End to end.** The three gadgets fit together. [`attack.mjs`](../scripts/gadgets/attack.mjs) lays the corridors out on a plain wall and pastes onto it what each gadget changed in its own board (`compose`): the altar, a delay line of k pieces on the altar's exit, and the coup-de-grace channel crossing the exit further down. On the 52 × 52 board with k = 3, the engine (`checkAttack`, in `npm test`) confirms:
- with no queen nobody moves;
- two queens waiting below the altar mate in exactly 8 moves (two captures on A, two delay pieces of the altar and three of the line, and the slide to the junction), against every defence, and no sacrifice is faster;
- one queen, at either stop, never mates.

The gadgets were found in separate patches of wall, and nothing guaranteed they would still work side by side, so this check matters. It also fixes the timing of a clause: its queens' travel to the stops, plus 3 + d moves, where d counts the delay pieces (the altar's two and the line's k).

**A clause diagonal cannot leave the checkerboard.** In the crossing region each clause diagonal is the boundary of White's wall and the checkerboard, while the gadgets above sit in solid White's wall. The two do not join along the diagonal. Under every corridor square stands a piece that keeps a pawn from pushing in, so these pieces form a chain under the diagonal: black pawns under the checkerboard part, white bishops under the solid part. Where the chain changes, the bishop takes the black pawn diagonally next to it. Every other piece fails there too:
- a white pawn would push into the corridor, and a rook would move up into it;
- a knight would jump into the corridor (onto its next square);
- a black pawn there must have black pieces diagonally below it, which brings the checkerboard back;
- a black bishop would take the white bishop.

z3 finds no patch there either (`grid_patch.py ... none`, three squares around the point where the diagonal leaves). A separate file between the checkerboard and the solid wall does not help, since the chain's first square right of the file is beside the file, where only pawns fit. So a clause diagonal has to end inside the checkerboard's geometry: either its altar is built there (`altar.py --checker`), or the queens turn up a file at an island, since files leave the checkerboard freely.

That suggests swapping the roles of files and diagonals in the crossing region: literal channels on the diagonals, clause channels on the files. The region does not care which is which, and an island lets a queen turn either way. The controllers' literal channels already leave up diagonals (`CONTROLLER_GLOBAL_ROWS`), and each clause's file would run straight up out of the region into solid White's wall, to its altar. An altar on a file could then do without rooks. The pawns beside a file each attack the file square diagonally above them, so one of them can be the altar's single recapture, if the square on the other side is left empty. The piece on the altar square would be a knight, which sees no square of the file.

z3 settles the count for such a file altar (`altar.py --in 0,1 --pawnbat`). In solid White's wall both squares beside a file must hold pawns (see "Beside a file"), so both pawns diagonally below A take back: an altar at the end of a file always takes back exactly twice, and one recapture is impossible. More can be added behind a pawn: a bishop on the pawn's diagonal sees A once the pawn has left. Once a pawn has taken back, the pawn below it can push up to take its place, but that costs White a move, and the queen on A runs on meanwhile. With the file ending at A, the pawn on A cannot push, so the altar piece can be a pawn after all. With these rules z3 finds walls for both upward exits (`--b 2 --delay 2 --delaypieces --loose`).

The engine checks it where it belongs, at the end of a clause file that comes out of a crossing region ([`fileclause.mjs`](../scripts/gadgets/fileclause.mjs)). A file in solid White's wall has no square where a queen is safe, so the queens wait on the file's stops in the checkerboard below its crossing, and slide up through the crossing and the wall to A in one move each. The first walls failed there: once both pawns had taken back, a white bishop or rook stepped into a square they had left, attacking A and, through A, the first square of the exit, and held off three queens. Only a pawn may reload: the pawn below an emptied square sees nothing of the exit. With that rule added, the engine (in `npm test`) confirms on a 40 × 40 region:
- with no queen nobody moves, and the file between its crossing and A is lost;
- three queens waiting on the file get one through the altar and its two delay pieces against every defence while White has exactly 2 moves elsewhere. The fight takes Black 5 moves, but the two captures on A that White answers cost both sides a move, which is how the race counts them (item 7 of "A tiny instance");
- with the queens kept to the clause file, two never get through, and three are not faster against White taking queens whenever it can.

The last check keeps the queens to the file because several queens in the region can also trade and sidestep through its walls; those routes belong to the region's timing argument, not to the altar.

Four-literal terms need a third recapture. A bishop behind one of the pawns fails: z3 finds no walls, and on the side of the exit the bishop would see through A into it. A bishop diagonally above A, on the side away from the exit (`--b 3`), touches A and sees neither the file nor the exit. It passes here, but fails in place: it can wait at home and step onto A once the queen that gets through has left it (item 7 of "A tiny instance"). So the third recapture is the exit's first delay piece, a bishop (`--bdelay`). `FILE_ALTAR4_ROWS` in the same region lets four queens through against every defence while White has exactly 2 moves elsewhere, as the three-queen altar does, and holds off any three kept to the file.

Two-literal terms then need care. In `encode`'s W-LOSE the terms have three literals or four (the clause terms: the end marker and three falsifiers), except the terms "x_i set both ways", and B-LOSE likewise. A tree of altars cannot help, since every altar on a file takes three queens or more. Instead, the controllers could make those moves impossible: if pushing one of x_i's two flip pawns blocks the other, White can never set x_i both ways. In G₃ that move loses at once, so removing it does not change who wins: `encodeP_correct` in [`G3Pairs.lean`](../lean/LatticeChess/G3Pairs.lean) proves it, and `encodeP_terms_long` that every remaining term then has at least three literals. A simpler way turned out to be a constant third literal (see "Two-literal terms" below).

**A layout this suggests.** The crossing region with literal diagonals and clause files, islands where a literal is in a clause. Above the region each clause file runs on into White's wall and ends at its altar, at the same height for all clauses. The exits leave up and to the right and run parallel, so none crosses another clause's file (a file cannot cross a diagonal in solid White's wall). They pass through delay lines that even out the timing, to junctions on the coup-de-grace channel.

Still open:
- ~~joining the corridor to the crossing region's clause diagonals, where queens wait at their islands rather than at stops by the altar~~: done with clause files (`region.mjs`, see "A tiny instance");
- ~~trees of altars~~ not needed: every term has three literals or more, and an altar on a file takes three or four queens; ~~several clauses' exits on one coup-de-grace channel~~ done for two (`MATE2_ROWS`);
- White's side: the mirror images, which `mirror` in `controller.mjs` gives.

## Two-literal terms

The terms "x_i set both ways" (a_i ∧ b_i in W-LOSE, c_i ∧ d_i in B-LOSE) have two literals, and every file altar takes three queens or more. There are two ways out: give those terms a third literal that is always true, or make the moves impossible on the board.

**A constant.** A controller whose flip pawn has already pushed is a constant. Its Q's v exit is always open, and so is its C's exit. Its Q can be the third queen of every term a_i ∧ b_i, and its C the third queen of every term c_i ∧ d_i. A literal queen serves every term it occurs in, since an attacker needs only one term, so one constant controller is enough. It is `CONTROLLER_GLOBAL_ROWS` in its set state, which the engine already checks, channels and clocks included.

Its clocks matter. A queen with no clock would give its side free waiting moves, and a waiting move is not harmless: if Black could pass, White would have to choose x_{i+1} before Black chose y_i. With a constant controller, releasing its queen lets the other queen onto the clock square, as everywhere else. Every term then has three literals or more, provided every clause has two. So `encode`'s own games can be played, and `G3Pairs` is not needed.

**The constant must be unset.** A set-state literal can be blocked (see "Blocking" under "What is missing"), and with the set constant the terms a_i ∧ b_i and c_i ∧ d_i need three set-state queens, one more than the races allow. So the constant is a controller whose flip pawn cannot push. Its queen leaves by eF and carries the literal ¬K, which is always true. B-LOSE takes the mirror image, an unset constant of Black's whose white queen leaves by its eF. `CONSTANT_ROWS` in `controller.mjs` is the parted controller with a black pawn on p1, in front of the flip pawn, and (10, 11) emptied, where that pawn would take a white one. A scan of every choice of pieces for those two squares finds no other: a white pawn on p1 guards eF, a rook there sees eT, a bishop sees eF, and a white pawn left on (10, 11) takes the black one. C then has no exit and only guards E. The engine checks every scenario of the unset state with no pawn move at all, the first stops of the not-v channel and of White's clock, and that Q is lost on every square of its not-v leg. On (10, 11) the black pawn can take C, which White can answer. With the region on top (`CONSTANT_ENTRY` in `entry.mjs`) the channel reaches its island in 2 moves and its clause island in 3, as from any controller (`checkConstant`, in `npm test`). K′ is its mirror image (`mirror`), which gives the same moves from the other side.

**The one-way controller.** The other way makes "set x_i both ways" impossible. A pair of White's variables, a_i (x_i set true) and b_i (x_i set false), shares one black target T on a square s. Two white flip pawns Fa and Fb stand diagonally below it, on p0a and p0b. Setting a_i is Fa taking T, and setting b_i is Fb taking T. Once one of them stands on s, the other has nothing left to take. Each variable keeps a merged controller (for a_i; b_i is the mirror image about s's file):
- **eTa**, Q's exit for "a_i true", is the square Fa guards from home besides s. It is safe once Fa has gone;
- **eFa**, Q's exit for "a_i false", is a square a pawn on s guards. It is safe only while neither pawn has moved. A pair's negative literals only ever occur together ("x_i unset"), so that is all a false literal needs;
- **C's exit** is p0a, which Fa leaves when it takes T.

[`paired_controller.py`](../scripts/design/paired_controller.py) asks z3 for symmetric walls that meet the merged controller's requirements in every state. [`paired_layouts.py`](../scripts/design/paired_layouts.py) first lists the layouts (Q's home, C's home, E) that pass necessary conditions, and [`paired.mjs`](../scripts/gadgets/paired.mjs) would check a solution with the engine.

T must not move. A bishop, pawn or queen on s would attack the flip pawns, and a knight would need eight black pieces around it. So T is a rook, and its four neighbours hold black pieces. The two above the flip pawns, the lids, are the hard part:
- a rook or queen there would take the flip pawn, and a knight would move into an exit;
- a bishop fits, but it needs black pieces on its two free diagonals, and those need more. z3 finds no walls for the 16 most compact layouts with bishop lids, and the unsat cores show this growing blob of black pieces leaving the queens no room;
- a black pawn needs nothing, since the flip pawn blocks it and its captures fall on black pieces. But once its flip pawn has gone, the lid can push into the empty square. `--lids pawn` allows that push and adds the states "a_i set, lid in" and "b_i set, lid in", with every requirement of the set states. There C leaves by taking the lid.

A pushed lid rules out more than it seems:
- it must go no further, so a piece stands below each flip pawn, and C cannot come up the file onto p0 as in `CONTROLLER_GLOBAL_ROWS`;
- it attacks the two squares diagonally below p0a, so C and E cannot stand there;
- no white piece can attack the square it left, so no black queen may see that square from home.

The filter knows all of this. **Status:** z3 finds no walls for any layout that passes it. That covers the 16 most compact layouts with bishop lids, and 17 more with Qa itself as the black piece the lid needs. With pawn lids it covers 10 layouts on 19 × 19 (margin 3), and 15 on 15 × 15 with an earlier version of the model. The pawn-lid cores run to dozens of requirements, so no single rule is to blame. The constant above makes the one-way controller unnecessary, so the search stops here.

## A tiny instance

The smallest QBF that uses every kind of term is ∃x₀ ∀y₀ (x₀ ∨ y₀) ∧ (x₀ ∨ ¬y₀), which is true (x₀ = 1). With n = 1, `encode` gives White the variables a₀, b₀ and the end marker z, Black c₀ and d₀, and these terms:

| formula | term | why | literal queens |
|---|---|---|---|
| W-LOSE | a₀ ∧ b₀ (∧ ¬K) | x₀ set both ways | Qa₀ by eT, Qb₀ by eT, the unset constant's Q by eF |
| W-LOSE | c₀ ∧ ¬a₀ ∧ ¬b₀ | y₀ set before x₀ | Black's own C in c₀'s controller, Qa₀ by eF, Qb₀ by eF |
| W-LOSE | d₀ ∧ ¬a₀ ∧ ¬b₀ | likewise | the same with d₀ |
| W-LOSE | z ∧ ¬a₀ ∧ ¬b₀ | ended before choosing x₀ | Qz by eT, Qa₀ by eF, Qb₀ by eF |
| W-LOSE | z ∧ ¬a₀ ∧ d₀ | ended with x₀ ∨ y₀ false | Qz by eT, Qa₀ by eF, Black's C in d₀'s controller |
| W-LOSE | z ∧ ¬a₀ ∧ c₀ | ended with x₀ ∨ ¬y₀ false | Qz by eT, Qa₀ by eF, Black's C in c₀'s controller |
| B-LOSE | c₀ ∧ d₀ (∧ ¬K′) | y₀ set both ways | White's queens in c₀'s and d₀'s controllers by eT, the mirrored unset constant's white queen by eF |
| B-LOSE | z ∧ ¬c₀ ∧ ¬d₀ | y₀ unset after the end | White's C in z's controller, White's queens in c₀'s and d₀'s controllers by eF |

The last two W-LOSE clause terms name x₀'s falsifier negatively (¬a₀ rather than b₀), and the constants are unset, so that no term needs more than two set-state queens (see "Blocking" under "What is missing").

So the board holds seven controllers: White's for a₀, b₀ and z, Black's for c₀ and d₀ (mirrored), and two unset constants, White's K for Black's attack and the mirrored K′ for White's. Black's crossing region has eight literal channels (a₀, ¬a₀, b₀, ¬b₀, z, c₀, d₀, ¬K) and six clause files with 18 islands. White's has six literal channels (c₀, ¬c₀, d₀, ¬d₀, z, ¬K′) and two clause files with 6 islands. Every term has three literals, so every altar is `FILE_ALTAR_ROWS` and no term needs a delay line of its own. Channels nobody uses (¬z, and White's a₀ and b₀ for n = 1) end short of the region, as in Fraenkel and Lichtenstein.

**Timing, as in Fraenkel and Lichtenstein (§3).** Let k be the most literals in a term (here 3), and t the moves a literal queen needs from home to its clause channel. For them t = 8: two in the controller, one to the switch, four in it, one onto the clause channel. Say the term holds after White's move. Then Black brings its l queens onto the clause channel in lt moves. White takes j of them at the altar, which costs Black j + 1 capture moves. The survivor rides a delay line of (k − l)t and two more moves to mate, kt + j + 3 moves in all. Meanwhile White's queen in the controller the first queen left enters White's clock channel, whose delay line makes White's mate take kt + j + 3 moves too. Black moves first, so Black wins by one move. If the term is false, some queen needs t + 1 moves, and White wins by one. Here t is the moves from Q's home to the clause file: the exit, the stops of the channel, the switch, one move along the literal diagonal to the island (a queen slides past any number of empty squares), one onto the file. Every literal route must take exactly t moves.

**What is missing, in the order to build it:**
1. **The region with literal diagonals.** ~~A generator on top of `buildGrid`~~ done: [`region.mjs`](../scripts/gadgets/region.mjs) (`buildRegion`) lays out the literal diagonals 21 apart, a clause file every other file with an island for each literal of its term, and a `FILE_ALTAR_ROWS` at the top of each clause file, all at one height; the file between two clause files stops short of the altars. For two clauses of the tiny instance, z ∧ b₀ ∧ d₀ and z ∧ b₀ ∧ c₀ (four literals, six islands, 106 × 106), `checkRegion` confirms with the engine that nothing moves, that every crossing below the altars behaves (islands are stops where a queen changes corridors in 2 moves, through-crossings are lost and take 3), that each clause file is lost from its highest crossing up to its altar, and that three queens on their islands force one through the altar onto its exit. That every queen is needed, and how long the fight takes, is the altar's own fight, which `fileclause.mjs` checks on a smaller board. The empty squares the island patch adds beside a crossing are dead: a queen there is safe, but no queen can get there alive.
2. **Altars side by side.** ~~Their exits run parallel to junctions on one coup-de-grace channel~~ done. `mate.py` now takes several junction distances: with `--junction 3,9 --exitlen 5 --size 25` z3 finds `MATE2_ROWS` in [`mate.mjs`](../scripts/gadgets/mate.mjs), one channel up to White's king with two junctions 6 apart, and the engine confirms that every square of the channel and the exits but the junctions is lost and that a queen on either junction mates. The exits have to end a few squares past their junctions: run to the edge of a larger board, a queen that takes the edge pawn past an exit's end cannot be taken back, and z3 found nothing. `buildRegion` with `mate: MATE2` runs each altar's exit on up and to the left to its junction, and every file left of the last clause file stops below the altars to let the exits pass. The file altar was found with its exit ending at the edge of its own board, so the bishop beside the exit's fifth square would move into it; there it becomes a white pawn. On the resulting 143 × 143 board the engine confirms all of item 1 again, the coup de grace in place, and that three queens on a clause's islands mate White in exactly the 6 moves the count gives: three captures on A, two delay pieces, one move to the junction (`npm run test:slow`). The exit timing for more clauses needs one junction per clause on the channel; z3 found two, more need a larger search. The clocks cannot reach this channel, so the altars now lead to the clocks' coup de grace instead (item 4, "The altars to the same coup de grace").
3. **Controller to region.** A hostile corridor from each exit's first stop (`runStops`) up to the region, through a one-way switch (`Switch.lean`), all of length t. A literal channel cannot come into the region along its own diagonal: inside the region a literal diagonal has White's wall above it and the checkerboard below, and the argument that keeps a clause diagonal from leaving the checkerboard keeps a diagonal in solid White's wall from joining it. So each literal comes up a file from its controller, as Fraenkel and Lichtenstein's literal channels do, and switches onto its literal diagonal at an island, which takes 2 moves like every other change of corridor. The pieces so far:
   - `buildGrid` can end in White's wall (`bottom`): a seam of bishops below the last diagonal, White's wall from there down, and files that start on a white bishop and come up through it. The engine checks the crossings and every corridor square of the lower part (`npm test`);
   - a turn for the controller's channels, which leave up diagonals: [`turn.py`](../scripts/design/turn.py) finds `HOSTILE_TURN` in `segment.mjs`, a black queen's corridor through White's wall that runs up a diagonal to a corner stop and on up a file. With `--local` z3 changes only the walls near the corner, so the diagonal below can come from far away. The engine confirms that nothing moves and that the corner is the corridor's only stop.

   Still missing: the two channels of `CONTROLLER_GLOBAL_ROWS` leave on neighbouring diagonals, and in plain wall two such diagonals cannot run side by side (the bishop under a square of one sees a square of the other and could move there). They cannot part at once either: `merged_controller.py --vdir/--ndir` fixes each channel's direction, and for the layout `1,-3 0,-1 2,-3` (`--runs 5 --global`) z3 finds no controller whose not-v channel leaves eF up a file, or up and to the left, while the v channel leaves eT up and to the right. They can part right after their first stops: with `--part 0,1:3 --size 19` z3 finds `CONTROLLER_PARTED_ROWS` in `controller.mjs` (22 minutes), where the not-v channel stops first on (11,12) and goes on up the file x = 11, and the v channel stops on (12,12) and goes on up its diagonal (`--part -1,1:3`, up and to the left, is unsat). The engine confirms every scenario of the merged controller, a first stop for every channel and clock, and that a black queen is lost at once on every square of both legs, with C at home or on the clock square (`checkControllerParted`, in `npm test`). So the not-v channel is a file already, and the v channel needs one turn into a file.

   That turn does not join, though. Running the v diagonal on to a `HOSTILE_TURN` corner, everything checked except where the v leg met the plain diagonal: z3 had put black pawns under the leg's squares, and the bishop under the next square takes the last of them. Both z3 designs had also put a cap at their corridor's end. `turn.py --open` fixes that for the turn: its file now runs on through plain wall. For the controller, `merged_controller.py --base ... --window ...` repairs a window of a board found before, and `--partopen` runs both legs on to the edge of the board. Moved onto 23 × 23 with six squares of each leg open, z3 repairs the window in 21 minutes but still keeps a black pawn under every square of the v leg. The engine confirms that controller (`CONTROLLER_PARTED_ROWS`, now 23 × 23: every scenario, every first stop, and both legs lost on every square). So the v channel is a diagonal of the region's kind, White's wall above it and the checkerboard below, and like the region's diagonals it cannot run on into solid White's wall. The not-v file runs on fine.

   **The region on the controller.** [`entry.mjs`](../scripts/gadgets/entry.mjs) stacks the region on the controller's board: `buildGrid` ending in White's wall, its files six apart from x = 1, so that the not-v file x = 13 is one of them. Its lowest diagonal lies high enough that the seams keep clear of the controller (y = x + 40 on 96 × 96). The not-v file runs on up from the controller into the region, to an island on its literal diagonal, and the diagonal on to an island on a clause file. The engine confirms on the whole board (`npm test`):
   - the controller's scenarios hold, so the region's walls stay still too;
   - every square of the route, from the first stop up the file, along the diagonal and up the clause file, is lost or a proper stop. As on the region's own files, the file has stops where it passes the checkerboard (a queen may wait there, which only costs it time), and four answerable squares where it passes the seams;
   - from eF, a queen reaches its island in 2 moves and the clause island in 3.

   The v channel still needs its turn: a diagonal of the region's kind, the checkerboard below it, turning up into a file. Then both routes take the same moves: the exit, the stop where the channel turns, the island. (Run on as a literal diagonal of the region itself, the v channel would reach its clause islands two moves before the not-v channel.) Its file must be a file of the region too: x = 19 (corner (19, 19)) or x = 25 (corner (25, 25)). `merged_controller.py --vturn K` asks z3 for the turn in place: the v leg runs K squares on to a corner, where the queen stops, and on up a file; only the queen and C move there, and the queen only along its corridor or where it is lost. With the corner at (25, 25) and the window 20…28 × 18…28 it is unsat (47 minutes), for two reasons. First, the model let the queen go back down the diagonal only as far as eT, but once set, p0 is empty and the diagonal runs on into C's channel, where White cannot take a black queen. That is no fault of the board: the first stop sees the same squares. The model now allows those moves. Second, a hand argument shows that this window has no room. The black pawns under the leg's new squares need non-white squares diagonally below them. The black pawn z3 must put under (21, 21) attacks (22, 19), so that square is empty or black. If empty, nothing frozen fits on (22, 18) below it. If it holds a black pawn, nothing frozen fits on (23, 18). If it holds another black piece, that piece moves or takes. Every candidate runs into the fixed White's wall at y = 17 or the fixed dead square (21, 17). So the band of checkerboard under the leg needs room further down. The nearer corner (19, 19) works: with the window 15…24 × 14…26 (on the controller moved onto 30 × 30) z3 finds the turn in 47 minutes. `CONTROLLER_V_ROWS` in `controller.mjs` holds it together with C's file, copied in from `CONTROLLER_CFILE_ROWS` (the two windows do not meet). The engine confirms on the merged board everything `checkControllerCFile` checks, with Q's channels running up both files x = 13 and x = 19, and that the corner is a proper stop from which Q goes on only up its file, back along its channel, or back down the diagonal past eT into C's channel, which its first stop sees too (`checkControllerV`, in `npm test`). On (17, 17) and (18, 18) Black's pawns can take back. With the region on top (`V_ENTRY` in `entry.mjs`, 112 × 112) every square of both routes is lost or a proper stop, and each route reaches its island in 2 moves from its exit and its clause island in 3 (`npm test`). The searches for (25, 25) were stopped.

   **C's file.** C's channel leaves p0 down its diagonal, and it must come into White's region below as a file. `merged_controller.py --cfile dx,dy` asks z3 for the turn in place. C stops first on p0 + (dx, dy) and turns there down a file to the bottom of the board. Every square of the file is lost for C, with Q at home or on E. At the turn only C and Q move, and C only along its corridor or where it is lost. Turning on (9,9) is unsat (16 minutes, window 5…12 × 2…9). The file would cross the diagonal C sees from home at (9,8). Then (10,9), the square between, can hold nothing: a black piece there needs a defender, which would see the file; a white piece there could move; and with the square empty, C slides into the file. Turning on (7,7) works: `CONTROLLER_CFILE_ROWS` in `controller.mjs` (17 minutes, window 3…12 × 2…10, with `--cguard`). Its file x = 7 lies six columns left of White's clock file x = 13 under E, so both can be files of one region. z3 lined the file with white pawns on its left and black pawns on its right, so a queen of either colour is lost on it; on two squares White's pawns can take back. A white pawn on (6,6) keeps a black queen that follows C off the turn, and the diagonal ends there. The engine confirms all of it (`checkControllerCFile`, in `npm test`). It also confirms that once C has gone, Q reaches neither the turn nor the file (`backlash.mjs`).

   Then the one-way switch. Here it has a second job. The v channel and C's channel lie on one diagonal through p0: C leaves p0 down and to the left, Q's v channel leaves eT up and to the right. So once set, C can go from p0 up the v channel and on into Black's region, where Black's corridors do not guard against a white queen. Q can likewise slide back down into C's channel. Fraenkel and Lichtenstein's switches stop queens going the wrong way. Gates now do this second job instead. C gets no further up the v leg than (16, 16). A black queen is lost on C's turn, where the diagonal ends. On the staircase layout C stops below every island, and no chase catches a queen on its route (see "Backlash, measured"). The first job is still open. A black queen in Black's region could come back down a clause file, along another literal's diagonal to its island, and down that literal's file into its controller. `Switch.lean` proves our switch for a black queen in a horizontal corridor. If that way back matters, the switch still has to be fitted to the file channels.

   **Backlash, measured.** A corridor is hostile only to its own side's queen: the pieces that take a black queen on a lost square are White's, so a white queen there is safe. [`backlash.mjs`](../scripts/gadgets/backlash.mjs) walks a queen that stops only where the other side cannot take it at once. Once Q has left the parted controller, C reaches all 17 squares of Q's two channels, unset or set: from home to (12,9), up Q's file to eT or eF and on, or, once set, from p0 up the shared diagonal. With the region on top it reaches 689 squares of Black's region, the not-v island in 4 moves (up the not-v file from (13,13) in one slide) and the clause island in 5. There it could take Black's queens while they wait on islands, which only White's pieces leave alone, or block Black's clock. So the plan needs Fraenkel and Lichtenstein's other defence, "the BP's defending the channel corners": on each of Black's routes a corner where a black pawn takes a white queen, and which C cannot get past without stopping there. Near the controller there is none. eT and (13,13) cannot be guarded by a pawn: the square above each, from which a black pawn would guard it, is an exit or a corridor square, so the pawn would have no square to stand on. And from (13,13) C slides up the not-v file past its first stop. So the gates must lie further out: the v corner, and the not-v island. The not-v island works only if the not-v file crosses nothing below it. That holds if every literal's file meets its own diagonal first: the literal diagonals start at their islands, and the leftmost controller's diagonal lies highest. Then no literal file crosses another literal's diagonal. The corner gate came with the corner (19, 19): the black pawns that take back on (17, 17) and (18, 18), and one above the corner, take a white queen on all three, so once Q has gone C gets no further up the leg than (16, 16) (`checkControllerV`). `merged_controller.py --vgate` asks for such a gate outright. The island gate needs an island that ends its file and starts its diagonal. `grid_patch.py --gate` with margin 3 is unsat while the diagonal still runs on below the island (15 minutes); `--start` makes the window's squares of the diagonal below the island wall; with margin 3 that is unsat as well (12 minutes). On the staircase layout itself, with White's wall below and to the left of the island, margins 3 and 4 are unsat while every file square must be lost cleanly or a stop (11 and 17 minutes). Allowing captures Black can answer, as on the rest of the file, margin 3 works (6 minutes): `ISLAND_GATE` in `entry.mjs`. A black pawn above and to the left of the island takes a white queen there. Black pawns on both squares diagonally below the island keep White's pawns off it, so a black queen can stop there. A white queen on the file below the island can leave the file only where Black takes it. `buildEntry` with `stair` builds the staircase layout with a gate at each route's island. The leftmost route's diagonal lies highest, and each diagonal starts at its island. Left of a route's file, its diagonal and the band under it become White's wall. Above a lower route's island the file runs on between the bands' walls, so a bishop caps White's wall there and the file above is a dead end of the region. On this layout the engine checks every route of the parted controller, of the controller with both turns, and of the constant, as before: the islands are stops, 2 moves from the exit to the island and 3 to the clause island (`checkEntry`). Once Q has gone, unset or set, C comes up the not-v file to 4 squares below its island and no further: 24 squares of the region on the parted controller's board, 41 with both turns, 20 for the constant. It never reaches an island, and it can take nothing without being taken back at once (`cOnEntry` in `backlash.mjs`; `npm test` checks the parted board and `npm run test:slow` the other two). Timing does the rest. In the set state C could take Q on her route from p0, which sees the whole v diagonal. But while Q stands on eT she guards p0, and she can take C there with nothing to take her back (engine check). So C reaches p0 at the earliest as Q leaves the corner, and the gate keeps C off the corner. Likewise Q on eF guards (12,9), C's way onto Q's file, while Q is unset and on her way. In the other direction Q can follow C down the shared diagonal to C's first stop, and `merged_controller.py --cguard` asks for C's turn to be lost for a black queen, with the diagonal ending there. `chase` in `backlash.mjs` runs these races on the staircase layout. A set-state queen, which the attacker moves out first, waits on its exit while the chaser makes as many moves as it likes, and moves on once threatened. An unset one runs straight from home. After that the runner makes one move along its route each turn: the first stop, the island, the clause island, then up the clause file to wherever it waits. The chaser moves in between, and on an unset route it may spend a move pushing the flip pawn. It stops only where no wall piece takes it, and where the runner takes it only if the chaser's side takes back, since a trade of queens kills the runner's literal. For Q by eF, Q by eT, C by p0 down its file, and the constant's Q, the chaser never takes the runner, never stands in its way, and never sees where it waits (`chaseEntry`, in `npm test`). Without the staircase and its gates, the same search finds C on squares from which it sees Q's waiting squares on the clause file. A threat to a waiting queen only makes it move on along its route, which it must do anyway, while the chaser's move delays its side's clock. So threats gain the chaser nothing (an argument, not yet a search).

   **Blocking.** The gates stop a queen that follows the other one. The shared diagonal also allows something cheaper: once set, whichever queen first stands on its exit shuts the other in. C on p0 sees eT and (10,10), and leaves Q at home only (12,9) and E. Q on eT sees p0 and (10,10), and leaves C at home only (11,9) and E. Neither can be taken there (engine checks). So a defender can kill a set-state literal of the attacker's term in one move, if its queen moves first. That releases the attacker's queen onto E. Before any clock runs, the attacker's clock then wins. Later it does not. After the attacker's first queen leaves, the defender starts its clock and the attacker moves its second queen. The defender then blocks a third. The blocked queen steps onto E one move later, and the defender's clock, one move behind its start, still finishes first.

   The attacker prevents this by moving every set-state queen onto its exit before its other queens. From there each guards its route: with Q on eT, C reaches only four squares near home, and with C on p0, Q reaches only three. Q on the corner and C on (7, 7) still keep the other off the shared diagonal. The defender must start its clock at once, since a block first would let the attacker's clock start first. So two such queens get out, and a third can be blocked. No term may need more than two set-state queens.

   In `encode` the set-state literals are exactly the positive ones, since both formulas carry negative literals by eF. Most terms have one. The terms for setting a variable both ways have two, plus the constant. The clause terms have the end marker and one positive falsifier per literal. Three changes bring every term down to two:
   - **The constant is unset.** Its controller's pawn cannot push, and its queen leaves by eF (for B-LOSE, by the mirror image);
   - **A clause term names White's falsifiers negatively:** ¬a_i for b_i and ¬b_i for a_i. With the end marker set, a position where the two differ has some x_i unset or set both ways. That already makes W-LOSE true through the fixed terms: the last unset x_i is caught by the end term or by the next variable's term. So W-LOSE is the same function, and the game is the same. [`G3Neg.lean`](../lean/LatticeChess/G3Neg.lean) proves it (`holds_wLoseN`), with every game value carried over (`encodeN_correct`, `encodeNS_correct`), and that every term then needs at most two set variables once each clause has at most one literal of Black's variables (`encodeN_set_le_two`);
   - **Each clause has at most one literal of Black's variables.** Black's falsifiers must stay positive, since Black's own C has no unset exit. A standard rewrite gives this:
     - an existential copy y'_j is chosen right after y_j;
     - two clauses say y'_j ↔ y_j;
     - y'_j replaces y_j everywhere else;
     - a dummy universal variable after each copy keeps the alternation.

     [`G3Copy.lean`](../lean/LatticeChess/G3Copy.lean) proves that the rewrite keeps the QBF's value (`qbf_copy`) and leaves at most one literal of Black's variables in each clause (`copyCNF_oneY`). With the previous change, every QBF has a G₃ encoding with exactly its value, in the set-only game too, whose every term needs at most two set variables (`encodeCopy_correct`, `encodeCopy_set_le_two`). The game takes 2n rounds instead of n.

   The tiny instance needs only the first two, since each of its clauses has one literal of y₀. Its clause terms become z ∧ ¬a₀ ∧ d₀ and z ∧ ¬a₀ ∧ c₀. Redesigning the controller instead would mean moving C's exit away from p0, which the pawn's geometry puts next to eT. The races with the detour and this rule are checked in an abstract model, [`termrace.mjs`](../scripts/gadgets/termrace.mjs), searched exhaustively. One attacking term races the defender's clock:
   - each literal's queen needs t moves to its island, or t + 1 if its literal is false when it leaves (the detour, which `checkEntry` measures);
   - a queen of the attacker's own variable cannot leave while that variable is unset;
   - a set controller can be blocked, which releases the shut-in queen onto E;
   - either side may push its own unset pawns;
   - both clocks take kt + 3 moves, and the attacker moves first.

   On every term of the tiny instance (`npm test`, for t = 2, 3 and 4), the attacker wins when the term is true and loses when it is false, both by exactly one move. With three set-state literals, the old clause terms and the set constant lose to blocking. With two, the attacker must open with a set-state queen. Opening with the unset one loses. The gates are a matter of the board's geometry, so the model leaves them out.
4. **Clocks.** From each clock square E a channel to the enemy king: White's down through White's region, Black's up through Black's, each with a delay line. Crossing the region as one more file does not work: z3 finds that a file can neither join the coup-de-grace channel nor turn into a diagonal that could.
   - A file cannot turn into a diagonal in a hostile wall either (`turn.py --first 0,1 --then 1,1`: unsat).
   - A file cannot meet the coup-de-grace channel, a diagonal in solid White's wall: `mate.py --exit 0,1` is unsat for junctions 3 to 6 squares from J. With a short exit z3 cannot even freeze the walls, since the bishop under the channel square next to the junction sees the file (as in "a file cannot cross a diagonal in solid White's wall").
   - Delay lines on a file are unsat too (`delay.py --dir 0,1 --period`).

   An anti-diagonal cannot cross the region either. Under two neighbouring squares of an anti-diagonal, the pieces that keep pawns from pushing in are diagonal neighbours, just as for a (1,1) diagonal. So where solid White's wall meets the checkerboard, a white bishop stands next to a black pawn, and one of them could take the other. Inside the region only files and the (1,1) diagonals with White's wall above them work. So a clock must cross the region as a file, and the coup de grace must take files. One way: build the coup de grace as a crossing region of its own above the altars, with a single diagonal that ends at White's king (`buildGrid` with one diagonal and `bottom`, so that it sits on White's wall). Every clock file and every altar exit then crosses that diagonal at an island, the junction, and a queen there sees the king down the diagonal. An altar's exit leaves A up a diagonal, so it would turn up into a file first (`HOSTILE_TURN`, mirrored).

   **The coup-de-grace region.** [`cdg.mjs`](../scripts/gadgets/cdg.mjs) builds it: `buildGrid` with one diagonal, ending in White's wall, files every six columns crossing it at islands, and White's king just past the diagonal's top end. The diagonal's squares from the king on are wall. [`cdg_corner.py`](../scripts/design/cdg_corner.py) found the king's corner in 16 seconds. A black pawn two squares left of the king guards J, the diagonal's square next to the king, so the king can never step onto the diagonal, and white pieces fill its other neighbours. The engine confirms, with 2 junctions on 40 × 40 and 6 on 64 × 64, that nothing moves, that every square of the diagonal is lost or mates, and that a queen on any junction mates (`npm test`).

   **Where the delay line goes.** A clock needs a delay line, and delay lines lie on diagonals. A file never turns into a diagonal, even where the queen takes a pawn to make the turn: the altar search with nothing to take back (`altar.py --in 0,1 --out -1,1 --b 0 --pawnbat`) is unsat with margins 2 and 3, with two delay pieces or none (24 to 54 seconds). A diagonal does turn into the other diagonal: `turn.py --first 1,1 --then -1,1` finds a corner in 32 seconds (`ZIGZAG_TURN` in `segment.mjs`, engine-checked). So a clock leaves its clock square on a diagonal and zigzags, with delay pieces on its legs (`DELAY_UP`, mirrored where it runs up and to the left). Then it turns up into a file (`HOSTILE_TURN`), crosses the region as a file and stops on a junction.

   **The clocks' legs.** In `CONTROLLER_V_ROWS` each clock has only a first stop: Black's up and to the left along x + y = 21, through C's home, White's one square down the file x = 13. Each needs a leg of its own instead, with delay pieces that its queen eats one by one. `merged_controller.py --bclock/--wclock` asks z3 for one in place. A leg is a direction, the squares the queen slides past, the delay pieces, and possibly a turn: '1,1:0:1' leaves E up and to the right and eats one piece at once; '0,-1:1:0/-1,-1:0:1' stops one square down the file and turns down and to the left onto a piece.

   **The gap.** Once C has gone, Black's queen on E can take the white pawn on (14,9), and nothing takes her back: only C guarded it, and no other wall piece can. It does not need closing. Taking it, like going back along the leg or home, is a waiting move of the clock queen: it costs the clock's own side a tempo. `termrace.mjs` lets each clock queen on E wait, with its first wait giving the other side a pawn push into the square it emptied, and no outcome changes (`npm test`). So `--bgap` lists pieces the clock queen may take for free, and (14,9) becomes the first delay piece of Black's clock, which leaves E up and to the right along x − y = 5.

   **What a leg must do.** Only the clock's progress matters, since the queen's other moves only cost its side tempo. So both checks follow the queen on E, on each station of its leg, and gone on down its line. In between, the other side may push pawns into squares that have been emptied (E, C's or Q's home, eaten delay pieces): z3 follows those `--pushes` deep, and the engine (`exploreClock` in [`clock.mjs`](../scripts/gadgets/clock.mjs)) follows all of them. In every position:
   - the queen is safe, also from the other queen on its exit or a stop of its route, and can go on;
   - a push that attacks it is answered by its next move on;
   - the walls stay still but for those pushes;
   - every other move of the queen loses it, goes back to a square it has stood on (also taking a pawn the other side pushed there) or home, takes a piece of the gap, or goes to a square the other queen guarded from home.

   The leg's run-on is plain wall, where a queen that stops is lost. Squares beyond the area a window can cover are left to it.

   **Which legs can leave E.** Black's first legs had solid walls, white bishops under the diagonal as in `DELAY_UP`. z3 found none: up x − y = 5 or 6, or zigzagging past (13,10). The reason is general. Under every empty square of a diagonal corridor in White's wall stands a piece that keeps the pawn below from pushing in, on the next diagonal down. Two neighbours on that diagonal see each other, so along a leg those pieces are either all white bishops (the solid kind) or black pawns and empty squares (the checkerboard's kind, as under the v channel): a white bishop next to a black pawn could take it, and one next to an empty square could step into it. A chain of white bishops must end on a white piece that never moves. But going down the chain from the leg's first empty square past its delay pieces, every square lies under a delay piece or under E:
   - a pawn there pushes up once the piece above it has been eaten, and the bishop above can then step into its square and back, waiting as long as it likes;
   - a rook moves up;
   - a bishop passes the problem one square down;
   - under E, on (13,7), a pawn or a rook moves into E once the queen has left, and a bishop attacks Black's queen at home on (12,8).

   So Black's leg must be of the checkerboard's kind, and its band needs room. Counting k = x − y − 5 from the leg, the v channel's band is black pawns on k = 1, White's pawns on k = 2 (they take on the leg, so it is lost), black pawns on the even squares of k = 3, and bishops and white pawns on k = 4 to 6 (`CONTROLLER_V_ROWS`; frozen by hand). With windows that cut the band, every search was unsat. With the band already in the board around the leg, z3 finds walls in place. White's leg is of the mirror kind already: white pawns over it, black pawns beside them.

   **The legs found.** [`clock.mjs`](../scripts/gadgets/clock.mjs) holds them, `CONTROLLER_CLOCK_ROWS` on 30 × 30 (`merged_controller.py --bclock 1,1:0:1 --bgap 13,10 --wclock 0,-1:0:1/1,-1:0:1 --pushes 1`):
   - Black's queen takes the pawn on (14,9) and runs on up x − y = 5;
   - White's takes the pawns on (13,7) and (14,6) and runs on down x + y = 20;
   - the white pawn on (13,10), which Black's queen sees up the file from E, is now the gap: z3 may put anything there, and taking it costs Black a tempo.

   The engine follows every position of each clock's progress with all of the other side's pushes (Black's 4, White's 8), and finds the controller's scenarios intact (`checkClocks`, in `npm test`). A third piece on Black's leg is unsat: on (16,11), C on p0 would see it along the rank.

   **Longer delay lines.** A clock needs about kt + 3 moves, so its leg needs more delay pieces than a window around the controller can hold: a delay line that repeats, of the checkerboard's kind. `delay.py --checker` finds none (unsat with 2 to 5 pieces, spacing 1 to 3). On a delay square the queen must be safe, so the white pawn of k = 2 beside it, which takes on the leg everywhere else, has to go, and under the strict rule that White has no move at all once the queen has eaten, nothing can stand in for it. The clocks' rule is weaker: White may push pawns into the squares the queen has emptied, and those positions are followed.

   With that rule (`delay.py --clock`) the band under the line turns around. Counting k from the line, the band under the delay pieces (`DELAY_ZONE`, `.pP.BP`) has:
   - nothing on k = 1, so no pawn pushes into a square the queen has eaten;
   - black pawns on k = 2, so no pawn of White's takes on a delay square;
   - White's pawns on k = 3, which take a queen that steps off the line;
   - empty squares on k = 4, bishops on k = 5 and White's pawns on k = 6.

   This band is the same under every piece, so a line can be cut in the middle and stretched. Its two ends, where it meets the plain band, z3 found with `--ends --loose --stops` (8 pieces, 8 minutes). The engine then pared them down to 20 squares at the start and 13 at the end (`CLOCK_LINE` in [`clockroute.mjs`](../scripts/gadgets/clockroute.mjs)). The line starts after a stop SB, where a queen may wait.

   The band's phase depends on the parity of x, and so do the ends:
   - the line above had SB and its last piece on odd x, so it stretched only two pieces at a time;
   - with the start of that line fixed (`--base`), z3 finds no end for a last piece on an even x (`--ends exit`, 2 minutes);
   - a line of 13 pieces with SB on an even x (33 × 33, 12 minutes) gives a second start of 9 squares, and the first line's end fits it.

   So `CLOCK_LINE` has one end, for a last piece on an odd x, and a start for each parity of SB. A line of any n ≥ 4 pieces works. The engine also caught a flaw in the search's model: a push that attacks the queen on a stop made the stop count as lost, so its other moves went unchecked. `delay.py` now decides whether a square is a stop where the queen arrives, before any push.

   **The routes.** [`clockroute.mjs`](../scripts/gadgets/clockroute.mjs) puts `CONTROLLER_CLOCK_ROWS` on a larger board and runs each clock on to a file:
   - Black's leg runs up x − y = 5 through the plain band, past SB and through the delay line, to a corner Z. The corner is the v channel's corner from `CONTROLLER_V_ROWS`. From Z the leg turns up the file x = Z.x.
   - White's route is the same, mirrored about y = 7.5 with the colours swapped. Rows 2 to 5 under White's leg in `CONTROLLER_CLOCK_ROWS` are now the mirror of the plain band, so that the leg runs on below the board. The controller's checks are unchanged by this.

   The engine follows every position of each clock's progress with all of the other side's pushes. `npm test` checks 8 and 8 pieces, 9 and 8, 4 and 5, and 5 and 12. The controller's scenarios still hold on the controller's window of that board. The concessions are answerable squares:
   - three under each of two pieces where the line starts;
   - two where it ends;
   - the two before the corner, as before the v channel's corner.

   A queen that stops on one of them is taken, but the clock's side can take back: the clock is traded for a pawn.

   **Counting.** Black's clock moves:
   - onto E;
   - onto (14,9);
   - onto each of the n pieces;
   - onto the corner;
   - up the file.

   That is n + 4 moves to wherever the file ends. White's queen eats two pieces before its leg turns, so for the same total it needs one piece fewer: 9 and 8 pieces, say, which needs lines of both parities. The corner must also lie on one of the region's files, six apart (x ≡ 1 mod 6 in the controller's coordinates), and clear of the line (Z.x ≥ SB.x + n + 7). By default `clockRouteBoard` puts each corner on the first such file.

   **Crossing the region.** From its corner, a clock's file runs up through its side's region and across the literal diagonals to a junction of the coup-de-grace region. At a through-crossing of the grid, a queen can step across between X+(−1,−1) on the diagonal and X+(0,−1) on the file (see "One step across is forced"). Onto a clause file that only makes a queen a move late. Onto a clock file it is a short cut: the clock's delay line lies behind the queen, so a literal queen that steps across rides the file to the junction and mates without passing an altar.

   Fraenkel and Lichtenstein avoid this twice over. Their clocks cross only through-intersections, where a queen that stops is taken. Their clock delay lines also lie at the end of the clock channel, next to the coup-de-grace channel. Ours cannot go there, since a file carries no delay line and never turns into a diagonal.

   So where a clock file crosses a literal diagonal, the crossing must be strict: X+(0,−1) must be lost too. It can only be answerable: its one possible attacker is a white pawn on X+(1,−2), and the black pawn on X+(1,0) takes back. `grid_patch.py --strict` finds such a patch in a minute (`STRICT` in [`crossing.mjs`](../scripts/gadgets/crossing.mjs), 9 squares; `buildGrid` takes a list `strict`). The engine confirms it on a grid that ends in White's wall, with a file crossing both diagonals strictly (`npm test`):
   - no stop of either corridor has a move onto a stop of the other;
   - every square of the file, from where it comes up through White's wall, is lost or a stop.

   A queen that steps across trades itself for a pawn, which costs only its own side, and the clock's queen slides past. The same holds for any other corridor of the clock's side that would cross its route after the delay line. So in the global layout, neighbouring controllers stand far enough apart for each clock's leg to reach its corner before the next controller's files (about n + 40 columns), and clock files cross literal diagonals only strictly.

   **From E to mate.** [`clockmate.mjs`](../scripts/gadgets/clockmate.mjs) puts Black's whole clock on one board, built from the parts above:
   - the controller with both clock legs;
   - Black's route through its delay line to its corner;
   - the region on top with both literal routes (`V_ENTRY` on the staircase layout);
   - above them, the coup de grace's diagonal with White's king at its top end (`CDG_CORNER`).

   The clock's file runs up from the corner through White's wall, across both literal diagonals at strict crossings, to its junction on the coup de grace's diagonal. The region's other files cross that diagonal strictly too. In the full layout they end at their altars below it, and only clock files and altar exits reach it. The engine confirms, for 4, 5, 8, 9 and 12 delay pieces (146 × 146, and 158 × 158 where the corner lies higher):
   - the controller's scenarios hold on its window, and nothing outside the controller moves;
   - every position of the clock's progress from E to its corner holds (`exploreClock`);
   - every square of the clock's file in the region is lost or a stop, and from a stop the queen moves only along its file or where it is lost; the junction is a stop;
   - at every strict crossing no queen steps across;
   - a queen on the junction mates, and on the coup de grace's diagonal a queen is lost or mates;
   - from the corner the queen reaches the junction in one move, so the clock mates on its (n + 4)th move.

   With `--routes` it checks the literal routes on the same board as well (`checkEntry`): each still reaches its island in 2 moves from its exit and its clause island in 3.

   White's clock gets a board of its own (`buildWhiteClockMate`):
   - the controller on top;
   - White's route down to its corner and down its file;
   - under them White's region, with the coup de grace and Black's king at the bottom.

   White's region is Black's kind turned half round with the colours swapped, as `mirror` turns a controller into Black's. It holds no routes of this controller, since its literal diagonals belong to Black's controllers. The board is square and wider than the turned region, which meets the board's plain wall on one side. So in its own frame the region is walled in left of its first file, and that empty file keeps the walls off the checkerboards. Black's leg runs on up to the board's top edge, so that the controller's window meets what it meets on Black's board. The checks are the same, with the region turned back round to be checked as Black's. They pass for 4, 5, 8, 9 and 12 pieces (130 × 130, or 136 × 136).

   Black's clock mates on its (n + 4)th move from home and White's on its (n + 5)th. So 5 and 4 pieces mate on the same move, and so do 9 and 8. `npm test` checks 5 and 4; `npm run test:slow` checks 9 and 8, with the literal routes beside Black's clock.

   **The altars to the same coup de grace.** [`clausemate.mjs`](../scripts/gadgets/clausemate.mjs) leads the altars to the clocks' coup de grace too. Its diagonal lies far enough above the literal diagonals for the altars, their exits and their turns to fit in the White's wall between. `buildGrid` now takes `seamGap`, which keeps the seam under that diagonal where it lies in every other gap. That White's wall is a diagonal band, so the altars stand along a diagonal, A = (x, x + dA) on clause file x. In the band every file is walled, except:
   - each clause file, up to its altar;
   - the file six columns left of it, from the turn's corner up.

   A walled file comes out of the wall again under the seam, on a bishop, so that the coup de grace's strips keep their files.

   Each exit leaves A up and to the left, through the altar's two delay pieces, to a corner six squares on, on the file to the left. There it turns up that file (`HOSTILE_TURN`, mirrored left to right). The altar and the turn were each found by z3 on its own board, and where their patches overlap they agree. The turn's file runs up through the seam to its junction on the coup de grace's diagonal. For the two clauses of item 1 (148 × 148), the engine confirms:
   - nothing moves, and White is not in check;
   - the crossings on the clause files, and the junctions, behave;
   - each clause file is lost from its highest crossing up to A;
   - past the altar, every square of the exit, the corner and the turn's file is lost or a stop, and the corner and the junction are stops;
   - a queen on a junction mates, and on the coup de grace's diagonal a queen is lost or mates;
   - from the last delay piece the junction takes two moves, the corner and the junction;
   - three queens on a clause's islands force mate in 7 moves: three captures on A, two delay pieces, the corner, the junction. White answers two of them on A, so it has 4 moves elsewhere meanwhile, and the check counts those (`forcesPasses`, see item 7). The search keeps Black to these moves and lets White make any move or none, so the win holds in the full game. It cannot be faster, since the altar leaves White 2 moves elsewhere before a queen stands on its last delay piece (`fileclause.mjs`), and from there the junction takes two more.

   So the turn costs a move. Counted as in `termrace.mjs`, where a capture that White answers costs both sides a move, the attack ends in five moves once its queens have arrived, not in Fraenkel and Lichtenstein's three. The clocks must then take kt + 5 moves. `termrace.mjs` takes that count as a parameter, and with 5 every term of the tiny instance has the same outcome (`npm test`). For t = 4 the clocks take 17 moves: 13 delay pieces on Black's clock and 12 on White's. `npm run test:slow` checks the two clauses.
5. **White's side, and the whole board.** White's side is not the half turn (`mirror`) but the vertical flip: the board turned upside down with the colours swapped. That is a symmetry of the rules too, and it keeps every leg running to the right, where a half turn would send White's region off to the left of the controllers. [`instance.mjs`](../scripts/gadgets/instance.mjs) builds the tiny instance as one position with every gadget in place:
   - the seven controllers stand side by side on the seam, 66 columns apart. White's (a₀, b₀, z and the unset constant K) stand as found, and Black's (c₀, d₀ and K′) are flipped;
   - each side is built in its own frame, where its region lies above its seam. Black's frame is the board and White's is the board flipped. In a side's frame, the controllers of the other colour stand as found and send up Q's routes and Black's clock (`blackRoute`). The side's own controllers stand flipped and send up C's route and the flipped White's clock (`whiteRoute`, which the flip turns into `blackRoute` 8 rows higher). So Black's region rises to the right above the seam and White's falls to the right below it, and every controller reaches both;
   - each region is the staircase of item 3. The routes' files come up to gated islands on their literal diagonals, the leftmost route highest. Each clock's file crosses strictly every literal diagonal whose route lies left of it; the others are still wall there. The clause files stand right of all of these, with their altars, exits and turns (item 4), and the coup de grace ends at the enemy king past the last clause;
   - only a constant has an unused clock, the one its C would release: Black's clock of K and White's of K′. Its file ends three squares past its corner, in White's wall.

   The board is 1422 × 1422 with the seam on row 684. Black's side has 8 routes, 6 clocks and 6 clauses with 18 islands; White's has 6 routes, 6 clocks and 2 clauses with 6 islands. Only fastboard can load it. Each check runs in the frame of what it checks. It leaves out the moves the start position already has (the controllers' queens and flip pawns), which the controllers' own checks cover. `npm run instance` confirms, in about 3 and a half minutes:
   - only the controllers' pieces move, each inside its window, and neither king is in check;
   - each controller's window is the one its checks pass on, except where a route's file runs on out of it, and those checks pass on each window as it stands (`npm test` checks these first two);
   - each of the 12 clocks, from E through its delay line to its corner (`exploreClock`), then across its region to its junction (`checkRegion` in `clockmate.mjs`). On each side's coup de grace a queen is lost or mates;
   - each of the 14 routes, from its stop up its file to its island and on along its literal diagonal: every square is lost or a stop, and the island and its clause islands are stops. From its exit the island takes 2 moves and each of its clause islands 3, and no other island or clause island is that close;
   - every island and strict crossing, and every through-crossing on a route's, a clock's, a clause's or a turn's file. The time to change corridors is measured near each crossing (`localSwitch`): one move in along one corridor, the moves within two squares of the crossing, one move out along the other. The crossings on the coup de grace's diagonal belong to the clocks and the clauses, since a queen there is lost or mates;
   - each of the 8 clauses: its file is lost up to its altar, and past it the exit, corner and turn are lost or stops. The junction is a stop where a queen mates. The clause's three queens on their islands force mate against every White defence while White has 4 moves elsewhere;
   - both intended lines, every move legal on the whole board (`playLine`):
     - **The QBF's line.** White sets x₀ = 1 (a₀) and Black y₀ = 1 (c₀). White ends (z), and Black has only d₀ left to set, which makes c₀ ∧ d₀ ∧ ¬K′ hold, so White attacks.
     - **White's mistake.** White sets x₀ = 0 (b₀) and Black answers y₀ = 0 (d₀). Now whatever White sets loses: a₀ makes a₀ ∧ b₀ ∧ ¬K hold, and ending (z) makes z ∧ ¬a₀ ∧ d₀ hold. The line plays z, and Black attacks.

     Each attack opens with its set-state queens onto their exits (see "Blocking"), then brings each queen on to its clause island. The defender starts its clock at once in the first queen's controller and runs it, taking back on the altar whenever it can. White mates on move 21 and Black on move 20, after 19 moves of attack: 12 along the routes and 7 through the altar. By then the clock has made 16 of its 17 moves. A defender that never takes back is mated two moves sooner, still one clock move short. Through the altar each move of the attack still forces mate against every defence near the clause, leaving the defender the fewest moves elsewhere (`passesMove`, counted as in the clauses' check). `npm run test:slow` checks both lines too.

6. **Any QBF.** `specOf` derives the spec `buildInstance` takes from the formula:
   - the terms are `encode`'s, with White's falsifiers named negatively (`encodeN`). Each term of two literals gets its side's unset constant as a third;
   - each controller sends up its routes into each side. A side's own variables go up by C, positively only, and the other side's by Q, both ways;
   - every clock is used, except the one a constant's C would release. That pawn never pushes, so its C never leaves.

   For the tiny QBF it gives exactly the hand-written spec. A clause with two of Black's literals would make a term with three set-state queens, which `specOf` refuses; `copyQBF` applies the copy rewrite first. A line is now just the variables set in turn. The attacked term is the first that holds after the losing move (`attackOf`), and no earlier move may lose.

   The two-round instance ∃x₀ ∀y₀ ∃x₁ ∀y₁ (x₁ ∨ y₀) ∧ (¬x₁ ∨ ¬y₀) ∧ (x₀ ∨ y₁) is true, with x₀ = 1 and x₁ = ¬y₀. It builds as a 2334 × 2334 board with eleven controllers. Black's side has 14 routes, 10 clocks and 12 clauses; White's has 12 routes, 10 clocks and 7 clauses. `node scripts/gadgets/instance.mjs --qbf=two --check=all --fight` confirms everything item 5 lists, in 25 minutes. It plays three lines:
   - **The QBF's line.** White answers y₀ = 1 with x₁ = 0. After the end, Black has only d₀ and d₁ left, each of which sets a variable both ways: White mates through c₁ ∧ d₁ ∧ ¬K′;
   - **White's mistake.** White answers y₀ = 1 with x₁ = 1, so ¬x₁ ∨ ¬y₀ is false. Ending makes z ∧ ¬b₁ ∧ c₀ hold, and Black mates;
   - **Black's mistake.** Black sets y₁ before y₀: White mates through c₁ ∧ ¬c₀ ∧ ¬d₀.

   Each mates as in item 5, after 19 moves of attack with the defender's clock at 16 of its 17 moves, or after 17 against a defender that never takes back: White on move 22 in the QBF's line and on move 20 after Black's mistake, Black on move 21 after White's. Of the 25 minutes the clocks take 9, the routes 11 and the crossings 3. The clauses take a minute and a half and the lines half a minute, since their searches track their positions (see "An engine for the whole board").

7. **Terms of four literals.** A clause of three literals makes clause terms of four (the end marker and three falsifiers), and every term of an instance must have the same length k: the clocks are as long as one attack, kt + 5 moves. So `specOf` pads the shorter terms with unset constants, two a side now (K and K2, K′ and K2′), the clocks take 4t + 5 = 21 moves (17 delay pieces on Black's clock, 16 on White's), and every clause file ends in a four-queen altar.

   **The four-queen altar, in place.** The first design put the third recapture on a bishop diagonally above A, on the side away from the exit. It passes on the clause file's own board, but in place White need not take back with it. The bishop waits at home until the queen that gets through has left A. Then it steps onto the emptied A, with a reloaded pawn behind it, and sees the whole exit diagonal, where the queen still has to pass. Another bishop of the wall, freed by the reload, steps onto the file below A and blocks the queue. So the bishop now stands on the exit's first square, as the first of the delay pieces (`altar.py --bdelay`). It is used up either way: taken on A, or eaten there by the queen that runs. Against four queens, taking back with it only loses White a tempo, since the queen it takes back would otherwise have had to eat it on the exit. Against three it is what stops them.

   **Counting as the race counts.** The strict move count of the fight no longer works. Once the bishop has left the delay line, the pawn under it can push up into its square, a refill: it costs White a move and the queen that runs a capture, so neither side gains, but the fight takes Black a move longer. In the race only White's moves elsewhere count, its clock's and its own attack's: a move White makes at the altar costs both sides a move. So the fights are now checked that way (`forcesPasses` in altar.mjs): Black reaches its goal, whatever White does at the altar, before White has had more than so many moves elsewhere, and on the clause file's own board not before White has had that many. The last capture on A, the d delay pieces, the corner and the junction are Black's moves that White does not answer at the altar, so White has d + 2 moves elsewhere and the attack takes d + 3 = 5 after its queens arrive, for three queens and for four. The refill also opens the rook two squares beside A onto A. z3 shows the rook has to be there: a pawn or a bishop there would see the first delay square (`--refill`). It does no harm: White can refill only while a queen of Black's stands on A, and that queen runs on before the rook can take it.

   z3 first gave three delay pieces, which keeps the old count of moves onto the last delay piece. Counted as the race counts it, that makes the attack a move longer: White never takes back with the bishop and has 3 moves elsewhere, not 2. With two delay pieces z3 finds the walls in a minute and a half (`altar.py --in 0,1 --out -1,1 --b 3 --bdelay --delay 2 --holes 3 --size 19 --at 9,12 --pawnbat --delaypieces --loose`). With `--holes 3` the pawns under the battery pawns may push up three rows deep without letting any piece move: the old altar's other failure, a bishop of the wall stepping through a reloaded pawn's square onto the file below A, is closed too. On the clause file's board the engine confirms that four queens get through against every defence while White has exactly 2 moves elsewhere, as through the three-queen altar, and that three never do (`npm test`). From a clause's islands to mate, on the clause's own board, four queens mate while White has 4 moves elsewhere, as three do (`clausemate.mjs --four`, 19 s).

   **The instance.** ∃x₀ ∀y₀ ∃x₁ ∀y₁ (x₀ ∨ x₁ ∨ y₀) ∧ (¬x₁ ∨ ¬y₀) is true, with x₀ = 1 and x₁ = 0. It builds as a 2644 × 2644 board with thirteen controllers. Black's side has 15 routes, 11 clocks and 11 clauses; White's has 13 routes, 11 clocks and 7 clauses. `node scripts/gadgets/instance.mjs --qbf=four --check=all --fight` confirms everything item 5 lists. On each clause's islands four queens mate while White has 4 moves elsewhere. It plays three lines:
   - **The QBF's line.** As in item 6, White answers y₀ = 1 with x₁ = 0, and after the end Black has only d₀ and d₁ left. White mates through c₁ ∧ d₁ ∧ ¬K′ ∧ ¬K2′;
   - **White's mistake.** White sets x₀ = 0, Black y₀ = 0, and White x₁ = 0, which makes the clause of three false. Ending makes z ∧ ¬a₀ ∧ ¬a₁ ∧ d₀ hold, and Black mates;
   - **x₀ both ways.** White sets x₀ = 1, Black y₀ = 1, and White then sets x₀ = 0 as well: a₀ ∧ b₀ ∧ ¬K ∧ ¬K2 holds, and Black mates.

   Each mates after 23 moves of attack, 16 along the routes and 7 through the altar, with the defender's clock at 20 of its 21 moves. The defender takes back twice on A with its pawns, never with the bishop, which would only lose it a tempo, so the fourth queen stays on its island. Against a defender that never takes back, each mates after 21. White mates on move 26 in the QBF's line. Black mates on move 25 after White's mistake and on move 24 after x₀ both ways. The whole check takes 78 minutes: the clocks 13, the routes 21, the crossings 4, the clauses 31 (a minute or two each) and the lines 8. Its parts run side by side in 40 (`--check=static,windows,clocks`, `--check=routes,crossings` and `--check=clauses,line --fight`).

8. **The whole game as races.** The gadgets' own checks close most deviations at once: a queen that leaves its corridor is lost, a chaser never catches a runner, nothing else on the board moves, and a capture White answers on an altar costs both sides a move. What they leave open is a race: which variable each side sets and when, which queen leaves by which exit and when, when each side starts its clock, and which queens it takes when it can. [`gamerace.mjs`](../scripts/gadgets/gamerace.mjs) plays that race for the whole game and searches it exhaustively. `termrace.mjs` raced one term against one clock. Here every controller's flip pawn and both its queens, both sides' attacks and both sides' clocks are in play at once. Its moves come from the controllers' checks:
   - **push:** a side sets one of its own unset variables. A constant's pawn never pushes;
   - **launch:** C leaves only by p0, once its variable is set, and carries it positively. Q leaves by eF while unset (carrying ¬v) and by eT once set (carrying v). Once set, it may also leave by eT and the detour to ¬v, one move slower. It may also stop on the exit the flip pawn guards (eT while unset, eF once set), where the pawn can take it;
   - **block:** in a set controller, the queen that first stands on its exit or the stop after it shuts the other in, which can then only step onto E;
   - **route:** t moves to the island, the last of which picks the clause. Once every literal of a term is on its clause's islands, c more moves mate;
   - **clock:** once one queen of a controller has left, the other may step onto E and run its side's clock, which mates in kt + c moves counting that step. A queen that steps onto E while the other is still at home can be taken there by it, which then runs its own clock;
   - **wait:** once any queen has left home, a side may pass (a clock queen into a gap, a pawn into an emptied home), and a queen on its route may step back.

   The search must not credit the winner with moves the board does not give it. So the side that should win (the QBF's) is held to fewer moves than the board gives it, and the other side gets more:
   - the winner never waits or steps back, never stops on a guarded exit, never sends out a queen that carries nothing and blocks nothing, and picks its clause as its queen arrives;
   - the loser may wait and step back as often as it likes once a queen has left home, and its queens on their clause islands count for every clause of their literal.

   A side left without a move is scored as losing. Only the winner can be left so, which only makes its win harder: the loser may always wait once anything has left home, and with everything at home it can always send out a queen. So a win for the winner here is a win on the board.

   The searches take t = 2 and c = 1. The value of c should not matter: every attack ends, and every clock runs, with c moves that nothing can interrupt once begun, so a larger c delays every finish alike. For the tiny instance c = 5, the board's count, gives the same outcome (11 M positions, 3 minutes).
   - **The tiny instance:** White wins held to its strategy (1.5 M positions, 18 s). With no side held to a strategy, each allowed one wait and one step back, White still wins (36 M positions, 8 minutes).
   - **Every QBF ∃x₀ ∀y₀ φ** whose clauses each have one literal of x₀ and one of y₀ (15 of them): the side the QBF names wins, held to its strategy against everything the other may do (`node --max-old-space-size=9000 scripts/gadgets/gamerace.mjs --all`, an hour and a half). White's six wins take 1.5 to 4 M positions each, Black's nine 26 to 43 M.

9. **The winner's strategy, explicitly.** Item 8's search finds who wins the races, not how. `strategy` in [`gamerace.mjs`](../scripts/gadgets/gamerace.mjs) is the how: one move for the QBF's side in every position. `--strategy` checks it against every move the other side has. Call the strategy's side X and the other side Y. In order of priority, X:
   1. mates if it can: the clock's last tick, or the altar's last move;
   2. takes a queen of Y's that stands on an exit X's flip pawn guards. That costs X a move, and costs Y the move that put her there and her literal for good;
   3. runs its clock once it runs, and goes through the altar once its term is complete;
   4. goes on with its **target**, the term it attacked first, while that is faster than a clock or no clock can be had. The target's count r is c for the altar, t for each queen at home (t + 1 by the detour), and what each queen on its way still needs. Its moves come in this order:
      - a queen that a push of Y's has left on a guarded exit moves on;
      - the queens at home leave, set-state queens first, since each shuts Y's queen in from its exit. Among those, the one whose controller a term of Y's needs that holds or is under way goes first;
      - the queens on their way move on.

      X never switches to another term, however slow detours make the target. Once the target is no faster than a clock, or is shut in, X runs the clock instead. A shut-in queen's controller has a clock that nothing can take, since the queen that shut it in has left;
   5. with everything at home, attacks the first term that holds (r = L), which becomes its target. A slower attack would open a clock for Y that beats it;
   6. takes a clock queen of Y's that has just stepped onto E with X's queen at home (Q×E), or starts its clock in a controller whose other queen has left home, where nothing can take it;
   7. with everything still at home, pushes as the G₃ game's winning strategy does (`goodPush`): after the push Y's formula is false, and every reply of Y's either makes X's formula hold or leaves X winning again.

   The check found five holes, each a line in which Y beat an earlier version:
   - Y stopped a queen on a guarded exit, and X left her alone, so she carried a false literal at full speed (rule 2).
   - Y stepped onto E with X's queen still at home, and X attacked by a detour instead of taking her. Rule 6 now counts that capture as a clock, which an attack must beat.
   - In every false QBF, Black sent a queen out by eF, and White's push left her on the newly guarded exit. Black moved another queen and lost her. Such a queen now moves first (rule 4).
   - In the two-round QBF, after a₀ c₀ b₁ c₁, White attacked b₁ ∧ ¬c₀ ∧ ¬d₀ by a detour, L + 1 moves, straight from the push phase. Black's clock in the launch controller won by a move. White must push z instead (rules 5 and 7). QBFs with one variable a side have no such term.
   - In a random two-round QBF, Black's attack was under way when White's push turned one of its literals false. Black switched to a term just as fast, which still had two queens at home that White could shut in. White shut one in with a queen of its own attack and won. So X now keeps to its target (rule 4): a detour makes it slower, but each detour costs Y a push. A version that still switched terms but avoided such terms passed the same checks. Keeping to the target is simpler, and it turns the argument below into a count.

   **A cut.** Suppose Y is to move and no queen of Y's stands on a guarded exit. Suppose X's clock runs where nothing can take it, or X's queens carry its whole target, faster than a clock, none of them on a guarded exit. And suppose X needs fewer moves than Y could need unopposed. That count (`least`) treats a literal of Y's made false by X's variables as one that needs the detour, or as impossible. Then `beats` stops and counts the position as won. From there the strategy only ticks, moves its target on, goes through the altar, or takes a queen Y has just stopped on a guarded exit, and it never pushes again. Each other move of Y's gains Y at most one move, and a stop on a guarded exit gains nothing that survives the capture. Without the cut (`--nocut`) the checks agree, only more slowly.

   **Results.** The strategy wins against every deviation:
   - the tiny instance: 1392 positions; without the cut, 1.6 M with t = 2, 10.6 M with t = 3 and 46 M with t = 4;
   - every QBF with one variable a side (15): 50 K positions or fewer each; without the cut, 1 to 1.6 M (3 minutes in all);
   - the two-round QBF (90 K positions, a second) and the four-literal one (720 K, 15 s);
   - 300 random QBFs of one or two rounds (120 true), including the fifth hole's: a million positions or fewer each, 14 minutes in all (`--random=300 --seed=2`);
   - 12 random QBFs of up to three rounds (`--rounds=3 --seed=3`, 3 of them true): up to 23 M positions each, 54 minutes in all;
   - with t = 2, 3 and 4, and with c = 1 and 5 (the board's).

   `npm test` checks the tiny instance, the small QBFs and the two-round one. `npm run test:slow` checks the tiny instance and the small QBFs without the cut, the four-literal QBF, and the random QBF of the fifth hole.

   **Why it wins, for every QBF.** This is the argument the Lean proof has to carry out.
   - **Tempo.** Count both sides' moves from a position with X to move. X's m-th move comes before Y's m-th, so X wins if it mates by its move m while Y needs at least m moves. A route takes t moves, a detour t + 1, the altar c, and a clock L = kt + c, counting its step onto E. So a term that holds takes L moves, as many as a clock.
   - **What Y needs.** Y mates by its clock, L moves, or by a term: at least t moves for each of its k queens and c through the altar, L again. Every other move comes on top: a push, a wait or step back, a queen lost, a move of a queen its last term does not use. So from a position with everything at home, if Y makes p pushes and w other such moves, it needs at least L + p + w moves.
   - **The push phase.** While everything is at home, X pushes by the G₃ strategy. At each of Y's turns, no term of Y's holds, since X's push left Y's formula false. At each of X's turns, X's formula holds or X has a good push. That is the G₃ game's value: `encodeS_correct`, with `encodeNS_correct` and `encodeCopy_correct` for the terms the board uses. At the start no term holds, since each has a positive literal.
   - **Y leaves the push phase.** Suppose Y sends a queen out of controller i, or steps a clock queen onto E with X's queen still at home. X starts its clock where Y's queen left, or takes the queen on E and runs its own clock from there. Nothing can take X's clock there, and it mates on X's move L, one move later for each queen of Y's that X takes on a guarded exit. No term of Y's held, so each needs a push, a detour or a stop on a guarded exit, where X takes the queen. So Y, which moved first, needs at least L + 1 moves counting the one that left the push phase, plus one for each queen X takes. X mates first.
   - **X attacks.** When a term T holds at X's turn with everything at home, X attacks it (rule 5). T needs L moves, plus a detour for each push of Y's that turns false a literal of T whose queen is still at home, plus a move for each queen of Y's that X takes. Each of those is a push or a lost queen of Y's. So X needs at most L + p + w moves and Y at least that many, and X moves first, as long as T is not shut in.
     - A push that leaves a queen of X's on a guarded exit costs X nothing: she moves on, as T needs anyway.
     - Suppose Y steps a clock queen onto E with X's queen at home there, at its move m. Y's clock then mates on Y's move m + L − 1. By then X has made m moves, each a move of T or a capture, and T has gained a move for at most each push or stop among Y's first m − 1. So T needs fewer than L moves more, and X ignores her.
     - If every move of Y's so far was a push against T or a stop, T may be no faster than a clock. X then runs the clock, which is no slower.

     Counting move by move, as the cut does, falls short here. A push of Y's can bring Y's term a move nearer and cost X a detour at once, a swing of two moves. Counted from the start of the attack, the push is a move Y's term did not need, so it costs Y a move as well. This is also why X keeps to T: the count starts from a position with everything at home, and a term X switched to later would not.
   - **Blocking.** Y shuts in a queen of T only by sending out its own queen first from a set controller of T where X's queen is still at home. If Y does so at its move b, X runs its clock from there, where nothing can take it, and mates on its move b + L (one later for each queen it takes). Y mates before that only if it needs at most b + L − 1 moves: p + w ≤ b − 1, with the block a move of the term Y mates with.

     X's queens that can be shut in leave first, one a move. T starts with at most two, its set-state literals. A push of Y's can add one: a literal ¬u of T whose queen is still at home, now leaving by the detour. X launches it at once, unless that move goes to taking a stopped queen, or to moving on a queen that a push left on a guarded exit. But a move of Y's that causes either of those adds no new queen to shut in. So after X's first move such a queen is still at home only if T had two set-state literals, and only while every move of Y's has been a push or a stop. Y can then block at move b only with p + w = b − 1, and with its term needing exactly L moves besides:
     - With stops alone (p = 0), Y's term held at X's first move. The block is at T's second set-state controller. Every term of Y's that holds then contains u, Y's last push, positively, and meets T's set-state literals in u's variable alone (see "The encoding"). X's first launch is from u's controller, since that queen is the one a term of Y's that holds needs (rule 4). So the block is no move of Y's term.
     - With a push, T has two set-state literals and also a literal ¬u for a variable u that Y can still push. Among the terms X attacks first, only Black's clause terms with a Black literal (z ∧ ¬a_j ∧ c_i, and so on) have both. Black attacks one only when the end term z ∧ ¬a_{n−1} ∧ ¬b_{n−1} does not hold, since that one comes first. So White has set every round, in order, and then z, and Black has set every round before White's next. Then every term of White's needs a detour, or a queen that only a guarded exit lets out, since each has ¬c_i ∧ ¬d_i for some round i, or c_i ∧ d_i. That is more than L moves besides.
   - **The encoding.** X's pushes keep G₃'s order: White sets one variable each round, in order, then z, and Black one each round, after White's. Anything else makes a term of the other side's hold, which `goodPush` never does. In that order X's own push never makes X's formula hold: a term of White's with a_{i+1}, b_{i+1} or z needs a round of Black's still unset, and one of Black's with c_i or d_i needs White's round i unset, or z set. So X attacks right after a push u of Y's, and T contains u positively. That push either breaks the order or is White's z. A term has at most two positive literals (`specOf` refuses more), and only these T have two:
     - for White, c_i ∧ d_i ∧ ¬K′: Black set round i both ways. Black's terms that hold contain u. c_i ∧ ¬a_i ∧ ¬b_i and d_i ∧ ¬a_i ∧ ¬b_i are false, since White set round i first. So they are clause terms z ∧ (White's falsifiers) ∧ u, with no other Black variable;
     - for Black, a_i ∧ b_i ∧ ¬K (White set round i both ways), or a clause term after White's z (the case above). White's terms with a_i, b_i or z positively are a_i ∧ ¬c_{i−1} ∧ ¬d_{i−1}, the same with b_i, and z ∧ ¬c_{n−1} ∧ ¬d_{n−1}. All are false, since Black set each round before White set the next, or z.

     Every other term X attacks first has one set-state literal, which X launches first, so nothing of T can be shut in.

   **The count, checked.** `--audit` checks the argument as an invariant of the position at each of Y's turns, phase by phase. The phases are the outline of the proof in Lean:
   - **push:** everything is at home. No term of Y's holds, and each push of Y's leaves X's formula holding or X winning the G₃ game;
   - **stopped:** everything is at home but queens of Y's that X took on guarded exits. Every term of Y's needs L + 1 moves or more, and X has a clock that nothing can take where it took a queen;
   - **attack:** X's target can still be carried, in r < L moves, and Y needs more than r (`least`, where a push of Y's that would cost X a detour counts as free, since it costs each side a move). None of the target's queens stands on a guarded exit. At most one of its queens at home can be shut in. If one can, Y has gained nothing yet (it needs L moves or more), still needs L after shutting her in, and one of the blocking argument's two cases holds: (a) no push of Y's is free, and every term of Y's with her variable positively needs L + 1; or (b) every term of Y's needs L + 1 even with every push free;
   - **clock:** X's clock runs where nothing can take it, and Y needs more moves than it does.

   It holds at every position a check reaches: 658 for the tiny instance (456 K without the cut), 39.6 K for the two-round QBF, 295 K for the four-literal one, 660 to 1,300 for each QBF with one variable a side, and 19 M for the 300 random QBFs. A queen that Y could shut in comes up at 4 of the tiny instance's positions, 160 of the two-round QBF's and of the four-literal one's, and 16 K of the random QBFs'. Both cases are needed: (a) alone covers 364 of those, (b) alone 438. At many positions the count holds by a single move (two thirds of the tiny instance's, a tenth of the random QBFs'), so it is exact, not loose.

   **In Lean.** [`Race.lean`](../lean/LatticeChess/Race.lean) defines the race game as `gamerace.mjs` plays it: a `Spec` (the controllers, who owns each, the two attacks' terms, the clocks), the positions, every move of either side (`Spec.moves`), mate, and the strategy (`Spec.sigma`) with G₃'s good pushes (`Spec.goodPush`). `npm run racecheck` compares the two on positions from plays of the strategy against random moves, on the instances above and a few random QBFs (`export-racecheck.mjs` writes them, `RaceCheck.lean` checks them): 65 K positions in 5 seconds, and 537 K with `--plays=2000`. At every one they give the same moves, to the same positions, and the same move of the strategy's. Every kind of move comes up, and every rule of the strategy's. The proof is done, for every QBF. [`RaceMoves.lean`](../lean/LatticeChess/RaceMoves.lean) gives every move exactly (`Spec.Mv`) and the strategy's choice in each case. [`RaceLeast.lean`](../lean/LatticeChess/RaceLeast.lean) defines the count (`NeedsGE`) and proves that a move lowers its mover's by at most one, but for a stop on a guarded exit (`needs_step`). [`RaceClock.lean`](../lean/LatticeChess/RaceClock.lean) proves the last phase: a clock that nothing can take wins (`clock_wins`). [`RacePlan.lean`](../lean/LatticeChess/RacePlan.lean) puts the plan for X's target in closed form and follows it a move at a time, and [`RaceAttack.lean`](../lean/LatticeChess/RaceAttack.lean) proves the attack phase, for every spec whose terms name each controller once and that gives X a clock at each pushable controller (`Hyp`). From the attack's invariant (`AttackInv`, with cases (a) and (b) as `BlockData`), X mates whatever Y does (`attack_wins`): it takes each queen of Y's stopped on a guarded exit, runs its clock where Y shuts in a queen of the target, and otherwise plays the target's next move, or a clock once the target needs all L moves. Each move of Y's and the answer lower the moves the target still needs plus Y's unset variables plus Y's queens, so the attack ends. [`RacePush.lean`](../lean/LatticeChess/RacePush.lean) proves the push and stopped phases. With everything at home (`HomeInv`), each term of Y's needs L + 1 moves or more (`TermsGE`: the count without the clock, which is L there). In the push phase (`PushInv`), X answers a push of Y's by attacking the first term of its own that holds, whose plan then needs L − 1 moves, or else by G₃'s good push (`push_reply`); a stop on a guarded exit by taking the queen, which starts the stopped phase (`StopInv`); any other launch by a clock where the queen left; and a clock by taking the queen on E. In the stopped phase, X has a clock where it took a queen, and plays it unless it can take another. Neither phase gives Y a mate, and X mates within 2L moves plus the unset pawns plus the controllers (`push_wins`), or within L plus Y's queens on the board (`stopped_wins`). The proof needs a little more of the spec (`HypP`: the altar takes a move, terms have k literals, X's terms name its own controllers only positively, X has a clock at each of its controllers), and takes two facts as hypotheses. [`RaceQBF.lean`](../lean/LatticeChess/RaceQBF.lean) gives them for the race game of a QBF (`specOf`, [`RaceSpec.lean`](../lean/LatticeChess/RaceSpec.lean), which `racecheck` compares with `instance.mjs`'s too). The spec meets `Hyp` and `HypP`. The G₃ game on the pawns is `G3.lean`'s set-only game on `encodeN`, so the QBF's side wins it from the start. At Y's turn the pawns are one of `G3.lean`'s canonical states, which each round keeps, since any other push makes a term of Y's hold (`Reach`, `hreach`). And where Y's push makes a term of X's hold, one other queen of X's target at most can be shut in, and harmlessly (`StartOK`, `hstart`): a target names two controllers positively at most; if it is c_i ∧ d_i ∧ ¬K′ or a_i ∧ b_i ∧ ¬K, no term of Y's that holds needs the second queen's controller, since it would have held before Y's push or needs the first's too, which X sends out first (case (a)); if it is one of Black's clause terms with a literal of Black's, it is the first of Black's terms to hold only once White has ended after all rounds (Black's end term comes first), and then every term of White's has a false literal of Black's (case (b)). So from the start X mates first, whatever Y does, within 2L moves plus twice the controllers (`race_true`, `race_false`), and for every QBF once `copyCNF` has given each clause one literal of Black's at most (`race_wins`).

The engine cannot solve a board this size, but items 5 to 7 check every part in place, the intended lines play out to mate, item 8 plays the whole game as races, and item 9 gives the winner's strategy in those races. What is left:
- **every deviation, for every QBF.** That the QBF's side wins the races for every QBF is proved (item 9, `race_wins`). What remains to be proved rather than searched is that the race model's moves are all the board gives either side: the gadgets' checks, made general in the board's size (the padding theorem carries a gadget checked on a small board to every bigger one);
- **the fifty-move padding** (step 4) over the whole position.

**An engine for the whole board.** The engine cannot even load a board this size. It sets itself up for each board size with its whole roster and a hash key for every square and kind of piece (472 kinds at 1400 × 1400), and it runs out of memory at 700 × 700. [`fastboard.mjs`](../scripts/gadgets/fastboard.mjs) plays by the same rules without that setup:
- it takes each piece's moves from the engine's own definitions, so a knight is a bounded knightrider on large boards, and a promotion offers the engine's choices;
- the walls are frozen, so a board is loaded as one it has seen plus the squares that differ;
- only pieces that look at a changed square, and the pieces that could move on the board it has seen, can have moves;
- a search keeps each position as its differences from where it started (`track` in controller.mjs). It keys its memo and loads each position by those alone, without reading 2644-square rows. It tests for check only the moves it will try (`legal` with a filter). This makes a clause's fight on the four-literal instance take about a minute instead of 23.

`load` in `race.mjs`, which every gadget check uses, takes its engine from `LATTICE_ENGINE`: `real` (the default), `fast`, or `check`, which runs both and fails wherever their moves, checks or outcomes differ. Every check in `npm run test:all` agrees in `check` mode. So do random positions with long pawn pushes, en passant and promotions, compared at every move (`crossCheckFast`, in `npm test`). With `fast`, `npm test` takes 30 seconds instead of 65.

## Next steps

1. Rebuild the controller from guarded segments (above):
   - Q sits in White's wall, with a hostile file up to its exits;
   - C sits in Black's wall;
   - the clock square lies on the seam between the walls.

   What is left to design is the core around the flip pawn and the exits, and the junction at the clock square. Black's controllers are the mirror image (`mirror` in `controller.mjs`: rotate the board and swap colours, checked with the engine). ~~Black's last two need a second exit for the same-coloured queen~~: not since the end term names x_{n−1} (see "Which exits `encode` needs").

   In the global layout above, Q leaves upward and C downward. So C sits on a diagonal above the flip pawn and slides down through p0 once the pawn has pushed (`controller_layouts.py --down`). Under the rules of "Layouts", only compact layouts survive (2 with three stops, 16 with five), and z3 finds no walls for the four tried. The rule that bites is the capture rule on the queens' own lines.

   A queen that stops on its own line to its exits has only wasted a tempo: leaving home has let the other queen onto the clock square. `--ownline` exempts those squares, as long as from there the queen can only move along its line or lose itself, and the other queen is free to start its clock. With that, 26 to 86 layouts survive, including spread-out ones where C sits far up its diagonal and the clock square lies away from the exits. That is what channel isolation needed. But z3 finds no walls for any of them, on 15 × 15 or 21 × 21, and the cores show why C cannot come down a diagonal or along p0's rank:
   - down a diagonal (`--down`): C's last square before p0 sits beside p1, which is empty before the push, and C can step onto p1 from there. Nothing can guard p1: a black pawn above C's square would push into C's line;
   - along p0's rank (`--side`): from its own line C can take the black pawns below the line, and nothing defends them, since their defenders would stand on the line (z3: unsat with that rule alone).

   So C comes up the file onto p0, as in `CONTROLLER_ROWS`, and turns there. That still fits the global layout: from p0, C can leave down a diagonal. What remains is the old problem, channel isolation. `merged_controller.py --runs K` now checks channels the new way: each leaves its exit in a straight run, and only its first stop must be safe, also from the queen released onto the clock square.

   With runs, isolation is solved for the original layout. `--global` asks for the directions of the global layout: Q's channels and Black's clock go up, C's channel and White's clock go down. With `1,-3 0,-1 2,-3 --relaxed --captures --runs 5 --global`, z3 finds a 15 × 15 controller, `CONTROLLER_GLOBAL_ROWS` in [`controller.mjs`](../scripts/gadgets/controller.mjs). The engine (`checkControllerGlobal`, in `npm test`) confirms every scenario of the merged controller, and finds a first stop for each channel:
   - Q's not-v channel leaves eF up a diagonal, and its v channel leaves eT up the next diagonal;
   - C leaves p0 down a diagonal;
   - White's clock leaves E downward, Black's upward;
   - the detour: from a v stop, one move more reaches a not-v stop.

   Every stop is safe also from the queen released onto the clock square. Two things remain:
   - the stray squares where a capture can be answered (now six per state). The race argument under "Crossings" covers them: a stray queen has left home, so it is inside a race;
   - the channels' later course: each first stop must lead on, through guarded segments, to its crossing region, its altar or the enemy king.

   Another way to open C's exit would be to let the push shield it instead of uncovering it. A black piece's line through p1 guards C's exit while the pawn stands on p0; once the pawn stands on p1, the exit is safe.
2. ~~Prove the lemma that `encode`'s games keep their value when variables can only be set.~~ Done: `encodeS_correct` in `G3.lean`.
3. Build the rest of the machine gadget by gadget with the z3 tool, checking each with the engine:
   - literal channels with one-way switches (the switch is already proved);
   - term channels with crossings: done as a region (`buildGrid`, see "Crossings"). Still open: joining it to the controllers and the altars, the mirror region for White's queens, and backlash (a white queen that enters Black's corridors can stop on some of their stops);
   - altars: one rook each, done as a gadget (`ALTAR_ROWS`, see "Altars"), with delay lines of every length from 3 (`delay.mjs`) and the coup-de-grace channel that ends in mate (`MATE_ROWS`); the three together are engine-checked end to end (`attack.mjs`). The next step is joining them to the crossing region. A clause diagonal cannot leave the checkerboard, so the plan is to swap roles (see "Altars"):
     - a region generator with literal diagonals, clause files that run on up into White's wall, and the other files capped where needed. `buildGrid` freezes only with a file every six columns across the board and diagonals about 15 apart (N = 48 with diagonals 33, 18 and 3 checks clean), so the generator should build on it rather than edit its output;
     - ~~the file altar checked inside a region~~ done for one literal diagonal (`fileclause.mjs`): three queens waiting on the clause file get through, and four through the four-queen altar, while White has 2 moves elsewhere. Still open: the queens arriving from their islands on several literal diagonals, and the exit's way on to a delay line and the coup-de-grace channel;
     - ~~a lemma that removing "x_i set both ways" from `encode`'s games keeps their value~~ done: `encodeP_correct` in `G3Pairs.lean`. Every term then has at least three literals (`encodeP_terms_long`), so every file altar takes three queens or more. ~~The controllers must make those moves impossible~~: a constant controller gives those terms a third literal instead (see "Two-literal terms"). z3 finds no walls for the one-way controller that would make the moves impossible.
4. Keep each deviation a small local fact where possible. Where only a race can settle it, use race lemmas like `RaceFamily.lean`.
