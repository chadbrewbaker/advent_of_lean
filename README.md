# Advent of Lean

![The Advent Train: a steam engine pulls twelve numbered boxcars through a snowy night. Every car stands open, showing a crate, a jar of thunder, a pine tree, a parabola, a little microwave, a tiny grid of lights, a shovel, a letter tile, an ice cream cone, a little robot, a coffee cup and a box inside a box inside a box. Two elves wave from the snow.](images/advent-train.svg)

This repository contains Lean 4 and other supporting code for modeling the Advent of Code 2026
problems: a specification, proved-correct algorithms and lower bounds, proved roofline floors, and
fast C and assembly kernels for the Apple M2 Ultra and x86, measured against those floors.

## The Advent Train calendar

Each door retells one day's puzzle as a riddle in verse, with pictures. Click a door to open it.

| | | | |
|:-:|:-:|:-:|:-:|
| [**1**<br>The Dusty Shed](01/) | [**2**<br>The Thunder Farm](02/) | [**3**<br>The Foggy Forest](03/) | [**4**<br>The Perilous Pier](04/) |
| [**5**<br>The Fancy Microwave](05/) | [**6**<br>The Foggy Airfield](06/) | [**7**<br>The Lava Flows](07/) | [**8**<br>The Word Pass](08/) |
| [**9**<br>The Peaceful Parlor](09/) | [**10**<br>The Icy Expanse](10/) | [**11**<br>The Sprawling Warehouse](11/) | [**12**<br>The Unfathomable Workshop](12/) |

On GitHub, a door opens that day's folder. Its README starts with the riddle, followed by the Lean
model, the proofs and the performance work.

Every folder also has an **`index.html`**: the full chapter from *The Advent Train* as one
self-contained web page, with the riddle, the pictures and three folds of answers:

1. **Answers:** the riddle's solution.
2. **Advanced answers:** how much work the best possible method needs, counted on paper.
3. **Machine answers:** the fastest code we found for the Apple M2 Ultra and for x86, explained line
   by line, with tabs for each machine.

The root [`index.html`](index.html) is the same calendar as a clickable web page. Open it from a
clone, or turn on GitHub Pages for this repository to browse it online.

## Faster solutions welcome

[`bench/`](bench/) times any C (or assembly) solution of any day next to ours: add one file, run
`bash bench/run.sh`, and open a pull request if you beat the [leaderboard](bench/LEADERBOARD.md).
See [`bench/README.md`](bench/README.md).

*The Advent Train* and its illustrations are © 2026 Chad Brewbaker, for personal use only. The
official puzzles are at [adventofcode.com](https://adventofcode.com).
