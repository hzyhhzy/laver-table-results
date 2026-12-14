# Well-ordering of iBLP through 030 · [中文版](README.zh-CN.md)

[Back to 030](../README.md) · [Kernel replay log](verification.txt) · [Optional DEN2 checks](tests/README.zh-CN.md)

The main file [IBLP030.lean](IBLP030.lean) is self-contained apart from `Std` in Lean 4.33.1. It formalizes standard diagrams, their comparison keys and expansion from `Limit`. It proves well-ordering through the six-row diagram $D=I[0][3][0]$. No large-cardinal hypothesis occurs in the theorem statements or the list of axioms.

[Successor.lean](Successor.lean#L44) imports this result. The inclusion of the open initial segment into the closed one preserves and reflects the order, and its image omits exactly the greatest element. The proof also rules out any strictly increasing map in the reverse direction.

## Verification

From this directory, check the main theorem alone with

```sh
lean -j1 -M4096 -DwarningAsError=true IBLP030.lean
```

For both files, their axiom reports and a fresh kernel replay, run

```sh
python verify.py
```

An optional argument gives the path to `lean` or `lean.exe`. The matching `leanchecker` must be in the same directory as the executable. The script copies both sources into an empty directory, sets `LEAN_PATH`, compiles them in order and checks 22 axiom reports in the main file and one in the corollary. It then runs `leanchecker --fresh --verbose Successor`, which also replays the imported proof and standard library.

The reported dependencies are confined to `propext`, `Classical.choice` and `Quot.sound`. Inspect the [theorem statements](verification.txt) as well as their axioms. A premise supplied as an argument would be visible in the type.

## Reading the proof

The concluding theorems are in `IBLP.WF030`. A standard diagram comes from a nonempty finite sequence of operations. Keys use lexicographic order on lists of lists of natural numbers.

| Source | What it establishes |
|---|---|
| [Operation and root](IBLP030.lean#L155) | Index conventions and the six-row diagram $D$. |
| [Child and Sound](IBLP030.lean#L3086) | Every index is allowed at a nonempty table. A certificate includes the legality of every step and certificates for all children. |
| [World](IBLP030.lean#L3198) and [Defense](IBLP030.lean#L4838) | Inductive trees provide well-founded positions. Reflection supplies the responses needed to transport a certificate through a copy. |
| [Winning](IBLP030.lean#L7504), [Grow](IBLP030.lean#L12888) and [Survey](IBLP030.lean#L13428) | The argument tracks the full table, including stars, newly inserted rows and their boundaries. |
| [Root](IBLP030.lean#L14313) and [Order](IBLP030.lean#L14620) | All expansions of $D$ are covered. A nonempty descent between reachable diagrams is equivalent to strict comparison of their keys. |
| [Initial segment](IBLP030.lean#L15126) and [display convention](IBLP030.lean#L15175) | All standard diagrams through $D$ are reachable from $D$. The comparison keys agree with the displayed row convention. |
| [Conclusions](IBLP030.lean#L15277) | `iblp030`, `iblp030_strict`, `leastStandard030`, `unique030`, `noInfiniteDescending030` and `finiteTermination030`. |
| [Strict comparison](Successor.lean#L44) | `successor030` identifies the closed order as the successor of the open order. |

The termination theorem quantifies over every function `Nat → Nat`. It has no bound or computability premise on the indices. The proof uses the mathematical operations and does not formalize the browser or TypeScript runtime. An optional [test suite](tests/README.zh-CN.md) separately compares 1,172 outputs and their keys with a pinned DEN2 implementation. None of the proof terms use those data.
