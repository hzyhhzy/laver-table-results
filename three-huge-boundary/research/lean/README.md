# Reconstructing the Lean sources · [中文版](README.zh-CN.md)

[Research overview](../README.md) · [Index](../INDEX.md) · [Release verification](../../VERIFICATION.md)

The [published theorem](../../lean/Boundary.lean) has a separate project and source manifest. This folder preserves material used in the intermediate arguments. Some experiments changed the definitions of identically named modules. Use the snapshot name to select the right version. A link in a note can point to any directory in this repository when the source is identical.

## Quick start

Run these commands from the repository root with Python 3.10 or later. The first command checks each local import closure against its recorded count and SHA-256 digest. The second creates a separate Lake project for the three late entries. Choose a destination that does not exist yet.

~~~sh
python -B three-huge-boundary/research/lean/restore.py
python -B three-huge-boundary/research/lean/restore.py roof --root JumpEnd --root TileBraid --root NormalizeFive --dest ../laver-notes
cd ../laver-notes
lake exe cache get
lake build Notebook
lake env lean --run InspectLate.lean
lake env leanchecker --fresh -v Notebook
~~~

When all three entries are included, the tool also writes `localmodules.txt` and copies the [dependency checker](InspectLate.lean). The last two commands audit dependencies and replay the compiled proof in a fresh kernel environment. Skip `InspectLate.lean` for a single entry. A full build and replay can take several hours.

The Python commands do not run Lean or download anything. The generated project uses the [release toolchain](../../lean/lean-toolchain) and [pinned mathlib](../../lean/lakefile.toml). Omit the repeated `--root` arguments to reconstruct the union of the recorded entry points for the selected snapshot. To examine a single dependency, any module in the closure can also serve as a root.

| Snapshot | Local modules | Main use |
| --- | ---: | --- |
| `roof` | 738 | Late proof-length and row arguments, including notes 43, 45, 47 and 48 |
| `fine` | 691 | Row comparisons, translations, early diagram refinements |
| `split` | 492 | Separating the two jumps in note 30 |
| `narrow` | 224 | The public window and interpolation in notes 12–13 |
| `t3` | 264 | Early six-edge diagrams |
| `q17-obstruction` | 589 | Earlier proof under 4-huge |
| `q17-finite` | 573 | Finite version for the seventeenth threshold |
| `diagonal` | 148 | Bit stretching and the finite diagonal estimate |
| `measure` | 59 | Auxiliary long line used in the first note |

## What was checked

[restore.py](restore.py) looks up each module in [catalog.json](catalog.json), applying the snapshot's replacements first, then the shared entries, then the adjacent release sources. It hashes each UTF-8 source with LF endings, then hashes the sorted list of module names and digests. The check detects changes to the underlying sources. Only local modules count toward the totals. The directories are a storage layout, so copying just one of them will omit dependencies.

The shared sources come from [commit e293216](https://github.com/hzyhhzy/laver-table-results/tree/e293216d0d51591e1c216c9f0b91136f2c52d212). This identifies the versions to compare if the release files change later.

The combination of [JumpEnd](roof/JumpEnd.lean), [NormalizeFive](roof/NormalizeFive.lean) and [TileBraid](roof/TileBraid.lean) uses 692 distinct local modules. At archival time these sources matched the checked build inputs. Importing the three entries together and running `#print axioms` on the four named theorems gave [these results](../records/late-entries.txt). [JumpEnd](../records/replayJumpEnd.log) also has its own earlier independent kernel replay. Other records refer only to the named entries at the time of the experiments. A source digest check alone does not check a proof.

The [dependency audit](../records/late-audit.txt) of these three modules and their imports traversed the types and bodies of 47,690 local theorems and found no local axioms. Together, the four named theorems used 60,472 declarations, with only `propext`, `Classical.choice` and `Quot.sound` as axioms.

The [fresh kernel replay](../records/replayNotebook.log) of the three entries together in `Notebook` passed in 4,247.3 seconds. It used previously compiled objects matched against the restored sources.

For the three main results, follow the [release checks](../../VERIFICATION.md). The numbered drafts and scripts are outside that audit. Source credits, [NOTICE](../../lean/Q5Bounds/Foundation/NOTICE) and [LICENSE](../../lean/Q5Bounds/Foundation/LICENSE) follow the shared projects.
