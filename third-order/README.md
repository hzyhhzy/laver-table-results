# First-row periods and third-order arithmetic · [中文版](README.zh-CN.md)

Let $p_m$ be the least positive period of row 1 in the ordinary binary Laver table on $2^m$ elements. The main theorem is

$$
\boxed{Z_3\nvdash \forall x\in\mathbb N\;\exists m\in\mathbb N\;(p_m>x).}
$$

[Lean statement and arithmetic formula](lean/Unprovable.lean) · [Proof](proof.md) · [Repository overview](../README.md)

The proof uses the finite tables directly. It needs neither a large-cardinal hypothesis nor a calculation of the proof-theoretic ordinal of $Z_3$. The [earlier $Z_2$ proof](../first-row-unprovability/README.md) uses BMS and remains available separately.

## What Lean checks

- [`Z3.firstRow_unprovable`](lean/Unprovable.lean) proves `¬ Z3.Proves Z3.LT.unbounded`. The only numerical symbols in the sentence are ordinary arithmetic operations and comparisons. Its bounded quantifiers range over a table code and entries.
- [`Z3.LT.standard_meaning`](lean/Unprovable.lean) identifies the sentence in the standard model with the literal period condition. For each $x$ there must be a size $2^m$ and a table $T$ satisfying the defining equations, such that every positive $p$ with $T(1,p+b)=T(1,b)$ for all $b$ exceeds $x$. [Encoding and decoding](lean/Certificate.lean)
- [`Z3.Refute`](lean/Calculus.lean) is a finite classical tableau calculus. It has three sorts, full induction with parameters, comprehension of number sets and families of number sets for **all** formulas, and extensionality. The [term language](lean/Language.lean) and [equational arithmetic](lean/Arithmetic.lean) are explicit. No choice scheme is added to $Z_3$.

Lean proves a metamathematical statement about the absence of a finite derivation. The result concerns all periods together. It leaves open both the truth of unboundedness and the existence of a table with period 32.

## The contradiction in three steps

1. Assume a proof. Its standard interpretation supplies arbitrarily large periods. Compatible rows of the finite tables then give strictly increasing maps on the natural numbers, including a generator $j$ with $j(0)>0$. A table with first-row period greater than $2^x$ must have order $m>j(x)$.
2. Interpret the proof a second way, keeping track of numerical witnesses along finite chains of columns. In this interpretation $j$ is available as a lower bound on a witness. Full induction lets us replace any available increasing function $f$ by $D(f)(x)=f^{\circ x}(x)$.
3. The same finite tables give columns that rule out $D(D(j))$. The cost of representing the input and a path of any fixed length grows only linearly in the input when measured in iterates of $j$. The double iteration requires at least quadratically many.

[Full argument and source map](proof.md) · [Diagonal step](lean/Obstruction.lean) · [Finite tables to increasing maps](lean/Rows.lean)

## Reproduce the check

Use Python 3.9+ and Lean 4.33.1. From the repository root run

~~~sh
cd third-order/lean
python check.py --replay
~~~

The script takes the compiler from Elan or accepts `--lean-bin PATH` to a directory containing `lean` and `leanchecker`. It rebuilds the 33 local modules and eight [shared finite-table modules](../laver_table_lower_bounds/lean/LaverLowerBounds) in a fresh directory, sequentially. Only Lean's standard distribution is required. The optional `--replay` runs `leanchecker --fresh Unprovable` on the complete environment.

Both final axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. These belong to the Lean metatheory.
