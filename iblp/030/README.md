# iBLP at 030 and third-order arithmetic · [中文版](README.zh-CN.md)

[IBLP research guide](../README.md) · [Paper in Chinese, 65 pages](paper/IBLP-030-Z3-equality.zh-CN.pdf) · [Chapters](paper/README.md) · [Lean verification](lean/README.md)

Let $D=I[0][3][0]$. Here $I$ denotes `Limit` in [Notation Explorer Rewritten](https://smilelee-lyx.github.io/ne-rewritten/), and the brackets follow the [DEN2 `op seq` convention](https://github.com/SmileLee-lyx/ne-rewritten/blob/54c52155ffce858a5752fa25a839e857b529e3ea/src/notations/DEN/DEN2.ts). The six-row diagram $D$ is called $R$ in the parent directory. Here $|D|$ denotes the **order type of the standard diagrams strictly below $D$**. We use “height” for the row count.

| Result | Proof and scope |
|---|---|
| $\lvert D\rvert=\lvert Z_3\rvert_{\mathrm{WO}}$ | [Paper proof](paper/IBLP-030-Z3-equality.zh-CN.pdf). The manuscript awaits independent review. Neither direction of the equality has been fully formalized. |
| Both the open and the closed initial segments at $D$ are well-ordered. | [`IBLP030.lean`](lean/IBLP030.lean#L15277) proves this in Lean 4.33.1 without large-cardinal hypotheses. Expansion indices may follow any sequence of natural numbers. |
| The closed order adds exactly one greatest element and cannot embed back into the open order. | [`successor030`](lean/Successor.lean#L44) proves the strict comparison. |

## The paper argument

$Z_3$ is classical third-order arithmetic with numbers, sets of numbers and sets of sets of numbers. It includes extensionality, number induction and full comprehension with parameters, without choice. The paper takes $|T|_{\mathrm{WO}}$ to be the supremum of the order types of primitive recursive linear orders that $T$ proves to be well-orders. Primitive recursive subdomains are allowed.

- **Upper bound.** For each externally fixed $k$, [Chapter 5](paper/05-upper.zh-CN.md) obtains a proof in $Z_3$ that the Kleene–Brouwer order on expansion histories from $D[k]$ is a well-order. Taking the supremum does not require a single proof in $Z_3$ for all $k$.
- **Lower bound.** For each fixed $r\ge 1$, [Chapter 8](paper/08-lower.zh-CN.md) interprets well-order proofs in $\Pi^2_r\text{-}\mathrm{CA}_0$ by finite refutation trees running below $D[r+7]$. Each $Z_3$ proof uses only finitely many instances of comprehension. [Chapter 9](paper/09-equality.zh-CN.md) takes the supremum over the fragments and combines the bounds.

## Why the comparison with Lean is strict

[`initial030`](lean/IBLP030.lean#L15140) identifies all standard diagrams through $D$ with those reachable from $D$, including $D$ itself. [`successor030`](lean/Successor.lean#L44) shows that the inclusion of the open order misses exactly the last point. A strictly increasing map in the reverse direction would compose with the inclusion to give a self-map moving $D$ down, contradicting well-founded induction.

Lean therefore proves a concrete well-order of type $|D|+1$. Writing $\lvert\mathrm{Lean}\rvert_{\mathrm{WO}}$ externally for the supremum over effective presentations provably well-ordered in Lean gives

$$
  |D| < |D|+1 \le \lvert\mathrm{Lean}\rvert_{\mathrm{WO}}.
$$

For the primitive recursive convention in the paper, attach a finite computation record to a finite sequence of operations from $D$, allowing the empty sequence. Checking all intermediate tables and steps is primitive recursive. Keep the least valid code for each final diagram by checking only smaller codes. Compare the retained codes by the row keys of their final diagrams. Every reachable diagram has a record and [`unique030`](lean/IBLP030.lean#L15299) gives uniqueness at equal keys, so this presents the same order.

The coding argument and the supremum over proofs are metamathematical. The Lean files prove well-ordering and the strict comparison on diagrams. They do not define the proof-theoretic ordinal of Lean or use the paper's equality with $|Z_3|_{\mathrm{WO}}$.

## Reproduce the checks

With [Lean 4.33.1](lean/lean-toolchain) installed, run from this directory

```sh
cd lean
python verify.py
```

The script compiles both modules in an empty directory, checks 23 axiom reports, then replays `Successor` and all its imports in a fresh kernel environment. The main file imports only `Std`. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. See the [verification log](lean/verification.txt), [proof guide](lean/README.md) and [optional numerical comparisons](lean/tests/README.zh-CN.md).
