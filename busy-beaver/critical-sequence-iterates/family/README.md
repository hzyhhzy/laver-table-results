# A $34+n$ state family for iterates of the Laver threshold · [中文版](README.zh-CN.md)

For every integer $n\ge0$, the generator produces a binary Turing machine with exactly $34+n$ working states. Under I3 it gives

```math
BB(34+n)>\#\{i\in\omega\mid\gamma_i\le\kappa_{2^{7+n}}\}
         =q^{\circ(2^{7+n}-3)}(5).
```

Here $q(a)$ is the first order at which the first row of the ordinary Laver table reaches period $2^a$. The superscript counts iterations starting from 5. For each fixed $n$, the arithmetic bound follows as soon as the indicated thresholds exist. Writing $m=2^{7+n}$, the existence of an $m$-huge cardinal suffices for that instance. In Dougherty and Jech’s notation the corresponding word is $u_m=L_1^{\circ m}(1)$. Their theorem makes this word nonzero in some finite table, which establishes the existence of $E_m$. I3 gives the whole family and its interpretation by critical points. [Level-by-level sufficient hypothesis, Dougherty–Jech §9](https://arxiv.org/pdf/math/9209202#page=33) · [Critical-point indexing](../README.md#why-the-critical-point-count-ends-in-minus-one)

| Extra states $n$ | Working states | Squarings per successful trial | Iterations of $q$ at 5 |
|---:|---:|---:|---:|
| 0 | 34 | 7 | 125 |
| 1 | 35 | 8 | 253 |
| 3 | 37 | 10 | 1,021 |
| 13 | 47 | 20 | 1,048,573 |

The row $n=3$ uses a fixed number of squarings. A [second 37-state machine](../bb37/README.md) keeps a counter on the tape and gives the stronger bound $BB(37)>q^{\circ q(5)}(5)$.

[Table generator](generate.py) · [Standalone BB(34) and its proof](../bb34/README.md) · [Base transition table](../bb34/transitions.txt)

## One extra state buys one more square

At $n=0$ use the base table verbatim. For $n>0$, insert a chain of states $A_1,\ldots,A_n$ and start in $A_1$. Each state writes 1 and moves right when it reads 0. It writes 0 and moves left when it reads 1. Both arms continue down the chain. At the end, the 0 arm enters old state 1 and the 1 arm enters old state 8. Redirect the target of **old state 34 on symbol 1** to $A_1$, retaining its write of 0 and move to the left. All other destinations in the old table follow their old labels. The generator numbers $A_i$ as $i$, old working state $s$ as $s+n$, and the external halt as 0.

On the blank tape, the chain writes $n$ ones ahead of the original initializer, so the first preparation starts with saved length $b=n$. On a retry the same chain encounters a run of ones and trims $n$ extra bits off the left copy. The redirected arm occurs once at the cut in trial preparation. Ordinary arithmetic, the square, the stop/retry decision and the blank entry bypass that arm. This can be checked on the base table using the finite controller windows. [Base-machine interfaces](../bb34/README.md#how-the-table-implements-the-trials) · [Transition checks](../verify.py)

After copying, the lengths are still $b+4,3,b+4$. The old cuts remove two bits from each outer run, and the chain removes $n$ further bits from the left one. The new active input, saved length and gap length are therefore

$$
p=b+2-n,\qquad b'=b+2=p+n,\qquad g=9+n.
$$

Since $b$ starts at $n$ and increases by two on each retry, the cuts always fit, and the inputs are $2,4,6,\ldots$ in order. The logical tape of each trial is $1^p\,0^{9+n}\,1^{p+n}\,00\,1$. Every positive square advances the active right edge by one cell. A gap of length $d+2$ gives exactly $d$ squarings, so here $d=7+n$.

Let $E_0=1$, $E_{s+1}=q(E_s)$ and $W=2^{E_m}$ with $m=2^d$. The general first-success lemma gives $p=W-2$ with return value $W/2$. The return run has $W/2$ bits, the saved run has $W-2+n$, and the final marker contributes one. The controller writes two ones in the gap and erases one saved bit, leaving exactly $3W/2+n$ ones on the tape. Since $E_3=5$, its step count exceeds $E_m=q^{\circ(m-3)}(5)$ as claimed. [Finite-table proof](../README.md#what-the-machine-tests)

## Generate and check

From the repository root, these commands print the full 47-state table and run the family checks, respectively.

~~~console
python -B busy-beaver/critical-sequence-iterates/family/generate.py 13
python -B busy-beaver/critical-sequence-iterates/verify.py family
~~~

The verifier checks the blank entry and controller windows for every $0\le n\le32$, replays five full trials from blank for $n=0,1,3,13,32$, and checks 4,680 squarings through depth 39 against independently generated finite tables of width at most 128. The tape invariant above proves the formula for every $n\ge0$.
