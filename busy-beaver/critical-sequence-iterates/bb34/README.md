# BB(34) exceeds the 125th iterate of $q$ at 5 · [中文版](README.zh-CN.md)

Under I3, the following bound comes from a 34-state, two-symbol Turing machine started on a blank tape.

```math
BB(34)>\#\{i\in\omega\mid\gamma_i\le\kappa_{128}\}=q^{\circ125}(5).
```

Here $q(a)$ is the least order at which the first row of the ordinary Laver table reaches period $2^a$. The superscript counts applications of $q$. The arithmetic bound already holds whenever this finite chain of thresholds exists. A 128-huge cardinal suffices by the level-by-level result of Dougherty and Jech. Under I3, with $\gamma_0$ the first generated critical point, the count includes $\kappa_{128}$ itself. [Thresholds and critical-point indices](../README.md#why-the-critical-point-count-ends-in-minus-one) · [Dougherty–Jech, §9, p. 33](https://arxiv.org/pdf/math/9209202#page=33)

[34-state transition table](transitions.txt) · [Arithmetic state map](roles.json) · [Verifier](../verify.py) · [The $34+n$ family](../family/README.md)

## Why seven squarings suffice

Put $E_0=1$, $E_{s+1}=q(E_s)$. The first three steps give $E_3=5$. A trial starts from a positive even $p$ and applies the same operation seven times. For $x>0$ this operation is $T(x)=Z(x+1,x+1)$, where $Z$ is the terminating unary-stack evaluation of a finite Laver product. Set $T(0)=0$. In a table of width $W\ge p+2$ write $F$ for left multiplication by $W-p-1$, using $W$ to represent zero. Then $T^{\circ d}(p)=W-F^{\circ 2^d}(1)$.

The first successful even input for $d$ squarings is $p=W-2$ at width $W=2^{E_{2^d}}$, and its return value is $W/2$. This follows by testing every smaller even input in that same finite table. For seven squarings, $2^7=128$ and $E_{128}=q^{\circ125}(5)$. [Proof of the first-success formula](../README.md#what-the-machine-tests) · [Unary arithmetic](../../q5-27/proof.md)

## How the table implements the trials

A trial has logical tape $1^p\,0^9\,1^p\,00\,1$. The left run holds the argument. The right run saves it for the next trial, and the last 1 marks the end. Each positive square advances the right edge of the active run by one cell. After the seventh positive square the controller looks across two zeros and sees the first two 1s of the saved run. A zero result pops to the saved run, so the same probe sees the final marker followed by a blank and requests another trial. Genuine arguments within the arithmetic stack obey the same pop invariant as in the 32-state and 33-state machines. [Stack and copier invariants](../README.md#how-the-two-tapes-run-the-test)

To see how the machine tries every even $p$, let $b$ be the saved length on entry to preparation. The controller forms a source with $b+3$ ones, a middle run of length 2 and a right copy already containing one bit. The seeded copier leaves runs of lengths $b+4,3,b+4$. Erasing the middle and the two nearest bits of each outer run leaves two runs of length $b+2$. The erased bits and the two original separators give exactly $2+1+3+1+2=9$ consecutive zeros. The blank entry writes 110 and begins preparation with $b=0$. Thus the inputs are $2,4,6,\ldots$.

The three copier exits can be checked on the actual instructions. A middle run of length 1 prepares a square by changing 010 to 101. A middle run of length 3 prepares a trial. An ordinary stack push has middle length at least 4 and resumes the counter after the first four bits, whose counted form is 0001. The modified arithmetic path from state 19 visits states $19,20,32,8,14$ at head positions $0,-1,0,-1,-2$. It changes the two cells at $-1,0$ from 00 to 01, exactly the write and exit needed by the copier. The verifier checks the exits with arbitrary tape contents outside each listed window. [Window checks](../verify.py) · [State numbers](roles.json)

On success the return run has $W/2$ ones and the saved run has $W-2$. The final marker survives. The halt writes two ones in the gap and erases the first saved bit. The exact final population is therefore $W/2+(W-2)+1+2-1=3W/2$. Each step from a blank tape adds at most one 1, giving the strict step bound above.

## Check the machine

From the repository root, run

~~~console
python -B busy-beaver/critical-sequence-iterates/verify.py bb34
~~~

State 1 starts on a blank two-way tape and state 0 halts. The two instructions per row apply to symbols 0 and 1 in that order. The first five trial inputs $2,4,6,8,10$ reach the first-square entry after **109, 347, 737, 3,277 and 4,083** steps. The verifier checks these blank-tape checkpoints, the controller windows, and the squaring identity in forward tables through width 128. The proof above handles arbitrary widths.
