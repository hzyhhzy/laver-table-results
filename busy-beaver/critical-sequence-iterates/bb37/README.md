# A 37-state machine iterating $q$ more than $q(5)$ times · [中文版](README.zh-CN.md)

In the ordinary binary Laver tables, let $q(a)$ be the first order at which the first row has least positive period $2^a$. The table of order $e$ has $2^e$ elements. Write $q^{\circ t}(5)$ for the result of applying $q$ to 5 exactly $t$ times. For two symbols, $BB(s)$ is the maximum number of steps taken by a halting machine with $s$ working states started on a blank two-way tape.

**Theorem.** Put $Q=q(5)$, $d=2^{Q-1}-1$, $N=2^d-3$ and $e=q^{\circ N}(5)$. Whenever these finite iterates exist, the machine given here halts with exactly $2^e+2^{Q-1}-2$ ones. In particular, in ZFC + I3,

$$
\boxed{BB(37)>q^{\circ(2^{\,2^{Q-1}-1}-3)}(5)>q^{\circ Q}(5).}
$$

I3 implies that first-row periods are unbounded, so $q$ is total. Up to width 32 the first-row period is less than 32. Thus $Q\ge6$, which gives $N>Q$. Periods at most double from one order to the next, so $q$ is strictly increasing and $q(a)>a$ for positive $a$. In this convention $q(5)$ counts as the first iteration. [Biane, §7.2](https://www.mat.univie.ac.at/~slc/wpapers/s80biane.pdf#page=18) · [Projections and periods](https://arxiv.org/pdf/math/9209202#page=9)

[37-state transition table](transitions.txt) · [Standalone verifier](verify.py) · [34-state machine](../bb34/README.md)

## 1. Testing the count of successful squarings

At $n=3$, the [$34+n$ state family](../family/README.md) uses ten squarings per successful trial and gives 1,021 iterations of $q$. This machine uses the same finite-table operation $T$ and records how many consecutive squarings return positive values. For a positive even $p$, let $D(p)$ count the positive terms of $T(p),T^{\circ2}(p),\ldots$ before the first zero.

~~~text
p = 4
repeat:
    k = 2
    x = T(p)
    while x > 0:
        x = T(x)
        if x > 0:
            k = k + 2
    if T(T(k)) > 0:
        halt
    p = p + 2
~~~

The second test receives $k=2\max(1,D(p))$. Both tests use the same unary stack. The machine starts with none of $Q,d,N$ written on the tape.

## 2. The finite-table lemma

Set $Z(0,v)=v-1$. For $u>0$ and $v\ge2$, put $Z(u,v)=0$ if $v-1$ is a power of two. Otherwise put $Z(u,v)=Z(Z(u,v+1),u)$. Set $T(0)=0$ and $T(x)=Z(x+1,x+1)$ for positive even $x$. In a table of width $W=2^a$ use representatives $1,\ldots,W$, where $W$ represents zero. For $0<u<W$, $2\le v\le W+1$ and $C$ the least power of two at least $v-1$, we have

$$
Z(u,v)=W-\bigl((W-u)\star_W(C+1-v)\bigr),\qquad 0\le Z(u,v)<u.
$$

Induct lexicographically on $(u,C+1-v)$. The inner call decreases the second coordinate by one. Its result is less than $u$, so the outer call decreases the first coordinate. If the outer call has right operand 1, the inner result must be zero, giving $Z(0,1)=0$. This also proves termination on every finite input in the domain. [Full arithmetic induction](../../q5-27/proof.md)

Let $2\le x\le W-2$ be even, set $r=W-x-1$, and let $F=L_r$ denote left multiplication by $r$. The row period is a power of two at most $x+1$. Since $x+1$ is odd, the period divides the least power of two at least $x$. Hence in the preceding formula we can replace column $C-x$ by $W-x=F(1)$ and obtain

$$
T(x)=W-F^{\circ2}(1).
$$

**Strict descent.** The row $r$ is odd and $r<W-1$. Its first value $r+1$ is smaller than $W$, so its period is at least 2. Both the period and the column $r+1$ are even. This column cannot be the first in its period. The entries increase strictly within a period, so $F(r+1)>r+1$. Projection to width 2 shows that $T(x)$ is even. Thus $0\le T(x)<x$, and $D(p)$ is finite for every positive even $p$.

Put $E_0=1$ and $E_{s+1}=q(E_s)$, so $E_1=2$, $E_2=3$ and $E_3=5$. For any positive integer $a$ for which $E_{2^a}$ exists, set $V=2^{E_{2^a}}$. Then

$$
\min\{p\ge2\mid p\text{ even and }D(p)\ge a\}=V-2,\qquad
T^{\circ a}(V-2)=V/2,\qquad D(V-2)=a. \tag{1}
$$

The first two statements are the first-success lemma for a fixed number of squarings. To see why they hold, put $z_s=L_1^{\circ s}(1)$. If $z_s$ is first nonzero at order $b$, it equals half the width at that order and has 2-adic valuation $b-1$ at every later order by projection. Hence $1\star z_s$ first becomes nonzero when the first-row period reaches $2^b$, at order $q(b)$. Induction from $z_0=1$ gives $z_{2^a}=V/2$ at width $V$.

Left self-distributivity makes every left multiplication an endomorphism. Conversely, any endomorphism $H$ equals $L_{H(1)-1}$ since 1 generates the table, with row 0 read as row $V$. When $H(1)\ne V$ and $x=V-H(1)$ is even, the squaring identity gives $V-H^{\circ2}(1)=T(x)$. Starting with $F=L_r$ for $r=V-p-1$, we get $T^{\circ a}(p)=V-F^{\circ 2^a}(1)$. If an intermediate $H$ sends 1 to $V$, it is the constant-zero map, and the formula persists. Put $G=L_{r-1}$. Since $G(1)=r$ and $G$ preserves products, $G\circ L_1=F\circ G$. Thus

$$
F^{\circ 2^a}(r)=G(z_{2^a})=G(V/2).
$$

For $p<V-2$ we have $r>1$. The period of row $r-1$ divides $V/2$, so the right side is $V$. As $r$ is odd and row periods are powers of two, an endomorphism takes value zero at $r$ exactly when it does at 1. This rules out every smaller positive even input. At $p=V-2$ we have $r=1$, giving the return value $V/2$. The next application of $T$ returns zero because $V/2$ is a power of two. This proves the exact count in (1). [Fixed-depth proof](../README.md#what-the-machine-tests)

## 3. Locating the first halting trial

Apply (1) to the counter with $a=2$. Since $E_4=Q$, the smallest positive even counter that passes the test is

$$
k_{\ast}=2^Q-2=2d,\qquad T^{\circ2}(k_{\ast})=2^{Q-1}.
$$

Now apply (1) to the input with $a=d$ and put $W=2^{E_{2^d}}=2^e$. Every even trial with $4\le p<W-2$ has $D(p)<d$. Consequently $k<k_{\ast}$ and the counter test fails. At $p=W-2$, equation (1) gives $D(p)=d$, hence $k=k_{\ast}$ and the counter test succeeds. This also shows why starting at 4 safely skips 2.

The equality $D(W-2)=d$ is essential. A lower bound alone would allow the counter to overshoot its first successful input. The two uses of (1) avoid any monotonicity assumption on $D$ or $T$.

Under I3, $\kappa_s=\gamma_{E_s-1}$, so $e$ counts the generated critical points up to and including $\kappa_{2^d}$, where $d=2^{q(5)-1}-1$. [Critical points and table orders](../README.md#why-the-critical-point-count-ends-in-minus-one)

## 4. From the algorithm to 37 working states

Each row of the numerical table gives the state number and the instructions on symbols 0 and 1, in that order. The instruction **1L7** writes a 1, moves left and enters state 7. State 1 starts on a blank two-way tape. State 0 is the external halt. The only halting instruction is state 32 on 0.

The logical tape at the start of a trial is

$$
1^p\,0^4\,1^2\,0^4\,1^{p-1}.
$$

The runs hold the active value, the counter and the spare. The counter has positive even length and the spare has odd length. Preparation includes the first step of the first square. On entry to state 6 the last active bit has already been erased and the head is on its left neighbor. Each positive square advances the right edge of the active run by one cell. A zero return pops through empty fields to the nearest nonempty run. This lets the first two runs take their turns at the arithmetic stack and leaves the spare for a retry.

### 4.1 The shared arithmetic stack and the three copy exits

The physical states corresponding to the original unary evaluator $K_1,\ldots,K_{20}$ are, in order,

~~~text
30 10 9 4 20 3 11 2 5 19 29 27 17 6 12 18 28 8 16 7
~~~

A positive active value $u$ occupies $u$ ones. A pending argument $v$ occupies $v-1$ ones. After the power-of-two counter scans $t$ bits of a nonempty field, its word is $0^{h-1}1^{t-h+1}$ with $h=2^{1+\lfloor\log_2t\rfloor}-t$. A trailing run of length one detects a power of two and causes both operands to be erased. Otherwise the machine restores the field and calls the copier. Entering at $K_{14}$ with source, middle and right lengths $s,L,v$ gives lengths $(s+1,L+1,s+v)$. Each pass consumes a source bit and extends both copies, preserving the right edge of the pending stack.

An ordinary push uses $(u-1,v_{\rm arg}-1,0)$, giving $(u,v_{\rm arg},u-1)$ and thereby the call stack $(u,v_{\rm arg}+1,u,\ldots)$. If $u=1$, the inner zero return consumes the resulting empty argument. For a positive $x$ followed by a reserved empty argument, copying $(x-1,0,0)$ gives $(x,1,x-1)$. Rewriting the central 010 as 101 gives lengths $x+1,x$, exactly the operands for $Z(x+1,x+1)$. This uses one cell after the active run, advancing the right edge of a positive result by one. [Stack and copier proof](../README.md#how-the-two-tapes-run-the-test)

The verifier matches 37 instructions of the 20-state routine directly. The remaining three arms are $K_2$ on 0, $K_8$ on 0 and $K_{15}$ on 1. In an arithmetic copy, $K_7$ erases at least the bit supplied by $K_3$, so $K_{15}$ reads 0 there. Its 1 arm serves trial preparation. The 0 arm of $K_8$ enters the controller below. On the 0 arm of $K_2$, physical state 10 distinguishes three middle lengths after copying.

- Length 1 starts a square. The controller changes 010 to 101, and state 16 starts scanning at the rightmost 1.
- Length 2 prepares a trial. The controller keeps the middle 11 and trims three bits from each adjacent run.
- An ordinary push occurs only when $v_{\rm arg}-1$ is not a power of two, giving middle length at least 4. The first three bits 111 are already the counter word for three processed bits, so state 16 resumes at the fourth bit.

### 4.2 Starting and retrying

Suppose state 2 is on the first blank after the spare of length $b$, with blank tape to its right. The initial instruction writes one 1, giving $b=1$. The machine rewrites eight blank cells as 11111010 and enters state 6 at the fifth new 1. The source has length $b+5$, the middle has length 1 and the right run is empty. The seeded copy gives $(b+6,2,b+5)$. Trimming three bits from each side leaves lengths $b+3,b+2$ on either side of the middle 11, with four zeros in each gap. The machine immediately starts the first square.

Thus $p=b+3$ and the new spare has length $p-1$. A failed trial pops this spare intact, so the next $p$ increases by two. The trials are $4,6,8,\ldots$.

### 4.3 Using parity to choose between counting and halting

Let $g$ be the position of the first zero after the active run. For a gap of three or four zeros, state 2 restores the gap and prepares another square. For a gap of two, let $r$ be the next run length. The controller makes the change

$$
1^x\,00\,1^r\quad\longrightarrow\quad 1^{x+2}\,0\,1^{r-1}.
$$

The head is now at $g+3$ in state 32. States 32 and 33 alternate on the remaining ones until the next zero.

- For odd $r$ the number of remaining ones is even. State 32 reads zero and halts. This happens only when both counter squares have returned positive values and the next run is the odd spare.
- For even $r$ the next run is the counter. State 33 reads zero. State 34 scans left to the zero at $g+2$, then state 35 crosses the $x+2$ ones and starts adding three bits at their left end. State 36 scans right to $g+2$. The word at $g-4$ through $g+2$ is now 1111110, even for $x=2$. It becomes 0000111, with the head at $g-5$ in state 6. This is precisely the entry to the next square after shifting the active run three cells left and extending the counter two cells left. The gap is three zeros and the first step has erased the last active bit. The right end of the counter and the entire spare stay in place.

Initially there are four zeros. The first positive square leaves three and the second leaves two, triggering the first increment by two. Each increment restores a gap of three, so every subsequent positive result triggers another increment. On reaching zero the active run therefore hands over a counter of length $2\max(1,D(p))$. The counter still has four zeros to its right. A zero during its test causes a retry, and two successive positive results lead to the odd halting branch. This completes the correspondence with the algorithm.

### 4.4 Final population

In the successful trial the second counter square returns $2^{Q-1}$ and the spare has length $p-1=W-3$. The parity test writes two ones and erases one, with no further population change on the scan. This leaves exactly

$$
2^{Q-1}+(W-3)+1=2^e+2^{Q-1}-2
$$

ones. A single step on a binary tape can add at most one 1. The running time from blank therefore exceeds $e$.

## 5. Reproduction and scope

Run `python -B verify.py` in this directory with Python 3.10 or later. The verifier reads [transitions.txt](transitions.txt) directly and uses only the standard library.

- It accounts for all 74 arms via the arithmetic core, the sweep rules and 11 local windows. Reading outside a specified window fails the check, so each result holds for arbitrary exterior tape contents.
- It constructs forward tables through width 256, checks 2,470 instances of the squaring identity and tests strict descent on positive even inputs.
- It replays the first six trials from blank, totaling 185,449 steps. Separate tests cover 21 preparations, 30 even updates, 30 odd halts and 3 entries just before the final square.

By (1) with $a=2$, the first counter increment on the blank run occurs at $p=2^Q-2$. It lies beyond the six replayed trials. The verifier tests the update and halt branches on specified local tapes. The proof in §§2–4 establishes halting and the bound for the entire run.
