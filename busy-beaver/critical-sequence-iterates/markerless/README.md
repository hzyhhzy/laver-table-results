# Shorter Laver table machines from right powers · [中文版](README.zh-CN.md)

A binary machine with **27 states** exceeds the fifth iterate of $q$ at 5. **29 and 30 states** suffice for the 13th and 29th iterates. The machines keep track of the remaining squarings by the number of blank cells between two blocks of ones.

Let $q(a)$ be the least order of an ordinary Laver table whose first row has period $2^a$. Set $E_0=1$ and $E_{i+1}=q(E_i)$, so $E_1=2$, $E_2=3$, and $E_3=5$. Write $q^{\circ t}(5)$ for $t$ applications of $q$ starting at 5. Each row below assumes only the existence of the indicated finite chain of thresholds. I3 suffices for all four.

| Right powers separated | Squarings $d$ | Working states | Step bound | Transition table |
|---|---:|---:|---|---|
| $R_5,R_6$ | 2 | 27 | $BB(27)>q(5)$ | [R5-27](R5-27.txt) |
| $R_9,R_{10}$ | 3 | 27 | $BB(27)>q^{\circ5}(5)$ | [R9-27](R9-27.txt) |
| $R_{17},R_{18}$ | 4 | 29 | $BB(29)>q^{\circ13}(5)$ | [R17-29](R17-29.txt) |
| $R_{33},R_{34}$ | 5 | 30 | $BB(30)>q^{\circ29}(5)$ | [R33-30](R33-30.txt) |

The first machine illustrates the original $R_5,R_6$ problem. The second achieves the stronger bound with the same number of states. Each starts in state 1 on an all-zero, two-way infinite tape with alphabet $\{0,1\}$. State 0 is the external halt. Each line gives a state number and its instructions on 0 and 1, in that order. For instance, 1R21 writes 1, moves right and enters state 21.

**Exact output.** Let $s=2^d$. The machine halts if and only if $E_s$ exists. When it does, put $W=2^{E_s}$. Take $\delta=2$ for the first two machines and $\delta=4$ for the last two. The number of ones on the entire tape at halt is

$$
\frac{3W}{2}+\delta-3.
$$

A step adds at most one 1, so the running time even exceeds the least separating parameter $W$ below. Under I3, with $\gamma_0=\kappa_0$, the [conversion between table orders and critical points](../README.md) gives $\kappa_s=\gamma_{E_s-1}$. The number of generated critical points at or below $\kappa_s$ is therefore $E_s$.

## 1. The rewriting problem and its finite models

Start with a single letter $x$ and a fully parenthesized binary product. Let $L_1=R_1=x$, $L_{i+1}=L_i x$, and $R_{i+1}=xR_i$. For a fixed positive integer $m$, allow both directions of the two rules

$$
a(bc)\longleftrightarrow(ab)(ac),\qquad L_{m+1}\longleftrightarrow x
$$

inside any subterm. The second rule concerns the fixed generator $x$. Only the first admits arbitrary substitutions.

In the quotient by mutual reachability put $a_i=[L_i]$. Right multiplication by $x$ returns to $a_1$ after $m$ steps. The least period $D$ thus divides $m$, and $a_1,\ldots,a_D$ are distinct. Left distributivity gives

$$
a_i a_1=a_{i+1},\qquad a_i a_{j+1}=(a_i a_j)a_{i+1}.
$$

First, induction gives $a_D a_j=a_j$. Now construct the other rows in descending order of $i$. Row $i<D$ begins at $a_{i+1}$. After $a_D$ it returns to $a_{i+1}$. After $a_t$ with $i<t<D$, the already constructed row $t$ gives an element of index greater than $t$. This proves closure of the orbit, so every term in the quotient belongs to it.

We use the elementary properties of ordinary Laver tables in [Dougherty–Jech, §3](https://arxiv.org/pdf/math/9209202#page=9). At width $V=2^n$ use positive representatives $1,\ldots,V$, with $V$ representing zero. Row $V$ is the identity. Each row $i<V$ increases strictly from $i+1$ to $V$ in each period. Its period is a power of two at most $V-i$, and it takes the value zero precisely in multiples of its period. Reduction to a smaller power of two is a homomorphism. A row lifted by one order keeps its period or doubles it.

**Why $D$ must be a power of two.** For $D>1$ take a power of two $P<D\le 2P$ and set $V=2P$, $c=V-D$. For $i=D-1,\ldots,1$ we claim that, for all $j\ge1$,

$$
a_i a_j=a_t\quad\Longleftrightarrow\quad(c+i)\star_V j=c+t.
$$

The first column agrees. If the current entry is $a_D$, the two recurrences return to $a_{i+1}$ and $c+i+1$. Otherwise it is $a_t$ with $i<t<D$. By descending induction row $c+t$ already matches row $t$ on all positive columns. It thus has both $D$ and $V$ as periods, so columns $i+1$ and $c+i+1$ agree. This proves the next column. Take $i=D-P$. Its matching row $P$ in width $2P$ has period at most $P$ and projects to the identity at width $P$, hence has period exactly $P$. Thus $P\mid D$ and $D=2P$. The case $D=1$ is immediate. The recurrence now identifies the quotient with the ordinary table of width $D$.

Conversely every power of two dividing $m$ gives a model with generator 1. The largest such width therefore suffices to decide separation, since it projects onto every smaller one.

Write $\ell_a(y)=a\star y$ and $z_i=\ell_1^{\circ i}(1)=R_{i+1}$. The first order in which $z_0$ is nonzero is 1. If $z_i$ first becomes nonzero at order $e$, its value there must be $2^{e-1}$ by projection. Its 2-adic valuation remains $e-1$ at all higher orders. Hence $z_{i+1}$ first becomes nonzero when the first-row period first exceeds $2^{e-1}$, at order $q(e)$. Induction gives $E_i$ as the first nonzero order of $z_i$. Also $q(e)>e$ since the first-row period is strictly below the width at positive orders.

For every $k\ge1$ for which $E_{k-1}$ exists, we have proved the divisibility criterion

$$
R_k\text{ and }R_{k+1}\text{ cannot be rewritten into one another}
\quad\Longleftrightarrow\quad 2^{E_{k-1}}\mid m .
$$

At the first nonzero order $R_k$ is half the width and $R_{k+1}$ is zero. Separation persists by projection. At lower orders both are zero. If there is no first nonzero order, both are zero in every finite table.

## 2. Testing just one right power

The machine uses a natural-number recursion. Put $Z(0,v)=v-1$ for $v\ge1$. For $u>0$ and $v\ge2$ put

$$
Z(u,v)=
\begin{cases}
0 & v-1\text{ is a power of two},\\
Z(Z(u,v+1),u)&\text{otherwise}.
\end{cases}
$$

Take any power of two $W>u$ with $W\ge v-1$, and let $C$ be the least power of two at least $v-1$. For $u>0$ we have

$$
Z(u,v)=W-\big((W-u)\star_W(C+1-v)\big)<u. \tag{1}
$$

Induct lexicographically on $(u,C+1-v)$. At column zero the row takes the value zero. Otherwise the inner call keeps $C$ and decreases the column by one, returning $z=Z(u,v+1)<u$. By the table recurrence the desired difference is $W-((W-z)\star_W(W-u+1))$. If $z=0$, the identity row gives $u-1=Z(0,u)$. If $z>0$, the period of row $W-z$ is a power of two at most $z\le u-1$. It divides the least power of two at least $u-1$, so the column can be reduced to the one in (1) for the smaller call $Z(z,u)$. The strict bound comes from every entry in row $W-u$ exceeding $W-u$. This induction proves termination as well.

Put $T(0)=0$ and $T(p)=Z(p+1,p+1)$ for positive even $p$. In any width $W\ge p+2$ take $r=W-p-1$ and $F=\ell_r$. The period of row $r$ is a power of two at most $p+1$. Since $p+1$ is odd and greater than 1, the period is at most $p$ and divides the least power of two at least $p$. The column $C-p$ in (1) can thus be replaced by $W-p=F(1)$. This gives

$$
T(p)=W-F^{\circ2}(1).
$$

The result is even by projection to width 2. Left distributivity makes every left multiplication an endomorphism. Since 1 generates the table, every endomorphism $H$ equals $\ell_{H(1)-1}$, with row 0 read as $W$. In particular $H(1)=W$ makes $H$ the constant zero map. Repeated squaring therefore gives

$$
T^{\circ d}(p)=W-F^{\circ 2^d}(1). \tag{2}
$$

This identity reduces the tests for $R_5,R_9,R_{17},R_{33}$ to two, three, four and five calls of the same operation.

### The first successful input

Let $s=2^d$ and suppose $E_s$ exists. Fix $W=2^{E_s}$, so $z_s=W/2$. We can test **all** positive even $p\le W-2$ at this one width. Since $r=W-p-1$ is odd, any endomorphism $H$ has $H(r)=W$ exactly when $H(1)=W$. Indeed a power-of-two period divides an odd number only if the period is 1. The endomorphism $G=\ell_{r-1}$ has $G(1)=r$, whence

$$
F^{\circ s}(r)=G(z_s).
$$

If $p<W-2$, then $r>1$. The period of row $r-1$ is strictly less than $W$ and divides $W/2$. Thus $G(z_s)=W$. The odd-column test for $H=F^{\circ s}$ and (2) give $T^{\circ d}(p)=0$. At $p=W-2$ we have $r=1$, and (2) instead gives $T^{\circ d}(p)=W/2$.

If $E_s$ does not exist, take a sufficiently large width for each candidate $p$. Now $z_s=W$ and $G(W)=W$, so the same argument gives zero for every trial. No monotonicity of $T$ is needed.

It suffices to try $p=2,2+\delta,2+2\delta,\ldots$. Both $\delta=2$ and $\delta=4$ hit $W-2$ because $4\mid W$. The first positive result after all $d$ squarings is enough to halt.

## 3. Using the gap instead of an end marker

Set $h=d-1$ and $v=\delta-h$, so $v$ is 0 or 1 for these machines. The logical tape at the beginning of a trial is

$$
1^p\,0^{d+2}\,1^{p-2+\delta}.
$$

The left block is active. The right block is the reserve for the next trial, with blank tape beyond it. Every positive squaring advances the right edge of the active block by one cell while the reserve stays fixed. When state 1 reads the first zero after the active block, the following cases suffice.

* **Two zeros before the next 1.** All $d$ squarings succeeded. Halt.
* **Three through $d+1$ zeros before the next 1.** Start another squaring.
* **At least $d+2$ consecutive zeros.** Either the machine has just started or a zero return has promoted the reserve to active status. Prepare another trial.

Preparation starts the first squaring directly. It bypasses the gap test while the entire initial gap of $d+2$ zeros is present. This is what distinguishes a new trial from a retry without placing a marker beyond the reserve.

### Unary stack

All state numbers below are literal table entries. A positive active value $u$ occupies $u$ ones. A pending argument $v$ occupies $v-1$ ones. Consecutive blocks have one zero between them. On a zero return, state 8 moves right across zeros and passes the first nonempty block to 12, which scans to its end. The block is already the new active value $Z(0,v)=v-1$. An empty block represents argument 1. In an ordinary push it arises only from $u=1$, and the inner call returns a value less than 1. Such a block is always consumed by a zero return and cannot trigger the gap test on a positive result.

State 12 crosses the separator following the active block. State 19 counts the pending block. After $t\ge1$ bits the processed part is

$$
0^{a-1}1^{t-a+1},\qquad a=2^{1+\lfloor\log_2t\rfloor}-t.
$$

The first bit leaves a single 1. On the next bit, 13 moves left erasing the old trailing ones and sends the first zero to 16 by moving one more cell left. If that zero was internal to the count, 16 also reads 0 and state 5 restores ones to the right, shortening the zero prefix by one. If it was the separator, 16 reads the last active 1 and state 10 leaves all intervening zeros in place. Only the newly read bit remains 1. These are the two induction steps for the formula.

At the right separator, 19 steps back into state 1. For a nonempty count, 1 erases the last bit and 6 examines its predecessor. That predecessor is 0 precisely when there was one trailing 1, equivalently when the block length was a power of two. In this case 17 crosses the zero prefix, 11 erases the active block and 8 pops. Otherwise 4 and 9 restore the count and left separator, erase the last active bit, and move left into 14 to copy. If the argument was empty, state 1 reads 0 and takes the control branch described above.

### One copier for three operations

Enter state 14 on the last source bit, or on the blank just left of the first separator for an empty source. With $s$ now denoting the source length, the copier implements

$$
1^s\,0\,1^L\,0\,1^v
\quad\longmapsto\quad
1^{s+1}\,0\,1^{L+1}\,0\,1^{s+v}.
$$

The right boundary stays fixed, together with all later separators and data. The exit is state 2 on the zero after the left copy.

State 14 scans left across the unprocessed source and temporarily marks the separator on its left. State 20 erases the existing left copy, extends it one cell to the left, and sends 18 right to restore the copy and its separator. State 3 crosses the remaining source, fills its right separator and steps back into 2. If a source bit remains, 2 keeps it and 7 erases the newly filled bit and the middle block, turning the right separator into a 1. State 15 must read a just-erased 0. State 9 restores the middle block, consumes one source bit and returns to 14. Each pass consumes one source bit and grows the right copy by one. The next visit to 14 grows the left copy by one. Once the source is empty, the last bit filled by 3 extends the middle by one and 2 reads 0. This also covers an empty source or middle.

| Use | Input lengths | Output lengths | Continuation |
|---|---|---|---|
| Ordinary push | $u-1,v_{\rm arg}-1,0$ | $u,v_{\rm arg},u-1$ | Compute $Z(u,v_{\rm arg}+1)$ with $u$ pending |
| Squaring | $x-1,0,0$ | $x,1,x-1$ | Change the central 010 to 101, giving lengths $x+1,x$ for $Z(x+1,x+1)$ |
| Preparation | $b+h,1,v$ | $b+h+1,2,b+\delta$ | Keep the first $p=b+2$ left bits, clear the gap and start the first squaring |

The shortest positive length that is not a power of two is 3, so the middle after an ordinary push has length at least 4. The other two middle lengths are 1 and 2. A short window distinguishes all three. During multiplication the last pending block retains its right boundary, and a positive result ends at that boundary. For squaring, erasing the last active bit and using the two empty blocks places the new boundary one cell to the right of the old active end. This explains why a positive return consumes one gap cell. On a zero return, 8 skips the remaining empty blocks and the reserve becomes the active block for the next trial.

### Complete control windows

Number the cells of each window from 0. Write $K_i@j$ for state $i$ with the head on cell $j$. Each path reaches the stated exit without reading any cell outside the window. The exit head may lie outside it. The [verifier](verify.py) checks these claims instruction by instruction, including all tape bits in each window.

| Branch | Entry | Exit |
|---|---|---|
| Seed the trial | $K_1@0,\ 0^{h+3+v}$ | $K_{14}@(h-1),\ 1^h0101^v$ |
| First squaring | $K_2@h,\ 1^h01101$ | $K_{14}@(-1),\ 0^{h+4}1$ |
| Ordinary push | $K_2@1,\ 101111$ | $K_{19}@6,\ 100001$ |
| Squaring product | $K_2@1,\ 10101$ | $K_{19}@5,\ 11001$ |
| Next squaring, $3\le j\le d+1$ | $K_1@1,\ 10^j1$ | $K_{14}@(-1),\ 0^{j+1}1$ |
| Halt | $K_1@1,\ 10011$ | $K_0,\ 11101$ |

At the ordinary push exit, the counter has processed four bits and encoded them as 0001. At the squaring product exit, it has processed two bits and encoded them as 01. Of the $h$ left bits erased on the first squaring path, $h-1$ adjust the gap and the last is the ordinary first step of squaring. The initial blank tape corresponds to $b=0$. Each failure increases $b$ by $\delta$, giving exactly the progression in §2.

The step counts below are in the order seed, first squaring, ordinary push, squaring product, halt, then each continuation gap in increasing order.

| $d$ | Steps |
|---:|---|
| 2 | 10, 8, 11, 10, 3, 12 |
| 3 | 7, 9, 15, 8, 3, 8, 12 |
| 4 | 10, 10, 19, 8, 3, 8, 10, 14 |
| 5 | 9, 15, 13, 6, 3, 10, 12, 14, 16 |

In the successful trial $p=W-2$, so $b=W-4$. The result has length $W/2$ and the reserve has length $W-4+\delta$. Halting adds one net 1. This proves the exact output formula.

## 4. Reproducing the checks

Run the following in this directory with Python 3.10 or newer. Only the standard library is needed.

~~~console
python -B verify.py
~~~

The script checks every instruction against the shared arithmetic core or the finite control windows. It independently constructs forward Laver tables through width 256, checks 86,870 products, 1,235 squaring identities and the separation criterion for $1\le k\le4$ and $1\le m\le256$. It replays all four machines from blank tape through trial $p=14$ and injects 98 small trials to exercise failures and local halts. The general result rests on the inductions and window proofs in §§1–3. The script does not run the machines to their true thresholds. This proof has not been formalized in Lean.

**Existence assumptions.** [Dougherty–Jech, §9, p. 33](https://arxiv.org/pdf/math/9209202#page=33) give a level-by-level sufficient condition. Their [$u_s$](https://arxiv.org/pdf/math/9209202#page=3) is our $R_{s+1}$. Thus a 4-huge, 8-huge, 16-huge or 32-huge cardinal suffices for the corresponding row, respectively. For I3 and unbounded first-row periods, see [Biane, §7.2](https://www.mat.univie.ac.at/~slc/wpapers/s80biane.pdf#page=18).

[All Busy Beaver machines](../../README.md) · [Repository home](../../../README.md)
