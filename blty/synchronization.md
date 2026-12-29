# A synchronized schedule inside mark 3

[Finite rules](finite.md) · [Arithmetic reflection](reflection.md) · [Extracting a cone](cones.md)

We work with pure application terms in the generator $J$ and words of such terms. Evaluation at the position $p$ uses the finite tables, passing to a stable value when it exists. A scheduled word $Q_t$ at time $t$ takes $p>0$ to $Q_t(p)-1$ and stops at zero. To certify a step one needs a table of order strictly larger than the pre-subtraction value. Any finite string of certified steps works in a single common table by projection.

The aim is to choose a particular stream $D_t$, with a primitive recursive description, for which

$$
\begin{aligned}
 \operatorname{Tot}(\mathrm{BLTY}_3)&\ \Longrightarrow\ \operatorname{Tot}(D),\\
 D_tJ^{g(t)}&=J^{g(t+1)},\\
 \operatorname{depth}(D_t\triangleright J)&\le g(t+1).
\end{aligned}
\tag{1}
$$

The two syntactic conditions give a common critical-orbit shift for *all* subterms. This is the input needed for the label construction in [the next part](reflection.md). A check only on the composite row would miss this point.

## 1. The two lists

Number rounds starting at $t=0$. Use the order on pairs of natural numbers that compares the first coordinate first. On the left, schedule a permanent cell for each pair $(i,j)$. Put

$$
  b(i,j)=\frac{(i+j)(i+j+1)}2+i,\qquad
  t(i,j)=
  \begin{cases}
   0 & b(i,j)=0,\\
   b(i,j)+1 & b(i,j)>0 .
  \end{cases}
$$

Insert each cell at the beginning of its round, in its prescribed place, copying the history at the cut immediately to its left. There are $1,1,2,3,\ldots$ active cells in successive rounds. Each reads $U$ from [equation (3)](finite.md). In its separate computation let $A_t$ be the round action, $C_t=A_{t-1}\cdots A_0$ the history of the entire left list before round $t$, $v_t=|C_t|$ its length as a word. Use the literal spelling $(T\triangleright J)\triangleright(TJ)$ for each read, acting letter by letter on $TJ$.

On the right append one new cell at the end in every round, including round 0. Always read the square of the entry. Let $B_t$ be this separate round action and $u_t=t(t+1)/2$. As proved below, the right history before round $t$ equals $L^{u_t}$, where $L=J\triangleright J$.

Run the lists together by placing the left one first. The actual round actions and the stream with one extra initial round are

$$
 Q_t=(C_{t+1}\triangleright B_t)A_t,\qquad
 D_0=J^2,\qquad D_{t+1}=Q_t .
 \tag{2}
$$

Indeed after the left scan each right history $T$ in its separate computation has become $C_{t+1}T$ in the combined computation. Each square is transported by $C_{t+1}$ and $(S\triangleright W)S=SW$ propagates this fact to the next cell. Thus the combined history is $C_t L^{u_t}$. The extra initial round in $D$ uses **composition twice** and a single decrement. Its purpose is to retain two higher rank cutoffs later.

## 2. Depth and normalization

The depth of a pure term is its binary tree depth, with $J$ at depth zero. Put $d(W)=\operatorname{depth}(W\triangleright J)$. For $W=w_\ell\cdots w_1$ and $h\ge0$,

$$
\begin{aligned}
 d(W)\le\ell+h
 &\quad\Longleftrightarrow\quad
       \operatorname{depth}(w_i)\le h+i-1\quad(1\le i\le\ell),\\
 \operatorname{depth}(W\triangleright R)
 &\le\max(d(W),\ell+\operatorname{depth}(R)).
\end{aligned}
$$

Both follow by counting the nodes above each letter. A pure $R$ of depth at most $p$ satisfies $RJ^p=J^{p+1}$. For $R=X\triangleright Y$, apply the claim for the two children at $p-1$ and use

$$
 (X\triangleright Y)J^p=(X\triangleright Y)XJ^{p-1}
    =XYJ^{p-1}=XJ^p=J^{p+1}.
$$

Thus $d(W)\le |W|+h$ implies $WJ^p=J^{|W|+p}$ for every $p\ge h$.

For the left list put $w_0=0$ and $w_{t+1}=1+u_t$. This counts actual reads so far, irrespective of their word lengths. At all cuts the histories have nondecreasing length from left to right. An insertion copies a cut. A read of history $T$ prefixes every affected history $S$ by the same word of length $|T|+1$, each of whose letters has depth at most $d(T)+1$. Because $|S|\ge |T|$, an existing common bound $d(S)-|S|\le w$ therefore grows by at most one. In particular

$$
    d(C_t)\le v_t+w_t,\qquad d(A_t)\le v_{t+1}+w_{t+1},
$$

as $A_t$ is the left portion of $C_{t+1}$.

Each cut in the separate right list has history $L^r$ for some $r$. A read uses $(T\triangleright L)T=TL$, adding one to its exponent. Every later cut has history $L^{r+h}$ before this read, so the same prefix adds one there too. The total exponent before round $t$ is $u_t$. Cell $i$ counting from 1 has exponent $r\le u_t+i-1$ before its read. Use the pure term $K_{r+1}=J^{r+1}\triangleright J$ for its action, since $L^r J=J^{r+1}$ and $L^r\triangleright L=K_{r+1}$.

Take $g(0)=0$, $g(t+1)=v_t+u_t+2$. The accumulated action of $D$ through round $t$ is

$$
           C_t L^{u_t}J^2=C_tJ^{u_t+2}=J^{g(t+1)}.
$$

This gives the shift identity by prepending the next action. In $Q_t$ the $i$th transported right letter has depth at most

$$
 v_{t+1}+\max(w_{t+1},u_t+i)=v_{t+1}+u_t+i.
$$

Starting from $A_t\triangleright J$, add these letters in read order. The bound after $i$ letters is $v_{t+1}+u_t+1+i$. At $i=t+1$ this is $g(t+2)$. The initial $J^2$ has $d=2$. This proves both syntactic assertions of (1).

The first read of $A_t$ fixes every position below $t+1$ by the height estimate in [§4](finite.md). Each later cell has history right-divisible by that of the updated first cell. To see this, at a boundary between adjacent cells write $C_i=N_i C_{i-1}$. Acting on both by $P$ replaces the factor by $P\triangleright N_i$. Acting on the right only just prepends a factor. Insertion copies the cut. Thus no later cell has lower first moved position. In particular $D_t$ eventually fixes any prescribed finite set of positions, with the same assertion below saturation in each table.

## 3. Embedding this schedule in the branching computation

Give the initial mark-3 cell the label $(0,0,0)$. At a split keep the old label on the left and create the following right label, according to the old mark.

$$
\begin{array}{c|c|c}
 3 &(i,0,0)&(i+1,0,0)\\
 2 &(i,j,0)&(i,j+1,0)\\
 1 &(i,j,k)&(i,j,k+1)
\end{array}
$$

The list stays in lexicographic order. All triples of sum at most $r-2$ have appeared by the $r$th split. Indeed the new block $i$ starts after $i$ splits and needs at most one more split before its first mark-2 cell is available. The subblock $j$ needs $j$ further splits and at most one extra for its first mark-1 cell. A final $k$ splits suffice.

On the smaller side of the comparison lemma, skip the first two rounds. For round $t$ of $Q$ use the scan after split number $t+3$. Use $(0,i,j)$ for every active left cell, and $(1,0,k)$ for $0\le k\le t$ on the right. These labels are present by the preceding bound and $b(i,j)\ge i+j$. Leave all other cells idle. The prescribed operations are $U$ and the permitted square reads. Delayed activation supplies exactly the left-cut history at each insertion. Thus any successful table for $\mathrm{BLTY}_3(x+2)$ works for $Q$ on $x$.

Totality of $\mathrm{BLTY}_3$ supplies the stable values of $J$ by [§7](finite.md). For $x>0$ compute $p=J^2(x)-1$, then use the preceding implication on $p$, enlarging the table as needed for the first scan. This proves the first implication in (1). Conversely totality for $D$ supplies all stable values of $J$ already from its first scan, since $J(x)\le J^2(x)$. All finite pure terms are then defined on positions by induction, using

$$
                  (X\triangleright Y)(p)\le X(Y(p)).
$$

Indeed the right side equals the left action evaluated at $X(p)\ge p$. These constructions of finite schedules, words, certificates and subterm codes are primitive recursive. Unbounded searches here are justified in PA from the indicated totality hypothesis by the finite witnesses just given.

## 4. A modification for use after obtaining the trace chain

For the next steps we change the left list only **after** applying [arithmetic reflection](reflection.md) to the literal terms in (2). We specify this change now.

A left cell born at round $b$ starts with the history $T$ of its strict left prefix up to that round. In a separate computation initialized with $T$, first read the square $r$ times, then read $U$ forever. Choose $r$ to be the greatest depth of a letter in $T$, taking zero for the empty word. Thus $d(T)\le |T|+r$. The local history after the squares is $T L^r$ in the word algebra and

$$
                      T L^r J=J^{|T|+r+1}.
$$

Let $H$ be the local history at some later read and let $S$ be the action of all cells strictly to its left from round $b$ through the left part of this round. The actual history is $SH$. Use the local read transported by $S$. This includes the effects of intervening insertions on the left. The history identity follows inductively from $(S\triangleright W)S=SW$. A local read $(H\triangleright J)\triangleright V$ with $V\mid HJ$ becomes

$$
               (SH\triangleright J)\triangleright(S\triangleright V),
             \qquad S\triangleright V\mid SHJ.
$$

Thus all these reads satisfy the comparison lemma. Write $A'_t,C'_t$ for the resulting left actions and histories. The lemma gives $A_t M_t=M_{t+1}A'_t$ and $C_t=M_t C'_t$ with $M_0=I$. Keep the same separate right list and set

$$
        Q'_t=(C'_{t+1}\triangleright B_t) A'_t .
$$

Then $Q_t M_t=M_{t+1} Q'_t$ by (2) of [the finite rules](finite.md). The chain substitution of §5 there takes any reverse chain for $Q$ to one for $Q'$ with **unchanged first term**. This is the stream used in [the cone construction](cones.md).
