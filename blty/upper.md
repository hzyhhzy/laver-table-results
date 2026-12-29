# An upper bound for Branching Laver Table Yarn

[Program](blty.py) · [Overview](README.md)

**Theorem.** There is a recursively axiomatized theory $S$, obtained from ZFC by adding one sentence about sets, such that
$$
 S\vdash\forall n\in\omega\ \operatorname{Tot}(\mathrm{BLTY}_n),
 \qquad
 \mathsf{ZFC}+I0\vdash
 \text{there is a transitive set model of }S.
$$
Here $\mathrm{BLTY}_n(x)$ is [the finite-mark program](blty.py). It tries the tables $A_s$ for $s=x+1,x+2,\ldots$ in order. A trial starts with main value $2^x$ and one cell of value $1$ carrying mark $n$. Each round splits the cells, sweeps them from left to right and halves the main value once. Zero fails the trial, and an odd main value returns $s$.

The same $S$ proves totality for the diagonal $x\mapsto\mathrm{BLTY}_x(x)$ and for the extension to mark $\varepsilon_0$ described below. In fact it proves well-foundedness of the position order for every schedule of U actions on a countable well-order of cells, with finitely many actions per round and the history convention of Section 3.

We first construct a sequence of embeddings that realizes all rounds in reverse. This gives an ordinal rank for every position in every round. We then construct the transitive model that gives the strict upper bound in consistency strength.

## 1. The theory $S$

For a limit ordinal $\lambda$ write $D=V_\lambda$ and $X=V_{\lambda+1}$. A subset of $D$ can code a graph on $D$, a finite tuple of elements of $X$, or a countable sequence of such elements, using tagged members. In particular, a sequence of graphs is coded by a single element of $X$. The set $D$ is definable in $X$ as the collection of objects that belong to some element of $X$.

By set recursion in the ambient universe form
$$
 \mathcal M_\eta(X)=(X,\in,T_{<\eta})\qquad(0\le\eta\le\lambda).
$$
The predicate $T_{<\eta}(\xi,p,a)$ holds if $\xi<\eta$ and the formula with code $p$ holds in $\mathcal M_\xi(X)$ at the finite assignment coded by $a$. Invalid queries are false. At each stage one uses the satisfaction relation of a set structure already constructed. All stages use the same language.

Let $S$ be ZFC plus the following assertion, denoted by $S_{\rm crit}$. There exist $\lambda$ as above and an elementary embedding
$$
 j_*\colon\mathcal M_\kappa(X)\longrightarrow\mathcal M_{j_*(\kappa)}(X),
 \qquad \omega<\kappa=\operatorname{crit}(j_*)<\lambda,
 \qquad \sup_{n<\omega}j_*^n(\kappa)=\lambda.
 \tag{1}
$$
Elementarity includes preservation and reflection for every formula of the indicated language. Set satisfaction and the recursion for $T$ make this a single first-order sentence. We use $\operatorname{crit}(f)$ for the least ordinal moved by $f$.

Put $j=j_*|D$. For an elementary self-embedding $f$ of $D$ define
$$
 f^+(a)=\bigcup_{\xi<\lambda} f(a\cap V_\xi)
 \quad(a\in X),\qquad f\triangleright g=f^+(g)
$$
where $g$ in the second formula is a graph. We have $j^+=j_*$ by comparing the two values on the cofinal family of rank segments $V_{j(\xi)}$. The extension acts coordinatewise on coded countable sequences, since the natural number tags are fixed.

We use the usual embedding algebra. Application preserves elementary self-embeddings with cofinal critical sequences, is left self-distributive, and satisfies
$$
 \operatorname{crit}(f\triangleright g)=f(\operatorname{crit}(g)),
 \qquad (f\triangleright g) f=f g.
 \tag{2}
$$
Juxtaposition denotes composition, with the rightmost map acting first. These laws follow by taking images of bounded restrictions of graphs. In particular $(f\triangleright g)|V_{f(\xi)}=f(g|V_\xi)$. The critical sequence of $f\triangleright g$ is the $f$-image of that of $g$. The algebra and the finite quotients used below are reviewed in [Dougherty, *Critical points in an algebra of elementary embeddings, II*, Section 2](https://arxiv.org/pdf/math/9503204#page=3).

## 2. Reflection for a whole sequence

Let $B_0$ consist of the nontrivial elementary self-embeddings of $D$ with critical point above $\omega$ and critical sequence cofinal in $\lambda$. For two countable sequences $Y,Z$ of such graphs let $\mathcal E(Y,Z)$ be the real coding all true equations between finite application terms in the entries of the two sequences. Variables from both sequences may occur in one equation. Write $h\triangleright Y$ for coordinatewise application.

Define decreasing sets $B_\xi$ for $\xi<\lambda$ by intersection at nonzero limits. A member $h$ of $B_\xi$ belongs to $B_{\xi+1}$ if it satisfies both conditions below.

1. If $f\in B_\xi$ then $h\triangleright f\in B_\xi$.
2. For every $Y\in B_\xi^\omega$ there is a single $Z\in B_\xi^\omega$ such that
$$
 \mathcal E(Y,Z)=\mathcal E(h\triangleright Y,Y).
 \tag{3}
$$

Membership in $B_\xi$ has one uniform definition over $\mathcal M_\eta(X)$ whenever $\xi\le\eta<\lambda$. The satisfaction relation of $D$ can be coded by a subset of $D$ and checked by its recursion clauses in $X$. The finite term evaluations and the real of equations are likewise available in $X$. For the recursion on $\xi$, write a formula with inputs $(p,\xi,f)$. Replace a test for membership of $g$ in an earlier $B_\nu$ by the query $T_{<\eta}(\nu,p,\langle p,\nu,g\rangle)$, always checking $\nu<\xi$. After writing the formula, supply its own code for $p$. Induction on $\xi$ verifies the definition, including at $\xi=\eta$. This argument requires no element of $X$ coding the whole set $B_\xi$.

**Lemma 1.** The set $B_\kappa$ contains $j$ and is closed under application. Moreover
$$
 f\in B_\kappa\quad\Longrightarrow\quad
 j\triangleright f\in B_{j(\kappa)}\subseteq B_{\kappa+1}.
 \tag{4}
$$

For $\xi<\kappa$, the label $\xi$ is fixed in (1), so $j$ takes members of $B_\xi$ into $B_\xi$ by application. Given $Y\in B_\xi^\omega$, the real $b=\mathcal E(j\triangleright Y,Y)$ is fixed. In the source of (1) ask for a sequence $Z\in B_\xi^\omega$ with $\mathcal E(Y,Z)=b$. In the target, $Y$ itself witnesses this assertion with the transformed parameters. Reflection proves the second condition. This proves $j\in B_\kappa$ by induction. The critical point is a limit ordinal, so the first condition at all smaller stages gives closure of $B_\kappa$. Finally the uniform definition at $\xi=\kappa$ transfers to the label $j(\kappa)$ in (1), giving (4).

A word is a finite composition of letters. Its action on a graph or a sequence is successive application by its letters. The empty word acts identically. If each letter of $H$ belongs to $B_{\kappa+1}$, then (3) holds for $H$ at $\xi=\kappa$. To see this, suppose it holds for $F,G$ and consider $H=FG$. Apply the property for $F$ to the interleaved sequence $(G\triangleright Y,Y)$. Keeping the first block of the original sequence and the second block of the new one gives a $Z'$ with
$$
 \mathcal E(G\triangleright Y,Z')=\mathcal E((FG)\triangleright Y,Y).
$$
Apply the property for $G$ to $(Y,Z')$ and keep the corresponding blocks. This gives $\mathcal E(Y,Z)=\mathcal E(G\triangleright Y,Z')$ as required. The empty word uses $Z=Y$.

## 3. Inserting actions in a well-order of cells

Use $J$ for a formal generator. From here on each formal letter is a pure application term in $J$. For words $U,V$, the word $U\triangleright V$ acts on each letter of $V$ by $U$. In evaluations we have
$$
 (U\triangleright V)U=UV,\qquad
 T(U\triangleright f)=U\triangleright T(f).
 \tag{5}
$$
The second identity is substitution for a pure term $T$, extended letter by letter to words. The first follows from (2).

Write $D_t$ for the word in round $t$, numbered from zero, and $C_t=D_{t-1}\cdots D_0$. A realization is a sequence with
$$
 e_0=j,\qquad e_i\in B_\kappa,\qquad
 e_i=D_i(e_{i+1})\triangleright e_{i+1}.
 \tag{6}
$$
Repeated substitution using (5) gives $j=C_t(e_t)\triangleright e_t$.

**Lemma 2.** If the stream has a realization, put $K=D_t C_t$ and append to round $t$ an action
$$
 r=(K\triangleright J)\triangleright V
 \tag{7}
$$
for any given finite word $V$. Thus $D_t$ becomes $rD_t$, with all other words unchanged. The new stream has a realization agreeing with the old one through $e_t$.

Indeed, for $u=e_{t+1}$ we have $(K\triangleright J)(u)=j$. Every letter of $r(u)=j\triangleright V(u)$ lies in $B_{\kappa+1}$ by (4). Apply (3) for this word to $Y=(e_{t+1},e_{t+2},\ldots)$ and call the resulting sequence $Z=(z_{t+1},z_{t+2},\ldots)$. The equations in the two blocks on the right of (3) include the assertion that the first block is the second acted on by $r$ evaluated at the first entry of the second block. They also include all old tail equations within the second block. Each individual assertion is a finite application equation. Consequently
$$
 e_i=r(z_{t+1})\triangleright z_i\quad(i\ge t+1),
 \qquad z_i=D_i(z_{i+1})\triangleright z_{i+1}\quad(i>t).
$$
At the junction put $z=z_{t+1}$ and $R=r(z)$. Equation (5) gives
$$
 e_t=D_t(R\triangleright z)\triangleright(R\triangleright z)
     =((R\triangleright D_t(z))R)\triangleright z
     =(R D_t(z))\triangleright z.
$$
This proves the lemma.

Now fix a countable well-order of cells. Each round reads a finite subset in increasing order. At a read of cell $c$ in round $t$, let $C_{c,t}$ contain the entire history of earlier rounds restricted to cells $\le c$. Let $P_{c,t}$ contain this round's earlier reads, all at cells $<c$. Both are composed in execution order, with the latest action on the left. Allow (7) with $K=P_{c,t}C_{c,t}$. The schedule and the words $V$ are fixed in advance.

Start with empty rounds and the constant sequence $j$. Insert the reads in lexicographic order of $(c,t)$, with the cell first. At this insertion the current word of round $t$ is exactly $P_{c,t}$ and the earlier cumulative word is $C_{c,t}$. Lemma 2 applies. At a limit take the eventual value of each coordinate. Coordinate $i$ can change only at reads from rounds $t<i$, of which there are finitely many in total. Each equation in (6) therefore stabilizes. This set recursion, using choice for the witnesses, proves (6) for the entire schedule.

For a U read take $V=KJ$. Its cell value and its action are
$$
 a=K\triangleright J,\qquad
 r=a\triangleright(KJ).
 \tag{8}
$$
In the finite table $A_s$ write $\star$ for application, with $0$ representing the last row and column. The composition of rows is $p q=p\star(q+1)-1$ modulo $2^s$. Thus $a=K+1$ and $a\star a-1=aK=KJ$ by (5). Formula (8) is the program's $a\star((a\star a)-1)$. A read replaces the main value $y$ by $r\star y$ and replaces every cell value $u$ in the suffix starting at the current cell by $r\star u$. This gives the prefix convention by induction. When a cell splits, identify the left copy with the old cell and insert the new one immediately to its right. Both copies inherit exactly the history through the old cell. No earlier read belongs to the new cell. This also explains how the formal words can be fixed without choosing a table size.

## 4. Position ranks and finite tables

For $e\in B_0$ enumerate the critical points generated by its finite application terms as
$$
 \gamma_0(e)<\gamma_1(e)<\cdots.
$$
The Laver and Steel theorems give this enumeration in order type $\omega$, cofinal in $\lambda$. If $e_{(1)}=e$ and $e_{(b+1)}=e_{(b)}\triangleright e$, then $\operatorname{crit}(e_{(2^i)})=\gamma_i(e)$. The quotient at $\gamma_s(e)$ for the two operations is the ordinary table $A_s$ with the composition in Section 3. A term gives row zero exactly when its critical point is at least $\gamma_s(e)$. See [Dougherty, Theorems 2.1 and 2.2](https://arxiv.org/pdf/math/9503204#page=3) and [Theorem 2.6 and the following discussion](https://arxiv.org/pdf/math/9503204#page=7).

For a nonempty word $W$, define $W(i)$ by
$$
 W(e)(\gamma_i(e))=\gamma_{W(i)}(e).
$$
For a letter this is the critical point of its application to $e_{(2^i)}$, by (2). For a word compose the actions of its letters. Writing $\nu_s$ for the number of trailing zero bits, with $\nu_s(0)=s$, the quotient theorem gives
$$
 \nu_s(W\star x)=\min\{s,W(i)\}
 \qquad\text{whenever }\nu_s(x)=i<s.
 \tag{9}
$$
Here $W$ on the left is evaluated in $A_s$. Indeed, a positive representative $x<2^s$ is represented by the left power $e_{(x)}$, whose critical point is $\gamma_i(e)$. The exact valuation follows by testing for row zero in all the projections through $A_s$. This also proves that $W(i)$ is independent of $e$, since any $s>W(i)$ reads its value from a finite calculation. The empty word gives $W(i)=i$. All these position actions are strictly increasing before truncation and never decrease their input.

For a realization (6), application by $D_t(e_{t+1})$ sends every left power of $e_{t+1}$ to the corresponding left power of $e_t$. Taking critical points gives
$$
 \gamma_i(e_t)=\gamma_{D_t(i)}(e_{t+1}).
 \tag{10}
$$
The direct limit of the position chains $\mathbb N$ with transitions $D_t$ compares representatives by moving both to a common later round. Equation (10) gives a strictly increasing map $[t,i]\mapsto\gamma_i(e_t)$ into $\lambda$. This proves well-foundedness even when strict decreases are separated by arbitrarily many transitions. In particular the trajectory
$$
 i_0=x,\qquad i_{t+1}=D_t(i_t)-1\quad(i_t>0)
$$
reaches zero after finitely many rounds.

In a finite table the work cells stay odd and the U actions are even, by projection to $A_1$. Left action on zero gives zero. A positive even main value stays even through the sweep, so the final division by two reduces its valuation by one whenever the value is nonzero. By (9), choosing $s>x$ greater than all the finitely many pre-division positions in the terminating trajectory realizes that trajectory without truncation. Thus a successful table exists for every mark $n$ and every input position $x$.

The search reaches such a table because each earlier trial ends. To see this directly in $A_s$, extend each position action by fixing the saturated position $s$. For an odd cell $a$ put $h=a(0)=\nu_s(a+1)$. Its U row $r$ has $\nu_s(r)=h$ by (9), since $(a\star a)-1$ is odd. When an even row $R$ acts on the cell, $h$ becomes $R(h)$ by $(R\star a)R=Ra$ and $R(0)=0$. At its own read a cell of height $h<s$ therefore increases its height strictly. In fact row $r$ has first moved position $h$, by the quotient theorem. Copies inherit height, and other actions cannot lower it. When every cell is read each round, the minimum height reaches $s$ within $s$ rounds unless the trial has already ended. All later U rows are zero and the main value is simply halved until the trial ends. This gives a bound of $2s$ rounds for BLTY. The initial odd value for $x=0$ ends the very first trial immediately.

## 5. Why ordinal marks give a well-order

Fix a countable ordinal mark $d$. A positive mark $b$ in round $t$ gives the two marks $b[t],b$ in that order, where $b[t]<b$. A zero mark stays zero. Keep the left copy as the original cell. This convention gives every cell a permanent position relative to all other cells once they exist.

Let $I(b,t)$ be the ordered set of permanent cells descended from one cell just before round $t$, in the schedule continued forever. A zero mark gives a singleton. For $b>0$ follow the right copy that keeps mark $b$. Each round on this line starts a new block to the right of all earlier blocks. Every permanent cell belongs to one of these blocks, since the right copy at each split has a new identity. Thus
$$
 I(b,t)\ \cong\ \sum_{u\ge t} I(b[u],u+1).
$$
Induction on $b$ shows this is a countable well-order. Each actual round is finite, so Sections 3 and 4 apply. The proof uses only strict decrease on the left, even if the decreases at limit marks are chosen by a noncomputable schedule. A totality sentence about a program additionally requires effective rules for the marks.

For the usual predecessor at a successor and increasing cofinal fundamental sequences at limits, the displayed sum gives order type $\omega^b$ by the same induction. The program in [blty.py](blty.py) uses natural marks and has cell order $\omega^n$. An optional extension with $\omega[t]=t$ would have cell order $\omega^\omega$. For an effective extension through $\varepsilon_0$ use Cantor normal form below $\varepsilon_0$. At a limit $\alpha+\omega^{\beta+1}$ use $\alpha+\omega^\beta t$, and at $\alpha+\omega^\beta$ with $\beta$ limit use $\alpha+\omega^{\beta[t]}$, always splitting off the final copy of the last summand. Set $\varepsilon_0[t]=b_{t+1}$ with $b_0=0$ and $b_{i+1}=\omega^{b_i}$. These recursive operations on finite notations strictly lower every positive mark in ZFC. The cell order then has type $\omega^{\varepsilon_0}=\varepsilon_0$.

The schedules may be continued independently of the stopping test because the marks and the formal words in (8) do not depend on the main number. Consequently $S$ proves the totality assertions above for the actual least-successful-table search.

## 6. From I0 to elementary maps at all bounded truth levels

We now prove the transitive model assertion. Work in ZFC and suppose a single $j_*$ with the same critical data as in (1) satisfies
$$
 j_*\colon\mathcal M_\eta(X)\prec\mathcal M_{j_*(\eta)}(X)
                       \qquad(\eta<\lambda).
 \tag{11}
$$
This is again a set assertion. It follows from I0 in the usual formulation with an elementary embedding of $L(V_{\lambda+1})$ into itself, critical point $\kappa<\lambda$, critical sequence with supremum $\lambda$, and set restrictions of the embedding. Indeed, $\lambda$ and $X$ are fixed. The inner model contains every member of $X$ and computes the same truth recursion on these set structures, by induction on the stage and on formulas. Applying the embedding to the uniform satisfaction formula there proves (11) for its restriction to $X$. Taking $\eta=\kappa$ gives $S_{\rm crit}$ directly. To get a transitive model of $S$ we will use the other levels too.

Write $\delta_u=\operatorname{crit}(u)$. For fixed endpoints $\beta\le\gamma<\lambda$ define $R_0(u,\beta,\gamma)$ to mean
$$
 u\in B_0,\qquad u(\beta)=\gamma,\qquad
 u^+\colon\mathcal M_\beta(X)\prec\mathcal M_\gamma(X).
$$
Let $R_{m+1}$ require $R_0$ and the following extra condition. For every $\zeta<\delta_u$, $A\in X$ and finite tuple $\vec x$ from $X$, there exist $v,A'$ with
$$
 \begin{aligned}
 &R_m(v,\beta,\gamma),\qquad
 \zeta<\delta_v<\delta_u,\qquad v(\delta_v)=\delta_u,\\
 &v^+(A')=A,\qquad v^+(\vec x)=u^+(\vec x).
 \end{aligned}
 \tag{12}
$$
The conditions decrease with $m$. Each $R_m$ is expressible over $\mathcal M_{\gamma+1}(X)$. In particular, checking all formulas in $R_0$ uses truth rows $\beta$ and $\gamma$, both available. The codes for the defining formulas are obtained by finite recursion on $m$, so induction on those codes and set satisfaction works uniformly in ZFC.

**Lemma 3.** For every $m$ and every $\beta<\lambda$ we have $R_m(j,\beta,j(\beta))$.

The base case is (11). For the induction step put $\gamma=j(\beta)$. Express the existence in (12) with parameters $\kappa,\zeta,A,\vec x,j^+(\vec x),\beta,\gamma$ and use (11) at $\gamma+1$. In the target the requested endpoints are $j(\beta),j(\gamma)$. The witness $v=j$, $A'=A$ works by the induction hypothesis at $j(\beta)$, since $\zeta<\kappa<j(\kappa)$, and the target value of the tuple is $j^+(j^+(\vec x))$. Reflection proves (12). It matters here that the induction covers all endpoints simultaneously.

## 7. A product with a smaller source

Fix $\beta=\kappa$ and $\gamma=j(\kappa)$ for the rest of the proof. Consider sequences $(u_i)_{i<\omega}$ with $R_0(u_i,\beta,\gamma)$ such that
$$
 \delta_i=\delta_{u_i}\text{ increase strictly to }\alpha<\kappa,
 \qquad
 \forall m\ \exists N\ \forall i\ge N\ R_m(u_i,\beta,\gamma).
 \tag{13}
$$
Call these sequences admissible. Put $Y=V_{\alpha+1}$. Define $P_i\colon V_\alpha\to V_\lambda$ by
$$
 P_i(x)=u_i u_{i+1}\cdots u_n(x)
 \quad\text{for any }n\ge i\text{ with }\operatorname{rank}(x)<\delta_{n+1}.
$$
Later factors fix the input. In particular $P_i$ fixes $V_{\delta_i}$ pointwise. Its ordinal range is cofinal in $\lambda$. Otherwise, from some $i$ onward all $s_i=\sup P_i{}''\alpha$ would be below $\lambda$, since $P_i=u_i P_{i+1}$ and the maps do not decrease ordinals. The cofinality of $s_{i+1}$ is $\omega$ in this case, as $\alpha=\sup_n\delta_n$. Continuity on countable increasing suprema gives $s_i=u_i(s_{i+1})>s_{i+1}$, a contradiction. The strict inequality holds because $s_{i+1}\ge\alpha>\delta_i$ and the critical sequence of $u_i$ is cofinal in $\lambda$.

Define $P_i^+(a)=\bigcup_{\xi<\alpha}P_i(a\cap V_\xi)$ for $a\in Y$. The restriction of this image to $V_{P_i(\xi)}$ is $P_i(a\cap V_\xi)$, by taking a common finite product for any two cuts. On $V_\alpha$ this extension agrees with $P_i$. Cofinality and the cut identity show that $P_i^+$ preserves and reflects equality and membership. In particular an object of rank $\alpha$ maps to one of rank $\lambda$, and hence neither can occur on the left of a true membership assertion in the corresponding structure. The same identities give $P_i^+=u_i^+P_{i+1}^+$. Write $P=P_0$.

**Lemma 4.** Simultaneously for all admissible sequences,
$$
 P^+\colon Y\prec X,\qquad
 P^+\colon\mathcal M_\xi(Y)\prec\mathcal M_{P(\xi)}(X)
 \quad\text{if }\xi<\alpha\text{ and }P(\xi)\le\gamma.
 \tag{14}
$$

First consider the pure membership language. We give the witness argument for the reverse implication in the existential step of formula induction. Suppose a witness exists at $P^+(\vec x)$ in $X$. Discard a finite prefix so that $R_1$ holds at all indices $i\ge N$. As each discarded factor is elementary for membership, there is a witness $A_N$ at $P_N^+(\vec x)$. For $i\ge N$ take
$$
 m_i=\max\{m\le i\mid R_{m+1}(u_i,\beta,\gamma)\}.
$$
These integers tend to infinity. Use (12) successively with $A_i$ and $P_{i+1}^+(\vec x)$ to obtain $v_i$ with $R_{m_i}(v_i,\beta,\gamma)$ and
$$
 \begin{aligned}
 &\tau_N<\delta_N<\tau_{N+1}<\delta_{N+1}<\cdots,\qquad
       \tau_i=\delta_{v_i},\\
 &v_i^+(A_{i+1})=A_i,\qquad
 v_i^+P_{i+1}^+(\vec x)=P_i^+(\vec x).
 \end{aligned}
$$
Use lower bound $0$ at $N$ and $\delta_{i-1}$ thereafter. The new sequence from $N$ on is admissible with the same $\alpha$. For its product $Q$ let
$$
 a'=\bigcup_{i\ge N}(A_{i+1}\cap V_{\tau_i}).
$$
We have $Q^+(a')=A_N$ and $Q^+(\vec x)=P_N^+(\vec x)$. Indeed the witness cuts are compatible because each later map fixes $V_{\tau_i}$ pointwise. At cut $\tau_i$ the tail $P_{i+1}^+$ has the same restriction on $\vec x$ as the original tuple. Applying $v_N^+\cdots v_i^+$ to these cuts recovers the corresponding cuts at $Q(\tau_i)$, cofinal in $\lambda$. The induction hypothesis for the shorter formula and the new sequence now yields a source witness. The forward implication simply maps the witness. This proves the first part of (14).

For the assertion about truth levels, observe that $P_i(\xi)\le P(\xi)\le\gamma$. As $u_i(\beta)=\gamma$ and $u_i(P_{i+1}(\xi))=P_i(\xi)$, we have $P_{i+1}(\xi)\le\beta$. Thus $u_i^+$ is elementary from the structure at $P_{i+1}(\xi)$ to the one at $P_i(\xi)$. In $R_0$ one need only restrict the truth predicate to the smaller bound using that bound as a parameter.

Induct on the source label $\xi$, and within that induction on the formula, for all admissible sequences satisfying the bound. A valid truth query at $\nu<\xi$ uses the earlier assertion for $\nu$, with $P(\nu)<P(\xi)$. Validity of codes and assignments is handled by pure membership elementarity. At the existential step the same witness argument works with $\xi$ added to the tuple. Discarding the finite prefix now gives the witness at level $P_N(\xi)$, and $Q(\xi)=P_N(\xi)\le\gamma$ keeps the new sequence within the induction hypothesis. This proves (14).

## 8. The transitive set model

Take $A_0$ to be the graph of $j$. At step $i$ use Lemma 3 for $R_{i+1}(j,\kappa,j(\kappa))$ with the empty tuple and $A_i$. Choose the lower bounds in (12) so that the critical points $\delta_i$ increase strictly below $\kappa$. This gives
$$
 R_i(u_i,\kappa,j(\kappa)),\qquad
 u_i(\delta_i)=\kappa,\qquad u_i(\kappa)=j(\kappa),\qquad
 u_i^+(A_{i+1})=A_i.
$$
The critical point $\kappa$ is strongly inaccessible. For example $j$ gives the nonprincipal $\kappa$-complete measure $\{a\subseteq\kappa\mid\kappa\in j(a)\}$, with completeness checked on sequences of length below $\kappa$ in $D$. Hence $\alpha=\sup_i\delta_i<\kappa$, and this sequence is admissible.

For its product $P$ put $a=\bigcup_i(A_{i+1}\cap V_{\delta_i})$. The same cut computation as in Lemma 4 gives
$$
 P^+(a)=j,\qquad P(\delta_0)=\kappa,\qquad P(\delta_1)=j(\kappa).
$$
The first part of (14) implies that $a$ is the graph of an elementary self-embedding of $V_\alpha$ with critical point $\delta_0$ and critical sequence cofinal in $\alpha$. The assertions about the graph and the natural extension are first-order over the respective successor rank structures. Thus $P^+a^+=j_*P^+$ and $a(\delta_0)=\delta_1$.

Apply the second part of (14) at $\delta_0$ and $\delta_1$. The vertical maps in the following square are elementary, and the bottom arrow is elementary by (11).
$$
 \begin{array}{ccc}
 \mathcal M_{\delta_0}(Y)&\xrightarrow{a^+}&\mathcal M_{\delta_1}(Y)\\
 \downarrow P^+&&\downarrow P^+\\
 \mathcal M_\kappa(X)&\xrightarrow{j_*}&\mathcal M_{j(\kappa)}(X).
 \end{array}
$$
Commutativity gives elementarity of the top arrow. All the smaller structures, their truth relations and the witness belong to $V_\kappa$, which computes them correctly and satisfies ZFC. Hence $V_\kappa\models S$.

In particular $\mathsf{ZFC}+I0$ proves $\operatorname{Con}(S)$. If $S$ is consistent, Gödel's second incompleteness theorem precludes $S$ from proving the assertion (11) with its existentially quantified witness. The separation here compares sufficient theories. A lower bound on BLTY itself requires the separate reflection argument.
