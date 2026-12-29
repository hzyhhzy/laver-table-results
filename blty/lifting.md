# Lifting by two levels of second-order elementarity

[Overview](README.md) · [Triangular array](triangle.md) · [Ground-to-extension argument](choice.md)

We work in ZFC. The method uses the inverse-product idea of Laver. For background see [Vincenzo Dimonte, *I0 and rank-into-rank axioms*, §6](https://arxiv.org/pdf/1707.02613#page=25). We give the versions for maps between different rank heights and for precisely the amount of elementarity needed in the array.

## 1. Cofinal maps and predicates

Throughout, $V_\alpha,V_\beta$ are true rank segments satisfying ZFC, of countable cofinality in the ambient universe. An elementary $p\colon V_\alpha\to V_\beta$ is cofinal if its ordinal images are cofinal in $\beta$. For any predicate $B\subseteq V_\alpha$ set
$$
                 p^+B=\bigcup_{\xi<\alpha}p(B\cap V_\xi).
$$
Use fixed finite tuple tags for relations, graphs and lists of parameters. We write $E_m(p)$ for cofinal elementarity with preservation and reflection of all $\Sigma^1_m$ formulas with arbitrary predicate parameters, using $p^+$ for those parameters. The quantifiers of the second sort range over the full power set of the domain. A first-order parameter can equally be supplied as a predicate for its singleton.

**Level zero.** Every cofinal elementary $p$ has $E_0(p)$. The extension commutes with Boolean operations and permutations of variables by restrictions. For a binary predicate $B$, let $X$ be its projection onto the first coordinate. At each $\xi<\alpha$ take an external increasing sequence $\theta_n$ cofinal in $\alpha$ and write

$$
 X\cap V_\xi=\bigcup_{n<\omega}
   \{u\in V_\xi:\exists v\in V_{\theta_n}\ B(u,v)\}.
$$

The sequence of sets on the right has a fixed finite rank bound above $\xi$ and belongs to $V_\alpha$, even if $(\theta_n)$ does not. Its image under $p$ is the sequence of their images since $p$ fixes $\omega$. Each image is calculated using a bounded restriction of $p^+B$, and $p(\theta_n)$ is cofinal in $\beta$. This is precisely projection of $p^+B$ below $p(\xi)$. Taking unions proves the assertion by induction on formulas.

In particular, if $q$ is a cofinal elementary self-embedding of $V_\alpha$, $p^+q$ is a cofinal elementary self-embedding of $V_\beta$. Apply level zero to the graph predicate, including the assertion of preservation for each fixed first-order formula. Bounded graph restrictions give

$$
              (p^+q)p=pq,\qquad
              p^+(q^+B)=(p^+q)^+(p^+B).
              \tag{1}
$$

For the latter, the section of $q^+B$ at $q(\xi)$ is $q(B\cap V_\xi)$. Take its image by $p$ using the restriction graph of $q$ through a height above $\xi$ and the identity on that graph, then use cofinality. Taking two maps in succession also gives $(pr)^+=p^+r^+$ for cofinal $r$ into the domain of $p$. For self-maps we write $p\triangleright q=p^+q$. The graph identities apply to arbitrary predicates, including maps, and make transport commute with finite application and composition words.

## 2. Complexity and a root lemma

Over a fixed $V_\beta$ a self-map is represented by its graph predicate. For cofinal elementary self-maps the graph of $h^+X$ is definable from $h,X$ by a first-order formula using bounded sections. We need the following syntactic bounds.

* $E_0(h)$ can be expressed both as $\Sigma^1_1$ and as $\Pi^1_1$. By §1 it suffices to require cofinal first-order elementarity. Assert a correct satisfaction predicate for first-order formulas exists and gives the required answers, or assert that all correct such predicates give them. Such a predicate exists externally and is unique. This argument also works with any specified finite list of predicate symbols.
* For $r\ge1$, $E_r(h)$ is expressible by a $\Pi^1_{r+1}$ formula. Recursively require $E_{r-1}(h)$ and downward reflection of every $\Sigma^1_r$ formula from $h^+B$ to $B$. Upward preservation follows by sending the first existential witness and using the lower level. For a specified predicate tuple the reflection implication is a disjunction of a $\Pi^1_r$ assertion and a $\Sigma^1_r$ assertion, hence has a $\Pi^1_{r+1}$ form. Quantify the tuple in its first block. For varying formula codes the truth predicate for the first-order matrix can be quantified with the polarity of the last block. Number and first-sort parameters can be coded together with the predicate tuple. This construction is uniform in $r$ by recursion on formula codes.

**Root lemma.** Suppose $e$ is a nonidentity $E_r$ self-embedding of $V_\beta$, $r\ge1$, and $\xi<\operatorname{crit}(e)=\theta$. Given $A,X\subseteq V_\beta$ there exist $h,X'$ such that

$$
 \begin{aligned}
    \xi<\operatorname{crit}(h)&<\theta,\qquad
      E_{\max(r-2,0)}(h),\\
     h^+A&=e^+A,\qquad h^+X'=X .
 \end{aligned}
 \tag{2}
$$

The existence statement with parameters $(\xi,\theta,A,e^+A,X)$ is $\Sigma^1_r$. For $r=1,2$ use the existential definition of $E_0$. After applying $e$ the parameters are $\xi,e(\theta),e^+A,e^+(e^+A),e^+X$. Take $h=e$ and $X'=X$ there. Reflection gives (2). This only prescribes the two displayed predicate images.

Two simple consequences will be used repeatedly. First, $E_i(p)$ gives downward reflection of $\Pi^1_{i+1}$ with parameters in the image. Send any proposed first universal argument upwards and reflect the remaining formula by $E_i$. Dually it gives upward preservation of $\Sigma^1_{i+1}$. Second, if $i$ is odd then for **self-maps** $E_i(e)$ implies $E_{i+1}(e)$. To reflect
$\exists X\,\varphi(X,e^+A)$ with $\varphi$ of class $\Pi^1_i$, take a target witness and apply (2). For $i=1$ the resulting $E_0(h)$ gives downward reflection of the matrix. For $i\ge3$ use the odd induction hypothesis on $E_{i-2}(h)$ to obtain $E_{i-1}(h)$, again sufficient. The identity map needs no argument.

It follows that finite application and composition words in $E_m$ self-embeddings have $E_m$. For $m>0$ take the largest odd $i\le m$. The property $E_i$ is $\Pi^1_{i+1}$ and is equivalent here to $E_m$. The acting map has $E_{i+1}$, so the image of a graph with $E_i$ has $E_i$. Composition uses functoriality. For $m=0$ apply §1.

## 3. Inverse products

**Lemma.** Let $P_t\colon V_\alpha\to V_\beta$ be cofinal elementary, eventually the identity on every bounded rank segment of $V_\alpha$. Suppose $P_t=e_tP_{t+1}$, where $e_t$ are $E_m$ self-embeddings of $V_\beta$ with critical points strictly increasing to $\alpha$ from below. Then $E_m(P_t)$ for all $t$.

Eventual fixation implies $V_\alpha\prec V_\beta$ by using a single late map on any finite tuple. Induct on $m$ for all such systems simultaneously. The case $m=0$ is §1. For $m>0$ the lower level holds already and we only need to reflect an assertion
$$
      \exists X\,\varphi(X,P_0^+B),\qquad \varphi\in\Pi^1_{m-1}.
$$
The same reasoning starts at any $t$. Include a cofinal sequence $c\colon\omega\to\alpha$ in a tagged parameter $B^*$ with $B$. Let $X_0$ witness the assertion. Apply (2) recursively to $e_t$, using $P_{t+1}^+B^*,X_t$. For $t>0$ take $\xi=\operatorname{crit}(e_{t-1})$ and at the first step take 0. We obtain

$$
 \begin{gathered}
 E_{\max(m-2,0)}(h_t),\qquad
 h_t^+(P_{t+1}^+B^*)=P_t^+B^*,\qquad h_t^+X_{t+1}=X_t .
 \end{gathered}
$$

Choice is available. The critical points of the $h_t$ strictly increase to $\alpha$. On $V_\alpha$ let $H_s$ be the eventual pointwise value of $h_s h_{s+1}\cdots h_{u-1}$ as $u$ increases. Each finite tuple stabilizes. Elementary inclusion and the finite products give elementarity into $V_\beta$.

The graph of $c$ is a predicate. Its images at each natural argument are its pointwise images, since all the maps fix $\omega$ pointwise. The compatibility of $B^*$ therefore gives $H_s(c(i))=P_s(c(i))$ by telescoping back from a sufficiently late $u$ with $P_u(c(i))=c(i)$. This proves cofinality. Also $H_s=h_sH_{s+1}$, and these maps eventually fix every bounded rank. Apply the preceding induction levels to this new system to get $E_{\max(m-2,0)}(H_s)$.

On each $V_\gamma$ below $V_\alpha$ the $X_t$ eventually agree, so let $X'$ be their limit on $V_\alpha$. Push its restriction at $\gamma$ back from a sufficiently late stage through the finite product. The result agrees with $X_0$ below $H_0(\gamma)$. By cofinality and the same argument for $B^*$,

$$
                   H_0^+X'=X_0,\qquad H_0^+B=P_0^+B.
$$

When $m=1$ use $E_0(H_0)$ on the matrix. Otherwise use downward reflection of $\Pi^1_{m-1}$ from $E_{m-2}(H_0)$. Thus $\varphi(X',B)$, proving the lemma.

One useful variant allows identity steps or steps with high critical points. Suppose the nonidentity critical points eventually exceed every $\xi<\alpha$ and there are arbitrarily late ones below $\alpha$. Group consecutive factors, ending each group at the **last** occurrence of the minimum remaining critical point. Each group is finite and critical points of the products are exactly the minima, increasing strictly to $\alpha$. Start this grouping at each index as needed.

## 4. One cell with a finite initial history

Use the independent [finite calculation and limiting factor](triangle.md#the-seeded-calculation) for a cell with generator $q$ on $V_\alpha$. There the finite history after its preliminary squares is $C_0$, with $C_0q=q^{|C_0|+1}$. Write $\eta=\operatorname{crit}(q)$, $L=q\triangleright q$ and

$$
 H_t=C_t\triangleright q,\quad R_t=H_t\triangleright(C_t q),\quad
 C_{t+1}=R_t C_t,\quad \rho_t=C_t(q(\eta)).
$$

Suppose $d_t\colon V_\alpha\to V_\nu$ are cofinal elementary with $d_t=d_{t+1}R_t$ and $d_t$ fixing $V_{\rho_t}$ pointwise. Let $z_t=d_t^+q$.

**Two-level lemma.** If $E_m(z_t)$ holds for cofinally many $t$, then $E_{m+2}(q)$.

For $s>t$, $d_t$ is $d_s$ composed with a finite word in $q$. Thus $z_t$ is a finite word in $z_s$ and all $z_t$ have $E_m$. We use (6)–(8) of [the seeded calculation](triangle.md#the-seeded-calculation), whose proof uses only ordinary elementarity and finite identities. For $t\ge1$ those formulas give
$$
 \begin{aligned}
 R_t&=M_{t+1} B_t N_t,\qquad N_t=H_t\triangleright R_{t-1},\\
 B_t M_t L^{b_t-1}&=L^{b_{t+1}-1},\\
 F_t&=d_t M_t L^{b_t-1},\qquad
 J=d_t^+H_t,\qquad \tau=J(\alpha)<\nu .
 \end{aligned}
$$

The $F_t$ stabilize on bounded segments to a cofinal elementary $F\colon V_\alpha\to V_\tau$ with $Fq=J\restriction V_\alpha$. Here $J$ acts on $V_\nu$, not the original finite-table symbol. Set
$$
       D_t=d_{t+1}M_{t+1}B_t,\qquad e_t=D_t^+N_t .
$$
Then $d_t=D_tN_t$ and
$$
      F_t=D_t N_t M_t L^{b_t-1}
         =e_t D_t M_t L^{b_t-1}=e_t F_{t+1}.
         \tag{3}
$$

Each $e_t$ is a finite word in $z_{t+1}$ by (1). To locate its critical point put $\xi_t=H_t(\rho_{t-1})=\operatorname{crit}(N_t)$. Since $d_t$ fixes $\rho_{t-1}$,

$$
    \operatorname{crit}(e_t)=D_t(\xi_t)
      <d_t(\xi_t)=J(\rho_{t-1}).
$$

For $\xi<\rho_{t-1}$, $N_t$ fixes $H_t(\xi)$, so $J(\xi)=D_t H_t(\xi)<\operatorname{crit}(e_t)$. This proves strict increase to $\tau$, since the $\rho_t$ increase to $\alpha$ and $J$ is continuous at $\alpha$ by countable cofinality.

Take $P_t$ to be the inverse product of $e_t,e_{t+1},\ldots$ on $V_\tau$. These are elementary into $V_\nu$ since $V_\tau\prec V_\nu$ by (8) and its proof in the seeded calculation. For each $x\in V_\alpha$, telescope (3) to a stage $s$ with $F_s(x)=F(x)$ and at which all later $e_u$ fix this point. This gives $P_t F=F_t$ and hence cofinality of $P_t$.

By §3 all $P_t$ have $E_m$. Set $K=F^+q$. By (1),

$$
        P_t^+K=F_t^+q,\qquad P_t K=(F_t^+q)P_t.
$$

The map $F_t^+q$ is a finite word in $z_t$ and has $E_m$. Transfer any formula and its predicate parameters along $P_t$ in the displayed commuting square and reflect back. This gives $E_m(K)$, using functoriality for all the predicate images.

Finally $Fq=KF=J\restriction V_\alpha$ has every finite level of second-order elementarity. Indeed $J$ carries the set $V_\alpha$ to $V_\tau$, with their full power sets available in $V_\nu$. On predicates $J$ agrees there with the extension of its restriction by cofinality. If $AB$ has all levels and $A,B$ have $E_i$, then $B$ has $E_{i+1}$. To reflect an existential assertion at level $i+1$ from the target of $B$, send a witness and its $\Pi^1_i$ matrix through $A$ and use reflection for $AB$. Preservation in the other direction follows from $E_i(B)$.

Begin with $E_0(F),E_0(q)$. Using the factorizations $KF$ and $Fq$ successively for $i=0,\ldots,m$ gives $E_{m+1}(F)$ and $E_{m+1}(q)$. Apply the cancellation once more to $Fq$ to obtain $E_{m+2}(q)$. This proves the lemma.

These arguments are inductions on finite levels for set structures. Their satisfaction relations, predicates, and all formula-code transformations are sets in the ambient ZFC model. They can therefore be used uniformly in the [simultaneous induction](triangle.md#simultaneous-induction-on-the-even-levels).
