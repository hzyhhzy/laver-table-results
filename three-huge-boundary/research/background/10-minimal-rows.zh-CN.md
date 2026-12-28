# 两种对角增长的最小行

[背景材料目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

$C(a,b)=2^b-2^a,\ E_b=2^b-1,\ \ell_b=2^b-2,\ g_b=2^b-3$。使用[有限工具](02-finite-kit.zh-CN.md)、[指数对角](03-diagonal.zh-CN.md)和[长前缀](04-long-prefix.zh-CN.md)，特别是桥链、平方宽度界、指数型与线性取等刚性。以下不需要 I3。

## 1. 加法和障碍

设 $0<a<b,\ H=C(a,b)$，所以 $H$ 是临界下标 $a$、首像 $b$ 的原生行。在 $A_d$ 内，$d>b$。

* 若 $1\le y<2^a$，且对所有 $1\le i<y$ 有 $F_i(a)>b$，则在 $d\le F_H(b)+1$ 的范围内有 $H\ast y=H+y$。这正是[04 第 3 节](04-long-prefix.zh-CN.md)的加法提升。从 $A_b$ 反向幂行开始，旧周期指数至多 $b$，故后缀提升给 $p_{t+1}(H+i)\le p_{b+1}(i)\le a$。若 $F_H(b)$ 在 $A_d$ 已截断，此论证也直接给出加法。
* 反之，在 $F_H(b)=d-1$ 时，若 $H\ast y=H+y,\ 1\le y<2^a$，则所有 $1\le i<y$ 都满足 $F_i(a)>b$。事实上 $p_d(H)=b+1$，首周期递增迫使 $H\ast j=H+j$ 对 $1\le j\le y$ 成立。若 $F_i(a)\le b$，则由复合行公式 $p_d(H+i)=p_{b+1}(i)>a$。所以 $(H+i)\ast(H+1)\ne(H+i)\ast1$，与递推矛盾。
* 更一般地，设 $H$ 是任意行，$c(H)=a,\ F_H(a)=b$，若 $H\ast y<2^b$ 且该输出非零，则 $H=C(a,b)$ 在该表中精确成立。因为低 $b$ 位已由临界首像决定，且 $H<H\ast y$。

使用范围的另一种说法是，设 $F_H(b)\ge u$，要证等号只需在 $A_{u+1}$ 应用第一条。假如要排除等号则用第二条。

## 2. 线性对角交替

记 $l_k=2^{2^k}$，定义

$$
 \mathcal L_b=\{1\le i\le\ell_b:F_i(b)=b^2\}\quad(b=l_k).
$$

每次在 $A_{b^2+1}$ 读等号。由平方宽度界，这些是达到最小可能值的行。位伸展给 $\ell_b\in\mathcal L_b$。
当 $k$ 为奇数时，$\mathcal L_b=\{\ell_b\}$。当 $k\ge2$ 为偶数时，$C(\sqrt b,b)\in\mathcal L_b$。

证明从 $b=4$ 开始，因指数对角界 $F_i(4)\ge256\ (1\le i\le13)$，结论成立。设 $b=a^2$。若 $\mathcal L_a=\{\ell_a\}$，则 $H=C(a,b)$ 的 $F_H(b)\ge b^2$。上节加法给 $H\ast\ell_a=\ell_b$，协变性得 $F_H(b)=F_{\ell_b}(b)=b^2$。

若已知 $C(w,a)\in\mathcal L_a$ 且 $2\le w<a$，先证

$$
 2\le c(H)=r<b,\ F_H(r)\ge b \quad\Longrightarrow\quad F_H(b)>b^2 . \tag{1}
$$

当 $r\le a$，$H\ast\ell_a$ 的前两像为 $0,F_H(a)$，在输入 $F_H(a)$ 的像为 $F_H(b)$。线性下界给出结论，除非 $r=a,\ F_H(a)=b$ 且恰好取等。这时线性取等刚性强制 $H\ast\ell_a=\ell_b$，因为首两个零位和其后所有高位都已确定。第 1 节的障碍 $C(w,a)<\ell_a$ 排除这种等号。对 $r>a$，使用[有限工具的桥链](02-finite-kit.zh-CN.md)从 $a=\sqrt b$ 到 $b-1$ 的部分按 $r$ 递增归纳。

对 $1\le x<\ell_b$，若 $F_x(1)\ge b$，则 $F_x(0)>0$。等于 1 时用指数界，超过 1 时用 $x\ast g_b$ 和 (1) 即可。若 $2\le F_x(1)<b$，沿桥链跨越 $b$ 用 (1)。若 $F_x(1)=1$ 而 $F_x(a)<b$，也沿从 $a$ 起的桥链解决。当 $F_x(1)=1,\ F_x(a)\ge b$，对 $x\ast\ell_a$ 用线性界；取等只可能在 $F_x(a)=b$。此时 $x\ast C(w,a)$ 的临界下标 $F_x(w)$ 在 $[2,b)$，首像为 $b$，次像为 $F_x(b)$，又由 (1) 排除。归纳完成。

## 3. 指数对角交替

设 $n_0=2,\ n_{j+1}=n_j^{n_j}$，

$$
 \mathcal K_b=\{1\le i\le g_b:F_i(b)=b^b\}\quad(b=n_j).
$$

在 $A_{b^b+1}$ 读等号。$g_b\in\mathcal K_b$，且 $1\le x\bmod 2^b\le g_b$ 时 $F_x(b)\ge b^b$。当 $j\ge2$ 为偶数时，$\mathcal K_b=\{g_b\}$。当 $j\ge3$ 为奇数时，$C(n_{j-1},b)\in\mathcal K_b$。

若 $b=a^a,\ \mathcal K_a=\{g_a\}$，则 $H=C(a,b)$ 的 $F_H(b)\ge b^b$。和线性情形相同，由 $H\ast g_a=g_b$ 得等号。若已知 $C(w,a)\in\mathcal K_a,\ 2\le w<a$，先证明

$$
 2\le c(H)=r<b,\ F_H(r)\ge b \quad\Longrightarrow\quad F_H(b)>b^b . \tag{2}
$$

当 $r\le a$，对 $H\ast g_a$ 用指数下界及取等刚性，等号会强制 $r=a,\ H\ast g_a=g_b$，与 $C(w,a)<g_a$ 和第 1 节的障碍矛盾。余下对 $r>a$ 用[指数对角第 1 节](03-diagonal.zh-CN.md)从 $a$ 至 $b-1$ 的桥覆盖归纳。把此证明用于 $1\le x<g_b$，按上一节末段逐项替换 $\ell_a$ 为 $g_a$，线性界为指数界即可。唯一须另说的是 $F_x(1)\ge b,\ F_x(0)=1$ 时，指数下界取等只允许 $x=g_b$，已经排除。归纳起步用 $2\to4\to256$ 的行 $C(2,4)=12$，其值由[03](03-diagonal.zh-CN.md)宽度 4 的结论 $F_{q_4}(4)=256$ 给出。

## 4. 奇数层最靠前的取等行

取 $N=n_j,\ j\ge2$ 偶数，$T=N^N,\ S=T^T,\ B=C(N,T)$。则

$$
 \boxed{\min\mathcal K_T=B.} \tag{3}
$$

**构造相交的两座桥。** 设 $v=\sqrt N,\ w=\sqrt v$。有 $N=l_k$，其中 $k$ 为奇数且 $k\ge3$。这是因为从 $l_k$ 到 $l_k^{l_k}$ 时下标变为 $k+2^k$，从 $k=1$ 起一直是奇数。第 2 节给 $\ell_v$ 和 $C(w,v)$ 两行实现

$$
 1\to v\to N,\qquad w\to v\to N.
$$

用 $g_N$ 搬运，记 $R=N^v,\ Z=N^w$，得到两座桥

$$
 N\to R\to T,\qquad Z\to R\to T,\qquad N<Z<R .
$$

还需从 $R$ 覆盖至 $T-1$。将到 $N$ 的通常桥链从 $v$ 起的部分用 $g_N$ 搬运，即覆盖至 $N^{N-1}\ge\sqrt T$。接上到 $T$ 的通常桥链从 $\sqrt T$ 起的部分。

**限制临界下标。** 在 $A_{S+1}$ 证明若 $2\le c(H)=r<T,\ F_H(r)\ge T$，则

$$
 F_H(T)=S\quad\Longrightarrow\quad r=N,\ H=B. \tag{4}
$$

当 $r\le N$，照上节对 $H\ast g_N$ 用指数下界及取等刚性，得到 $r=N,\ H\ast g_N=g_T$，故 $H=B$。当 $N<r<R$，用第一座桥，所得临界下标为 $N$，临界像严格大于 $T$。当 $r=R$，用第二座桥，所得临界下标为 $Z$，已由前一种情形排除。最后 $r>R$ 时用覆盖从 $R$ 开始的部分逐步归纳。以上也证明了同一临界假设下 $F_H(T)\ge S$，这是[03](03-diagonal.zh-CN.md) 的原下界。

**任意起始行。** 假设 $1\le x<B$ 且 $F_x(T)=S$。若 $F_x(N)<T$，则 $F_x(T-1)\ge T$。沿上面的桥从 $N$ 跨越 $T$，(4) 迫使跨越前的点是 $N$ 且后一像恰为 $T$。故只可能 $F_x(N)=N,\ F_x(R)=T$。然而第二座桥给出的临界下标 $F_x(Z)$ 严格在 $N,T$ 间，矛盾。

现有 $F_x(N)\ge T$。若 $F_x(1)=1$，对 $x\ast g_N$ 用指数界，得 $F_x(N)=T$。由于 $x$ 固定 0、1，它的低 $N$ 位或者全零，或者落在 $[1,g_N)$。后者由第 3 节及其临界证明排除（(2) 同样适用于高位任意的混合块，余数在 $[1,g_N)$），因为会有 $F_x(N)>T$。所以 $c(x)=N,\ F_x(N)=T$，由 (4) 得 $x=B$，矛盾。

若 $2\le F_x(1)<T$，用 $t=g_N\ast g_N$ 给出的 $1\to N\to T$。由 (4)，必有 $F_x(1)=N,\ F_x(N)=T$。第 3 节同样排除低 $N$ 位在 $[1,g_N)$。若低位等于 $g_N$，则取等刚性强制 $x=g_N$（用 $x<B<2^T$），与[长前缀](04-long-prefix.zh-CN.md)的 $F_{g_N}(T)>S$ 矛盾。否则低位只能是 $\ell_N$。这时 $F_x(0)=0$，令 $y=x\ast g_N$。有

$$
 F_y(0)=N,\qquad F_y(N)=T,\qquad F_y(T)=S .
$$

故 $N<F_y(1)<T$，由 $y\ast t$ 再用 (4) 立即矛盾。

若 $F_x(1)\ge T$，因为 $x<B$，必有 $N\le F_x(0)<T$。由 $x\ast g_N$ 用 (4) 迫使 $F_x(0)=N$，于是 $x=B-1$。但 $B-1=g_N\circ g_N$ 在 $A_{S+1}$ 中由[04](04-long-prefix.zh-CN.md)成立，由 $F_{g_N}(T)>S$ 得 $F_{B-1}(T)>S$，仍矛盾。至此 (3) 得证。
