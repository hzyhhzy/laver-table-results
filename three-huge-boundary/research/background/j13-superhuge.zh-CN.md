# 把 Goucher 的小见证界降到 $J_{13}(\gamma_{16})$ 以下

[背景材料目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

本文给出一个有限表的纸面证明。沿用 [Adam P. Goucher 的反射和见证提取定理](https://github.com/apgoucher/q5_bounds)，替换其中提供有限表数据的部分。Goucher 的 Lean 主定理针对 $q(5)$，下文的新结论不是其仓库已经形式化的定理。

## 1. 结论

记 $A_m$ 为 $2^m$ 元普通二进制 Laver 表，表元用模 $2^m$ 的余数表示，末元为 0，$v_m(0)=m$，非零时 $v_m$ 是二进赋值。$J_i$ 是第 $i$ 行，$j=J_1$。$P\ast R$ 是行的应用，$P(x)=v_m(P\ast_m2^x)$ 是行在点指标上的作用。行的普通复合另记为 $\circ$。

令

$$
\mathcal T=\mathrm{ZFC}+\text{存在真类多个 1-superhuge 基数},
\qquad L=f_{\varepsilon_0}(120).
$$

算术句、Hilbert 证明树、长度和基本列完全采用 [q5_bounds 的约定](https://github.com/apgoucher/q5_bounds/blob/master/README.md)。以 $W_{\mathcal T}(L)$ 表示这些长度不超过 $L$ 的有界算术存在句证明所对应的最小标准见证的最大值。空集按 0 处理。下面也会证明每一份这样的证明都有标准见证。

**定理。** 若某个 $m$ 满足 $13\ast_m65536\ne0$，令 $N=J_{13}(16)<m$。取

$$
X_0=J_{13}\ast J_{14},\qquad Q=X_0\ast J_{12},\qquad B=Q\ast J_7.
$$

则对每个有界算术矩阵 $\Delta$，若 $\mathcal T$ 有长度至多 $L$ 的 $\exists n\,\Delta(n)$ 的证明，则有标准自然数 $n<B(6)$ 满足 $\Delta(n)$。特别地

$$
\boxed{W_{\mathcal T}(L)< B(6)<N.}
$$

这里 $B(6)$ 读的是行 $B$ 在第 $2^6$ 列的二进赋值。$N$ 是第 13 行第 65536 列首次非零的表阶减一。在通常的临界点解释中 $J_{13}(\gamma_{16})=\gamma_N$。定理不假定首行曾达到周期 32，不用 I3，不预设 $\mathcal T$ 相容，也没有证明 $N$ 存在。

### 需要向原证明提供什么

在表阶 $d$ 下，一串 $z_0<\cdots<z_n<d$ 是四点网格，指每四个按序选出的点 $a'<b'<c'<d'$ 都有行，其临界点为 $a'$，且依次把 $a',b',c'$ 送到 $b',c',d'$。临界点记为 $\operatorname{cr}P=v_d(P)$。称一个四点网格是种子，若 $z_0=0$、非平凡时 $z_1=1$，且对 $i<k<n$ 有插值行 $I$ 满足

$$
I(0)=z_i,\qquad I(1)=z_k,\qquad I(2)<z_{k+1}.
$$

采用原证明的 [gridLimit](https://github.com/apgoucher/q5_bounds/blob/master/Q5Bounds/Q5/Lower/Epsilon.lean)。所需条件是，对每个 $2\le s<n\le\mathrm{gridLimit}$，给出四点网格 $z$、两行 $J,G$ 和三个点 $w,q,r$，满足

$$
\begin{gathered}
\operatorname{cr}J=0,\quad J(0)=q,\quad J(w)=r,\\
0<w<q<r<J(q)<J(r)=z_0,\qquad \operatorname{cr}G=z_0,\\
J(z_i)=G(z_i)<z_s\qquad(0\le i<s).
\end{gathered}\tag{1}
$$

这正是 [LiftData](https://github.com/apgoucher/q5_bounds/blob/master/Q5Bounds/Q5/Lower/LiftBase.lean#L20-L26)。为什么它足够见第 9 节。关键是 $G$ 要在多处与 $J$ 取相同的值，还要保证这些值在指定的第 $s$ 点之下。一条数值很大的长链本身没有提供这个性质。

## 2. 低位背景

下文在给定的 $A_m$ 里计算。可以先升高表阶至至少 17，投影相容性保证已经未饱和的读数保持不变。实际上 $N\ge16$ 已经足够。称一个点像未饱和是指严格小于 $m$。

使用普通有限表的如下性质。作用保序且不减小输入，固定临界点以下的点。若 $x<y$ 且 $P(y)<m$，则 $P(x)<P(y)$。记 $P\equiv_c R$ 为行号模 $2^c$ 相同。应用和复合保持同余，且

$$
\begin{gathered}
(P\ast R)(P(x))=P(R(x)),\qquad
\operatorname{cr}(P\ast R)=P(\operatorname{cr}R),\\
P\ast(R\circ S)=(P\ast R)\circ(P\ast S),\qquad P\ast R\equiv_{\operatorname{cr}P} R,\\
R\equiv_c S\ \Longrightarrow\,
P\ast R\equiv_{P(c)}P\ast S,\qquad P\circ R\equiv_{P(c)}P\circ S.
\end{gathered}
$$

最后一个式子也可由 $P\circ R=P\ast(R+1)-1$ 得到。同余读数只在一侧输出严格低于截断时使用。作用的复合以及这些有限表公式见[已有有限表证明第 2 节](https://github.com/hzyhhzy/laver-table-results/tree/main/finite-order/proof-length)。

设 $a=J_7(2)$。使用以下低位资料，均允许更高点饱和。

$$
\begin{gathered}
a\ge9,\quad J_{12}(2)=4,\quad J_{12}(4)=a,\quad
J_{13}(1)=4,\quad J_{13}(2)=16,\quad J_{13}(4)=a,\\
J_{14}(1)=4,\quad J_{14}(4)=16,\quad J_{15}(0,1,2)=(4,5,6),\\
J_8\equiv_a J_3\ast J_2,\quad J_{10}\equiv_a J_8\ast J_2,\quad
J_{11}\equiv_a j\circ j.
\end{gathered}\tag{2}
$$

多输入记号表示逐点列出，以下同。前两行的小常数可直接用 $A_9,A_{17}$ 核对。含 $a$ 的等式和第三行见[同一证明 §2.2](https://github.com/hzyhhzy/laver-table-results/tree/main/finite-order/proof-length)，特别是其中处理 $J_6(3)=m$ 的分支。另有 $J_{11}\circ j\equiv_5 J_{15}$，因为 $(J_{11}\circ j)(0)=4$，故该行加一恰被 $2^4$ 整除而不被 $2^5$ 整除。其余用到的低位读数在下文逐项写出。

现在 $\operatorname{cr}X_0=4,\ X_0(4)=a,\ X_0(a)=N$，所以

$$
\operatorname{cr}Q=2,\quad Q(2)=a,\quad Q(a)=N.
$$

这一步直接选用较低的 $Q$，不需把 $N$ 与 $J_{11}(4)$ 比较。置

$$
\delta=Q(3),\quad b=Q(4),\quad d_5=Q(5),\quad d_8=Q(8),
\qquad \xi=B(2).
$$

于是 $a<\delta<b<d_5<d_8<N$。对 $i\ge1$ 记 $g_i=Q\ast J_i$，令

$$
g=g_1,\quad h=g_2=g\ast g,\quad z=g_3=h\ast g,\quad B=g_7,\quad e=B\ast j.
$$

由应用恒等式及 $Q$ 固定 $0,1$，

$$
\begin{array}{ll}
g(0,1,a,\delta)=(1,a,b,d_8),&
h(1,a)=(a,b),\quad\operatorname{cr}h=1,\\
z(0,1,a,\delta)=(a,\delta,b,d_5),&
B(0,1,a)=(\delta,b,N),\\
\operatorname{cr}e=\delta,\quad e(\delta)=b,\quad e(b)=\xi,&
e(\xi)=B(4)<B(6)<N .
\end{array}\tag{3}
$$

特别地 $b<\xi$。定义

$$
T=e\ast h,\qquad K=T\ast g.
$$

因为 $g\equiv_2 j$，搬运到 $B$ 后有 $e\equiv_\xi B\ast g=g_8$。将 (2) 沿 $Q$ 搬运，得到

$$
e\equiv_\xi z\ast h,\qquad T\equiv_\xi g_{10},\qquad
K\equiv_\xi g_{11}\equiv_\xi g\circ g.\tag{4}
$$

这里 $T(1)=a,\ T(a)=\xi,\ \operatorname{cr}T=1$。因此 $K(0)=a,\ K(a)=\xi$，且 $K(1)=b$ 也可由 (4) 读出。

## 3. 把第二次复合限制在较低的点以内

令 $\varphi=g(2),\ \psi=h(2)$。先证

$$
a<\delta<\psi<\varphi<b,\qquad d_8<K(2)<\xi.\tag{5}
$$

写 $L_0=g\ast j$，则 $L_0(1)=a,\ L_0(a)=\varphi$，且 $h\equiv_\varphi L_0$。故 $\psi=L_0(2)<\varphi$。又有 $z=h\ast g\equiv_\psi L_0\ast j$，而 $(L_0\ast j)(a)=\psi$，在 $1$ 处严格读取即得 $\delta<\psi$。由 $K(2)<K(a)=\xi$ 和 (4) 得 $K(2)=g(\varphi)>g(\delta)=d_8$。

记 $c=T(2)=e(\psi)$，则 $b<c<\xi$。定义截短第二次复合所用的行

$$
K'=T\ast j,\qquad X=T\ast K',\qquad \nu=T(c).
$$

因为 $K'\equiv_c K$ 且 $K'(a)=c$，由 (4) 得

$$
X(\xi)=\nu,\qquad X\equiv_\nu K\circ K.\tag{6}
$$

这里 $\nu$ 确实未饱和。由 $h(\varphi)=g(\varphi)=K(2)$ 以及 (5) 得

$$
\nu=T(e(\psi))=e(h(\psi))<e(K(2))<e(\xi)=B(4).
$$

对每个 $i<\xi$ 都有 $K(K(i))=X(i)<\nu$。以下取

$$
t=K(b),\qquad A=K(\xi),\qquad C=K(t).
$$

从 (6) 在 $a,b$ 处读取，得到

$$
0<1<a<b<\xi<t<A<C<\nu<B(4)<B(6)<N<m.\tag{7}
$$

这里无需 $K(K(\xi))$ 未饱和。用 $X$ 代替直接的二次复合正是为了避开这个要求。

## 4. 提高共同读数的精度

本节是 [Precision](https://github.com/apgoucher/q5_bounds/blob/master/Q5Bounds/Q5/Lower/Precision.lean) 的低位改造。目标是

$$
K\equiv_{T(\delta)}e\ast z,\qquad K(d_5)<T(\delta).\tag{8}
$$

第一式由 $e\ast z=T\ast(e\ast g)$ 和 $e\ast g\equiv_\delta g$ 直接得到。以下不预设第二式。置

$$
U=K\ast g,\qquad D=(K\ast U)\ast K,\qquad F=D\ast g,\qquad W=F\ast g,\qquad M=F\ast K.
$$

$U$ 的临界点是 $a$，把 $a,b,\xi$ 分别送到 $b,\xi,t$。由 (4) 得 $U\equiv_\xi g_{12}$，故 $U(\delta)=d_5$，用到了 $J_{12}(3)=5$ 和 (5)。$K\ast U$ 临界点为 $\xi$。对 $x<\xi$ 有 $D(x)=K(U(x))$。因此

$$
D(0,1,a,b,\delta)=(a,b,t,A,K(d_5)),
\qquad D(d_8)<K(t)=C,
$$

最后一步用了 $d_8<\xi$ 和 $U(\xi)=t$。又 $D\equiv_\xi K$，从而 $F\equiv_\xi U,\ W\equiv_\xi g_{13}$。逐项得到

$$
F(1)=1,\quad F(a)=b,\quad F(\delta)=d_5,\quad
F(t)=A,\quad F(K(d_5))=D(d_8)<C.
$$

于是 $F(\xi)<A$。又 $W(a)>d_5$，因为 $g_{13}(a)=Q(16)>Q(5)$，且 $d_5<\xi$。即使 $Q(16)\ge\xi$，由同余也足以推出这个严格不等式。由 $W(d_5)=F(d_8)$ 和 (4) 得

$$
M(b)=F(\xi),\qquad M\equiv_{F(\xi)} W\circ W,\qquad
M(a)=W(W(a))\ge F(d_8)>F(d_5).
$$

等号的守卫是 $M(a)<M(b)=F(\xi)$。又 $M(F(d_5))=F(K(d_5))<C$，所以

$$
M(M(a))>F(K(d_5)).
$$

此处即使左侧饱和，仍有严格号。反设 $T(\delta)\le K(d_5)$。令 $P=F\ast(T\ast z)$，则

$$
P(b)=F(T(\delta))\le F(K(d_5))<C.
$$

另一方面 $z\equiv_\delta g\circ g$ 由 $J_3\equiv_3 j\circ j$ 沿 $Q$ 搬运得到。再沿 $T,F$ 搬运，得 $P\equiv_{P(b)} M\circ M$。这使得 $M(M(a))=P(a)<P(b)$，矛盾。至此 (8) 成立。

还需一行 $L_\ast$ 以便在指定位置拉开间隔。定义

$$
U_\ast=e\ast(g\ast J_2),\qquad L_\ast=U_\ast \ast g.
$$

$g\ast J_2$ 临界点为 $a$，把 $a\mapsto\varphi\mapsto g(4)$。于是 $U_\ast$ 临界点也为 $a$，且

$$
L_\ast\equiv_a g,\quad L_\ast(1)=U_\ast(a)=e(\varphi),\quad
L_\ast(a)<L_\ast(e(\varphi))=U_\ast(b).
$$

写 $u=e(\varphi)$。由 $\delta<\varphi<b$ 得 $b<u<\xi$，所以

$$
U_\ast(b)<U_\ast(u)=e(g(4))<e(b)=\xi.
$$

还要证明 $d_5<u$。由第 3 节的 $z\equiv_\psi L_0\ast j$ 和 $(L_0\ast j)(a)=\psi$ 可读出 $z(2)<\psi$。于是 $e(z(2))<u<\xi$，由 (4) 读出

$$
d_5=z(\delta)<z(\psi)=(z\ast h)(z(2))=e(z(2))<u.
$$

综上

$$
 L_\ast\equiv_a g,\qquad d_5<L_\ast(1)<L_\ast(a)<\xi .\tag{9}
$$

## 5. 在 $A$ 以下得到第一张网格，在 $C$ 以下得到第二张网格

### 5.1 根为 $a$ 的链如何变成网格

沿用 [Goucher 的前插引理](https://github.com/apgoucher/q5_bounds/blob/master/Q5Bounds/Q5/Lower/GridPrepend.lean)及[插值的归纳](https://github.com/apgoucher/q5_bounds/blob/master/Q5Bounds/Q5/Lower/Grid.lean)。为说明更换供给行之后条件仍成立，给出具体论证。

写 $\mathcal L(p;x,y;k)$ 表示从 $x$ 到 $y$ 的 $k$ 段严格上升链，每段 $r\to r'$ 有临界点为 $p$ 的行 $P$ 满足 $P(p)=r,P(r)=r'$，且 $y<m$。若

$$
\mathcal L(a;x,y;k),\qquad \xi<x,
$$

则有末点严格小于 $y$ 的长度 $k$ 的网格种子（长度指末下标）。从单点 0 开始，还维护每对相邻点都是某行在 $0,1$ 上的像。对每一段 $r\to r'$ 及其行 $P$，令

$$
R_0=P\ast(e\ast g),\qquad D_0=P\ast g .
$$

由于 $P$ 固定 $0,1,2$，且 $e$ 固定 $0,1,a$，故

$$
R_0(0)=D_0(0)=1,\quad R_0(1)=D_0(1)=r,\quad
D_0(r)=P(b)<P(u)=R_0(2),\quad R_0(r)=P(\xi)<r'.
$$

这里 $u<\xi<r$。对旧网格 $x_0,\ldots,x_l$，末点 $x_l<r$，前插得到 $0,R_0(x_0),\ldots,R_0(x_l)$。全部新点严格小于 $r'$。

旧四点轨道沿 $R_0$ 搬运。对以 0 开头、后三点为 $R_0(x_i),R_0(x_j),R_0(x_k)$ 的轨道，取插值行 $I(0)=x_i,I(1)=x_j,I(2)<x_{j+1}$。令 $V=R_0\ast I$，则 $V$ 固定 0。行 $V\ast D_0$ 的前两步正确，第三步输出严格低于 $V(R_0(2))\le R_0(x_k)$。由 adjustLast 将第三步提高到指定值。相邻点的像行由普通复合及恒等行给出。插值若首点非零，则把旧插值行左复合 $R_0$。若首点是 0，用相邻对 $x_j,x_{j+1}$ 的像行 $P'$，取 $R_0\ast P'$，其 $2$ 处像严格低于它在 $r=R_0(1)>2$ 处的像 $R_0(x_{j+1})$。归纳闭合。

### 5.2 两条实链

链可沿任一使末点未饱和的行搬运。另有链乘法

$$
\mathcal L(p;x,y;k),\quad\mathcal L(x;y,z;l),\quad p<x
\quad\Longrightarrow\quad\mathcal L(p;x,z;k2^l).
$$

对第二条链的每段用该段的行搬运第一条链并拼到其后，长度翻倍，旧链保留为前缀。参见 [AtlasEntrance](https://github.com/apgoucher/q5_bounds/blob/master/Q5Bounds/Q5/Lower/AtlasEntrance.lean)。

$j,J_3$ 给出 $\mathcal L(0;1,4;2)$，沿 $J_{13}$ 搬运给出 $\mathcal L(1;4,a;2)$。链乘法得 $\mathcal L(0;1,a;8)$。沿 $g$ 搬运并再次相乘得 $\mathcal L(0;1,b;2048)$。

为避免名称冲突，本小节重新命名若干辅助行。令

$$
M_0=K\ast K,\quad U=K\ast g,\quad P=M_0\ast U,\quad D=P\ast K,\quad E=D\ast g,\quad F=E\ast K,\quad V=P\ast E.
$$

所需点像可以由 (3)、(7) 逐一核对。

| 行 | 临界点 | 所需点像 |
|---|---:|---|
| $M_0$ | $a$ | $a\mapsto\xi,\ b\mapsto t,\ \xi\mapsto A,\ t\mapsto C$ |
| $U$ | $a$ | $a\mapsto b\mapsto\xi\mapsto t$ |
| $P$ | $\xi$ | $\xi\mapsto t\mapsto A\mapsto C$ |
| $D$ | $0$ | $0\mapsto a,\ 1\mapsto b,\ a\mapsto t,\ b\mapsto A$ |
| $E$ | $a$ | $a\mapsto b\mapsto t\mapsto A$ |
| $F$ | $0$ | $0\mapsto b,\ 1\mapsto t,\ t\mapsto A$ |
| $V$ | $a$ | $a\mapsto b\mapsto A\mapsto C$ |

取 $E$ 给的 $\mathcal L(a;b,t;1)$。把 $\mathcal L(0;1,b;2048)$ 沿 $F$ 搬运，得到 $\mathcal L(b;t,F(b);2048)$，其中 $F(b)<F(t)=A$。相乘并去掉第一段，得到

$$
\mathcal L(a;t,F(b);2^{2048}-1).
$$

由于 $\xi<t$，第 5.1 节给出长度至少 65535、末点严格小于 $A$ 的种子。截取前 65535 段记为 $x$。

### 5.3 保持原长度预算

[Diagonal.level_lt](https://github.com/apgoucher/q5_bounds/blob/master/Q5Bounds/Q5/Lower/Diagonal.lean) 只需网格种子。按 [Epsilon.before_six](https://github.com/apgoucher/q5_bounds/blob/master/Q5Bounds/Q5/Lower/Epsilon.lean) 中取得种子以后的同一计算，$120<124\le x_{124}$，$124+3(120+2)=490\le493$，故 $f_{\varepsilon_0}(120)<x_{493}$。由 gap 得 $2^{257}\le x_{259}$。再由 [price16](https://github.com/apgoucher/q5_bounds/blob/master/Q5Bounds/Q5/Lower/GridCost.lean) 和 [lowLine](https://github.com/apgoucher/q5_bounds/blob/master/Q5Bounds/Q5/Lower/GridLine.lean)，有

$$
\mathrm{gridLimit}\le x_{509}<k,\qquad
\mathcal L(0;1,y;k),\qquad y\le x_{510}<A .
$$

取 $E'=V\ast K$，它将 $0,1,A$ 分别送到 $a,A,V(t)$，其中 $V(t)<V(A)=C$。于是有 $\mathcal L(a;A,E'(y);k)$，可再次使用第 5.1 节。这给出任意 $n\le\mathrm{gridLimit}$ 的网格种子 $x_0,\ldots,x_n$，末点 $x_n<C$。下文只用这第二个种子。

## 6. 把指定断点和末点变成同一行的两个像

固定 $2\le s<n\le\mathrm{gridLimit}$。令

$$
Y=B\ast J_{15},\qquad R=Y\ast g .
$$

$\operatorname{cr}Y=\delta$，$Y(\delta)=B(4)$、$Y(\xi)=B(6)$。由 (5)、(7) 得

$$
R(0)=1,\quad R(1)=a,\quad
R(2)=Y(\varphi)>Y(\delta)=B(4)>\nu,
\qquad R(\nu)<R(Y(\delta))=Y(d_8)<B(6).
\tag{10}
$$

比较 $Y(\varphi)$ 时有 $\varphi<b<\xi$。这一步用的是较低的 $B\ast J_{15}$，不需要 $J_9(3)$ 的未饱和性。

因 $g(0)=1,\ g(1)=a,\ g(a)=b<R(2)$，对第二个种子以 $R,g$ 作前插，再删掉最后一点，得到四点网格

$$
y_0=0,\qquad y_i=R(x_{i-1})\quad(1\le i\le n).
$$

取插值行 $I(0)=x_{s-1},\ I(1)=x_{n-1},\ I(2)<x_n$，令 $H=R\ast I$。由临界点公式 $H$ 固定 0，且

$$
y_s=H(1),\qquad y_n=H(a),\qquad
H(\nu)<H(R(2))=R(I(2))<R(\nu)<B(6).
\tag{11}
$$

## 7. 在同一个网格上构造两个有共同读数的行

以下改写 [LiftBase](https://github.com/apgoucher/q5_bounds/blob/master/Q5Bounds/Q5/Lower/LiftBase.lean) 的核心计算。为免混淆，这里 $z$ 仍指第 2 节的行，最终网格写作 $Z_i$。

定义

$$
J=H\ast K,\quad P=H\ast g,\quad W=H\ast z,\quad U=H\ast e,\quad D=H\ast h,\quad
Z=H\ast(X\circ L_\ast),\qquad Z_i=Z(y_i).
$$

### 7.1 整张网格的上界和前段公式

由 (6)、(9)、(11)，

$$
Z_n=H(X(L_\ast(a)))<H(\nu)<B(6).
$$

所以 $Z_i$ 仍是四点网格。对 $i<s$，有

$$
Z_i=J(J(P(y_i))).\tag{12}
$$

具体地，$L_\ast\equiv_a g$ 给 $X\circ L_\ast\equiv_{X(a)}X\circ g$。再用 $X\equiv_\nu K\circ K$，且 $X(a)<\nu$，沿 $H$ 搬运后有

$$
Z\equiv_{H(X(a))} J\circ J\circ P.
$$

右边在 $H(1)$ 上的值恰为 $H(X(a))$。故在 $y_i<H(1)$ 时能够严格读取。另由 (9) 得

$$
J(J(H(d_5)))=H(X(d_5))<H(X(L_\ast(1)))=Z_s.\tag{13}
$$

### 7.2 构造辅助行

定义

$$
E_1=(W\ast P)\circ D,\qquad E=U\ast(W\ast E_1),\qquad G=J\ast E.
$$

$\operatorname{cr}D=H(1)$，$\operatorname{cr}(W\ast P)=H(a)>H(1)$，所以 $\operatorname{cr}E_1=H(1)$。于是

$$
\operatorname{cr}E=U(W(H(1)))=H(e(\delta))=H(b),\qquad
\operatorname{cr}G=J(H(b))=H(t).
$$

对任意 $v<H(1)$，置 $p=P(v),\ l=J(p)$。因为 $p<H(a)<H(\delta)$，所以 $U(p)=p$。又 $D(v)=v$ 且 $D\ast P=W$，从而

$$
D(p)=W(v),\qquad E_1(p)=(W\ast P)(W(v))=W(p).
$$

现在控制两次读取所需的截断。由 $K\equiv_\xi g_{11}$ 和 $J_{11}\circ j\equiv_5 J_{15}$ 得

$$
K\circ g\equiv_{d_5}g_{15},\qquad g_{15}(1)=d_5.
$$

沿 $H$ 搬运，利用 $v<H(1)$ 得 $l<H(d_5)$。再由 (8) 得

$$
J\equiv_{H(T(\delta))}U\ast W,\qquad
l<H(d_5)<H(T(\delta)),\qquad
J(l)<H(K(d_5))<H(T(\delta)).
$$

最后一串严格号也可以在 $T(\delta)$ 饱和时使用，因为 $H(K(d_5))=J(H(d_5))<m$ 由 (13) 及作用不缩小输入保证。

故在 $p,l$ 两处有

$$
l=U(W(p)),\qquad
E(l)=U(W(E_1(p)))=U(W(W(p)))=J(l).
$$

取 $v=y_i$，则 (12) 给出 $Z_i=J(l)$。这就证明了

$$
G(Z_i)=(J\ast E)(J(l))=J(E(l))=J(Z_i)<Z_s \qquad (i<s),
$$

其中严格号来自 $l<H(d_5)$ 和 (13)。

### 7.3 核对窗口和投影

取 $w=H(1),\ q=H(a),\ r=H(b)$。$J$ 临界点为 0。由 (3)、(4)、(7)、(11)、(12) 得

$$
J(0)=q,\quad J(w)=r,\quad
0<w<q<r<J(q)=H(\xi)<J(r)=H(t)=Z_0.
$$

这里 $Z_0=J(J(P(0)))=J(J(H(1)))$。连同第 7.2 节，恰好是 (1)。全部最终网格点、四点轨道输出、两个行的所需临界点和读数都严格小于 $B(6)$。投影到表阶 $B(6)$ 时它们逐个保持，因此 (1) 在 $A_{B(6)}$ 中成立。

## 8. 端点的意义

构造不要求 $J_{11}(4)$ 或 $J_9(4)$ 的未饱和性。与直接投影较高网格的区别在于换掉了起点 $J_{11}(4)$ 的生成方式，并用 (6) 把 $K$ 的二次复合只保留到所需位置。另一处必要改动是 (9)，否则把原来的行整体沿 $Q$ 搬运，会把某些输入推到 $Q(a)=N$，不再有下一次作用的空间。

还可以将定理的前提改为某阶有 $B(6)<m$，这里 $B$ 仍是第 1 节的同一个行词。在这种情形下，先把表阶升至至少 17，允许 $Q(a)$ 饱和。由 $B(6)<m$ 得 $\xi=B(2)<m$ 和 $b=B(1)<\xi$，从而 $a=Q(2)<b$。第 2 节 (4) 中的同余先在 $Q(a)=B(a)$ 处成立，再降至 $\xi$。为保证 $d_5,d_8$ 未饱和，先作第 3 节关于 $\delta,\psi,\varphi$ 的推导，得到 $d_8=g(\delta)<K(2)<\xi$，再用 $d_5<d_8$。其余严格比较只使用 $B(6)<m$。因此在该较弱前提下仍有 $W_{\mathcal T}(L)<B(6)$。

## 9. 与 Goucher 证明的接合处

以下说明第 1 节所用的替换，不把原始 Lean 主定理的不等号直接换一个端点。

1. [Lower.lean](https://github.com/apgoucher/q5_bounds/blob/master/Q5Bounds/Q5/Lower.lean) 中的 bounded_reflection 在选择有限表之前给出。证明的验证、数值输入及编译所需的长宽估计不涉及特定表阶。
2. [FiniteReflection.lean](https://github.com/apgoucher/q5_bounds/blob/master/Q5Bounds/Q5/Lower/FiniteReflection.lean) 的 programAt 给出对任意表阶成立的程序。boundFor 在末尾用 firstTable 初始化见证提取。把这一步所用的表阶换成 $d=B(6)$，并使用第 7 节的 (1)。
3. [Reduction.lean](https://github.com/apgoucher/q5_bounds/blob/master/Q5Bounds/Q5/Lower/Reduction.lean#L22-L38) 的 witnessAt 中周期假设仅传给 prepareAt。[Graph.lean](https://github.com/apgoucher/q5_bounds/blob/master/Q5Bounds/Q5/Lower/Graph.lean#L215-L224) 的 prepareAt 又只在调用 fundedDiagram 时使用它。用 (1) 提供同一类型的 LiftData 即可，此后的 initialise、install、publish、Clock.witness 都不再要求首行周期。程序输出的标准见证严格小于 $d$。
4. 于是原来的 symbolLimit 所覆盖的所有证明都有见证 $<B(6)$。收窄到 $L$，取最小见证的最大值即得所述不等式。这一步无须把“计算表出现某值”直接视为只有一个自由变量的有界公式。若另行推导某个指定算术句的证明长度，应同时指定有限计算记录的编码和证明系统。

## 10. 核验范围

CheckLow.lean（旧稿 `CheckLow.lean`） 中的合并定理 `j13` 以 $17\le m$、$J_{13}(2)=16$ 及 $J_{13}(16)<m$ 为前提。它给出 $B(6)<J_{13}(16)$ 和一组满足低位关系的行。对**任意**满足 $I(2)<\nu$ 的插值行，它还给出 $Z,J,G,w,q,r$，同时满足窗口不等式、末点界和如下共同读数条件

$$
Z(R(I(1)))< B(6),\qquad
\forall x<R(I(0)),\quad J(Z(x))=G(Z(x))<Z(R(I(0))).
$$

给定第 6 节的插值行，这里的 $R(I(0)),R(I(1))$ 正是 $y_s,y_n$。因此同一对 $J,G$ 同时适用于全部 $i<s$。

- LowCore.lean（旧稿 `LowCore.lean`） 核验第 2 至 4 节所需的低位关系、截断精度和第 6 节的行 $R$。其中 `makeCore` 只要求 $9\le m$ 和 $B(6)<m$。
- Joint.lean（旧稿 `Joint.lean`） 核验插值后的点像、上界及第 7 节的共同读数。证明使用已有的有限表基础（旧稿 `Base.lean`）和作用引理（旧稿 `ShortAction.lean`）。
- 本地复核脚本（旧稿 `verify.ps1`） 在已有有限表基础模块上依次编译所需文件，并用[小表程序](../../../finite-order/proof-length/small_tables.py)单独验算 $13\ast_{17}4=65536$。由投影相容性即得 $m\ge17$ 时 $J_{13}(2)=16$。[运行记录](../records/verification.txt) 显示合并定理仅使用 Lean 的三个常规公理。

第 5 节构造足够大的网格、第 6 节选择插值行、最后的投影和第 9 节对 Goucher 见证提取证明的改造仍由纸面论证覆盖。上述文件没有将新结论与 Goucher 仓库做端到端 Lean 联编。
