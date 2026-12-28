# 第 7 行的三重复合给出六条边，低于首行第 257 个阈值

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

本稿先给出**有限表图**。从这张图到 ZFC 加一个 3-huge 的短证障碍，需要处理六条边在证明解释器中的使用，另行讨论。全文区分两个前提，前两节用通常的 I3 嵌入确定很高的下标之间的次序，第三节以后只用有限表和已证明的有限引理。用 $q(257)$ 指**首行**周期达到 $2^{257}$ 的最小阶数。

## 1. 要传到有限表的一个不等式

固定 I3 嵌入 $j$。$J_1=j,\ J_{a+1}=J_a(j)$，作用在嵌入上的括号表示 Laver 应用。在序数参数处用通常的取值和复合，$J_i^k$ 为复合 $k$ 次。$a_0<a_1<\cdots$ 是生成临界点，$\kappa_i=j^i(a_0)$。$a_0,a_1,a_2,a_4$ 分别是 $\kappa_0,\ldots,\kappa_3$。令

$$
Y=J_7,\quad s=\bar j(a_1),\quad s_2=\bar j(a_2),\quad
u=\bar j(s),\quad v=J_3(s),\quad w=J_2(s),\quad d=j^2(s).
$$

$\bar f(x)=\sup_{\xi<x}f(\xi)$。关键估计是

$$
\boxed{Y^3(J_8(a_6))<j(a_{256}).} \tag{1}
$$

使用 [Dougherty I 第 20–24 页](https://arxiv.org/pdf/math/9205202#page=20)、[Dougherty II 第 25 页](https://arxiv.org/pdf/math/9503204#page=25)、[Dehornoy 命题 1.10](https://dehornoy.lmno.cnrs.fr/Surveys/Dgs.pdf#page=9) 的常用计算。已有[三重复合比较稿](../background/q17-5-threefold-input-20261202.zh-CN.md)和[短迹稿 §4](../background/89-three-huge-small-points.zh-CN.md)。所用恒等式为

$$
\begin{aligned}
J_{i+1}(J_i x)&=J_i(jx),&
\bar J_{i+1}(J_i x)&=J_i(\bar j x),\\
\bar J_{i+1}(\bar J_i x)&=\bar J_i(\bar j x),&
J_2(x)&\le j(x).
\end{aligned}
$$

上确界用于极限点。第二式把 $j$ 的整个受限函数沿 $J_i$ 搬运，第三式用第一式并对复合取上确界。还有

$$
a_1<s<a_2,\quad u<a_3<v<w<js,\quad
d=J_{11}(s)<a_{256}<J_5(s),\quad
J_7(a_2)=J_8(a_4)=J_{11}(a_2)=a_{256}.
$$

### 多留两格

短迹稿中的链直接给

$$
J_8(s_2)=\bar J_9(a_2)>J_9(s)
=\bar J_{10}(a_2)>J_{10}(s)
=\bar J_{11}(a_2)>J_{11}(s)
=\bar J_{12}(a_4)>J_{12}(s_2)
=\bar J_{13}(a_4)>J_{13}(a_2)=a_{16}.
$$

由 $J_7(a_1)=a_4$ 和 $s_2<a_4$，得

$$
J_7(s)=\bar J_8(a_4)>a_{16}.
$$

因此

$$
a_{258}\le J_8(a_6)<\bar J_8(J_7(s))
=J_7(u)<\bar J_7(a_3)=J_6(s).
$$

其中首个不等式只用 $J_8(a_4)=a_{256}$ 和下标严格递增，最后的等式用 $J_6(a_1)=a_3$。再用一次上确界转移，

$$
Y(J_8(a_6))<\bar J_7(J_6(s))=J_6(u)<J_6(a_3).
$$

故 $Y^2(J_8(a_6))<J_6(a_8)$，继而 $Y^3(J_8(a_6))<J_6(j(a_8))$。这个推导也可把 258 换成 $J_8(a_{16})$ 对应的下标。它避免了把 $Y(a_{256})<J_6(a_3)$ 擅自向上平移两个点。

### 控制 $J_6(j(a_8))$

$J_2(x)\le jx$ 给 $J_3(jx)\ge j^2x$。由 $J_3(j^2x)=j^3x$ 得 $J_4(j^2x)\le j^3x$。因 $J_4$ 固定 $s$，有

$$
J_4(js)=J_5(s)>a_{256}>d,\qquad
J_5(d)<J_5(J_4(js))=J_4(d)\le j^3s<j(a_{256}).
$$

为连接到这个上界，$u=\bar J_3(a_1)$ 的共尾数为 $a_1$，$J_4$ 的临界点为 $a_2$，故

$$
J_4(u)=\bar J_4(\bar J_3(a_1))=\bar J_3(s)\le v<js .
$$

此外

$$
J_3(v)<\bar J_3(w)=J_2(u)\le j(u),\qquad
J_2(w)<\bar J_2(js)=j(u)<j(v).
$$

分别用协变得

$$
J_5(js)>J_4(ju)>J_3(jv)>j^2w.
$$

由 $w>a_3$ 得 $jw>a_8$。于是

$$
J_6(j(a_8))<J_6(j^2w)<J_6(J_5(js))=J_5(d)<j(a_{256}).
$$

这就证明了 (1)。

## 2. 切回普通有限表

取 $m$ 为 $Y^3(J_8(a_6))$ 的下标加一，由 (1) 有 $m<q(257)$。以下 $f_b(t)=v_m(b\ast2^t)$，零的赋值为 $m$。行直接写作下标函数，大写字母兼指相应表元素。复合行满足 $(A\circ B)(x)=A(B(x))$，应用行满足 $(A\ast B)(A(x))=A(B(x))$。由 [Dougherty–Jech](https://arxiv.org/pdf/math/9209202) 的投影，(1) 以下的全部严格临界点比较都传入该表。

写 $J=1,Y=7,T=14,\ a=256,\ \nu=Y^3(a)$。下标数据为

$$
Y(0)=3,\quad Y(1)=4,\quad Y(2)=256,\quad
\sigma(T)=1,\quad T(1)=4,\quad T(4)=16,\quad T(16)=256 .
$$

令 $c_i=Y^i(0)$，则 $c_i<c_{i+1}$，$c_4=J_6(J(4))\ge J(4)$。后一式在下标语言中用 $Y=6\ast1$，所以 $\nu>c_4$，特别有 $q(5)\le\nu$。$Y(2)=256$ 与 $T(16)=256$ 亦可由[有限对角计算](../background/06-Q16.zh-CN.md)和 $T=13\ast1$ 得到。

## 3. 直接产生插值所需的行

**从本节起只需 $Y^3(J_8(6))<m$ 与 $m\ge9$。** 精确的常数 $a=256$、$T(4)=16$ 可以分别换成 $a=Y(2)$、$k=J_{13}(2)$，保留 $5<k<a$。改用 $E=J_8\circ J_{15}$。小表给 $J_{15}(0),J_{15}(1),J_{15}(2)=4,5,6$，协变给 $J_8(4)=Y(2)$。取

$$
B=Y\ast(Y\circ Y\circ E),\qquad R=B\ast1 .
$$

则 $\sigma B=3$，因为 $Y\circ Y\circ E$ 在 0 上严格移动。协变立即给出

$$
 B(3)=Y^3(a)=\nu,\qquad B(4)=Y^3(J_8(5)),\qquad B(a)=Y^3(J_8(6))<m .
$$

由于 $B$ 固定 0、1、2，再次协变得到

$$
\boxed{R(0)=1,\quad R(1)=2,\quad \nu<R(2)=B(4),\quad R(\nu)=B(8)<m.} \tag{2}
$$

这里 $R(1)=2$ 很重要。简单地把第二个位置也放得很高会破坏后面的分裂。

## 4. 六条边

对每个允许的网格长度 $n$、分点 $2\le s<n$，在上面同一个 $A_m$ 中取原有的 [GridSeed](../../../two-superhuge/lean/Q5Bounds/Q5/Lower/GridBase.lean) $u_0,\dots,u_{n+4}$，$u_0=0,u_1=1$，终点至多 $J_9(3)<J_1(4)<\nu$。这部分在 $A_m$ 本身直接使用 [funded 的取种子部分](../../../two-superhuge/lean/Two/Diagram.lean)。种子每四个点都是一行的连续四个临界像（含首动点），且对 $i<k<n+4$ 有一行 $I$ 使 $I(0)=u_i,I(1)=u_k,I(2)<u_{k+1}$。

置 $t_0=0,t_{i+1}=R(u_i)$，由 (2) 和 [prepend](../../../two-superhuge/lean/Q5Bounds/Q5/Lower/GridPrepend.lean) 是四点网格。令 $I$ 插值 $u_{s-1},u_s$，设 $A=R\ast I$。有

$$
A(0)=0,\quad A(1)=t_s,\quad A(2)=t_{s+1},\quad A(\nu)<t_{s+2}.
$$

再将 $u_s,u_{n+1},u_{n+2},u_{n+3}$ 的轨道行沿 $R$ 搬运得到 $B'$。其首动点为 $t_{s+1}$，接着依次送至 $t_{n+2},t_{n+3},t_{n+4}$。置 $H=B'\circ A,\ P=H\ast1$。则

$$
 H(0)=0,\quad H(1)=t_s,\quad H(2)=t_{n+2},\quad H(\nu)<m .
$$

对 $x<t_s$，$(A\ast1)(x)<(A\ast1)(t_s)=t_{s+1}$，$B'$ 固定这两个低位置 $x,(A\ast1)(x)$，故 $P(x)<t_{s+1}$。

记

$$
V=H\ast Y,\quad U=H\ast T,\quad L=(T\ast T)-1,\quad
M=H\ast L,\quad G=V\ast(V\ast(V\ast U)),\quad Z=V\circ V\circ V\circ M .
$$

由前驱公式得 $L(0),L(1),L(2)=4,k,a$。因而

$$
Z(H(2))=H(\nu)<m .
$$

取

$$
 p_i=V^i(0),\qquad b_i=V^i(H(1)),\qquad 0\le i\le3 .
$$

注意 $p_0=0,b_0=H(1)$，$Y(0)=3>1$。分布和边为

$$
0=p_0<b_0<p_1<b_1<p_2<b_2<p_3<b_3<Z(0),
\qquad V(p_i)=p_{i+1},\quad V(b_i)=b_{i+1}\quad(i<3).
$$

且 $r=b_3$ 满足

$$
 \sigma G=r,\qquad G(r)=V(r)=Z(0).
$$

对 $x<H(1)$，[低段一致引理](../../../two-superhuge/lean/Two/Diagram.lean)分别用于 $L,T\circ1,Y\circ1$ 在 0 一致为 4，以及 $T\circ L,L\circ1$ 在 0 一致为 $k$，给

$$
 M(x)=U(P(x))=V(P(x)),\qquad U(M(x))=M(P(x)).
$$

所需 $H(5),H(k+1)$ 均未饱和。故令 $d_x=V^3(P(x))$ 有

$$
 G(d_x)=V(d_x)=Z(x),\quad G(Z(x))=Z(P(x))<Z(t_{s+1}).
$$

从而

$$
(G\ast V)(Z(x))=(G\ast G)(Z(x))=G(Z(x)).
$$

取 $z_i=Z(t_i)$ 对 $i<s$，$z_i=Z(t_{i+1})$ 对 $s\le i\le n$。所有下标严格小于 $H(2)$，网格保留四点轨道，且

$$
(G\ast V)(z_i)=(G\ast G)(z_i)=G(z_i)<z_s\qquad(i<s).
$$

所以同一张 $A_m$ 中得到了[二层图](../../../two-superhuge/lean/Two/Diagram.lean)的六边对应物。它比四边图多出 $p_2\mapsto p_3$ 和 $b_2\mapsto b_3$，反射域上界为 $b_3$，严格越过 $p_3$。

## 5. 当前结论的范围

六边图的有限部分由 $Y^3(J_8(6))<m$ 推出。I3 下还能取 $m<q(257)$。这里尚未给出从这张图解释所有规定篇幅的 ZFC 加 3-huge 证明的核验，也不能将 I3 下的下标比较无条件用于只假设首行达到第 257 个阈值的有限表。即便把短证明障碍全部接通，也不能说一个真的固定有限计算在该理论里绝对不可证。

## 6. 已经实际检查的部分

[ThirdEntrance.lean](../../lean/ThirdEntrance.lean) 的 `gate` 和 `relay` 从 $9\le m$ 及 $Y^3(J_8(6))<m$ 推出第 2 节所需的首行周期和式 (2)。[ThirdDual.lean](../../lean/ThirdDual.lean) 的 `dual3` 给出完整的双重一致性。[ThirdDiagram.lean](../lean/fine/ThirdDiagram.lean) 的 `funded3` 证明每个 $n\le\mathrm{gridLimit}$ 及 $2\le s<n$ 有 `Diagram3 F m n s`。三者使用已核验的 two-superhuge 模块，在 Lean 4.33.1 的编译检查中只列出 `propext`、`Classical.choice` 和 `Quot.sound`。这三个文件尚未覆盖第 1 节和从图导出短证明障碍的部分。
