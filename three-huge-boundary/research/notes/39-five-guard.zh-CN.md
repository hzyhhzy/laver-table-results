# 首动下标 5 的辅助行能用 q(9) 以下的表支付

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

以下所有行均为普通二进制 Laver 表的行。$m$ 为表阶，$x\ast y$ 是表乘法，$x\circ y=x\ast(y+1)-1$，$x(i)=v_m(x\ast2^i)$ 是行对下标的作用，$\sigma x=v_m(x)$。零的读数取 $m$。在读数未饱和时

$$
 (x\ast y)(x(i))=x(y(i)),\qquad \sigma(x\ast y)=x(\sigma y).
$$

令 $j=1,\ Y=7,\ \mu=Y(2),\ K=j(4)$。后面保留符号 $\mu$，不需要把 256 的具体计算放进证明。

## 结论与前提

在[大表证明](../lean/fine/FiveGuard.lean)所用的 4-huge 图中，可以取得一张 $j(8)<m$ 的有限表和三行 $G,M,R$ 满足

$$
\begin{aligned}
 \sigma G&=5,\quad j(7)<G(5)=M(0)=D,\\
 G(D)&=M(1),\qquad M(2)<R(2),\\
 R(0)&=1,\quad R(1)=2,\qquad R(9(3))<j(8).
\end{aligned}
$$

因此在 $j(8)=q(9)-1$ 阶表中仍可使用全部指定的未饱和读数。此处的 $9(3)$ 是第九行作用在下标 3 上。

这给出[第 13 篇](13-free-window.zh-CN.md)里网格所需的所有支付数据。唯一变化是公开行 $j$ 在 $w=3$ 的值为 $8$，**盖过**域界 $r=5$。所以需要把旧证明中的 $J(w)=r$ 放宽到 $r\le J(w)$。单凭本篇的表运算尚未证明关于 3-huge 的短证障碍。

## 第一跳如何越过 j(7)

令

$$
 S=3\ast2,\qquad P=S\ast3,\qquad C=P\ast1.
$$

[有限表恒等式](../../lean/Hinge.lean)给出 $P(0,1,2,4)=(2,4,K,j(8))$，于是

$$
 C(3)=5,\qquad C(4)=K,\qquad C(K)=j(8).
$$

第一式由模 $2^{17}$ 的 $C=12$ 读出，后两式是应用恒等式。令 $D=C(\mu)$。这里不能仅靠 $C(4)=K$ 就断言 $D$ 超过 $j(7)$。

在序数图上用 $\delta_i$ 写出下标对应的点，令 $s=\sup j''\delta_1$。由[低段读数](../lean/roof/LowPoints.lean)得

$$
 s<\delta_2,\qquad \delta_3<j(s),\qquad j(j(s))<\delta_\mu .
$$

$S$ 的首动点是 $\delta_3$，故 $S(s)=s$。将两次应用恒等式展开，

$$
 P(s)=P(S(s))=S(3(s))=3(2(s))=j(j(s)).
$$

于是

$$
 C(\delta_\mu)\ \ge\ C(P(s))=P(j(s))\ \ge\ P(\delta_3)>\delta_{j(7)}.
$$

末个严格不等式已在 [hingeThree](../lean/roof/HingeGap.lean) 中证明。由此 $j(7)<D$，见 [guardLower](../lean/fine/FiveGuard.lean)。

## 第二跳与网格

取

$$
 X=8\ast8,\qquad G=(C\circ X)\ast8,\qquad M=C\circ Y\circ11.
$$

第八行的读数为 $8(3)=4,\ 8(4)=\mu,\ 8(\mu)=Y(4)$。所以 $X$ 固定 3，将 $4,\mu$ 分别送至 $\mu,Y(4)$。结合 $11(0,1,2)=(2,4,\mu)$，得到

$$
 \sigma G=5,\quad G(5)=D=M(0),\quad G(D)=C(Y(4))=M(1),\quad M(2)=C(Y(\mu))=:\nu .
$$

这些都是[有限表等式](../lean/roof/FiveMoves.lean)。

接着取

$$
 B=(C\circ Y)\ast(2^\mu-1),\qquad R=B\ast9 .
$$

行 $2^\mu-1$ 把 $0,1$ 送到 $\mu,\mu+1$。由 $Y(0,1)=(3,4)$，

$$
 \sigma B=5,\quad B(5)=\nu,\quad B(K)=C(Y(\mu+1)).
$$

用到[图上两处严格界](../lean/fine/FiveGuard.lean)

$$
 9(5)<K,\qquad Y(\mu+1)<K.
$$

第一处来自 [core9](../../lean/StripCells.lean) 的低段，其输入界 $8(\sup j''\delta_2)$ 已超过 $\delta_5$。第二处由 $\mu<6(2)$ 和 $Y(6(2))=6(4)<K$ 得出，其中 [core6](../../lean/StripCut.lean) 的低段包含 $\delta_4$。于是

$$
 B(K)< C(K)=j(8).
$$

$B$ 固定 $0,1,2$，并且 $9(0,1,2)=(1,2,\mu)$。因此 $R(0,1)=(1,2)$ 且 $R(2)=B(\mu)>B(5)=\nu$。最后 $9(3)<K\le\nu$，故

$$
 R(9(3))\le R(\nu)=B(9(5))\le B(K)<j(8).
$$

见 [fiveBridge](../../lean/FiveBridge.lean)。

## 公开行

在 $j(8)$ 阶的投影中，令 $e=j(5)$，取首动下标 $e$、首像 $D$ 的行 $a=2^D-2^e$。因为 $8<e<D$，置 $J=a\ast j$ 后仍有

$$
 J(0,1,2,3,5)=(1,2,4,8,D),\qquad \sigma J=0.
$$

所需的原始顺序是 $0<1<2<3<4<5<8<D$。网格搬运保序，因而 $J(3)>5$ 且 $J(5)=G(5)$ 这两个条件可以同时保留。
