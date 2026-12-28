# 将更低的障碍化为一行的四项要求

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

在通常有限表 $A_m$ 中证明一个**充分条件**。它还没有给出比 $q(17)$ 更低的无条件定位。下文行的下标作用用函数记号，$\ast$ 是 Laver 应用，$\circ$ 是普通复合。

设 $j=J_1$，用行号表示 $J_i$，记

$$
 A=J_7(2),\quad \chi=J_{10}(4),\quad \xi=J_9(3),\quad
 \eta=J_9(4),\quad K=j(4).
$$

足以找到一行 $R$ 满足

$$
 \boxed{R(1)=3,\qquad R(2)=8,\qquad j(R(3))\le R(4),\qquad R(\eta)<m.} \tag{1}
$$

这里 $R(0)$ 和 $R(3)$ 可以不指定。末个严格界给 $4\le\eta<m$，所以 $j(R(3))$ 未饱和。由 $R(2)=8$ 知 $R(3)\ge9$。若在 $m<q(16)$ 取得 (1)，就能把解释 3-huge 短证明所需的有限图降到该处。程序可先寻求 $R(\eta)<j(15)$，然后投影到 $R(\eta)+1$。

## 1. 真正需要的窗口

原[六边图](03-third-diagram.zh-CN.md)从两条轨道给出若干点。其中提供给解释器的公开对象只用到了

$$
 \sigma J=p,\quad p \longmapsto b \longmapsto q \longmapsto v,\quad
 u\longmapsto r\longmapsto D,\qquad
 p<b<q<u<v<r<D .
$$

在 [GraphSetup.fill](../lean/fine/Q5Bounds/Q5/Lower/GraphSetup.lean) 中放入的左端是 $u$。旧构造把它写为 $J(w)$，但 $w$ 并没有出现在元组中。在 [GraphBasics](../lean/fine/Q5Bounds/Q5/Lower/GraphBasics.lean) 中验证的是 $Ju=r$。所以可把 $u$ 直接作为日后沿行搬运的一个位置。搬运后的 $u$ 取搬运前 $u$ 的像。沿首动点不低于 $D$ 的行推移时 $u$ 保持不变。由此，[Window](../lean/fine/Q5Bounds/Q5/Lower/Graph.lean) 的保持及推移不再需要 $u$ 的前像。

下文构造 $p=0$ 的情形，给出两次跳跃以及 [09](09-grid-two-images.zh-CN.md) 的条件。09 的整个搬运仍用同一行来搬运 $u$，无须为它取前像。这里给出的是对有限图接口的纸面改动，已核验的 q(17) 工程保留原来的较强前提。

## 2. 三个小插值

[原有低位恒等式](../../lean/Q5Bounds/Q5/Lower/AtlasConstants.lean)、[精度不等式](../../lean/Q5Bounds/Q5/Lower/Precision.lean)和[第 9 行比较](../../lean/Q5Bounds/Q5/Lower/Atlas.lean)给出

$$
 J_9(0)=1,\ J_9(1)=2,\ J_{10}(1)=2,\ J_{10}(2)=A,\quad
 J_{11}(5)<J_{10}(3)<\chi<\xi<\eta<K.
$$

另外 $J_{12}(2)=4,\ J_{12}(4)=A$，故 $J_{13}(4)=A$。由 $11\equiv j\circ j$ 在高度 $A$ 一致，沿 $12$ 搬运后，在 $2$ 读取，得到

$$
 J_{13}(J_{13}(2))=(12\ast11)(2)<(12\ast11)(4)=J_{11}(4).
$$

这里先在右侧取得未饱和上界再换行，见 [belowTheta](../../lean/Two/SmallGate.lean)。只需这些关系，不必代入 $A=256$。

记 $I=10$，取

$$
 T=13\ast15,\qquad L=13\circ14\circ j,\qquad X=9\ast7 .
$$

由 $J_{15}(0)=4,\ J_{15}(4)=8$ 及 $J_{14}(1)=4,\ J_{14}(2)=8,\ J_{14}(4)=J_{13}(2)$，有

$$
\begin{aligned}
 &\sigma T=1,\quad T(1)=A,\quad T(A)=J_{13}(8)=c,\\
 &L(0)=A,\quad L(1)=c,\quad L(2)=J_{13}(J_{13}(2))=d<I(3),\\
 &\sigma X=1,\quad X(1)=\xi,\quad X(2)=\eta .
\end{aligned}
$$

末行用 $J_7(0)=3,J_7(1)=4$。$J_{13}(2)>8$ 可用 $A_9$ 验证。故 $A<c<d<I(3)$。

## 3. 同一行提供两处空隙

令 $H=R\ast I$。则 $\sigma H=3$，且

$$
 H(3)=R(2)=8,\qquad H(8)=R(A),\qquad
 H(9)\le H(R(3))=R(I(3)),\qquad H(j(9))\le R(\chi)<m .
$$

下面一直在 $H(R(3))$ 处取上界。只在 $R(3)=9$ 的特例，才可直接将它换成 $H(9)$。

取 $Y=H\ast j$，其首动点为 0，令

$$
 p=0,\quad b=1,\quad q=2,\quad u=3,\quad v=Y(2)=H(4),\quad r=Y(3).
$$

因 $Y(H(3))=H(8)$，有 $8<v<r<R(A)$。设

$$
 G=Y\ast(R\ast T),\quad M=Y\circ R\circ L .
$$

协变给出

$$
 \sigma G=r,\qquad G(r)=M(0)=D,\qquad G(D)=M(1)=E,\qquad
 M(2)=Y(R(d))<H(j(R(3)))\le R(\chi)<m.
$$

最后用 $R(d)<R(I(3))=H(R(3))$。又 $Y(r)<Y(R(A))=D$，故取 $a=2^D-2^{Y(r)}$，改用 $J=a\ast Y$。它保留前面所有低边且 $J(r)=D$。

## 4. 网格预算

令 $B=R\ast X,\ R'=B\ast j$。有

$$
 \sigma B=3,\quad B(3)=R(\xi),\quad B(8)=R(\eta)<m .
$$

所以 $R'(0)=1,R'(1)=2$，并且

$$
 M(2)<R(\chi)<R(\xi)<R'(2)=B(4),\qquad
 R'(\xi)\le R'(B(3))=B(8)<m.
$$

由 [Growth](../../lean/Q5Bounds/Q5/Lower/Growth.lean) 中的种子，上述 $\xi$ 已超过所用网格终点。于是 [09 的网格拼接](09-grid-two-images.zh-CN.md) 取 $k=1$、$C=j$ 即可。拼接以 $G^2(r)$ 结束，无须控制 $G^3(r)$。

**剩余问题**是取得满足 (1) 的一行，特别是 $R(3)=9$ 的情形。这里没有假设任意低位前缀均可沿用到更高处。
