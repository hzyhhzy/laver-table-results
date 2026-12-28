# 给两次辅助像接上完整网格

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

[六边图](03-third-diagram.zh-CN.md)中用了一行 $G$，其首动点 $r$ 以及三次像 $G(r),G^2(r),G^3(r)$ 全部未截断。这里证明一个独立的替代条件。只需该行前两次像，再用一行 $M$ 跨过第二次像。第三次像可以饱和。以下全在一张 $A_m$ 中运算，行号同时代表其对下标的作用，$\ast$ 为应用，$\circ$ 为复合。

## 数据

设 $Y$ 首动点为 0，存在

$$
 0<l<b<w<q<u<v<r,\quad
 b=Y0,\ w=Yl,\ q=Yb,\ u=Yw,\ v=Yq,\ r=Yu.
$$

另有 $G$ 满足

$$
 \sigma G=r,\qquad Y(r)\le D=G(r),\qquad E=G(D)<m.
$$

若 $Y(r)<D$，取首动点 $Y(r)$、首像 $D$ 的行 $a=2^D-2^{Y(r)}$，改用 $a\ast Y$。这保持列出的六条边，并使 $Y(r)=D$。

取 $k\ge1$、行 $M$ 和下标 $\nu$ 使

$$
 M(0)=D,\qquad M(k)\ge E,\qquad M(k+1)=\nu<m.
 \tag{1}
$$

上面的 $k$ 不要求是 1。取 $n\ge3,\,2\le s<n$。再假设有 [GridSeed](../../lean/Q5Bounds/Q5/Lower/GridBase.lean) $x_0,\ldots,x_{n+4}$ 和两行 $R,C$ 使

$$
 R(0)=C(0)=1,\quad R(1)=C(1)=k+1,\quad
 R(2)>\max\{\nu,C(k+1)\},\qquad R(x_{n+4})<m.
 \tag{2}
$$

这里不需要 $R(\nu)<m$。因 $R(2)$ 已能在表中严格读出，只需给原网格末点留出余量。

## 构造

令 $t_0=0,t_{i+1}=R(x_i)$。由 [pushGrid](../../lean/Q5Bounds/Q5/Lower/GridPrepend.lean) 得四点网格。令 $I$ 插值 $x_{s-1},x_s$，因而 $I(2)<x_{s+1}$。取 $A=R\ast I$。有

$$
 A0=0,\quad A1=t_s,\quad A(k+1)=t_{s+1},\quad
 A(\nu)<A(R(2))=R(I2)<t_{s+2}.
$$

$\nu\ge k+1$ 是因为 $M$ 严格递增至 $k+1$。用四点网格取首动点为 $t_{s+1}$ 的行 $B$，其三次像依次为 $t_{n+2},t_{n+3},t_{n+4}$。令 $H=B\circ A$。得

$$
 H0=0,\quad H1=t_s,\quad H(k+1)=t_{n+2},\quad H(\nu)<t_{n+3}<m .
$$

置 $L=2^k-1$，则 $L0=k,L1=k+1$。置 $P=H\ast L$，对 $x<t_s$ 有

$$
 (A\ast L)(x)< (A\ast L)(A1)=A(k+1)=t_{s+1}.
$$

$B$ 固定 $x$ 和 $(A\ast L)(x)$，所以 $P(x)<t_{s+1}$。

设 $\widehat Y=H\ast Y,\widehat G=H\ast G,Z=H\ast M$，并置

$$
 z_i=Z(t_i)\ (i<s),\qquad z_i=Z(t_{i+1})\ (s\le i\le n).
$$

由于 $t_{n+1}<H(k+1)$ 且 $Z(H(k+1))=H(\nu)$，整个网格未饱和。各行沿 $Z$ 搬运即可保留网格的任意四点轨道。前六条边沿 $H$ 搬运，首点仍为零，且 $z_0=H(D)$ 是 $\widehat Y,\widehat G$ 在 $H(r)$ 上的共同像。

## 双重一致性的短证法

考虑三行

$$
   (G\ast Y)\circ M,\qquad(G\ast G)\circ M,\qquad G\circ M.
$$

它们在 0 的值都是 $E$。由[低段一致引理](../../../two-superhuge/lean/Two/Diagram.lean)，沿 $H$ 搬运后在 $x<t_s=H1$ 上相同。这里 $H(E+1)\le H(\nu)<m$。若 $M(k)=E$，则 $M\circ L$ 在 0 的值也是 $E$，故

$$
 (\widehat G\ast\widehat Y)(Zx)=(\widehat G\ast\widehat G)(Zx)
 =\widehat G(Zx)=Z(Px)<Z(t_{s+1})=z_s.
$$

若 $M(k)>E$，比较 $G\circ M$ 与 $2^E-1$，得到

$$
 \widehat G(Zx)< H(E+1)\le H(M(k))=Z(Hk)< Z(t_{s+1}).
$$

最后一式用 $Hk=Ak<t_{s+1}$。取 $x=t_i$ 即得 [Diagram3](../lean/fine/ThirdDiagram.lean) 的所有结论。

因此无需控制 $G(E)$。这是一条带条件的构造，(1)、(2) 仍须另外满足。若 $G(E)$ 原本就可用，可取 $k=1,M$ 为已知的接续行。对于别的 $M$，不必让它在输入 1 恰好命中 $E$，也不必要求它与 $G$ 交换。
