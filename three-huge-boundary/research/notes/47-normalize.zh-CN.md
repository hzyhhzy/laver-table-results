# 把第六、七、八项下方的变起点统一为 5

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

沿用[第 30 篇](30-split-relay.zh-CN.md)的弱条件。令 $j=1,\ K=j(4),\ L=j(5),\ \mu=7(2),\ \xi=9(3)$。只在普通有限表 $A_m$ 中工作，所有行号也表示其作用，$\sigma U$ 是行的首动下标。公开行写成 $Y=C\ast1$，因此其临界点和前三个像是 $C(0),C(1),C(2),C(4)$。取 $m\ge17,\ h=5,6,7$，并要求

$$
 C(4)<r<D,\qquad Y(r)\le D\le G(r),\qquad
 \sigma G=r,\qquad G(D)\le j(h)<m.
$$

没有使用公开行的额外点、网格或余量。第 $h+1$ 项的候选配图必须先满足这些条件。

## 结论

若 $C(4)\le\xi$，或者 $C(0),\ldots,C(4)$ 中至少有一个点落在 $[5,\xi]$，则存在一行 $U$ 满足

$$
 \sigma U=5,\qquad U(5)\ge D>K,\qquad U(K)\le G(D)\le j(h).
$$

若 $C(5)\le r$，还有

$$
 L\le D,\qquad U(L)\le G(D).
$$

后一情形可以把公开行改成 $j$，指定域界改成 5，改用第一跳 $L$，从而满足相同的跳跃条件。这里没有承诺保留原先的网格条件。第一种情形只保证 $U(K)$，不可擅自换成 $U(L)$。

## 证明

置 $Z=G\circ C$。有 $D<G(D)\le j(h)$。若 $r\ge C(h)$，则 $Y(r)\ge C(j(h))\ge j(h)$，矛盾。所以

$$
 4<h,\quad r<C(h),\quad D<Z(h)\le Z(8).
$$

在 $C(i)<r$ 时，$Z(i)=C(i)$，且

$$
 j(i)\le C(j(i))=Y(C(i))<D,\qquad Z(j(i))<G(D).
$$

故 $K<D,\ Z(K)<G(D)$。另有 $C(5)\le r\Rightarrow L\le C(L)\le D$。

**利用公开轨道的某项。** 先取 $t\le4$ 使得 $v=C(t)\in[5,\xi]$。有一行 $T$ 满足 $\sigma T=t,\ T(t)\ge8,\ T(8)<K$。在 $t=0,1,2,3,4$ 时可分别取 $255,9\ast3,9\ast2,7\ast(8\ast3),240$。第四项引用 [JumpTilt](../lean/roof/JumpTilt.lean)，另外几项由低表和 $9(4)<K$ 即得。令 $V=Z\ast T$，则

$$
 \sigma V=v,\quad V(v)\ge Z(8)>D,\quad V(Z(8))=Z(T(8))<Z(K).
$$

若 $v=5$ 直接用 $V$。否则用如下短桥。$B=12\ast8$ 给出 $5\to\mu\to11(4)$，因为 $12(3)=5,\ 12(4)=\mu,\ 12(\mu)=11(4)$。$W=9\ast4$ 给出 $\mu\to\xi\to9(4)$，且 $11(4)<\xi$。故 $S=W\ast B$ 满足

$$
 \sigma S=5,\quad S(5)=\xi,\quad S(\xi)<9(4)<K.
$$

令 $U=V\ast S$，临界点是 $V(5)=5$，且

$$
 U(5)=V(\xi)\ge V(v)\ge Z(8)>D,\qquad
 U(D)\le U(V(v))=V(S(v))\le V(Z(8))<Z(K).
$$

即得结论。

**首三个像保持不动。** 剩下 $C(4)=4$，所以 $C,Z$ 固定 0 至 4。若 $r<C(5)$，直接取 $U=Z$，因 $Z(5)\ge D$ 而首动下标为 5。若 $C(5)\le r$，对所有 $i\ge5,\ C(i)\le r$ 反向归纳。这些 $i$ 必须小于 $h$，至多为 6。构造 $R_i$ 使

$$
 R_i(t)=C(t)\ \ (t<i),\qquad R_i(i)\ge D,\qquad R_i(j(i))\le G(D).
$$

$C(i)=r$ 时直接取 $Z$。否则在 $r\le C(i+1)$ 时取 $V=Z$，在 $C(i+1)<r$ 时取 $V=R_{i+1}$。均有 $V(i)=C(i),\ V(i+1)\ge D,\ V(8)\le G(D)$。低表给出 $T=2^i$，其前两步为 $i\to i+1\to8$。于是 $Q=V\ast T$ 的首动点为 $C(i)$，$Q(C(i))=V(i+1)$，且 $Q(D)\le V(8)$。取 $R_i=Q\circ C$，利用 $C(j(i))<D$ 即可。最后取 $U=R_5$。

[WideCore](../lean/roof/WideCore.lean)、[NormalizeLow](../lean/roof/NormalizeLow.lean)、[NormalizeLift](../lean/roof/NormalizeLift.lean) 和 [NormalizeFive](../lean/roof/NormalizeFive.lean) 已由 Lean 4.33.1 编译通过，共 339 个依赖模块，入口为 `WideReserve.fifth`。本定理约束第 30 篇的充分条件。它没有从假设中推出 3-huge 正面证明，也没有排除全部辅助行。
