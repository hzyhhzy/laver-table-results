# 两个上确界条件分别足以到 q(8) 和 q(16)

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

普通表的 $q(k)$ 是首行最小正周期首次恰为 $2^k$ 的表阶。前面已给出一个 3-huge 足以到 $q(5)$ 和 $q(17)$ 存在性的 3-huge 短证明障碍。本篇从存在性一侧缩小所需的额外假设，尚未把这个额外假设去掉。

## 结论

令 $j:V\to M$ 为测度超幂的传递化，$\kappa_i=j^i(\operatorname{crit}j)$。用 $\bar j(x)=\sup_{\xi<x}j(\xi)$ 表示取上确界。置

$$
 s=\bar j(\kappa_1),\quad u=\bar j(s),\quad c=j(s),\quad
 D_8=j(u),\qquad D_{16}=\bar j(c).
$$

假定存在强不可达 $\tau$ 满足 $\kappa_3<\tau\le\kappa_4$，且 $M$ 在背景宇宙中对 $\tau$ 长序列封闭。

- 若 $\tau\ge D_8$，则 $q(8)$ 存在。
- 若 $\tau\ge D_{16}$，则 $q(16)$ 存在。

两个条件都可用严格小于 $\kappa_4$ 的 $\tau$ 实现。形式证明直接采用下面的测度陈述，避免把真类嵌入作为原始对象。

## 1. 普通测度表述

固定不可数基数 $k<l<w<m<\tau$，最后一个强不可达。取 $\mathcal P(\tau)$ 上正规、细、$k$ 完备的超滤子 $U$。以下条件对 $U$ 几乎所有 $x$ 成立。令 $t=\operatorname{otp}(x)$，$p:t\to x$ 为递增枚举，$\bar p(y)=\sup_{z<y}p(z)$。要求

$$
\operatorname{otp}(x\cap l)=k,\quad
\operatorname{otp}(x\cap w)=l,\quad
\operatorname{otp}(x\cap m)=w,\quad
w<t\le m .
$$

最后附加以下两条中的相应一条，式中出现的枚举值须有定义。

$$
\begin{aligned}
 P_8&:\quad p(\bar p(\bar p(k)))\le t,\\
 P_{16}&:\quad \bar p(p(\bar p(k)))\le t .
\end{aligned}
$$

用 $P_i$ 也指存在满足第 $i$ 个条件的整组数据。完整 4-huge 测度的最后一条为 $t=m$，这里允许 $t$ 真正小于 $m$。

从开头的嵌入取得测度时，以 $j''\tau\in M$ 为种子，$k,l,w,m$ 分别取 $\kappa_0,\ldots,\kappa_3$。在种子处 $j(t)$ 对应的枚举长度是 $\tau$，枚举函数就是 $j\upharpoonright\tau$，三个截断序型依次是 $\kappa_0,\kappa_1,\kappa_2$，最后一条化为 $D_i\le\tau$。严格地说，这里 $t$ 是依赖 $x$ 的函数，对种子的求值是 $j(\operatorname{otp})(j''\tau)$。

反过来从测度取超幂，细性与正规性给出 $[\mathrm{id}]_U=j''\tau$。超幂对 $\tau$ 序列封闭，因为一列 $\langle [f_i]_U:i<\tau\rangle$ 可用 $j(\langle f_i:i<\tau\rangle)$、种子以及其递增枚举恢复。完备性给出 $\operatorname{crit}(j)\ge k$。在种子处读三条序型等式，得到 $j(k)=l,\ j(l)=w,\ j(w)=m$，故临界点恰为 $k$。其余读数与上面相同。

## 2. 充分性的证明

采用[3-huge 树代数](../../../three-huge/proof.zh-CN.md)，取序数线 $\tau+2$，$\top=\tau+1$。由正规性选择到一个同时满足全部型条件和树抽样条件的 $x$。把枚举扩为

$$
 f(i)=p(i)\ (i<t),\qquad f(t)=\tau,\qquad f(i)=\top\ (i>t).
$$

因为 $x\cap k$ 是某个 $r<k$ 的初段，且可要求 $k,l,w,m\in x$，所以

$$
 f(r)=k,\quad f(k)=l,\quad f(l)=w,\quad f(w)=m .
$$

这就足以构造满足上确界转移的生成元。其标签为 $f$，只用到四步仍未饱和。旧的 4-huge 证明还使用了 $f(m)<\top$，这里不作此假定。

在生成的普通表 $A_n$ 中，$\delta_i$ 为第 $2^i$ 个左幂的首动点，$\delta_n=\top$。记第 $i$ 行的序数作用为 $F_i$，$f=F_1$，$B=F_2$，$R=F_3$。有 $\delta_1=k,\delta_2=l,\delta_4=w$。由四步仍未饱和知 $n\ge q(5)>17$，因而可用 $A_{17}$ 中的有限读数。置

$$
 a=\bar f(\delta_1),\quad b=\bar f(a),\quad e=f(a),
 \quad v=R(a),\quad z=B(a).
$$

在这四步假设下即可证明

$$
 \boxed{\delta_7<f(b)<\delta_8,\qquad
        \delta_{15}<\bar f(e)<\delta_{16}.}
$$

给出核心计算。上确界与应用的相容性给出

$$
 b=\bar R(\delta_1)<\delta_3<v<z=\bar R(\delta_2)
      <e=\bar B(\delta_2)<\delta_4.
$$

严格分离来自生成元及各行的上确界转移，详见 [LowPoints](../lean/roof/LowPoints.lean)。特别地，只用 $f(\delta_i)<\top$ 对 $i\le4$ 的结论。

由 $B\ast R\equiv_8 F_{15}$ 与 $F_{15}(\delta_3)=\delta_7,\ F_{15}(\delta_4)=\delta_8$，有

$$
 \delta_7<F_{15}(z)=B(v)\le\bar B(e)=f(b)<f(\delta_3)=\delta_8 .
$$

同样，$f\ast R\equiv_{16}F_{14}$，$F_{14}(\delta_4)=\delta_{16}$，且

$$
 F_{14}(z)=\overline{F_{14}\ast R}(\delta_8)>
 (F_{14}\ast R)(\delta_7)=\delta_{15}.
$$

最后一项用 $F_{14}\ast R\equiv_{16}F_{255}$。所以 $\delta_{15}<F_{14}(e)=f(v)\le\bar f(e)$。由于 $f(B(i))=F_{13}(i)$ 对 $i<\delta_2$ 成立，$\bar f(e)=\bar F_{13}(\delta_2)<F_{13}(\delta_2)=\delta_{16}$。这里的同余下标为读数可传递的截断高度。上述严格界均在 [LowGaps](../lean/roof/LowGaps.lean) 中核验。

于是 $P_8$ 给 $\delta_7<t$，$P_{16}$ 给 $\delta_{15}<t$。在第一种情形 $f(\delta_7)<\top$，在第二种情形 $f(\delta_{15})<\top$。由 $F_1(\delta_i)=\delta_{v_n(1\ast2^i)}$ 知首行相应项非零。向下投影，每降一阶周期只能保持或减半，得到相应的首次等号和之前的所有阈值。

## 3. 这些假设之间的距离

在 ZFC 下有以下相对一致性递进，每一项都给出前一项的一个传递集合模型。

$$
 H(3),\qquad P_8,\qquad P_{16},\qquad H(4).
$$

这一节是集合论推导。Lean 的测度定理不依赖本节。

1. 在 $P_8$ 下把测度投到 $\kappa_3$ 即有 3-huge 测度。由于 $\tau$ 强不可达，$V_\tau$ 包含这张投影测度，也正确判定全部测度条件，因而是所需模型。
2. 在 $P_{16}$ 下，$\kappa_1,\kappa_2,\kappa_3$ 都是强不可达基数且是强不可达基数的极限。可从 $\kappa_0$ 的可测性出发，逐次用初等性及 $M$ 与 $V$ 在 $\tau$ 以下的一致性。于是 $s$ 也是强不可达基数的极限，$\kappa_1<s<\kappa_2$，且 $\operatorname{cf}(s)=\kappa_1$。取共尾映射 $\kappa_1\to s$ 再施 $j$，因 $\sup j''\kappa_1<j(\kappa_1)$，有 $u<c$。$c=j(s)$ 仍是强不可达基数的极限，取 $u<\alpha<c$ 强不可达。则

   $$
   \kappa_3<D_8<j(\alpha)<D_{16}\le\tau.
   $$

   中间 $j(\alpha)$ 在两边均强不可达。用 $j''j(\alpha)$ 作种子投影，得 $P_8$ 的实例，最后序型几乎处处严格小于第三像。此测度及全部参数属于 $V_\tau$。
3. 在 $H(4)$ 下取 $\tau=\kappa_4$。因 $c<\kappa_3$，可取强不可达的 $c<\alpha<\kappa_3$。于是 $D_{16}\le j(c)<j(\alpha)<\tau$。同样投到 $j(\alpha)$ 即有 $P_{16}$，测度及参数仍属于 $V_\tau$。

以上严格分层针对充分条件。不能据此倒推它们对于相应周期的必要性。

## 4. 核验入口

[测度定义](../lean/roof/LowStandard.lean)的 PartialMeasure 只涉及基数、集合、序型和超滤子。AtRank 和 UpTo 见[枚举与上确界](../lean/roof/LowRanks.lean)。[四步生成元](../lean/roof/LowMeasure.lean)和[减弱后的坐标计算](../lean/roof/LowStart.lean)分别给出抽样和有限读数。最终的 [LowConclusion](../lean/roof/LowConclusion.lean) 中，ThreeHuge.Slice.q8 和 ThreeHuge.Slice.q16 的结论都是普通表首行首次恰取该周期。257 个本地模块编译通过。[内核独立重检](../records/replayLow.log)以 `--fresh` 模式通过，用时 836.3 秒，峰值驻留内存 1745.6 MiB。
