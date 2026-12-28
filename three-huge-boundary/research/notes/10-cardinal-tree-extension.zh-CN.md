# 3-huge 树模型中的平方根可以延伸到哪里

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

沿用[树代数构造](../../../three-huge/proof.zh-CN.md)以及[最后一步判据](06-last-step-root.zh-CN.md)。这里构造一批更高截断的平方根，并算出它们的精确表阶。

## 1. 限制首动点和标签

构造 $X_\theta$ 时只接纳首动点为强不可达基数的非空码。要求 $f:d\to\theta$ 将定义域中的每个强不可达基数映到强不可达基数。单位独立保留。记新代数为 $X^\ast_\theta$。

节点仍有完整的分支集 $\Phi:X^\ast_d\to X^\ast_\theta$。原证明中关于递归、投影、嵌套、左自分配、严格降秩以及单生成表的论证照用。特别是投影若非单位，则保持原首动点且只限制标签的定义域。从 $\theta+1$ 到 $\theta$ 的投影的单位纤维至多两元，有两元只可能在 $\theta$ 强不可达时发生。

## 2. 多出一个后继基数的空间

假设 $\rho$ 强不可达且是强不可达基数的极限。设 $\theta>\rho$ 且 $(\rho,\theta)$ 中没有强不可达基数。

**引理。** $X^\ast_\theta$ 的每个非空节点满足 $d<\rho$，或恰为 $T_\rho=(\mathrm{id}_\rho,B\mapsto B)$。

若 $d\ge\rho$，则 $f[\rho]\subseteq\rho$。否则取 $\alpha<\rho$ 使 $f(\alpha)\ge\rho$，再取强不可达的 $\beta\in(\alpha,\rho)$，就有 $\rho<f(\beta)<\theta$，矛盾。首动点若小于 $\rho$，其有限迭代不可能饱和。故首动点只能等于 $\rho$。若 $d>\rho$，则 $f(\rho)>\rho$ 再给出矛盾。余下的码由特殊条款唯一确定。

对 $\rho<\theta<\rho^+$，把树中的 $T_\rho$ 缩为叶，余下每节点的分支数 $<\rho$，全树只有 $<\rho$ 个节点。分支及节点标签共有至多 $\rho$ 种，因 $\rho^{<\rho}=\rho$。故 $|X^\ast_\theta|\le\rho$。在 $\theta=\rho^+$，单个码仍只用有界多个序数标签。取 $\rho<\xi<\rho^+$ 严格超过缩树中所有序数输出，则 $r_\xi$ 固定该码。对子码递归即可验证，节点投影的定义域没有缩短。因此

$$
 X^\ast_{\rho^+}=\bigcup_{\xi<\rho^+} X^\ast_\xi.
 \tag{1}
$$

如果内模型 $N$ 与背景共享 $V_\rho$ 且对背景的 $\rho$ 长序列封闭，则 $X^\ast_\theta$ 及运算和投影对 $\theta\le\rho^+$ 完全一致。封闭性保证 $\rho^+$ 一致、$\rho$ 的强不可达性一致，标签中所有 $<\rho^+$ 序数是否强不可达也一致。低级 $\xi\le\rho$ 用原树证明的绝对性。对其上每个候选，$T_\rho$ 是唯一指定的码，其余根的 $d<\rho$，两边的分支集 $X^\ast_d$ 相同。对子码秩归纳，所有子码在两边，整个标签及图都由长至多 $\rho$ 的序列组成，故也在两边。再按高度归纳，所有较低投影的检验相同，根的接纳条件相同。这里不主张 $\rho^+$ 处整个代数的大小有界于 $\rho$。

## 3. 两个不同的嵌入

令 $j:V\to M$ 来自一个 3-huge 测度 $U$。写 $\lambda=\kappa_3,\ \mu=j\lambda$。$M$ 对 $\lambda$ 长序列封闭。$\kappa_0$ 可测，故强不可达且为强不可达基数的极限。由初等性和低秩绝对性，$\lambda$ 在两边均有此性质，$\mu$ 在 $M$ 中也有此性质。

在 $M$ 中由 $j(U)$ 定义的传递超幂记为 $i:M\to N$。它给出 $N$ 在 $M$ 中对 $\mu$ 长序列的封闭性。另一个映射是外部的

$$
 j|M:M\to N.
$$

这个映射初等，因为类 $M$ 在 $V$ 中由参数 $U$ 的超幂定义，而在 $M$ 中同一公式配参数 $j(U)$ 定义 $N$。对每个待转移公式作相对化即可。下面从 $N$ 反射存在性用的是 $j|M$。两个映射的临界点不同。

## 4. 精确的根长

对 $\lambda<D<\lambda^+$，令 $\Theta=jD$。有 $\mu<\Theta<(\mu^+)^M$。如原树稿第 4 节，对每个 $\kappa_0<\theta\le\Theta$ 置

$$
 d_\theta=\min\{\alpha:j\alpha\ge\theta\},\qquad
 w_\theta=(j|d_\theta,\ B\mapsto r_\theta^M j(B)).
$$

较低处取单位。仍有 $d_\theta<\theta$。当 $\theta>\mu$ 时用 $d_\theta\le D<\lambda^+<\mu$，其余与原稿相同。$j$ 保持强不可达性，故满足新的标签要求。

对所有这些 $\theta$，$X^\ast_{d_\theta}$ 在 $V,M$ 间相同且大小至多 $\lambda$，所以两张图属于 $M$。原证明其余各项给出 $w_\theta\in(X^\ast_\theta)^M$ 并且所有投影相容。$d_\Theta=D$ 直接给出

$$
 w_\Theta\ast w_\Theta=j(w_D).
 \tag{2}
$$

由于 $N,M$ 在高度 $(\mu^+)^M$ 内的代数相同，$w_\Theta$ 也是 $N$ 中的码，等式 (2) 在 $N$ 中成立。

$w_{\mu+1}$ 所生成普通表的阶数恰为 $q(5)$。确实设 $u_0=w,\ u_{k+1}=w\ast u_k$，则 $u_4$ 首动点为 $\mu$，在投影到 $\mu$ 后成为单位。在普通表中，$u_4$ 非单位等价于首行周期至少 32，因为 $u_3$ 模 32 为 16，在更小表中为零。相邻两级的投影保生成元，单位纤维至多两元，所以阶数恰在这一步从 $q(5)-1$ 到 $q(5)$。对于 $\mu+1$ 到 $\Theta$，没有可作首动点的新强不可达基数，投影的单位纤维为单元，故单生成表的阶数保持不变。

在 $N$ 中式 (2) 的根因而有左幂长 $2^{q(5)}$。沿 $j|M$ 反射，得到

$$
 M\models\exists b\in X^\ast_D\,
   (b\ast b=w_D\ \land\ \ell(b)=2^{q(5)}).
 \tag{3}
$$

在 $D=\lambda^+$，用 (1) 于 $w_{\lambda^+}$，取某个 $\lambda<D'<\lambda^+$ 使 $w_{D'}=w_{\lambda^+}$。由嵌套，$D'$ 处的根仍可用。故 (3) 对整个 $\lambda<D\le\lambda^+$ 成立。

## 5. 最早的稳定高度也超过这个范围

把 $w_{\mu+1}$ 的首动点递增列为 $\gamma_0,\ldots,\gamma_{q(5)-1}$。有 $\gamma_4=\lambda$。$\gamma_5$ 本身强不可达，严格大于 $\lambda^+$。若在 $\gamma_5$ 取得 $w_{\gamma_5}$ 的平方根，按[最后一步判据](06-last-step-root.zh-CN.md)该根的表阶必为 $q(6)-1$，从而严格大于 $q(5)$。因此 (3) 构造的这批根无法原样承担最后一步。

进一步，$w_{\gamma_5}$ 是 $V_{\gamma_5}^M$ 中的码，故在某个 $D_\ast<\gamma_5$ 已稳定。取 $D_\ast$ 为不小于 $\lambda+1$ 且固定该码的最小投影高度。若 $D_\ast\le\lambda^+$，(3) 和嵌套将给出刚才的矛盾。于是

$$
 \lambda^+<D_\ast<\gamma_5.
$$

这说明存在一段不可忽略的新增标签或子码。要走平方根路线，不必一直处理到强不可达基数 $\gamma_5$，但必须越过 $\lambda^+$。这里没有推出 $q(6)$ 存在。
