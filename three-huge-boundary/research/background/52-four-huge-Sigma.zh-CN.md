# 反方向的定位。4-huge 给出第 13 行的高端点

[背景材料目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

2026-12-13，纸面推导。目标是有限表算术句

$$
 \mathsf{Ex}(\Sigma)\equiv \exists s\ (13\ast_s65536\ne0),\qquad
 \Sigma=J_{13}(16).
$$

记 $\Theta=J_{11}(4)$，$a=J_7(2)$。以下 $H(n)$ 是《经典 Laver 表与有界 Wholeness 公理》定义 23.1 的测度形式。**本篇取 ZFC**，使用文稿 §§3、23 和[低端点上确界法](../../../laver_table_lower_bounds/lower_endpoints/endpoints.zh-CN.md)的思路。目标为

$$
 \mathrm{ZFC}+H(4)\ \vdash\ \mathsf{Ex}(\Sigma)\land
 \mathsf{Ex}(\Theta)\land\Sigma<\Theta .
$$

不预设 $q(5)$ 存在。关键是核对把全秩自嵌入换成成员迹后哪些等式还成立。

## 1. 截在第四个像点

按文稿 §§23.2–23.3 的超幂构造，在 $H(4)$ 下取 $j$，其临界列为
$\kappa_0,\dots,\kappa_4$，$\gamma=\kappa_4$。只须用该处的集合超幂 $j:B\to M$，其中 $B=V_{\gamma^+}$。令

$$
 D=V_\gamma,\qquad N=j(D),\qquad J=j\!\upharpoonright D .
$$

$\gamma$ 强不可达，$M$ 传递，$D\subset M$ 且 $D=V_\gamma^M$，$M$ 对长至多 $\gamma$ 的背景序列闭合。这里 $N$ 只需是 $M$ 内的秩层。$D$ 的高度是 $\gamma$，$N$ 的高度是 $j(\gamma)>\gamma$。

有 $D\prec N$。具体地，$j$ 固定 $V_{\kappa_0}$ 的点，将 $V_{\kappa_0}$ 送到 $V_{\kappa_1}$，故 $V_{\kappa_0}\prec V_{\kappa_1}$。连续转移这条集合结构的初等性直到 $V_{\kappa_3}\prec D$，再转移一次即 $D\prec N$。每次源层的集合满足表和有穷赋值都在 $B$ 中，目标转移可用集合满足的绝对性。对 $\delta<\gamma$，$V_\delta$ 大小小于 $\gamma$，故 $J\upharpoonright V_\delta$ 的图在 $M$，其秩小于 $j(\gamma)$，所以在 $N$。$J$ 将 $[\kappa_0,\gamma)$ 上的序数严格抬高，逐段用临界列即可。

这给出了文稿 (13)–(14) 所需的全部资料。文稿引理 3.5–3.10 和命题 3.11 的有限闭合论证遂给一张 $A_s$，其中第 $i$ 行是成员迹 $T_i$，首行为 $T_J$，零行为恒等迹。记实现的截断作用

$$
 f_i(\alpha)=\min(F_i(\alpha),\gamma),\qquad \alpha<\gamma,
$$

其中 $F_i$ 为 $T_i$ 的任一实现。该值由迹唯一确定。延拓 $f_i(\gamma)=\gamma$。注意 $\gamma$ 是序数而 $s$ 是自然数。

## 2. 行号同余的实际含义

对任意极限 $\zeta\le\gamma$，把迹限制到 $V_\zeta^2$ 上所得等价关系是乘法同余。对 $\beta<\zeta$，文稿 (20) 计算乘积在 $V_\beta^2$ 上的值，只需右迹在 $V_\beta^2$ 上的限制和左迹对这个限制的成员读数。因为 $\zeta$ 是极限，该限制本身在 $V_\zeta$。让 $\beta$ 遍历即得。一个迹在这里等于恒等迹当且仅当 $c(T)\ge\zeta$。一边逐秩固定，另一边若 $c(T)<\zeta$，用序数对 $(c(T),c(T))$ 可察觉差异。

商仍是带左单位的有限单生成 LD 系统，故由引理 3.2 是某个 $A_r$，商映射为行号模 $2^r$。所有临界点均是极限序数，饱和点也为极限。任取两不同临界点，以较大的作 $\zeta$，可见较小的必对应严格较小的二进赋值。

反过来，若两行临界点相同，则对每个 $i$，由 $c(T_i\ast T_k)=f_i(c(T_k))$，两者的左乘结果同时为零行或同时非零。对 $0\le r<s$，取 $i=2^s-2^r$。其右侧的末尾 $2^r$ 个元素（含零）投影到 $A_r$ 为一一对应。行 $i$ 取值在这部分中，投影后是 $A_r$ 的零行，故第 $i$ 行周期恰为 $2^r$。于是 $i\ast_s k=0$ 当且仅当 $2^r\mid k$，可区分任何两档。

记实际临界值为 $\gamma_0<\cdots<\gamma_s=\gamma$，则

$$
 f_i(\gamma_t)=\gamma_{J_i(t)},\qquad
 i\equiv k\bmod 2^t\ \Longleftrightarrow\,
 T_i\upharpoonright V_{\gamma_t}^2=T_k\upharpoonright V_{\gamma_t}^2 .
$$

第二式由上面的商取 $\zeta=\gamma_t$ 得到。读同余时，只要一方的输出严格小于 $\gamma_t$，另一方就与它相等，输入为任意序数也可。由 $J$ 的前三次像及小表，$\gamma_0=\kappa_0,\gamma_1=\kappa_1,\gamma_2=\kappa_2,\gamma_4=\kappa_3$，$s>4$。小表已知的有限值可先用投影作截断计算。

## 3. 在刚好碰到截断的地方保留严格性

文稿引理 3.9 还有以下加强。若 $\alpha,J\alpha<\gamma$ 且 $F_i\alpha<\gamma$，可为下一行选一个**实际**实现，使

$$
 F_{i+1}(F_i\alpha)=F_i(J\alpha).
 \tag{1}
$$

允许右端恰等于 $\gamma$。确实，取引理 3.7 中足够大的 $\delta$ 使 $\alpha,J\alpha<\delta$。引理 3.8 的近似 $G_\delta$ 与 $J$ 的迹在这个高度内相同，故 $G_\delta(\alpha)=J\alpha$，因为两者在 $\delta$ 以下的成员完全一样且 $J\alpha<\delta$。引理 3.9 的实现是 $F_i(G_\delta)$ 限制到 $D$，所以得到 (1)。对有限多次查询可以同时选 $\delta$。截断后的等式与选取无关。同样的证明适用于任意右行 $G$，前提为 $\alpha,G\alpha,F_i\alpha<\gamma$。

从 $F_1=J$ 出发，三次用 $\alpha=\kappa_2$，由 $F_i(\kappa_2)=\kappa_3$（$i=1,2,3$）得

$$
 F_2(\kappa_3)=F_3(\kappa_3)=F_4(\kappa_3)=\gamma .
$$

再用 $F_4(\kappa_2)=\gamma_3$ 得 $F_5(\gamma_3)=\gamma$。因此

$$
 F_5(\kappa_2)<\gamma,\qquad J_5(2)<s .
$$

这里必须先选实现再用严格递增。仅从截断等式 $J_5(3)=s$ 推不出这一步。

于是[固定端点稿 §2.2](../../../finite-order/proof-length/README.zh-CN.md) 中从 $J_5(2)$ 起的严格比较适用。为避免对表阶的预设，先记 $a=J_7(2)$。$J_6(3)=J_5(2)<s$。沿 $J_6$ 搬运 $J_3\equiv_3 j\circ j$ 得 $J_7(a)<J_6(3)$，具体见该稿。于是 $a<s$，由低点计算 $a\ge9$。又

$$
 J_9(4)=J_8(8)<J_8(a)=J_7(4)<J_7(a)<s,
 \qquad J_{11}(4)<J_{10}(4)<J_9(4).
$$

这给出 $\Theta<s$。这里尚不需要 $s>16$。

## 4. 第 13 行

写 $K=f_{11}, A=f_{12}, B_0=f_{13}$，$\mu=\gamma_a=K(\kappa_2)$。有 $A(\kappa_2)=\kappa_3,A(\kappa_3)=\mu,A(\mu)=\gamma_\Theta<\gamma$。这里的三个 $f$ 只作截断作用，以下严格内点计算可任选实现。

先在任意序数 $\alpha<\kappa_2$ 证明

$$
 K(\alpha)=J(J(\alpha)).
 \tag{2}
$$

置 $U=T_3\ast T_2$。固定端点稿 §2.2 已给 $T_{11}\equiv_a U\ast T_3$（行号同余）。因 $K(\alpha)<\mu$，可在这里读出。$U$ 的临界点为 $\gamma_3>\kappa_2$，故由 (1) 对一般右行的版本，$(U\ast T_3)(\alpha)=U(f_3(\alpha))=f_3(f_2(\alpha))=f_2(J(\alpha))=J(J(\alpha))$。所有作为下一步输入的值都在截断内。

对作用 $L$ 写 $L(<\beta)=\sup_{\alpha<\beta}L(\alpha)$。令 $s_2=J(<\kappa_2)<\kappa_3$。由 (2)

$$
 J(<s_2)=K(<\kappa_2)<\mu.
$$

严格性来自 $\mu$ 正则。$K$ 的实现将 $\kappa_2$ 的正则性转移到 $\mu$，实现的传递目标包含 $V_\gamma$，任何反例共尾函数都在 $V_\gamma$，故正则性真实成立。$\kappa_3$ 的正则性同样保证 $s_2<\kappa_3$。

若 $\beta<\gamma$，$A(\beta)<\gamma$ 且 $J(<\beta)<\gamma$，则

$$
 B_0(<A(\beta))=A(J(<\beta))
$$

只要右边小于 $\gamma$。在引理 3.8 中同时取 $\delta>\beta,J(<\beta)$，为 $A$ 的实现按引理 3.9 选择下一行。近似的序数作用在 $\beta$ 以下完全等于 $J$，其限制是 $D$ 中的集合。把这个限制及其值域上确界按 $A$ 转移，再限制嵌入到 $D$，正好计算 $A(\beta)$ 上全部输入的上确界。目标传递，序数上确界绝对。这个论证不假定 $A$ 在 $\beta$ 下的逐点像共尾于 $A(\beta)$。

令 $t=A(s_2)$。将公式先用于 $\beta=\kappa_2$，再用于 $\beta=s_2$，得到

$$
 B_0(\kappa_2)<B_0(<\kappa_3)=t,\qquad
 B_0(<t)=A(J(<s_2))<A(\mu)=\gamma_\Theta.
$$

因为 $B_0(\kappa_2)$ 严格未饱和，由 $A_{17}$ 的计算和投影必有 $s>16$ 且 $B_0(\kappa_2)=\gamma_{16}$。$t$ 为极限，故 $B_0(\gamma_{16})<B_0(<t)$，即 $\Sigma<\Theta$。

## 5. 和 3-huge 的关系

这个上界用到一次 4-huge，整体为固定篇幅的集合论推导。若只给 3-huge，直接取 $D=V_{\kappa_3}$，(13) 以下的构造只能截到临界指标 4。它不能读到 $\gamma_{16}$。这并不排除 3-huge 有其他证明，也没有给出 3-huge 的短证明见证下界。
