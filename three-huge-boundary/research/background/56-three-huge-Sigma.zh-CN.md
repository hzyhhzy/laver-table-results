# 3-huge 足以越过第 13 行和第 11 行的跳点

[背景材料目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

2026-12-13，纸面研究稿，未形式化。这里的 $H(3)$ 取《经典 Laver 表与有界 Wholeness 公理》定义 23.1 的测度形式，**背景为 ZFC**。用[短定义域成员迹](55-short-traces.zh-CN.md)改进[第 52 稿](52-four-huge-Sigma.zh-CN.md)的 4-huge 上界。整个推导不假定 LT、I3 或 $q(5)$ 存在。

## 1. 算术结论

在 $A_s$ 里写 $J_i(t)=v_s(i\ast_s2^t)$，其中 $v_s(0)=s$。当右端小于 $s$ 时下标稳定。记 $\Sigma=J_{13}(16),\ \Theta=J_{11}(4)$。以下论证给出

$$
 \mathrm{ZFC}+H(3)\ \vdash\,
 \exists s\ \big[J_{13}(16)<J_{11}(4)<J_{10}(4)<J_9(4)
 <J_7(4)<J_7(J_7(2))<J_5(2)<s\big].
 \tag{A}
$$

因此特别有 $13\ast_s65536\ne0$ 和 $11\ast_s16\ne0$。这些是有限表中实际能取到的点。这不是说 3-huge 是每个点所需的最弱假设。

## 2. 在超幂的内部秩层放置短映射

由文稿引理 23.3–23.4 取

$$
 j:B=V_{\kappa_3^+}\to M,\qquad
 \kappa_i=j^i(\kappa_0)\quad(0\le i\le4).
$$

$\kappa_0$ 是临界点。这里 $\kappa_4=j(\kappa_3)$ 只用作 $M$ 内的高度，**没有要求 $M$ 对 $\kappa_4$ 序列封闭**。$M$ 对背景中长 $\kappa_3$ 的序列封闭，包含真正的 $V_{\kappa_3}$。$\kappa_0,\ldots,\kappa_3$ 在背景中均强不可达。令

$$
 N=j(V_{\kappa_3})=V_{\kappa_4}^M .
$$

它是传递 ZFC 集合模型，且 $V_{\kappa_3}\prec N$。证明是先由 $j$ 在 $V_{\kappa_0}$ 上逐点固定得 $V_{\kappa_0}\prec V_{\kappa_1}$，再连续转移三次。初等性用集合满足谓词表达，所需表都在 $B$ 内。$N$ 对背景可数序列封闭，因为该列先在 $M$ 中，再由 $M$ 判定 $\kappa_4$ 正则得秩界。

在 $\kappa_3$ 下令

$$
 s_2=\sup_{\xi<\kappa_2}j(\xi)<\kappa_3.
$$

严格性用 $\kappa_3$ 正则。选

$$
 s_2<\beta<\alpha<\kappa_3,\quad
 V_\beta\prec V_{\kappa_3},\quad V_\alpha\prec V_{\kappa_3},
 \quad \operatorname{cf}\beta=\operatorname{cf}\alpha=\omega_1 .
$$

这种点存在。反射到 $V_{\kappa_3}$ 的高度无界，见文稿引理 3.5，且对上升列取极限封闭，故可取严格递增长 $\omega_1$ 的列的上确界两次。$s_2\ge\kappa_2$。

现在改在 $N$ 里看秩层。取

$$
 \gamma=j(\beta)>\kappa_3,\quad D=V_\gamma^N=j(V_\beta),
 \quad P=j(V_\alpha),\quad J=j\upharpoonright V_\alpha .
$$

由初等性 $D\prec P\prec N$。又 $V_\alpha\prec V_{\kappa_3}\prec N$，所以 $V_\alpha\prec D$。$M$ 认为 $\gamma$ 的共尾性是 $\omega_1$，用序列封闭知在背景中也不可数。由于 $|V_\alpha|<\kappa_3$，$J$ 的图是 $M$ 的小子集，故在 $M$ 中。其秩小于 $\kappa_4$，故 $J\in N$，也有 $P\in N$。$J$ 在临界点起严格抬高定义域中的全部序数，并且 $J\beta=\gamma$。故

$$
 (\alpha,J,P)
$$

是[第 55 稿](55-short-traces.zh-CN.md)的非恒等短实现。这里 $\alpha<\kappa_3<\gamma$，并没有把 $J$ 延长到 $D$。

## 3. 把严格界推到第 5 行

用第 55 稿得到有限表 $A_s$。各行的截断序数作用写成 $f_i$，生成行为 $f_1$。按其 (11) 及第 52 稿 §2，临界点 $\gamma_t$ 与赋值 $t$ 严格对应，$\gamma_s=\gamma$。因为 $J\kappa_0=\kappa_1,J\kappa_1=\kappa_2,J\kappa_2=\kappa_3<\gamma$，有

$$
 \kappa_0=\gamma_0,\qquad\kappa_1=\gamma_1,\qquad
 \kappa_2=\gamma_2,\qquad\kappa_3=\gamma_4,\qquad s>4 .
$$

记 $f(<\theta)=\sup_{\xi<\theta} f(\xi)$。低表计算给

$$
 f_i(\kappa_2)=\kappa_3\ (i=1,2,3),\qquad f_4(\kappa_2)=\gamma_3.
$$

所有这些等式只用 $A_5$ 的投影，且 $\gamma_3$ 是介于 $\kappa_2,\kappa_3$ 的极限序数。

选 $\beta>s_2$ 正是为了让 $f_1(s_2)=j(s_2)<\gamma$。对 $i=1,2,3$，依次用第 55 稿 (12) 在 $\kappa_2$ 处得

$$
 \begin{aligned}
 f_2(<\kappa_3)&=f_1(s_2)<\gamma,\\
 f_3(<\kappa_3)&=f_2(s_2)<\gamma,\\
 f_4(<\kappa_3)&=f_3(s_2)<\gamma.
 \end{aligned}
$$

每次下一行的右侧严格界都由 $s_2<\kappa_3$ 和前一行得到。最后一次仍在 $\kappa_2$ 使用 (12)，此时 $f_4(\kappa_2)=\gamma_3$，所以

$$
 f_5(\kappa_2)\le f_5(<\gamma_3)=f_4(s_2)<\gamma.
$$

这就证明了 $J_5(2)<s$。全过程没有使用 $J(\kappa_3)$。

## 4. 余下的点比较

给出细节以区分已经在表内的计算和必须使用序数作用的步骤。下标只在表中计算，$j_0=J_1$ 表示数值上的首行。算术小常数和同余见[固定端点稿 §2.2](../../../finite-order/proof-length/README.zh-CN.md)。

**到第 11 行。** 令 $a=J_7(2)$。$J_6(3)=J_5(2)<s$。沿 $J_6$ 搬运 $J_3\equiv_3 j_0\circ j_0$，左侧沿用 $J_6(1)=3$，在 2 处严格读出

$$
 J_7(a)=(J_6\triangleright J_3)(2)
 <(J_6\triangleright J_3)(3)=J_6(3)<s.
$$

因此 $a<s$，由 $A_9$ 的投影 $a\ge9$。又

$$
 J_9(4)=J_8(8)<J_8(a)=J_7(4)<J_7(a).
$$

因 $J_{10}(a)=J_9(4),\ J_{11}(a)=J_{10}(4)$，得到
$\Theta=J_{11}(4)<J_{10}(4)<J_9(4)$。以上各读数都严格低于饱和点。

**第 13 行。** 写 $K=f_{11}, A=f_{12}, B_0=f_{13}$，
$\mu=\gamma_a=K(\kappa_2)$。有 $A(\kappa_2)=\kappa_3,A(\kappa_3)=\mu,A(\mu)=\gamma_\Theta<\gamma$。在 $\alpha'<\kappa_2$ 上，由 $T_{11}\equiv_a (T_3\ast T_2)\ast T_3$ 的严格读数及第 55 稿 (10)，

$$
 K(\alpha')=f_3(f_2(\alpha'))=f_1(f_1(\alpha')) .
$$

这里 $T_3\ast T_2$ 的临界点为 $\gamma_3$，故固定 $\alpha'$。这是第 52 稿 (2) 的短迹版本，使用的中间输入都未饱和。于是

$$
 f_1(<s_2)=K(<\kappa_2)<\mu .
$$

最后的严格性在 **$N$ 内** 使用正则性。$K$ 的短实现 $F:V_b^N\to Q$ 有 $F\kappa_2=\mu<\gamma$，故 $b>\kappa_2$。由于 $V_b^N\prec N$，$\kappa_2$ 的正则性转移为 $Q$ 中的 $\mu$ 正则。$Q$ 含 $V_\gamma^N$，所以 $N$ 中任何反例共尾函数都在 $Q$。$K$ 的限制由 $N$ 中的迹给出，故这已足够。

令 $t=A(s_2)$。两次用第 55 稿 (12)，分别取 $\kappa_2$ 和 $s_2$，得

$$
 B_0(\kappa_2)< B_0(<\kappa_3)=t,\qquad
 B_0(<t)=A(f_1(<s_2))<A(\mu)=\gamma_\Theta.
$$

其中 $t<\mu$ 且为极限。第一式迫使 $J_{13}(2)$ 未饱和，投影到 $A_{17}$ 或从 $A_{17}$ 投影下来可知 $s>16$ 且 $B_0(\kappa_2)=\gamma_{16}$。于是

$$
 B_0(\gamma_{16})< B_0(<t)<\gamma_\Theta .
$$

这证明了 (A)。

## 5. 与首行周期 32 的间隙

这张表的 $f_1(\kappa_3)$ 按短迹定义就是饱和点，因为 $\kappa_3>\alpha$。所以在这张表里 $J_1(4)=s$。它有 $J_1(3)=8<s$，故首行周期**恰为 16**。如果 $q(5)$ 存在，必有

$$
 \Sigma<\Theta<J_{10}(4)<J_9(4)<J_7(4)<J_7(a)<J_5(2)<s<q(5).
$$

这个构造并不提供首行周期 32。对同样的短迹机制，换用 4-huge 则可把短定义域上移到 $\kappa_3$ 与 $\kappa_4$ 之间，直接看见第四次像，见第 57 稿。
