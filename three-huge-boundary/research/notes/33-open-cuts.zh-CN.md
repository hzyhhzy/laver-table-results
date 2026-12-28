# 首个上确界位于相邻临界点之间，且在左乘下协变

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

给[第 32 篇](32-hinge.zh-CN.md)的两次搬运各留一点余量，能否插入反射证明所需的有限坐标？本篇给出一个通用规则。它说明一个自然的上确界方案在**第一个额外坐标**处就遇到了困难。

## 一个统一的标记

仍在 4-huge 提供的同一份模型中。$\delta_i$ 是从 0 起的临界点，$\delta_m$ 是截断。写 $a(i)$ 表示针对下标的作用，序数参数处同一字母表示模型中的实际作用，$\bar a\alpha=\sup_{\beta<\alpha}a(\beta)$。定义

$$
 E_i=2^i-1,\qquad c_i=\bar E_i\delta_1 .
$$

对 $0<i,\ i+2<m$，

$$
 \boxed{ \delta_i<c_i<\delta_{i+1}. }\tag{1}
$$

对 $0<i,\ a(i)+1<m$，

$$
 \boxed{\bar a c_i=c_{a(i)}.}\tag{2}
$$

此外，若 $\sigma a\ge2,\ a(i+1)<m$，则 $a(c_i)=c_{a(i)}$。本篇用到的上确界等式不需要假定这个额外条件。

**证明。** $E_i(0)=i,E_i(1)=i+1$。标记严格高于第一个像，因为 $\delta_1$ 是极限。第二个像仍是一个能被移动的临界点，在小于它的输入处不能是连续像。具体地，取首动点为 $\delta_{i+1}$ 的行 $2^{i+1}$，它在该点的像 $\delta_{i+2}$ 未触顶，使用 [Rich.break_at](../../lean/Rich/Bars.lean)。这给出 (1)。

任何 $b(0)=i$ 的行都满足 $b\equiv_{i+1}E_i$，因为 $b\ast1$ 的二进赋值为 $i$。在 $\delta_1$ 以下，$E_i$ 所有值严格低于 $\delta_{i+1}$，故用 $b$ 代替 $E_i$ 给出同一个 $c_i$。此处只要 $i+1<m$。

若 $\sigma a\ge1$，有 $\bar a\delta_1=\delta_1$。由上确界的复合公式，

$$
  \bar a c_i=\overline{a\ast E_i}(\bar a\delta_1)
           =\overline{a\ast E_i}\delta_1=c_{a(i)}
$$

因为 $(a\ast E_i)(0)=a(i)$。若 $\sigma a=0$，则 $k=a(0)>0$ 且 $\bar a\delta_1=c_k$。此时 $\sigma(a\ast E_i)\ge k$，可用已证情形，

$$
 \bar a c_i=\overline{a\ast E_i}c_k
           =c_{(a\ast E_i)(k)}=c_{a(i)} .
$$

对 $\sigma a\ge2$，$a$ 固定 $\delta_1$，又 $a(c_i)\le a(\delta_{i+1})$ 未触顶时，把上确界作为参数直接沿 $a$ 搬运即得点值公式。见 [EarlyMark](../lean/fine/EarlyMark.lean) 的 mark_low、mark_high、mark_shift 与 mark_nat。

## 应用于临界点 4 之后的两次搬运

记 $j=1,\ s=\bar j\delta_1,\ u=\bar j s$。连续使用 (2)，得到

$$
 c_1=s,\quad c_2=u,\quad c_4=\bar j u,\quad
 c_K=\bar j(\bar j u),\qquad K=j(4).
$$

所以对于所有 $t\le m$，

$$
 \boxed{\delta_t<\bar j(\bar j u)\iff t\le K.}
$$

在 [第 32 篇](32-hinge.zh-CN.md) 的记法下，$b=P(3)$，$W,Q,Y$ 满足

$$
 \bar W c_K=\bar Q c_K=c_{j(8)},\qquad
 \bar Y c_K=c_b,\qquad \bar Y c_b=c_{j(8)} .
$$

于是图中原有的等式可以整体移到严格更高的位置，但每个新位置都落在相应原点和下一个临界点之间。特别是，取所有小于 $c_K$ 的输入仍然只包含下标 $0,\ldots,K$。这就解释了为什么这种额外的序数空间不能直接供普通有限表中的网格使用。

[MarkCase](../lean/fine/MarkCase.lean) 的 markCutoff 和 markBridge 是上述实例。两个文件连同 308 个本地依赖模块已编译通过。尚未由此决定 $W(K+1)$ 等新读数的大小，也没有推断别的辅助行不存在。
