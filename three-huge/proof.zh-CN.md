# 从 3-huge 测度到首行周期 32 · [English](proof.md)

[定理和复核方法](README.zh-CN.md) · [Lean 主定理](lean/ThreeHuge.lean)

记 $A_m$ 为 $2^m$ 元的普通二元 Laver 表，取余数 $0,\ldots,2^m-1$ 为代表。运算满足 $a\ast 1=a+1\bmod 2^m$ 和左自分配律。记 $p_m$ 为第 1 行的最小正周期。证明的关键是让某张表中的右结合项

$$
u_0=1,\qquad u_{i+1}=1\ast u_i
$$

满足 $u_4\ne 0$。先看这个条件为什么够，再看 3-huge 如何给出它。

## 1. 把问题化成四次作用

考虑一个左自分配代数。设 $E$ 同时是左单位和右零元，且以下关系良基

$$
b\prec a\quad\Longleftrightarrow\quad a\ne E\ \land\ \exists x,\ b=a\ast x.
$$

对一个生成元 $g$，分别考虑左结合幂与右结合幂

$$
a_0=E,\quad a_{i+1}=a_i\ast g,\qquad
w_0=g,\quad w_{i+1}=g\ast w_i.
$$

**引理。** 若 $w_4\ne E$，则某张普通有限表满足 $u_4\ne0$。

此时 $g\ne E$。由良基性，左结合幂有最小正返回时间 $L>1$，即 $a_L=E$。先证 $L$ 是 2 的幂。设 $H=2^m$ 整除 $L$ 且 $H<L$。令 $N=2H$，$R=L-N$。则 $R$ 非负且为 $H$ 的倍数。定义 $s(0)=E$，对 $0<i<N$ 令 $s(i)=a_{R+i}$。

在 $A_{m+1}$ 中，每个非零行的周期都整除 $H$。这是因为周期是 2 的幂，而且首次到零之前，行值严格增加并大于行号，故周期小于 $N$。下面的等式把左结合幂的最后一段与这张表对齐

$$
a_{R+i}\ast a_b=s(A_{m+1}(i,b))\qquad (0<i<N,\ b\ge 0).
$$

先对行号 $i$ 降序归纳，再对 $b$ 归纳。由左自分配律，下一项由上一项右乘 $a_{R+i+1}$ 得到。若上一项对应的表值为零，利用 $E\ast x=x$，并在末尾用 $a_L=E$ 回绕。否则上一项对应某个 $j>i$，可用第 $j$ 行的归纳假设。该行的周期整除 $R$，故列号 $R+i+1$ 可以换成 $i+1$。

再对 $b$ 归纳，类似地得到 $a_R\ast a_b=s(b\bmod N)$。取 $b=L$。若余数非零，右侧会在严格介于 0 和 $L$ 之间的位置等于 $E$，与最小性矛盾。因此 $2H$ 整除 $L$。从 $H=1$ 开始得到 $L=2^n$。现在取整个长度为 $L$ 的块，令 $R=0$，就有 $g\ast a_b=a_{A_n(1,b)}$。于是 $w_i=a_{u_i}$，引理得证。

在 $A_4$ 中，$u_0,u_1,u_2,u_3$ 依次为 $1,2,12,0$。利用二元表之间的投影，大表中 $16\mid u_3$，小表中 $u_3=0$。若 $A_n(1,16)=0$，首行以 16 为一个周期，就会有 $u_4=0$。所以所得的表满足 $A_n(1,16)\ne0$。首行最小正周期从 1 开始，每次只能保持或翻倍，故这一表项首次非零时周期恰好为 32。

[普通表的递归构造](lean/ThreeHuge/Canonical.lean)沿用仓库中[已有的构造](../exact-values/j11-gamma3/lean/CanonicalTables.lean)，背景见 [Dougherty 与 Jech 的论文第 3 节](https://arxiv.org/abs/math/9209202)。[Finite.lean](lean/ThreeHuge/Finite.lean) 证明上述返回引理，并用行递推逐项核验小表，无需枚举巨表。

## 2. 为什么 3-huge 给出四次移动？

[测度假设](lean/ThreeHuge/Standard.lean)采用[定义 14.1](https://hexagonmath.org/pdf/2612.03816v1#page=39) 的约定。取不可数基数 $\kappa<\mu<\nu<\tau$，以及 $\mathcal P(\tau)$ 上的真、正规、细、$\kappa$ 完备超滤子 $U$。对几乎所有 $x$，$x\cap\mu$、$x\cap\nu$ 和 $x$ 的序型分别为 $\kappa,\mu,\nu$。以下将基数与其初始序数等同。

由细性，几乎所有 $x$ 都含 $\kappa,\mu,\nu$。对固定 $i<\kappa$，由完备性，几乎所有 $x$ 都包含 $i$ 以下的每个序数。取对角交后，这对 $x\cap\kappa$ 中所有 $i$ 同时成立。因此 $x\cap\kappa$ 是一个初段 $r$。又因为 $\kappa\in x$ 且 $x\cap\mu$ 的序型为 $\kappa$，必有 $r<\kappa$。

令 $h=\nu+1$。用一条包含 $0$ 到 $\tau$ 的序数线 $O$，在末尾再加饱和值 $\top=\tau+1$。把 $x$ 的递增枚举 $J$ 延长一位，规定 $J(\nu)=\tau$，$i\ge h$ 时 $J(i)=\top$。由 $\kappa,\mu,\nu$ 在 $x$ 中的下标得到

$$
r\longmapsto\kappa\longmapsto\mu\longmapsto\nu\longmapsto\tau<\top .
$$

第一步来自 $x\cap\kappa=r$。第四步能被读出，靠的是把 $\tau$ 本身保留为有效位置。

还要证明 $\tau$ 正则且为强极限。对任意固定 $i<\kappa$，几乎处处有 $r>i$，所以完备性给出 $\kappa$ 的正则性。若 $\delta<\kappa$ 且有单射 $f:\kappa\to\mathcal P(\delta)$，对 $f(r)$ 的每一位分别用超滤子判定，再取少于 $\kappa$ 个集合的交，就得到 $f(r)$ 几乎处处为常值，矛盾。对相邻两基数 $\alpha<\beta$，若 $\beta$ 有短共尾映射，就把它限制到 $x\cap\beta$ 选中的参数和值。正规性保证每个选中的目标仍有选中的共尾见证。把 $x\cap\beta$ 按序型压回 $\alpha$，因定义域端点也被选中，得到 $\alpha$ 的短共尾映射。同理，若有 $\beta\to\mathcal P(\delta)$ 的单射且 $\delta<\beta$，为每对不同的输入选取一个区分位，就与 $\alpha$ 的强极限性质矛盾。连续三次传递即可。

对应 [Huge](lean/ThreeHuge/Huge.lean)、[Order](lean/ThreeHuge/Order.lean) 和 [Stretch](lean/ThreeHuge/Stretch.lean)。

## 3. 构造大小受控的作用代数

要使生成元的临界点沿 $J$ 移动，困难在于大小为 $\tau$ 的集合上的任意函数未必能用 $\tau$ 以下的序数编码。

使用良基树。$E$ 的临界点为 $\top$，序数作用为恒等。非单位树 $a$ 的层级为 $t$，定义域截点为 $d<t$，临界点为 $c\le d$，序数作用为 $f$。在 $d$ 以下，$f$ 严格递增、值小于 $t$，在 $c$ 以下固定每一点。从 $d$ 起取值 $\top$。对 $c<z\le d$，要求存在 $i<z$ 使 $f(i)\ge z$。

令 $X_t$ 为层级至多 $t$ 的合格树，$\pi_z$ 为截到 $z$ 的投影。每个非单位树存一张以 $X_d$ 为输入的表 $\Phi_a$，各个输出是它的子树。定义

$$
a\ast b=\Phi_a(\pi_d b),\qquad E\ast b=b .
$$

局部条件要求 $\Phi_a$ 保持单位和乘积，在 $c=d$ 时为恒等。记树 $b$ 的序数作用为 $F_b$。对 $b\in X_d$ 和 $i<d$ 要求

$$
c(\Phi_a b)=f(c(b)),\qquad F_{\Phi_a b}(f(i))=f(F_b(i)).
$$

各次投影彼此相容。在 $z\le c$ 时投影为 $E$，在 $z>c$ 时保留 $c$ 和 $f$ 中取值小于 $z$ 的部分。对 $z<t$ 要求 $\pi_z(\Phi_a b)=(\pi_z a)\ast(\pi_z b)$。

这里有两重良基性。检验整张表时，输入集合已经在更小的层级 $d$ 确定。输出可以仍在层级 $t$，但此时是严格子树。按这两个次序的字典序递归就能定义合格性。固定输入枚举，并只在最早能容纳一张表的层级构造该树。这样相同的 $d,c,f$ 和取值表唯一确定树，因为由投影条件可归纳确定各个较低截面。反过来，一组合格的局部数据只要满足 $\lvert X_d\rvert\le\lvert O\rvert$ 就能实现。已有更低层的代表时直接沿用，否则构造新节点。

由局部条件，投影保持乘积，进而得到左自分配律。另有 $a\ast E=E$ 和 $c(a\ast b)=F_a(c(b))$，包括临界点被截断的情形。非单位左因子的任何乘积都是它的子树，正好给出第 1 节用的良基关系。

**大小估计。** 对 $t<\tau$ 归纳。由正则性，$D=\bigcup_{d<t}X_d$ 的大小小于 $\tau$。沿 $D$ 中输入组成的有限路径记录各非单位节点的 $(c,d)$ 和序数作用的图。由对子树的归纳，$D^{<\omega}\times t\times t$ 上的这两个关系唯一确定 $X_t$ 中的树。强极限性给出 $\lvert X_t\rvert<\tau$。

顶层还要考虑 $d=\tau$。此时必有 $c=d$，否则跨过 $\tau$ 的条件迫使某个 $i<\tau$ 满足 $f(i)=\tau$，下一项就无处可去。这种节点的取值表为恒等，故无需记录其分支。其他节点的输入都少于 $\tau$ 个。对子树归纳并利用正则性，每棵树都有界 $b<\tau$，使所需坐标都在 $b\cup\{\tau\}$ 中，需记录的输入都在 $\bigcup_{d<b}X_d$ 中。固定 $b$ 时用上面的有限路径计数，仍少于 $\tau$ 棵。对所有 $b$ 取并，得到 $\lvert X_\top\rvert\le\tau$。

对应 [Tree](lean/ThreeHuge/Tree.lean)、[Good](lean/ThreeHuge/Good.lean)、[Action](lean/ThreeHuge/Action.lean)、[Ext](lean/ThreeHuge/Ext.lean)、[Cover](lean/ThreeHuge/Cover.lean) 和 [Size](lean/ThreeHuge/Size.lean)。

## 4. 为什么选出的部分包含所需的每一张表？

固定 $X_\top$ 到 $\tau$ 的单射。取坐标集 $I_x=x\cup\{\tau,\top\}$，树集 $P_x$ 由编码落在 $x$ 中的树组成。每个固定对象几乎处处都被选中。正规性还给出反向的控制。若随 $x$ 变化的 $b_x$ 几乎处处被选中，则它几乎处处为一个常值。否则，对每个固定对象取 $b_x$ 不等于它的测度一集合，再作对角交就矛盾。

设函数 $g_x$ 将选中的输入送到选中的输出。对每个固定输入 $a$，上述论证给出一个几乎处处的常值 $g(a)$。再次取对角交，就有

$$
\text{对几乎所有 }x,\quad\forall a\text{ 在 }x\text{ 处被选中},\quad g_x(a)=g(a).
$$

这也适用于限制到固定截点的输入。类似地可以保证选出的部分对各运算封闭，且保留跨过某个截点的见证和区分两棵不同树的见证。

反设在测度一的集合上存在通过局部检验、却找不到代表的表。每个这样的 $x$ 选取一张。先将 $t,d,c$ 固定，再对序数作用、取值表和各级投影使用上面的函数论证。得到的固定数据通过全局检验，因为任意有限组固定参数几乎处处同时被选中，存在性条件也有局部见证。第 3 节给出的全局代表几乎处处被选中，因此它能实现原来缺失的表，矛盾。

现在选一个同时有这些性质和第 2 节四次移动的 $x$。用 $J$ 重排坐标，第 $z\le h$ 层取 $P_x\cap X_{J(z)}$。对低于 $\top$ 的序数值使用 $J$ 的逆映射，饱和值 $\top$ 保持不变。这里须分清 $J(h)=\top$ 作为截点和 $\top$ 作为饱和值的两种用途。重排后的系统满足相同的检验，并能实现每张合格的局部表。

对应 [Measure](lean/ThreeHuge/Measure.lean)、[Hull](lean/ThreeHuge/Hull.lean)、[Fill](lean/ThreeHuge/Fill.lean)、[Index](lean/ThreeHuge/Index.lean)、[Read](lean/ThreeHuge/Read.lean) 和 [Write](lean/ThreeHuge/Write.lean)。

## 5. 将枚举提升为生成元

比较重排系统与原系统直至第 $h$ 层。要求单位、序数数据和截面相互匹配，还要求两个方向的输入及对应的表值都能匹配。对子树归纳并用取值表的外延性，得到匹配的唯一性。再先对截点、后对树归纳，证明两边每棵树都有匹配。输入已在较低截点匹配，取值用子树归纳搬运，截面用外层归纳搬运，最后用局部表的可实现性得到目标树。

由此得到保持乘积的 $G:X_h\to P_x$，满足

$$
\begin{aligned}
c(Gb)&=J(c(b)),\\
F_{Gb}(J(i))&=J(F_b(i)) &&(i<h),\\
\pi_{J(i)}(Gb)&=G(\pi_i b) &&(i\le h).
\end{aligned}
$$

由 $J$ 固定 $r$ 以下的所有坐标，归纳得到 $G$ 逐点固定 $X_r$。

最后对 $t$ 归纳，构造 $a_t$，对所有 $b\in X_h$ 满足 $a_t\ast\pi_t b=\pi_t(Gb)$。当 $t\le r$ 时取 $E$。否则令 $d_t=\min\{i:J(i)\ge t\}$。由四次移动和饱和规则，$d_t\le h$ 且 $d_t<t$。取 $J$ 中低于 $t$ 的部分，临界点为 $r$，在 $X_{d_t}$ 上使用取值表 $b\mapsto\pi_t(Gb)$，截面使用已构造出的 $a_z$。上述等式给出全部局部检验。又由 $J(d_t)\ge t$ 可得 $\pi_t G\pi_{d_t}=\pi_t G$，所以所需等式在整个 $X_h$ 上成立。

取 $t=\top$，得到 $g=a_\top$，有 $c(g)=r$ 和 $F_g=J$。于是 $c(w_4)=J^4(r)=\tau<\top=c(E)$。由第 1 节，首行最小正周期必定有第一次等于 32 的阶数。[最终定理](lean/ThreeHuge.lean)还证明所有满足定义的普通二元表族共享这个最小阶数。

对应 [System](lean/ThreeHuge/System.lean)、[Match](lean/ThreeHuge/Match.lean)、[Total](lean/ThreeHuge/Total.lean)、[Root](lean/ThreeHuge/Root.lean)、[Jump](lean/ThreeHuge/Jump.lean) 和 [Conclusion](lean/ThreeHuge/Conclusion.lean)。
