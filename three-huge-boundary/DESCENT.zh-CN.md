# 从完整 3-huge 测度向下反射 almost 3-huge 测度塔 · [English](DESCENT.md)

**定理。** 设 $U$ 是参数为 $\kappa<\mu<\nu<\tau$ 的 3-huge 测度。对每一个基数 $\xi<\kappa$，都有基数 $\delta$ 和一座测度塔 $W$ 满足

$$
 \xi<\delta<\kappa,\qquad
 W\text{ 在 }(\delta,\kappa,\mu,\nu)\text{ 上见证 almost 3-huge}.
$$

$U$ 的四个参数全是强不可达基数。因此降下来的测度塔整个落在一个不可达基数以下。见[形式化定理](lean/Boundary/Descent.lean)和[最小临界点的比较](lean/Boundary/Minima.lean)。

用超幂可以很快看出原因。把 $U$ 投影到 $\tau$ 以下的各个序数，每个投影都在 $V_\tau$ 里。目标模型对长度 $\tau$ 的序列封闭，因而包含整座投影塔。在目标里，塔的参数低于原参数的像。由初等性，原宇宙中也有一座参数更小的塔。以下给出 Lean 使用的直接证明，显式构造每层超滤子，全程只量化集合。

## 1. 种子及其递增枚举

把基数同它的初始序数等同，以 $\forall^U x$ 表示“对 $U$-几乎所有 $x$”。[完整测度](lean/ThreeHuge/Standard.lean)是 $\mathcal P(\tau)$ 上的正规、细、$\kappa$ 完备超滤子，满足

$$
 \forall^U x\quad
 \big(\operatorname{otp}(x\cap\mu),\operatorname{otp}(x\cap\nu),\operatorname{otp}x\big)
 =(\kappa,\mu,\nu).
$$

[FullLimit](lean/Almost/FullLimit.lean)证明四个基数都强不可达。对满足上述条件的 $x$，让 $e_x:\nu\to x$ 为递增枚举，$p_x$ 为它在 $x$ 上的逆，置 $T_x(a)=e_x^{-1}[a]$。其余位置可任意赋值。由细性，每个固定的 $i<\tau$ 几乎处处属于 $x$。

任何随 $x$ 变化的 $f(x)<\nu$ 都几乎处处等于某个固定 $i<\tau$ 的 $p_x(i)$。对 $e_x(f(x))\in x$ 用正规性即可。因此要证明 $\forall^U x\ \forall z<\nu\ P(x,z)$，只须对每个固定的 $i<\tau$ 证明 $\forall^U x\ P(x,p_x(i))$。否则可逐点选出反例函数。要检验 $p_x(d)$ 以下的全称量词，只须考察 $i<d$。见 [Section](lean/Boundary/Section.lean)。

固定 $a\subseteq\tau$，设其序型为 $i<\tau$，则

$$
 \forall^U x\quad \operatorname{otp}T_x(a)=p_x(i).
$$

事实上，由正规性，几乎所有 $x$ 都对递增双射 $i\to a$ 及其逆封闭，故 $x\cap i$ 与 $x\cap a$ 同序型。特别地，几乎处处有 $p_x(\mu)=\kappa$ 和 $p_x(\nu)=\mu$。

置 $\delta_x=p_x(\kappa)$。由完备性和细性，对每个固定的 $i<\kappa$，几乎处处有 $p_x(i)=i$。给定 $i$，取 $j<\kappa$ 满足 $|i|<|j|$，便有 $|p_x(i)|<|p_x(\kappa)|$ 几乎处处成立。用上面的全称量词判据，得 $\delta_x$ 几乎处处为初始序数。同理它几乎处处不可数，大于预先给定的 $\xi<\kappa$，并且小于 $p_x(\mu)=\kappa$。见 [Orders](lean/Boundary/Orders.lean)。

## 2. 构造每层超滤子

对每个 $i<\nu$，我们要在 $\mathcal P(\nu)$ 上构造集中于 $i$ 的子集的超滤子 $W_{x,i}$。关键是对固定的 $d<\tau$ 和**任意随 $x$ 变化**的谓词 $P_x$ 建立

$$
 \left(\forall^U x\quad P_x\in W_{x,p_x(d)}\right)
 \iff
 \left(\forall^U y\ \forall^U x\quad P_x(T_x(y\cap d))\right). \tag{1}
$$

右边两个量词的次序很重要。只把 $U$ 限制到每一个种子上得不到这条等式。

固定 $d$。因为 $\tau$ 是强极限，能取单射 $c_d:\mathcal P(d)\to\tau$ 和 $b_d:\mathcal P(\mathcal P(d))\to\tau$。在第 $i=p_x(d)$ 层，先规定当且仅当有 $B\subseteq\mathcal P(d)$ 满足以下三条时接受谓词 $P$。

1. $b_d(B)\in x$。
2. $\forall^U y\ (y\cap d\in B)$。
3. 对所有满足 $c_d(a)\in x$ 的 $a\subseteq d$，有 $P(T_x(a))\iff a\in B$。

在任意第 $i$ 层取 $d=e_x(i)$ 就同时定义了所有层。

证明 (1) 的正向。几乎处处选出见证 $B_x$。由正规性，$b_d(B_x)$ 几乎处处为常数，因而 $B_x$ 几乎处处等于同一 $B$。对几乎所有 $y$ 都有 $a=y\cap d\in B$。固定这样的 $y$，由细性，$a$ 的编码落在几乎所有 $x$ 中，再用第 3 条即得右边。

反向取 $B=\{a\subseteq d:\forall^U x\ P_x(T_x(a))\}$。等式右边给出第 2 条，细性给出第 1 条。对每个 $a$，超滤子决定了 $P_x(T_x(a))$ 的真假，故第 3 条对该 $a$ 几乎处处成立。沿编码作对角交，就得到对所有编码落在 $x$ 里的输入同时成立的第 3 条。

这套规则几乎处处给出真超滤子。例如若有正测度多个 $x$ 不满足交封闭性，就逐点选取两个导致失败的谓词。对它们及其交分别使用 (1)，右侧的两重超滤子量词保持交，得到矛盾。其余条件同理。再用第 1 节的判据，同时覆盖所有层。异常位置可用主超滤子补齐，不改变 (1)。见 [Votes](lean/Boundary/Votes.lean)。

## 3. 测度塔的各项条件

下面逐项检查[测度塔的定义](lean/Almost/Measure.lean)。各项结论都对几乎所有 $x$ 成立。

- **集中与相容。** 固定 $d\le t$，几乎处处有 $T_x((y\cap t)\cap d)=T_x(y\cap t)\cap p_x(d)$。对任意随 $x$ 变动的低层谓词应用 (1)，即得投影相容。取 $y\cap d$ 同时给出集中性。细性来自每个固定 $i<d$ 几乎处处满足 $i\in y$。
- **正规性。** 假设在第 $p_x(d)$ 层，对每个 $z<p_x(d)$，谓词 $A_{x,z}$ 都有全测度。固定 $i<d$，在 $z=p_x(i)$ 处使用 (1)。先在外层变量 $y$ 使用正规性，让内层结论对所有 $i\in y\cap d$ 同时成立。固定这样的 $y$，在内层变量 $x$ 使用全称量词判据，即得到所有 $z\in T_x(y\cap d)$ 的结论。反向应用 (1) 即可。
- **完备性。** 对以 $p_x(a)$ 为长度的族，其中 $a<\kappa$ 固定，把前一条的对角交换成对 $i<a$ 的 $\kappa$ 完备性。再用 $\delta_x$ 以下的全称量词判据，得到每个较短初段的结论。任意基数小于 $\delta_x$ 的指标集都可以用这样的初段重编号。

上述三条见 [Mass](lean/Boundary/Mass.lean)。

在第 $p_x(\nu)=\mu$ 层，要求 $z\cap\kappa$ 和 $z$ 的序型依次为 $\delta_x$ 和 $\kappa$。在 (1) 中令 $z=T_x(y\cap\nu)$，再用 $y\cap\mu,y\cap\nu$ 的序型分别为 $\kappa,\mu$ 即得。对任意固定的 $d$，由细性 $d\in y$ 几乎处处成立，所以 $\operatorname{otp}(y\cap d)<\nu$。把序型降下来就小于 $p_x(\nu)=\mu$。

最后，在第 $p_x(d)$ 层给定随 $x$ 变化的函数 $f_x:\mathcal P(\nu)\to\mu$。对每个 $y$，选取 $b_y<\nu$，使 $f_x(T_x(y\cap d))$ 对几乎所有 $x$ 等于 $p_x(b_y)$。由于 $\operatorname{otp}y=\nu$ 几乎处处成立，能取出 $y$ 中位于 $b_y$ 的点。由正规性，这个点可以几乎处处取成固定的 $i$。选 $t>\max(i,d)$。对几乎所有 $y$，有

$$
 b_y<\operatorname{otp}(y\cap t)<\nu.
$$

在变量 $x$ 上搬运此不等式，再对第 $t$ 层用 (1)。这说明第 $p_x(t)$ 层满足给定函数所需的条件。全称量词判据给出所有函数的结论。后三项见 [Levels](lean/Boundary/Levels.lean)。

## 4. 严格比较

把上述有限多个全测度事件与 $\{x:\xi<\delta_x<\kappa\}$ 取交，选一个 $x$ 即得定理。再取最小临界点，就得到 [Minima](lean/Boundary/Minima.lean) 中形式化的严格不等式。

从一致性强度来看，取秩初段 $V_\tau$。由不可达性，它满足 ZFC。降下来的测度塔以 $\nu$ 为上界，塔本身、检验塔所需的集合和函数，以及有关的基数和序数关系，全部落在 $\tau$ 以下。在完备性条件中，可先把任意小指标集换为 $\delta$ 以下的序数。因此 $V_\tau$ 满足存在 almost 3-huge 测度塔的断言。Lean 已经给出较小的塔和不可达上界，最后这段取秩模型的解释保留为纸面论证。

[返回概览](README.zh-CN.md) · [周期 32 的证明](ALMOST.zh-CN.md)
