# 再降低 q(5) 的闭包要求

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

沿用[第 41 篇](41-almost-three.zh-CN.md)的普通二进制 Laver 表、集合树码和附录编号。第 41 篇的 Lean 包核验到 almost 3-huge。本篇的纸面证明把这个假设再降了一次。

令 $j:V\to M$ 是传递超幂，写

$$
 k=\operatorname{crit}(j),\quad l=j(k),\quad m=j(l),\quad
 \lambda=j(m),\quad \mu=j(\lambda),\quad
 \tau=\sup j''m,\quad s=2^\tau.
$$

这里 $2^\tau$ 指幂集基数。我们只要求

$$
 \boxed{\qquad m<\tau<s<\lambda,\qquad {}^s M\subseteq M.\qquad} \tag{1}
$$

**定理。** ZFC 加上 (1) 便能证明 $q(5)$ 存在。ZFC 加存在 almost 3-huge 基数能给出这一理论的传递集合模型。

在 (1) 中 $\tau$ 是共尾性 $m$ 的奇异强极限基数。全长 $\lambda$ 的闭包和所有短于 $\lambda$ 的闭包都不必作为假设。$s$ 是为了容纳奇异高度处的树代数。本文保留幂集这个因子，第 6 节单独说明缘由。

## 1. 单个测度的写法

取不可数基数 $k<l<m<\tau$，令 $s=2^\tau$。取 $\mathcal P(s)$ 上一个正规、细、$k$ 完备的真超滤子 $U$，使下列各式同时在 $U$ 几乎处处成立。

$$
\begin{aligned}
 \operatorname{otp}(x\cap l)&=k, &
 \operatorname{otp}(x\cap m)&=l,\\
 \operatorname{otp}(x)&<m, &
 \operatorname{otp}(x\cap\tau)&=\sup(x\cap m).
\end{aligned} \tag{2}
$$

这就是本篇使用的集合型假设。若从 (1) 出发，先用 $j''s$ 派生这个测度。反过来，从 (2) 取传递超幂，$[\mathrm{id}]_U=j''s$。由完备性固定 $k$ 以下的序数。前两式给 $j(k)=l,\ j(l)=m$，第三式给 $s<j(m)$，末式给

$$
 \tau=\operatorname{otp}(j''s\cap j(\tau))=\sup(j''s\cap j(m))=\sup j''m.
$$

目标对 $s$ 长序列封闭。事实上，给各项选择代表函数，对函数列施 $j$，由 $j''s$ 的递增枚举读出各项的代表，再分别在种子 $j''s$ 上求值即可。因此以下可直接取见证为这个集合测度的超幂。

$k$ 可测，$l,m$ 在外部也都强不可达，且为强不可达基数的极限。这可由初等性和闭包逐次传递。对一个不超过 $s$ 的内部强不可达基数，不存在外部短共尾列，所有更小序数的子集和内部给出的基数界在外部仍有效。于是 $\tau$ 是强不可达基数的极限，取 $m$ 以下无界多个强不可达 $\alpha$ 的像 $j(\alpha)$ 即可。$j$ 严格递增、$m$ 正则，所以 $\operatorname{cf}(\tau)=m$。

## 2. 奇异高度处要用多少数据

若 $\rho$ 是强不可达基数的极限，则 $\xi<\rho$ 时 $X_\xi\in V_\rho$ 且 $|X_\xi|<\rho$。这个结论只须先取一个严格位于 $\xi$ 与 $\rho$ 之间的强不可达基数，再用第 41 篇附录 A.3。

在高度 $\rho$，每个节点的输入域是某个 $X_d$，$d<\rho$。每层有限深度的节点数至多为 $\rho$，全部节点和标签的传递闭包大小也至多为 $\rho$。所有路径和标签可用一个大小为 $\rho$ 的固定集合编码，故

$$
 X_\rho\subseteq H_{\rho^+},\qquad |X_\rho|\le 2^\rho. \tag{3}
$$

这里不使用 $\rho$ 正则。若传递内模型包含所有长度 $\rho$ 的外部序列（各项属于内模型），则两边共享 $H_{\rho^+}$。用 $\rho$ 上的良基外延关系编码，再传递化即可。低级的树、输入集合、投影和运算相同，逐个子码核对给出高度 $\rho$ 的树代数也相同。

设 $N$ 为 $M$ 内由 $j(U)$ 定义的传递超幂。区分以下两件事。

- $M$ 中的内超幂映射临界点是 $l$，其作用是给出 $N$ 在 $M$ 中对 $j(s)$ 长序列的闭包。
- 外部的限制 $j\upharpoonright M:M\to N$ 是初等映射。把公式相对化到由 $U$ 定义的超幂类，再施 $j$，即得此断言。

因此 $V,M$ 在高度 $\tau$ 及以下的树代数相同。$M,N$ 在高度 $j(\tau)$ 及以下的树代数相同，因为 $j(\tau)$ 在 $M$ 中仍为强不可达基数的极限，$j(s)=(2^{j(\tau)})^M$。不要求两者在 $\mu$ 一致。

## 3. 生成元的投影提前稳定

在 $M$ 内建到高度 $j(\tau)$ 的生成元 $b$。对于 $k<\theta\le j(\tau)$，令

$$
 d_\theta=\min\{\alpha:j(\alpha)\ge\theta\},\qquad
 b_\theta=\big(j\restriction d_\theta,\,
       B\mapsto r_\theta^M j(B)\ \ (B\in X_{d_\theta}^M)\big).
$$

更低处取 $I$，令 $b=b_{j(\tau)}$。由于 $d_\theta\le\tau$，第 2 节和 (1) 保证两张图都在 $M$。从 $k$ 出发最多四跳就越过所有这些输入截断。第 41 篇附录 B 的投影归纳适用，给出 $b_\theta\in X_\theta^M$ 和 $r_\theta b=b_\theta$。其中大小条件用 (3) 替换。

关键等式为

$$
                         r_\lambda b=r_\tau b. \tag{4}
$$

两边的域都恰为 $m$，标签都是 $j\restriction m$。每个 $B\in X_m$ 已属于某个 $X_\alpha$，$\alpha<m$，因为 $m$ 强不可达。于是 $j(B)\in X_{j(\alpha)}^M$，而 $j(\alpha)<\tau$。两张分支表都逐项等于 $B\mapsto j(B)$，故 (4) 成立。这里要比较整张表，只数临界点不够。

由第 2 节也有 $b\in X_{j(\tau)}^N$。下面统统在 $N$ 的树代数中作旧运算。对 $y\in X_{\mu+1}^N$，因 $d_b=\tau$，有

$$
             b\ast y=b\ast(r_\tau y)=j(r_\tau y). \tag{5}
$$

最后一步只须在 $j(\tau)$ 以下核对，那里 $N,M$ 一致。

## 4. 直接添加一个元素

取

$$
 S=\{y\in X_{\mu+1}^N:r_\lambda y=r_\tau y\}.
$$

这是两个同态取值相同的子代数，包含 $I,b$。向下投到 $\mu$ 后仍在 $S$ 中。加入新元素 $g$，规定 $P(g)=b$，旧元素 $P(y)=r_\mu y$。新乘法为

$$
\begin{aligned}
 I\star y &=y,\\
 x\star y &=x\ast P(y) &&(x\in S,\ x\ne I),\\
 g\star y &=j(r_{\lambda+1}P(y)).
\end{aligned}
$$

因 $\lambda+1<j(\tau)$，最后一行的输入在 $M$ 中，输出在 $X_{\mu+1}^N$ 中。旧的非单位行只读到 $\mu$，因而旧乘法不变。对最后一行用初等性、$P(y)\in S$ 和 (5)，得到

$$
 r_\mu(g\star y)=j(r_\lambda P(y))
               =j(r_\tau P(y))=b\ast P(y)\in S.
$$

因 $\tau<\lambda<\mu$，这也证明 $g\star y\in S$。上式和旧投影同态性说明 $P$ 是同态。于是每个左乘都是同态，新代数左自分配。$I$ 仍为左单位和右零元。所有旧非单位行送到真子树，新行送到旧代数，故给 $g$ 一个高于全部旧秩的秩就有严格下降性。

所需的迭代现在很短。$r_{\lambda+1}b$ 的首动点是 $k$。因 $P(g)=b$，从 $g$ 开始反复左乘 $g$，前四步结果的首动点依次为

$$
                       l,\quad m,\quad\lambda,\quad\mu.
$$

前三步的首动点都被投影到 $\lambda+1$ 保留，最后一步严格低于 $\mu+1$，故 $g\star(g\star(g\star(g\star g)))\ne I$。第 41 篇附录 C 的单生成表论证给出首行周期至少为 32，向下投影取首次等号即得 $q(5)$。

## 5. 相对一致性强度

在 almost 3-huge 假设下取嵌入 $i:V\to Q$，令 $m=i^2(\operatorname{crit}i)$、$\lambda=i(m)$。$\lambda$ 在背景强不可达，故 $\tau=\sup i''m<\lambda$，且 $m<\tau$，$s=2^\tau<\lambda$。由 $i''s$ 派生第 1 节的测度。该测度及其所有检验数据都属于 $V_\lambda$。因此

$$
             V_\lambda\models\mathrm{ZFC}+\text{存在满足 (2) 的测度}.
$$

第 41 篇第 6 节又由完整 3-huge 给出 almost 3-huge 的传递集合模型。本篇把存在性证明降到严格更低的一档，严格性按这种相对一致性比较理解。

## 6. 尚未用到的节省不能算作定理

在 (1) 中只写 $M$ 对 $\tau$ 长序列封闭会少掉一个关键步骤。即使每个 $X_\tau$ 的单独元素均在 $M$ 中，整张图 $B\mapsto j(B)$ 的定义域是 $X_\tau$，从 (3) 直接得到的大小界是 $2^\tau$。这时不能把这张图属于 $M$ 当成已知。补最后一点本身只花一个新元素，困难在于补点前的 $b$ 必须已经能被旧树当作输入。

这个论证也说明了降低闭包时可以检查什么。若给出另一种树代数，使得 $\tau$ 处的整张输入表可在 $M$ 中构造，同时保留 (4)、(5) 和投影同态，那么第 4 节仍然适用。
