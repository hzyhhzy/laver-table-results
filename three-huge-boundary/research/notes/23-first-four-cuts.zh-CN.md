# 在 3-huge 之上分别读出 q(6)、q(7)、q(8)

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

本篇把[第 21 篇](21-two-suprema.zh-CN.md)的第一个附加条件再分成三段。新结论给出满足不同闭包条件时**确切读到的首行周期**。单凭 3-huge，已知的存在性结论仍到 $q(5)$。这里也没有从一个有限表反推任何大基数。

## 1. 统一坐标

取 3-huge 的测度嵌入 $j:V\to M$，$\kappa_i=j^i(\operatorname{crit}j)$，记 $\lambda=\kappa_3$、$\mu=j\lambda$。允许测度给出更多闭包。先只用 $M^\lambda\subseteq M$，在 $M$ 里构造[树生成元](../../../three-huge/proof.zh-CN.md) $w=w_{\mu+1}$。以下均在这个固定的低段读数。记 $f_a$ 为其第 $a$ 个左幂的序数作用，$\delta_i$ 从 0 起按大小列出首动点。于是

$$
  \delta_0=\kappa_0,\quad \delta_1=\kappa_1,\quad
  \delta_2=\kappa_2,\quad \delta_4=\lambda,\quad
  \delta_{q(5)-1}=\mu .
$$

用 $j$ 也表示第一行标签，省去已注明的高度限制，$B=f_2$、$R=f_3$。横线表示严格初段上取上确界。$s=\bar j(\delta_1)$，$u=\bar j(s)$，$v=R(s)$，$w'=B(s)$。新旧四个截断写成

$$
 D_5=\bar j(u),\qquad
 D_6=B(u),\qquad
 D_7=\bar B(\bar R(s)),\qquad
 D_8=j(u).
$$

下标 $i$ 说明在哪一段中选点，并不表示对同一函数的迭代次数。$D_5$ 在 $\lambda$ 以上，读出周期仍与 $\lambda$ 相同。

**定位公式**

$$
 \boxed{\lambda<D_5<\delta_5<D_6<\delta_6<D_7<\delta_7<D_8<\delta_8.}
 \tag{1}
$$

## 2. 推导

由[LowPoints](../lean/roof/LowPoints.lean) 的上确界相容性和有限表低位运算，

$$
 \delta_1<s<\delta_2,\qquad
 \delta_2<u<\delta_3<v<w'<j(s)<\delta_4.
$$

第 21 篇给出了 $\delta_7<j(u)<\delta_8$。对于 $D_5$，用 $\bar R(\delta_1)=u$ 和 $j\ast R$ 在 $\delta_{16}$ 以下与 $f_{14}$ 一致，得

$$
 \bar j(u)=\overline{j\ast R}(s)=\bar f_{14}(s)
     =\bar f_{15}(\delta_1)<f_{15}(\delta_1)=\delta_5.
$$

这里 $\bar f_{14}(\delta_1)=\delta_1$，最后的严格不等式是临界点处的上确界跳跃。另一侧，$\delta_2<u$ 且 $u$ 为极限，所以 $j(\delta_2)=\lambda<D_5$。

对 $D_6$，在 $s$ 处用上确界转移，得到 $B(u)=\bar R(Bs)$。由 $w'>\delta_3$ 且 $w'$ 为极限，

$$
 \delta_5=R(\delta_3)<\bar R(w')=D_6<B(\delta_3)=\delta_6 .
$$

对 $D_7$，有 $\bar B(s)=u$，因为 $B=j\ast j$ 且 $s=\bar j(\delta_1)$。所以

$$
 D_7=\overline{B\ast R}(\bar B s)=\bar f_{15}(u).
$$

把 $B\ast R$ 换成第 15 行只用到 $\delta_8$ 以下的同余，输入小于 $u<\delta_3$ 时输出严格低于 $\delta_7$。由 $\delta_2<u<\delta_3$ 以及 $u$ 为极限，

$$
  \delta_6=f_{15}(\delta_2)<\bar f_{15}(u)< f_{15}(\delta_3)=\delta_7 .
$$

这里最后的严格号可直接经 $f_{15}(u)$ 取得。这样即得 (1)。

## 3. 多出来的闭包给多少周期

令 $\lambda\le\tau<\mu$ 为强不可达基数，假定 $M^\tau\subseteq M$。由封闭性，$M$ 与 $V$ 共享 $V_\tau$。原来的树构造可做到高度 $j(\tau)+1$。具体地，每个输入截断 $d\le\tau+1$。高度 $\tau+1$ 的特殊叶子之外，其余非单位码的定义域小于 $\tau$，全体输入码的基数至多为 $\tau$。两模型在这些树、投影、运算上相同。$j$ 在标签及输入集合上的两张图因封闭性落在 $M$。从 $\kappa_0$ 出发，经过 $\mu>\tau$ 已越过所有定义域，故树的饱和要求照旧满足。

记这个扩展生成元为 $b$，生成的表阶数为 $n$。它左乘自身时，实际输入是 $w_{\tau+1}$，因而

$$
 b\ast b=j(w_{\tau+1}).
$$

$w_{\tau+1}$ 生成的表阶恰为 $h=\#\{i:\delta_i\le\tau\}$，这是因为向下投影恰保留下这些首动点。于是 $b\ast b$ 的左幂长为 $2^h$。由左自分配和 $b$ 为生成元，**$A_n$ 首行周期恰为 $2^h$**。更进一步，$n$ 等于 $q(h)$ 的充分条件是 $\tau=\delta_{h-1}$。这时 $j(\tau)$ 就是使 $b\ast b$ 左幂长翻倍的最后一个首动点，删去它把生成表阶降一，见[第 10 篇](10-cardinal-tree-extension.zh-CN.md)。若 $\tau$ 严格位于两点之间，不把 $n$ 和 $q(h)$ 混同。

| 闭包长度所在范围 | 上述构造给出的首行周期 |
|---|---:|
| $\lambda\le\tau<\delta_5$ | $32$ |
| $\delta_5\le\tau<\delta_6$ | $64$ |
| $\delta_6\le\tau<\delta_7$ | $128$ |
| $\delta_7\le\tau<\delta_8$ | $256$ |

特别是，要求 $\tau\ge D_6$ 便足以证明 $q(6)$ 存在，$\tau\ge D_7$ 足以证明 $q(7)$ 存在，还分别可用 $D_8$ 和第 21 篇的 $D_{16}$。这几个条件只涉及测度、超幂、固定高度的树和有限个作用。不存在预设所求 $q(i)$ 的循环。

## 4. 在第一个新临界点之前还有一道障碍

令 $h=\delta_5$，考虑完整的树码 $w_h$，把不小于 $\lambda+1$ 且满足 $r_{D_\ast} w_h=w_h$ 的最小高度记为 $D_\ast$。这样的高度存在，因为 $\delta_5$ 在 $M$ 中强不可达，$w_h\in V_h^M$。这里可使用第 10 篇限制首动点的树代数，以保证首动点的强不可达性。上确界转移在这个子类里仍成立，因为相应限制是统一可定义的，$j$ 依然保持树码的取值表和各个有界初段的上确界。

实际上有

$$
 \boxed{\lambda<D_5<\bar R(\delta_3)\le D_\ast<\delta_5 .}
$$

首先 $\bar B(s)=u$、$\bar B(u)=\bar j(u)$。沿 $B$ 对 $j$ 使用上确界的复合等式，

$$
 \bar R(u)=\bar R(\bar B s)=\bar B(\bar j s)=D_5.
$$

因 $u<\delta_3$，$\delta_3$ 为极限，故 $\bar R(u)\le R(u)<\bar R(\delta_3)$。又 $R(\delta_3)=\delta_5$，有 $\bar R(\delta_3)<\delta_5$。若 $r_Dw_h=w_h$，嵌套和乘法相容性说明它的第 3 个左幂也由高度 $D$ 的码原样给出。该幂在一切 $\xi<\delta_3$ 上的标签为 $R(\xi)<\delta_5$，故全都必须严格小于 $D$。取上确界给出下界。

因此即使闭包已经覆盖三重复合 $j^3$ 在 $\kappa_1$ 以下取值的上确界 $D_5$，也还没有读全平方根方案所需的那张旧树。这条限制仅针对该方法。

## 5. 没到下一个临界点也可以补最后一步

设 $\lambda<\tau<\delta_5$ 强不可达，$M^\tau\subseteq M$。若还满足 $D_\ast\le\tau$，则可以在同一个假设下证明 $q(6)$ 存在。尽管第 3 节直接读出的周期仍是 32，这里可以用[第 6 篇的代数补点引理](06-last-step-root.zh-CN.md)再翻一倍。

令 $N$ 是 $M$ 由 $j(U)$ 所作的内超幂。$M$ 中的 $N$ 对长 $j(\tau)$ 序列封闭，故在 $j(\tau)$ 以下两者树代数一致。取 $b=w_{j(\tau)}$，有

$$
 b\ast b=j(w_\tau)=j(w_{\delta_5}).
$$

第一个等号使用定义域为 $\tau$ 的截断，第二个等号正是稳定假设。$b$ 属于 $M$ 的 $X^\ast_{j(\tau)}$，所以也属于 $N$ 中的该代数。在 $N$ 里将 $b$ 原样放到 $X^\ast_{j(\delta_5)}$。通过外部初等映射 $j\upharpoonright M:M\to N$ 搬运 $w_{\delta_5+1}$，得

$$
 h=j(w_{\delta_5+1}),\qquad
 r_{j(\delta_5)}h=b\ast b,\qquad
 \ell(b\ast b)=32,\quad \ell(h)=64.
$$

这里没有要求 $M$ 和 $N$ 在 $j(\delta_5)$ 处共享整座代数。引理在 $N$ 内给出有限表，结论向外绝对。若能让 $\delta_5$ 在 $M$ 中还是不可达基数的极限（可将这个性质加入树的首动点及保标要求），那么在 $D_\ast$ 和 $\delta_5$ 之间确实有可选的不可达高度。闭包能否覆盖所选高度仍需另证。

## 6. 核验范围

[TwoMiddle.lean](../lean/roof/TwoMiddle.lean) 的 fiveEight 核验 (1)，reach、q6、q7 从相应位置仍未饱和推出普通表的首次周期结论。[FirstSupport.lean](../lean/roof/FirstSupport.lean) 的 firstGap 核验 $D_5<\bar R(\delta_3)<\delta_5$。两个文件与 259 个本地模块的依赖闭包已通过编译。第 3 节从闭包构造延长生成元、第 4 节的支持高度和第 5 节的补点论证是纸面推导。

[独立内核重检](../records/replay23.log)也已通过。以 FirstSupport 为入口，用 `--fresh` 重检 259 个模块，共用时 840.2 秒，峰值驻留内存 1659.8 MiB。
