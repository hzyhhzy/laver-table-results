# 3-huge 短证明障碍的一个更小端点

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

## 结论和约定

在普通 Laver 表 $A_m$ 中写 $f_i(x)=v_m(i\ast2^x)$，$v_m(0)=m$。同一个行号也用来表示其下标映射。行之间的 $\ast$ 是表乘法，$\circ$ 是复合。记

$$
j=f_1,\quad Y=f_7,\quad A=Y(2),\quad K=j(4),\quad \xi=f_9(3),\quad T(x)=Y^3(x).
$$

在同一张表中考虑乘法式

$$
 W_\ast=7\ast(7\ast((7\ast14)\ast(8\ast(11\ast64)))).
$$

令 $d_\ast$ 是它首次非零的表阶。旧的 $d_0,d_1$ 分别是 $7\ast(7\ast(7\ast(7\ast4)))$ 和 $7\ast(7\ast(7\ast(8\ast64)))$ 首次非零的表阶。$q(t)$ 是首行最小正周期首次达到 $2^t$ 的表阶。

**有限部分。** 只要 $W_\ast$ 在 $A_m$ 非零，就能在 $A_m$ 实现 [13 的全部窗口及网格](13-free-window.zh-CN.md)。进而对理论 $T_3=\mathrm{ZFC}+\text{存在一个 3-huge 基数}$，采用[这里规定的纯成员语言证明系统](q17-obstruction.zh-CN.md)，树形书写预算 $f_{\varepsilon_0}(120)$、逐行书写预算 $f_{\varepsilon_0}(119)$ 内证明存在的每个有界算术条件都有小于 $m$ 的见证。把两类最小见证分别添入 0 后的最大值记为 $W_t,W_l$。定理的有限入口无须先假设大基数。完整的 Lean 定理与核验范围见文末。

**定位部分。** 在外部假设 $H(4)$ 下，可以同时取得各个端点，且

$$
 \max(W_t,W_l)<d_\ast,
 \qquad q(16)<d_\ast<d_0<d_1<q(17).
$$

这些不等式没有比较 $q(16)$ 与 $W_t,W_l$。关于 $q(17)$ 的具体封闭语句沿用已完成的[原工程](q17-obstruction.zh-CN.md)。本稿给出的是更早的见证上界，未另用一条新的成员语言公式去表述 $W_\ast$。

## 1. 新的代价函数

表的两个恒等式是

$$
 f_{a\ast b}(f_a(x))=f_a(f_b(x)),\qquad \sigma(a\ast b)=f_a(\sigma b)
$$

其中 $\sigma=v_m$。每行作用保序、在饱和前严格增大，且输入不超过 $m$ 时输出不小于输入。令

$$
 P=Y\circ Y\circ f_{7\ast14}\circ f_8,\qquad b_\ast=P(f_{11}(6)).
$$

由首动点公式 $v_m(W_\ast)=b_\ast$。由 $8=7\ast1$，

$$
 P(Y(x))=T(f_{14}(j(x))).
 \tag{1}
$$

特别有

$$
 P(3)=T(4),\qquad P(A)=T(f_{14}(4)).
$$

在 $m\ge9$ 时，先不预设首行周期有 32。由 $Y=f_{6\ast1}$ 和 $f_6(1)=3$，

$$
 K\le f_6(K)=T(3)\le T(4)=P(3)\le b_\ast .
$$

最后一步只用 $6\le f_{11}(6)$。因此 $W_\ast\ne0$ 就保证 $K<m$。对较小的 $m$，可先取 $m+9$ 阶，若原乘法式非零则高表中的 $b_\ast$ 也严格小于 $m$，重新投影便得到同一结论。投影把一切表达式逐项取余，包括左参数 $7\ast14$。

现在可用首行周期 32 的 [低位事实](../../lean/Q5Bounds/Q5/Lower/AtlasConstants.lean) 和 [网格种子](../../lean/NSeed.lean)。有

$$
 \xi<K\le T(3)<T(4)<P(A)<P(f_{11}(4))<b_\ast<m .
 \tag{2}
$$

这里 $3<A<f_{11}(4)<f_{11}(6)$，最后一个严格不等式由 $b_\ast<m$ 保证。证明见 [NFine.lean](../lean/narrow/NFine.lean)、[NFineWord.lean](../lean/narrow/NFineWord.lean)。

## 2. 把辅助行与网格放到同一小区间

原六边图的公开行和第一次跳跃仍可保留。取

$$
 r=T(1),\quad D=T(4),\quad G=(7\circ7\circ7)\ast14,
$$

其中复合写在行上。于是 $\sigma G=r,\ Y(r)=G(r)=D,\ G(D)=T(f_{14}(4))$。由 $0<1<Y(0)$ 得到两条严格交错的三步轨道，所需未饱和条件是 $D<m$。

取 $H=12\ast12$。由 $12$ 的轨道

$$
 2\longmapsto4\longmapsto A\longmapsto f_{11}(4),
$$

得 $\sigma H=4,\ H(4)=A,\ H(A)=f_{11}(4)$。取 $V=H\ast7$，则

$$
 V(0)=3,\qquad V(1)=A,\qquad V(2)=f_{11}(4).
$$

这一步把第 7 行的第二个读数移到第一个输入，同时保住它在 0 的读数。取 $M=P\circ V$，便有

$$
 M(0)=D,\qquad M(1)=G(D),\qquad M(2)=P(f_{11}(4)) .
$$

接着设

$$
 C=7\circ (7\ast14)\circ8\circ11\circ15,\qquad
 B=7\ast C,\qquad R=B\ast1.
$$

这个选择使

$$
 B(Y(i))=P(f_{11}(f_{15}(i))).
$$

利用 $f_{15}(0)=4,f_{15}(2)=6$ 得

$$
 B(3)=M(2),\qquad B(A)=b_\ast.
$$

由 $B(3)>3$ 知 $C(0)>0$，所以 $\sigma B=Y(0)=3$。于是 $R(0)=1,R(1)=2$，而

$$
 M(2)=B(3)<B(4)=R(2),\qquad
 R(\xi)<R(B(3))=B(8)<B(A)=b_\ast .
$$

这里用了 (2) 以及 $A>8$。因此 [09 的两次辅助像引理](09-grid-two-images.zh-CN.md) 中 $k=1$ 的全部条件在 $A_m$ 内满足。该证明的实质是用同一个 $P$ 作用于 $f_{11}(4)$ 和 $f_{11}(6)$，两个输入之间区区两个位置已经足够支付整个网格。见 [NFinePay.lean](../lean/narrow/NFinePay.lean) 的 fineRelay、finePay 和 [NFineWord.lean](../lean/narrow/NFineWord.lean) 的 fineFunding。

## 3. 在两个首行阈值之间定位

只在本节引入 $H(4)$，并使用 [08](08-four-huge-localization.zh-CN.md) 的同一张截断表。那里下界的证明已经给出 $j(15)<T(3)$。上界证明中的 $a_{16}<Y(s)$ 允许将 $a_6$ 换成 $a_8$，由

$$
 f_8(a_8)\le \bar f_8(Y(s))=Y(u)<Y(a_3)
$$

取下标便得 $f_9(4)=f_8(8)<Y(3)$。

由 $f_{11}(6)\le f_{11}(A)=f_{10}(4)<f_9(4)$，且 $8\ast8=7\ast2$，有

$$
 \begin{aligned}
 f_8(f_{11}(6)) &\le f_8(f_9(4))= f_{8\ast8}(f_9(4))\\
                &< f_{7\ast2}(Y(3))=Y(6).
 \end{aligned}
$$

等号用 $f_9(4)=f_8(8)$ 再用协变。继续施 $7\ast14$ 及两次 $Y$，得 $b_\ast<T(f_{14}(6))$。所有上界均可从下列链的右端逆向保证未饱和

$$
\begin{aligned}
 j(15)&<T(3)<T(4)<T(f_{14}(4))<b_\ast\\
      &<T(f_{14}(6))<T(f_{14}(8))<T(f_{14}(f_{15}(6)))\\
      &<T(A)<T(f_8(6))<j(16)<m .
\end{aligned}
$$

其中 $8=f_{15}(4)<f_{15}(6)<f_{15}(8)=f_{13}(2)$，且 $f_{14}(f_{13}(2))=A$。由首次非零等于未饱和下标加一即得所言定位。

## 4. Lean 核验

新端点的[有限表见证定理和最终定位定理](../lean/fine/FineResult.lean)已接回原有的六边图接口并编译通过，共 594 个本地模块。无需把自由窗口的整个分支加到原证明中。五个增量文件为

- [Flexible.lean](../lean/fine/Flexible.lean) 给出双跳网格引理。
- [FineBase.lean](../lean/fine/FineBase.lean) 准备 $P,V$ 和低位比较。
- [FinePay.lean](../lean/fine/FinePay.lean) 从一次非零得到原六边图需要的全部数据。
- [FineLocate.lean](../lean/fine/FineLocate.lean) 从 $H(4)$ 得到第 3 节的严格链。
- [FineResult.lean](../lean/fine/FineResult.lean) 给出 fineWitness、shortBelowFine 和 between_16_17_finer。最后一个定理在同一式子里量化两个实际最大值和五个具体端点，另保留原有两条具体语句的证明长度下界。

三个最终定理的公理检查只列出 Lean 的 propext、Classical.choice、Quot.sound。这里 $H(4)$ 是定位定理显式写出的前提。前面各节链接的 narrow 文件另行验证了自由窗口下的有限代数计算。

另对 FineResult 的 594 个本地模块作了[依赖审计](../records/auditFine.log)。46,033 条本地定理没有使用额外公理。Lean 的独立内核[从头重检](../records/replayFine.log)在 4,197 秒后以状态 0 结束，峰值常驻内存约 5.15 GiB。重检只覆盖本篇的 FineResult 及其依赖，不含后续新增的其他模块。
