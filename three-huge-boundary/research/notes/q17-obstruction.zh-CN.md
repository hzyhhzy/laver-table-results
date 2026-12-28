# Laver 表的 $q(17)$ 与一个 3-huge 基数的短证明界

[研究记录目录](../INDEX.md) · [当前结论与未决问题](../README.zh-CN.md) · [Lean 版本](../lean/README.zh-CN.md)

设 $q(t)$ 是二进制 Laver 表 $A_m$ 第 1 行周期第一次达到 $2^t$ 的阶数 $m$。**在外部假设存在一个 4-huge 基数时，$q(17)$ 存在，且在 $T_3=\mathrm{ZFC}+\text{存在一个 3-huge 基数}$ 中，证明其存在所需的篇幅超过下文两个明确预算。** 主定理见 [ThirdBound.lean](../lean/fine/ThirdBound.lean) 中的 `q17_full` 和 `q17_true_and_long`。

这里表 $A_m$ 有 $2^m$ 个元素，按 $0,\ldots,2^m-1$ 编号。$\ast$ 代表表乘法，$0$ 代表通常从 1 开始编号的写法中的 $2^m$。记两个固定词

$$
 w_0=7\ast(7\ast(7\ast(7\ast4))),\qquad w_1=7\ast(7\ast(7\ast(8\ast64))).
$$

令 $d_i=\min\{m:w_i\ne0\text{ 在 }A_m\text{ 中成立}\}$。证明给出

$$
 q(16)<d_0<d_1<q(17).
$$

所以这份证明实际上在 $q(17)$ 之前就遇到短证明障碍。它没有判定 $q(16)$ 的情形，也没有排除 $T_3$ 中存在更长的证明。

## 精确量词与预算

[Theory3](../../lean/CertMembershipTheory.lean) 是带等号的纯隶属语言中的一阶理论。除 ZFC 外，唯一增加的非逻辑公理是一个 3-huge 基数的测度表述。[theory_in_sets](../../lean/CertMembershipSemantics.lean) 在 Lean 的集合宇宙中核对了其语义。外部假设 [H4](../../lean/Rich/H4.lean) 直接给出五个严格递增的基数和一个正规、细、首基数完全的超滤，集中于满足四个序型等式的集合上。

- 树形 Hilbert 推导按 [cost](../../lean/CertMembershipCost.lean) 计，预算 $L_{\rm tree}=f_{\varepsilon_0}(120)$。
- 允许复用已有行的 Hilbert 证明按 [Written](../../lean/CertMembershipLines.lean) 的总书写成本计，预算 $L_{\rm lines}=f_{\varepsilon_0}(119)$。这里计入公式、上下文和必要的推理数据。允许多次引用同一行。该预算已超过 $2\uparrow\uparrow10$。
- 两个数中的 $f_{\varepsilon_0}$ 都用 [Hierarchy.fastEpsilon](../../lean/Q5Bounds/Q5/Lower/Cantor.lean) 的基本列和迭代约定。

对每种预算取所有合格的有界算术矩阵 $P(n)$，其存在句在该预算内有 $T_3$ 证明。令 $W$ 为这些矩阵的最小见证的最大值，集合中另加入 0。[Covers](../../lean/CertMembershipResult.lean) 还保证每个这样的矩阵确有见证。主定理同时证明

$$
 W_{\rm tree}(L_{\rm tree})<d_1,\qquad W_{\rm lines}(L_{\rm lines})<d_1 .
$$

[CertCases](../../lean/CertCases.lean) 固定了两个具体存在句的算术编码，分别表示某张表第 1 行周期至少为 $2^{17}$，以及某张表中 $w_1\ne0$。两句都具有 [Long](../../lean/CertMembershipResult.lean) 性质，即句子大小小于 $2^{64}$，而所有树形证明和可复用行证明的成本分别严格超过相应预算。`seventeen_in_sets` 和 `word_in_sets` 核对了这两句与普通有限表问题的等价性。长度结论特指这些句子和上述演算。

## 证明如何分开

1. **从一个有限表取出见证界。** [FinalThird](../lean/fine/FinalThird.lean) 的 `finite` 只要求在一张 $A_d$ 中 $w_1\ne0$，就能把两种预算下的全部最小见证压到 $d$ 以下。这里无需假设任何大基数。关键是从词的非零性得到 [有限作用图](../lean/fine/ThirdDiagram.lean)，再由 [内部反射与见证提取](../../lean/Q5Bounds/Q5/Lower.lean) 处理任意给定的短证明。该文件的 `no_short_word` 在外部只假设 H3 时也能排除 $w_1\ne0$ 的存在句的短证明。
2. **只用有限比较传递到首行周期。** 在 $A_m$ 中令 $J_a(i)=v_2(a\ast2^i)$，约定 $v_2(0)=m$。若 $v_2(w_1)<J_1(16)<m$，[exact_seventeen](../lean/fine/ThirdExact.lean) 就给出 $d_1<q(17)$ 和两种障碍。直观上，若存在短证明，第一步会给出小于 $d_1$ 的见证。编码中的见证足以确定一个不超过它的表阶，这与第一次达到该周期的阶数矛盾。
3. **证明所需的表确实存在。** 从 H4 出发，在 [Rich](../lean/README.zh-CN.md) 中构造能保持所需上确界的作用树，识别有限表中的临界点下标。利用 [低位读数](../../lean/Rich/Cells.lean) 和 [上确界比较](../../lean/Rich/Bridge.lean) 得到 [location](../../lean/Rich/Locate.lean) 的严格链

   $$
    J_1(15)<v_2(w_0)<v_2(w_1)<J_1(16)<m.
   $$

   投影到首次非零的阶数即得结论。[q_of_q5](../lean/fine/ThirdBound.lean) 还证明同一外部假设保证所有 $1\le t\le q(5)$ 的 $q(t)$ 都存在。

## 当时的核验

见[记录](../records/q17-obstruction-verification.txt)。本文的源文件按当时的版本单独存档。

## 来源

这份工程沿用 [laver-table-results 的 2-huge 下界](https://github.com/hzyhhzy/laver-table-results/tree/2c2f42a441600f5ccd8becdb496a7688525d76c9/two-huge) 及 [3-huge 上界](https://github.com/hzyhhzy/laver-table-results/tree/87ce95c095c13f36979001b8568db7c0a72a6381/three-huge) 的工作。Hilbert 编码、反射、强迫与有限表方法源于 [Adam P. Goucher 的 q5_bounds](https://github.com/apgoucher/q5_bounds/tree/4997b0cf25f2ae8cf2633c07cab80b379aacd09c)。一阶逻辑基础沿用 [BMS-Well-Ordering-Lean](https://github.com/EgoFakeFantasy/BMS-Well-Ordering-Lean) 分发的 YesMetaZFC 片段，附 [NOTICE](../../lean/Q5Bounds/Foundation/NOTICE) 与 [LICENSE](../../lean/Q5Bounds/Foundation/LICENSE)。
