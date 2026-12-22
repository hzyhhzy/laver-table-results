# 一个 3-huge 基数足以推出 $q(5)$ 存在 · [English](README.md)

**后续结果。** [一个 almost 3-huge 基数就足够了](../three-huge-boundary/ALMOST.zh-CN.md)。[联合定理](../three-huge-boundary/README.zh-CN.md)还比较了两类基数，并给出了周期 512 的证明长度下界。

记 $A_m$ 为有 $2^m$ 个元素的普通二元 Laver 表，末项用余数 $0$ 表示。令 $p_m$ 为首行的**最小正周期**。

$$
\boxed{H(3)\ \Longrightarrow\ \exists!\,n\in\mathbb N\,
       \bigl(p_n=32\ \land\ \forall m<n,\ p_m<32\bigr).}
$$

唯一的这个 $n$ 就是 $q(5)$。[Lean 证明](lean/ThreeHuge.lean)还给出了一个等价的判据，即 $A_n(1,16)$ 第一次非零。

## 需要什么假设？

[H3 的定义](lean/ThreeHuge/Standard.lean)采用 [《Classical Laver tables and the Wholeness Axiom》定义 14.1](https://hexagonmath.org/pdf/2612.03816v1#page=39) 的测度表述。存在不可数基数 $\kappa<\mu<\nu<\tau$，以及 $\mathcal P(\tau)$ 上的真、正规、细、$\kappa$ 完备超滤子 $U$。对 $U$ 几乎处处的 $x$ 有

$$
\operatorname{otp}(x\cap\mu)=\kappa,\qquad
\operatorname{otp}(x\cap\nu)=\mu,\qquad
\operatorname{otp}(x)=\nu .
$$

证明从这个测度出发，构造代数和生成元，再导出普通有限表，无需 I3。这给出了单个阈值存在的充分条件。更弱的理论是否已经足够，以及某套形式系统中最短证明有多长，仍是另外的问题。

## 为什么四次移动就够？

选取合适的 $x$，把递增枚举延长一位，可使某个点 $r$ 依次移动到 $\kappa,\mu,\nu,\tau$。将这个映射提升到由良基树构成的代数上，连续四次从左边乘以生成元，所得的项仍然能移动临界点。有限表论证将这一事实转化成某阶 $A_m(1,16)\ne0$。首行周期每次只能保持或翻倍，因而必定有一阶恰好达到 32。

[证明及 Lean 源码导读](proof.zh-CN.md) · [核验记录](lean/verification.txt)

| 定理 | 内容 |
| --- | --- |
| [ThreeHuge.q5_of_H3](lean/ThreeHuge/Standard.lean) | 对直接递归构造的表族，存在首行周期首次等于 32 的阶数。 |
| [ThreeHuge.three_huge_q5](lean/ThreeHuge.lean) | 所有满足定义的表族共享唯一的最小阶数。结论同时给出仓库的 `Q5At` 和按平移定义的周期条件。 |
| [ThreeHuge.three_huge_entry](lean/ThreeHuge.lean) | 第 1 行第 16 列存在首次非零的阶数。 |

## 复核方法

使用 Lean 4.33.1，保留仓库的相对目录结构。Lake 直接引用已有的[有限表定义](../laver_table_lower_bounds/lean/LaverLowerBounds/FiniteTable.lean)和[周期引理](../laver_table_lower_bounds/lean/LaverLowerBounds/FinitePeriods.lean)。Mathlib 版本已在 [lake-manifest.json](lean/lake-manifest.json) 中固定。

```sh
cd three-huge/lean
lake build ThreeHuge
lake env leanchecker --fresh ThreeHuge
```

首次构建可能需要从源码编译 Mathlib。最后一行在新的 Lean 内核环境中重放全部声明，包括导入项。这里直接在 Lean 数学中证明蕴涵，3-huge 测度是定理的显式前提。打印出的公理依赖只有 `propext`、`Classical.choice` 和 `Quot.sound`。

[返回主页面](../README.zh-CN.md)
