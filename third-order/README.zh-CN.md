# 首行周期与三阶算术 · [English](README.md)

记 $p_m$ 为含 $2^m$ 个元素的普通二进制 Laver 表中第 1 行的最小正周期。主定理是

$$
\boxed{Z_3\nvdash \forall x\in\mathbb N\;\exists m\in\mathbb N\;(p_m>x).}
$$

[Lean 主定理与算术公式](lean/Unprovable.lean) · [详细证明（英文）](proof.md) · [仓库总览](../README.zh-CN.md)

这条证明直接使用有限表，不需要大基数假设，也不需要计算 $Z_3$ 的证明论序数。此前通过 BMS 得到的 [$Z_2$ 证明](../first-row-unprovability/README.zh-CN.md) 单独保留。

## Lean 检查了什么

- [`Z3.firstRow_unprovable`](lean/Unprovable.lean) 证明了 `¬ Z3.Proves Z3.LT.unbounded`。目标句中的数值符号只有普通算术运算和比较。表的编码和表内各项都通过显式的有界量词检验。
- [`Z3.LT.standard_meaning`](lean/Unprovable.lean) 验证了公式在标准模型中的含义。对每个 $x$，都要能找到某个阶数 $m$ 和一张满足定义方程的 $2^m$ 元表 $T$，使得任何满足“对所有 $b$ 都有 $T(1,p+b)=T(1,b)$”的正整数 $p$ 都大于 $x$。[有限表的编码与解码](lean/Certificate.lean)
- [`Z3.Refute`](lean/Calculus.lean) 是一套有限推导的经典语义树演算。变量分为自然数、数集和数集族三类。数归纳和两级概括都允许**任意公式及参数**，另有外延性。[项与公式](lean/Language.lean) 和 [算术等式规则](lean/Arithmetic.lean) 均显式给出。对象理论不额外加入选择模式。

这是关于有限证明不存在的元数学结论。它针对所有周期的统一无界性。它没有判定首行周期实际上是否无界，也没有判定是否存在首行周期为 32 的表。

## 矛盾从哪里来

1. 假设有一份证明。按标准模型解释它，就得到任意大的首行周期。此时有限表中投影相容的行给出一族自然数上的严格递增映射，其中有个生成元 $j$ 满足 $j(0)>0$。若首行周期大于 $2^x$，则表的阶数必满足 $m>j(x)$。
2. 换一种方式解释同一份证明。在有限列链上跟踪可取得的数值见证，先得到见证下界 $j$。完整归纳允许把可取得的递增下界 $f$ 提升为 $D(f)(x)=f^{\circ x}(x)$，即从 $x$ 出发迭代 $x$ 次。
3. 用同一批有限表构造的列链却排除了 $D(D(j))$。以 $j$ 的迭代次数为单位，容纳输入和任意固定长度的列链只需要关于输入的一次式，连续使用两次 $D$ 至少需要二次式。取足够大的输入就产生矛盾。

[详细证明和源码索引](proof.md) · [最后的对角论证](lean/Obstruction.lean) · [从有限表得到递增映射](lean/Rows.lean)

## 复核方法

使用 Python 3.9 或更高版本和 Lean 4.33.1。在仓库根目录执行

~~~sh
cd third-order/lean
python check.py --replay
~~~

脚本默认通过 Elan 定位编译器，也可用 `--lean-bin PATH` 指定含有 `lean` 和 `leanchecker` 的目录。脚本在全新的目录中依次编译 33 个本地模块和 8 个[共用有限表模块](../laver_table_lower_bounds/lean/LaverLowerBounds)，仅依赖 Lean 标准发行版。可选参数 `--replay` 会执行 `leanchecker --fresh Unprovable`，从空环境重放整个证明。

两个最终定理的公理报告都只有 `propext`、`Classical.choice` 和 `Quot.sound`。它们属于 Lean 元理论。
