# 普通 Laver 表首行周期无界在 Zermelo 集合论中不可证 · [English](README.md)

[纸面证明](proof.zh-CN.md) · [Lean 结论](lean/ZConclusion.lean) · [纯集合论句子](lean/ZArithmeticSentence.lean) · [Z 公理](lean/ZAxioms.lean) · [推理规则](lean/ZDeduction.lean) · [返回总目录](../README.zh-CN.md)

记 $p_m$ 为大小 $2^m$ 的普通二进制 Laver 表的首行最小正周期，记 $U=\forall x\in\omega\,\exists m\in\omega\;(p_m>x)$。本目录的结论是

$$
 Z+\mathrm{Th}_{\Pi^0_1}(\mathbb N)\nvdash U .
$$

## 公理体系

这里 $Z$ 包含完整分离、幂集、无穷、正则、外延、空集、配对及并集。$\mathrm{Th}_{\Pi^0_1}(\mathbb N)$ 采用含幂、截断减、商和余数的初等算术语言中标准为真的有界公式的全称闭包。结论不要求先知道普通表的周期究竟有界还是无界。它也没有给出某个固定周期不可达到的结论。

按一致性强度排列，$Z>Z_\omega>Z_2$。一份 $Z_\omega$ 证明只用到有限多个类型。完整分离让 $Z$ 能对最大类型作归纳，构造所需的有限段迭代幂集，逐份验证这类证明的可靠性。因而 $Z$ 能证明 $Z_\omega$ 的一致性，无须把所有有限段收集成一个集合。同理，$Z_\omega$ 内的高阶类型足以验证 $Z_2$ 的一致性。这一背景比较可参阅 [McLarty 的讨论](https://arxiv.org/abs/1102.1773)。下表中的不可证性定理直接针对 $Z$，无需先证明这条强度比较。

## 从结论反查定义

| [ZConclusion.lean](lean/ZConclusion.lean) 中的定理 | 结论 |
| --- | --- |
| `Zerm.Z_not_proves` | 从 Z 的公理出发，没有推出 $U$ 的自然演绎证明 |
| `Zerm.Z_truePiOne_not_proves` | 允许上述全部真算术句也一样 |
| `Zerm.countermodel` | 存在一个满足 Z 和全部上述真算术句，且满足 $\neg U$ 的一阶结构 |
| `Zerm.full_witness` | 同一模型的最小归纳集、内部算术、各阶表和首行共同正周期的对应 |
| `Zerm.standard_periods` | 翻译前的普通算术句在标准自然数上的含义恰为最小周期无界 |

算术原句为 [ZOmega.LT.unbounded](../finite-order/lean/Unprovable.lean)。它用 $d=2^m$ 进制的 $d^2$ 个数字表示一张表，检验 $a*1=a+1\bmod d$、左自分配律，并要求 $1*1,\ldots,1*x$ 中没有 0。表的 [FiniteTable 定义](../laver_table_lower_bounds/lean/LaverLowerBounds/FiniteTable.lean) 只预设正大小、有限载体上的运算和这两条表等式。标准含义中的周期满足 $p>0$ 且对所有 $b$ 有 $1*(p+b)=1*b$。

翻译所得 [SF.unbounded](lean/ZArithmeticSentence.lean) 是 [SF Empty](lean/ZLang.lean) 类型的闭句。语法只有等号、成员、否定、合取和存在量词。自由变量的名字来自一个类型，添加量词时用 Option 增加一个新名字。`First` 检查待译算术公式只使用数变量和一阶数值构造，`first_U` 对实际目标做了该检查。

[ZAxioms.lean](lean/ZAxioms.lean) 同时验证了公理实例与结构条件的两个方向。分离的公式允许无界集合量词和任意参数。[ZDeduction.lean](lean/ZDeduction.lean) 给出有等号的经典自然演绎，逐条证明可靠性。`plus = true` 时还允许使用真有界公式，前提是当前上下文已知每个代入的参数均为自然数。两个最终不可证定理分别对关闭和开启这条规则的系统成立。独立的反模型定理也排除了任意对这些模型可靠的其他证明系统。

## 证明路径

1. [ZSeed](lean/ZSeed.lean) 在标准自然数中假设首行周期无界，由此取得一组递增作用，再用对角论证得到一个开放初始条件。它给出一个固定的数名，在后续每个阶段，任何可用阶数的表都无法让首行周期超过这个数名所表示的界。若标准世界的周期本来就有界，则直接用 [ZStandard](lean/ZStandard.lean) 的有限层次满结构。
2. [ZCells](lean/ZCells.lean) 到 [ZCertify](lean/ZCertify.lean) 在格位上定义标签、两种读数及固定宽度的资格测试。概括允许公式量化整个标签域。[ZRoad](lean/ZRoad.lean) 依次满足所有取名、判定、见证、概括和归纳要求。[ZTruth](lean/ZTruth.lean) 与 [ZLabels](lean/ZLabels.lean) 给出真值引理和取商。
3. [ZTransfer](lean/ZTransfer.lean) 用每个后期阶段的标准赋值验证有界公式的双向传递。存在量词的逆向使用专门列入任务的有界见证选择。[ZRepresent](lean/ZRepresent.lean) 验证六种运算的图可定义。[ZDeck](lean/ZDeck.lean) 汇集两条分支都提供的性质。
4. [ZPair](lean/ZPair.lean) 到 [ZCopy](lean/ZCopy.lean) 以小二元关系表示图，用内部良基性和有编码的双模拟构造集合。未在边支撑内的标签是孤立点。[ZOmegaGraph](lean/ZOmegaGraph.lean) 给出最小归纳集。[ZSeparation](lean/ZSeparation.lean) 递归翻译任意集合论公式，完成分离。
5. [ZRelations](lean/ZRelations.lean) 将可定义的数对关系编码成 $\mathcal P(\mathcal P(\omega))$ 的子集。[ZLoop](lean/ZLoop.lean) 用对一切闭合关系量化的纯公式定义递归运算。一个方向需要实际的运算图，另一个方向在标签结构内作数归纳。[ZOps](lean/ZOps.lean)、[ZTerm](lean/ZTerm.lean)、[ZArithmeticSentence](lean/ZArithmeticSentence.lean) 验证所有算术项和一阶算术公式的保真翻译。
6. [ZConclusion](lean/ZConclusion.lean) 合并反模型、算术翻译和可靠性。该文件中的最终定理无猜想、I3 或其他额外公理参数。

## 复核

使用 Python 3.9 或更新版本及 Lean 4.33.1。在仓库根目录运行

~~~sh
cd zermelo/lean
python -X utf8 check.py --replay
~~~

[复核脚本](lean/check.py) 读取 [lean-toolchain](lean/lean-toolchain)，默认由 Elan 选用指定版本。也可在命令末尾加 `--lean-bin PATH`，指定包含 `lean` 和 `leanchecker` 的目录。脚本在空目录中逐个编译本项目的 51 个模块及 58 个共享依赖，再运行 `leanchecker --fresh ZConclusion`。所有源码都在本仓库内，库依赖只有 Lean 标准发行版。

[复核记录](lean/verification.txt) 末行应为 `Verified ZConclusion (109 modules)`。最终定理在 Lean 元理论中只使用 `propext`、`Classical.choice`、`Quot.sound`。待研究的对象理论由独立的纯一阶语法和推理规则定义。

## 与 ZF 的界线

幂集只需在刚好高于旧图的一个格位上，把所有行一起收进更大的小域。替换需要对任意定义的函数在整个小域上的值取得共同的大小界。当前证明中的有限多个上界与逐点取见证都不直接提供这一性质。

## 相关工作

[有限阶算术](../finite-order/README.zh-CN.md) · [有限阶算术下的证明长度下界](../finite-order/proof-length/README.zh-CN.md) · [三阶算术](../third-order/README.zh-CN.md) · [通过 BMS 得到的二阶算术结论](../first-row-unprovability/README.zh-CN.md)
