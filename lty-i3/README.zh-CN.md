# LTY_1 与 ZFC + I3 的证明论序数 · [English](README.md)

**纸面证明由[曹知秋](https://github.com/ZhiqiuCao)完成，Lean 4 形式化由曹知秋与 [hzyhhzy](https://github.com/hzyhhzy) 共同完成。**

[主定理](bridge/YarnBridge/Conclusion.lean) · [独立核对文件](bridge/VerifyLTY.lean) · [Lean 输出](reports/VerifyLTY.txt) · [原稿与形式化的对应关系](docs/papers.zh-CN.md)

假设一阶迹链理论 $T_1$ 对原始递归良序断言可靠，Lean 证明了

$$
\mathrm{LTY}_1 > \mathrm{PTO}(\mathrm{ZFC}+I3),\qquad
\mathrm{LTY}_1 = \lambda_1 = |T_1| = |T_{\rm seg}|.
$$

这里的可靠性指 $T_1$ 证明为良序的每个原始递归表示在外部确实是良序。这是曹知秋[稿件 2230](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-zh/高阶Laver表纱线序型与迹链理论的证明论序数.pdf) 第 1 节采用的前提。$T_1$ 和 $T_{\rm seg}$ 都以 ZF 为底，分别加入对每个标准正整数宽度给出的迹链公理和分段公理。

**若已知 $\mathrm{LTY}_1$ 存在，严格比较本身无需再假设上述可靠性。** $\mathrm{LTY}_1$ 的存在性仍有前提。[Conclusion.lean](bridge/YarnBridge/Conclusion.lean) 给出以下入口。

```lean
theorem LTY₁_gt_PTO_ZFC_I3
    (sound_T₁ : ∀ D : Presentation, Traces.Proves D → D.sound) :
    ∃ (H : Periods) (wf : WellFounded (yarn H).lt) (S : Sound),
      LTY H wf > PTO S
```

- `H` 表示有限 Laver 表的第一行周期无界。`wf` 给出直极限的良基性。`S` 是 ZFC + I3 对这里所用良序断言的可靠性。三者都是这条定理的结论。
- [Comparison.lean](bridge/YarnBridge/Comparison.lean) 的 `LTY_gt_PTO` 只取 `H` 和 `wf`，从中推出 `S` 并完成严格比较。证明构造了**一个共同的真初段**，容纳全部通过检查的良序，因此也能控制它们的上确界。[严格性的证明](docs/comparison.zh-CN.md)
- [Manuscript.lean](bridge/YarnBridge/Manuscript.lean) 的 `manuscript` 采用逐点稳定的表作用和临界序列共尾的 I3。[定义核对](docs/definitions.zh-CN.md) 说明有限表编号、证明检查器和 I3 定义的对应。
- `LTY₁_gt_PTO_ZFC_I3_iff` 证明包含序数存在性的目标与上述可靠性等价。`LTY₁_gt_PTO_ZFC_I3_iff_WF` 将同一前提写成单个原始递归线性序的良基性。[单个检验序与固定宽度](docs/single-order.zh-CN.md)
- [FromSegments.lean](bridge/YarnBridge/FromSegments.lean) 给出从第一阶分段理论可靠性出发的证明。[FromModels.lean](bridge/YarnBridge/FromModels.lean) 可从各宽度分别有外部良基模型出发。[Ordinary.lean](bridge/YarnBridge/Ordinary.lean) 核对通常的原始递归语法和最小元版本的良序定义。

## 复核

需要 Lean 4.34.1、Lake 和 Python 3.10 或更高版本。进入 `lty-i3` 后运行

```sh
python -X utf8 verify.py
```

脚本从 [v30 源码](inputs/v30/sources.sha256) 安装本证明用到的 420 个模块，首次运行时下载 [Roger Hu 的固定版本](https://github.com/Rogerhu12/laver-reflection/tree/90b46bfe40481994ea73a3d79de9dd3b9ff8423b)，核对 SHA-256，编译主定理，并执行 `#check` 和 `#print axioms`。**无需另找 v30 压缩包。** 在 Windows 上建议使用较短路径。若系统命令为 `python3`，用它替换 `python`。

```sh
python -X utf8 verify.py --full --fresh
```

`--full` 构建和审计三个工程。`--fresh` 用 Lean 自带的 `leanchecker` 从空环境重放最终模块及其依赖。若已持有 Hu 的[固定源码包](https://codeload.github.com/Rogerhu12/laver-reflection/tar.gz/90b46bfe40481994ea73a3d79de9dd3b9ff8423b)，可加 `--hu /path/to/upstream.tar.gz` 离线运行。解压包含三个 `.vendor` 目录的完整离线包后，也可以直接运行上述命令。

准备好依赖后，若只想查看主定理，可在 `bridge` 目录执行

```sh
lake build YarnBridge.Conclusion
lake env lean VerifyLTY.lean
```

| 工程 | 含有声明的模块数 | 声明数 | 其中定理数 |
|---|---:|---:|---:|
| [YarnI3](reports/YarnI3.txt) | 431 | 8,658 | 5,074 |
| [YarnChoice](reports/YarnChoice.txt) | 14 | 403 | 184 |
| [YarnBridge](reports/YarnBridge.txt) | 88 | 681 | 480 |

统计包含私有和自动生成的声明，跳过仅汇总导入的根模块。各工程的 `Audit.lean` 递归核对本项目声明使用的公理。允许的三项是 `propext`、`Classical.choice` 和 `Quot.sound`。它们属于 Lean 元理论。对象理论中的选择公理由另一条公式表达。

## 源码与文献

- 曹知秋的[稿件 2230](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/02_Yarn_Order_Types_and_Trace_Chain_Ordinals.pdf) 给出 $\mathrm{LTY}_1$ 与迹链理论的对应。[稿件 2237](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-zh/T_seg和T_m的证明论强度.pdf) 讨论相对强度。这里在宽度一见证上直接建立比较所需的强迫扩张，没有把该稿附录 B 的一般条件当作已证结论。
- [稿件 2234](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-zh/LTY-F1函数完全性的证明论强度.pdf) 及 v30 的完整工程讨论 PA 中的反射等价。本目录的 [v30 选集](inputs/v30) 保持原包字节，含 407 个 `F1PA` 和 13 个 `F1Segments` 模块，另有 5 个构建文件。[完整 v30 的四个缺失导入](recovery/RECOVERY.zh-CN.md) 均不在此比较的依赖中。
- Roger Hu 的 [laver-reflection](https://github.com/Rogerhu12/laver-reflection/tree/90b46bfe40481994ea73a3d79de9dd3b9ff8423b) 提供基础理论与强迫库。`bridge/prepare.py` 核查重复模块和重叠声明，把需要的其他模块生成到 `bridge/.vendor/YarnHu`。可查看[依赖和复核记录](docs/verification.md)。

## 命题与证明结构

按 [2230](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/02_Yarn_Order_Types_and_Trace_Chain_Ordinals.pdf) 定义 $\mathrm{LTY}_1$，把证明论序数取为有证明码的原始递归良序序型的上确界，允许原始递归子域。当前用本工程的原始递归表达式、集合论公式编译和纯 ZF Hilbert 检查器。选择公理与 I3 作为两个前件。I3 要求极限层上有移动某个序数的初等自嵌入。已核对的语法与公式变体见[定义核对](docs/definitions.zh-CN.md)。

| 阅读入口 | 已有结果 |
|---|---|
| `YarnI3/Comparison.lean` | `strict_iff_anchor` 把严格性等价地化为所有证明共用同一个直极限的真初段上界。 |
| `YarnI3/UniformTrials.lean`、`Growth.lean` | 严格性失败或存在不良基的被证序时，取得任意大的有限反例。若排除了这类反例，`model_of_not_rich` 通过自环测试与纯 ZF 完备性得到一个 ZFC + I3 模型，可去掉单独的线性假设。辅助证书允许只附纯 ZF 反下降证明，`PTO` 所用 `Checked` 保持原定义。 |
| `YarnI3/Stream.lean`、`RowInduction.lean` | 用共同有限实现、商与算术转移构造内部证书流。若行正确性可由辅助测试表达，能对证明行作归纳。 |
| `YarnI3/Work.lean` | 给出接受证书流的集合模型所需结构与矛盾推导。证明用到统一的内部证明检查，涵盖非标准码。 |
| `YarnI3/RecordTheorem.lean`、`TestingRecords.lean` | 对满足单调性和互补性的公式测试，在同步列上证明记录可用，以及两种读法的比较。 |
| `YarnI3/Coordinated.lean`、`Comprehension.lean` | 统一选择记录表和有限测试。若初始条件可在任意长的块上实现，能在同一滤子里使用公式（9）。 |
| `YarnI3/Ambient.lean`、`Chain.lean` | 迭代起点得到任意标准有限长度的截段。证明相邻段具有 v30 要求的初等包含及编码性质。 |
| `YarnI3/Alternating.lean`、`Rising.lean`、`SingleTower.lean` | 在 `WellFounded (yarn H).lt` 及 `Universal.Rich H` 下从隔列取出的同步块构造起点。下方固定、严格上移以及同步性全部由有限表证明。 |
| `YarnI3/RowSyntax.lean`、`RowZF.lean` | 由相邻标签段的初等包含得到商模型的七条固定公理、分离和替换。`Concrete.pure_model` 已把这条链合成到上述两个前提。这个模型可以有非标准自然数。 |
| `YarnI3/BandExit.lean`、`TwoTables.lean`、`UpperTower.lean` | 从足够长的同步块统一取得整族行的截点表和图表，证明前六个上方截点的移位规律。 |
| `YarnI3/GraphTable.lean`、`TransportChart.lean` | 在普通标签商中验证公式（12）及（13）。应用后整张图的判据适用于指定区域的所有输入。 |
| `YarnI3/RowIdentities.lean`、`Stability.lean` | 模型内编号的两类应用恒等式、复合方块与低截段上的相邻图一致性。 |
| `YarnI3/Between.lean`、`HighMaps.lean`、`MapSlice.lean` | 任意标准有限高度的纯 ZF 模型，相邻的初等包含，以及同步行在前几层之间的初等映射。截点以下的集合组成传递集，随包含和同步行相容移动。这里的初等性针对外部标准公式。 |
| `YarnI3/BetaWell.lean`、`Omega.lean` | 在任一层内证明 ω 的元素恰好对应选出的算术模型，包括非标准数。 |
| `YarnI3/NaturalIso.lean`、`CertificateSet.lean` | ω 的对应保持算术以及配对编码。`actual_map` 给出在每一层都收集成集合的完整反例函数和逐步证明证书。 |
| `YarnI3/RankModels.lean`、`InternalElementarity.lean` | 截段是模型内部的累积层次。在取得实际图及固定段后，证明对内部的全部公式码及赋值保持真值。 |
| `YarnI3/FullGraph.lean`、`TrackedGraphs.lean`、`ShiftGraph.lean` | 收集相邻层的整张映射图，用新的输入变量证明图的像相等，得到式（14）对任意内部子域的版本。 |
| `YarnI3/GraphFamily.lean` | `graph_family` 给出同一模型内定义域恰为 ω 的函数，统一列出各行图。 |
| `YarnI3/WidthOne.lean`、`ConcreteWidth.lean` | 接入 v30 的 `Grid.Geometry` 及内部稳定极限证明，得到具体模型第五层的 `HasSeg 1`。 |
| `YarnI3/SegReduction.lean` | 在同一个模型中得到 I3、宽度一无下降以及可能非标准的反例证书。给出剩余排除条件 `ExcludeReal`。 |
| `YarnI3/SegmentWitness.lean`、`SerialRanks.lean` | 各内部临界点及右幂的取值。给出禁止可定义多值下降关系的 `no_family`。 |
| `YarnI3/NumericTruth.lean`、`NumericInterpretation.lean`、`NumericInduct.lean` | 由单调方程构造正负真值表，经内部归纳证互补。实现赋值、替换和逐行归纳。 |
| `YarnI3/NumericImages.lean`、`NumericChallenge.lean`、`NumericCritical.lean` | 在函数图封闭且含 ω 的极限秩段上验证非标准公式的分离及替换。反例函数在该段可读时，`rank_no_i3` 排除 AC 与 I3 同时成立。 |
| `YarnI3/CriticalRanks.lean` | 在任意宽度一见证的每个临界秩段上证明图封闭、含 ω、纯 ZF、相邻初等包含和条件式 `no_i3`。 |
| `YarnI3/Obstruction.lean` | 证明证书条件沿算术同构传递。给定保留二元实数关系、能读内部证明的选择公理与 I3 模型，由此推出矛盾。 |
| `choice/YarnChoice/LocalStep.lean`、`Commuting.lean` | 在给定相邻三层强迫资料和外部可数性等条件下，构造相容泛型族与提升，证明相邻方块交换。 |
| `YarnI3/TraceDown.lean` | 取可数初等子模型，验证算术及保留的证明码仍满足反例条件。 |
| `YarnI3/CofinalUnion.lean`、`StageRegular.lean` | 证明全部临界层初等嵌入并模型、临界点的正则性，以及右幂限制可收集性。 |
| `bridge/YarnBridge/Collect.lean`、`GroundJump.lean` | 建立收集等基础条件，利用两张映射和外部可数性证明跳跃原理。 |
| `bridge/YarnBridge/ExtensionReader.lean`、`DirectStop.lean` | 从强迫扩张读出原反例。由 Hu 的稳定性给出 ZFC 和有条件的 I3 否定。 |
| `bridge/YarnBridge/Histories.lean`、`CriticalOrder.lean` | 对每个内部编号构造强迫并证明临界点为直接极限截点，核对前缀与终端偏序相同。 |
| `bridge/YarnBridge/AlignedSteps.lean`、`StablePrefix.lean` | 相容条件可以延长和反投影。两种投影包含映射在任意名字上相同。 |
| `bridge/YarnBridge/MoveGraph.lean`、`FixedBelow.lean`、`CriticalLift.lean` | 提升在旧集合上的限制是新扩张中的图。内部最小秩论证给出逐点固定，连续两次提升交换。 |
| `bridge/YarnBridge/OldTable.lean`、`InternalMove.lean`、`RankBridge.lean` | 保留层中的全部赋值可找回，内部真值表仍正确，从而得到内部初等图。 |
| `bridge/YarnBridge/Tree.lean`、`Extends.lean`、`Tip.lean` | 在第 $j+2$ 个扩张中建立树顶点，证明后一个顶点的图扩张前一张图，且当前临界提升固定旧顶点。 |
| `bridge/YarnBridge/Descending.lean`、`NoFirst.lean` | 把强制存在的秩值组成原模型中的可定义下降关系，用宽度一排除起始秩函数。 |
| `bridge/YarnBridge/Scoring.lean`、`SerialTree.lean` | 第零扩张若没有非空后继封闭子集，就能内部构造起始秩函数。 |
| `bridge/YarnBridge/Branch.lean`、`TreeI3.lean`、`ChoiceI3.lean` | 第一扩张中用选择公理构造分支，取并得到 I3，排除反例。 |
| `bridge/YarnBridge/Comparison.lean` | 由可数化消去最后的模型条件，推出可靠性和严格比较。 |
| `YarnI3/UpperLevels.lean`、`UpperSerial.lean` | 在分段见证内标记层数，利用带有限尾数的序数解释下降，排除可继续关系。 |
| `YarnI3/PRMatrix.lean`、`PRPresentations.lean`、`UpperSearch.lean` | 有界语法到原始递归表示的内外正确性，由第一行搜索界的逆序取得周期无界。 |
| `YarnI3/KBValid.lean`、`KBStop.lean`、`KBJumps.lean` | 理论内证明每个记录序良序，外部用可靠性排除任意跳步下降。 |
| `YarnI3/PlainTruth.lean`、`PlainBound.lean` | 数值证明的可靠性及完备性，将共同的上界推广到所有一阶语义后承。 |
| `bridge/YarnBridge/FromSegments.lean`、`Logical.lean` | 以分段方案可靠性为唯一前提推出目标，并核验纯证明版与语义版的序数相同。 |
| `YarnI3/TraceChart.lean` 至 `TraceTests.lean` | 直接从迹链推出周期检验和有限下降记录的良序性。 |
| `YarnI3/TraceFormulas.lean` 至 `TraceTheory.lean` | 将迹链编码为纯集合语言的句子。证明有限公理列表的数值可证性和语义后承等价。 |
| `bridge/YarnBridge/FromTraces.lean` | 从迹链理论可靠性同时得到两序型的存在与严格比较。 |
| `YarnI3/KBExtend.lean` 至 `KBSound.lean`、`bridge/YarnBridge/TestBounds.lean` | 用有限记录的序型给出 $\mathrm{LTY}_1$ 的上界。两族外部检验的可靠性等价于$\mathrm{LTY}_1$ 存在。 |
| `YarnI3/FixedForm.lean` 至 `FixedSound.lean` | 对固定原始递归表示在全部内部自然数上校验下降列。每份证明可单独指定其模型的高度。 |
| `YarnI3/WideRanks.lean` 至 `WideTraceModel.lean` | 在同一个解释模型内构造预先指定的有限多条一阶迹链公理的见证。 |
| `YarnI3/TraceEquality.lean`、`bridge/YarnBridge/TraceEquivalence.lean` | 证明每个可证良序都严格小于 $\lambda_1$，全体的上确界等于 $\lambda_1$。给出严格比较的等价前提。 |
| `YarnI3/WideScheme.lean`、`SegmentEquality.lean`、`bridge/YarnBridge/BothSchemes.lean` | 在一个模型中同时实现任意指定的有限多个分段宽度。证明两种方案的可靠性等价、序数相同。 |
| `YarnI3/TapeLogic.lean` 至 `TapeCompleteness.lean` | 对每个自然数公式码证明两种证明谓词等价。两种证明论序数都等于语义后承所得的上确界。 |
| `YarnI3/SelfEmbedding.lean` 至 `SelfFormulas.lean` | 非恒等、移动序数和临界序列共尾三个版本的 I3 给出相同的可证良序和序数。 |
| `YarnI3/LiteralTables.lean` 至 `StableYarn.lean` | 有限表与两种编号、第一行周期和逐点稳定、原包迹作用和本工程转移系统的逐项核对。 |
| `bridge/YarnBridge/Manuscript.lean` | 原稿约定下的完整比较和前提等价性。 |
| [FixedSentence](YarnI3/FixedSentence.lean)、[SentenceBound](YarnI3/SentenceBound.lean)、[FiniteWidths](bridge/YarnBridge/FiniteWidths.lean) | 每个固定宽度的上确界严格低于方案的上确界。充分大的固定宽度已严格超过 ZFC + I3。 |
| [SingleSound](YarnI3/SingleSound.lean)、[SingleStrength](YarnI3/SingleStrength.lean)、[OneOrder](bridge/YarnBridge/OneOrder.lean) | 单个检验序的良基性等价于目标的存在前提，并区分逐宽度公理方案和单个全称公理。 |

## 证明范围

工程从稿件 2230 的一阶迹链理论可靠性或稿件 2237 的一阶分段理论可靠性分别推出周期无界和直极限良基。比较本身使用宽度一见证。证明没有消去全部存在前提，也没有要求 2237 附录 B 的一般命题成立。

详见 [有限初段与树秩](docs/finite-ranks.zh-CN.md)、[第一阶宽度一](docs/width-one.zh-CN.md)、[原稿对应](docs/papers.zh-CN.md)、[v30 修复与单独复核](recovery/RECOVERY.zh-CN.md)。`reports` 中保留审计输出。原包的 PA 反射等价与本工程的比较命题是两个不同目标。
