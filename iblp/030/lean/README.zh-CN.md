# iBLP 的 [0][3][0] 初段良序 · [English](README.md)

[返回 030 导读](../README.zh-CN.md) · [核验输出](verification.txt) · [与 DEN2 对照](tests/README.zh-CN.md)

**已经在 Lean 4.33.1 中证明。** 以 [Notation Explorer Rewritten 的 DEN2](https://github.com/SmileLee-lyx/ne-rewritten/blob/54c52155ffce858a5752fa25a839e857b529e3ea/src/notations/DEN/DEN2.ts) 为准，记 `D = I[0][3][0]`。所有从 `Limit` 经非空有限 `op seq` 得到、比较键不超过 `D` 的图案，在原行键的双层字典序下构成良序。严格低于 `D` 的版本也已证明。任给一个无限自然数串，依次用它的各项作展开下标，从 `D` 开始必在有限步后到空表。

良序证明在一个文件 [IBLP030.lean](IBLP030.lean) 中。它只导入 `Std`，无 Mathlib 依赖。文中的大写 `I` 表示网页上的 `Limit`。命名空间为 `IBLP.WF030`。

[Successor.lean](Successor.lean#L44) 在此基础上证明 `successor030`。从严格初段到闭初段的包含映射保序且反映序，像恰好漏掉最大元。任何反向严格保序映射都会产生矛盾。[导读](../README.zh-CN.md)说明这如何给出严格小于 Lean 可证良序上确界的结论。

## 如何复验

安装 Lean 4.33.1 后，在本目录直接运行

```sh
lean -j1 -M4096 -DwarningAsError=true IBLP030.lean
```

要一并检查公理清单和重放内核，可运行

```sh
python verify.py
```

也可把 `lean.exe` 或 `lean` 的路径作为脚本的唯一参数。脚本把两个源码文件复制到新建的空目录，设置独立的 `LEAN_PATH`，编译并核对主文件的 22 条公理输出和后继引理的 1 条公理输出，最后调用同一工具链的 `leanchecker --fresh --verbose Successor`，连同导入的 `IBLP030` 和标准库一起重放。整个过程串行运行。只验证良序证明本身不需要 Python。

[本次复验原始输出](verification.txt) 包括工具链版本、文件摘要、主要定理类型、公理依赖和重放结果。主定理只依赖 `propext`、`Classical.choice`、`Quot.sound`。请同时检查定理类型和公理清单。即使一个定理把大基数写成假设，单看 `#print axioms` 也未必能发现。这里 `iblp030` 与 `iblp030_strict` 的类型直接是 `WellFounded`，没有 `I3`、策略存在性、全局结构正确性或良基性假设。

## 先看这几处

| 源码位置 | 内容 |
|---|---|
| [155–175](IBLP030.lean#L155) | `op` 的下标约定、六行根 `D` 和直接计算 `I030` |
| [3086–3099](IBLP030.lean#L3086) | `Child` 允许非空表的所有自然数下标。`Sound` 另行证明每步合法和后继可归纳 |
| [14313–14351](IBLP030.lean#L14313) | 任意裸复制次数的 `rootBlocks`、`expansions` 和无前提的 `sound030`、`acc030`、`wf030` |
| [14620–14628](IBLP030.lean#L14620) | `order030` 把非空下降路径与严格键序等同。图案和键值域都得到严格全良序 |
| [14735–14742](IBLP030.lean#L14735) | `reachable030` 证明默认基本列、任意 `op seq` 和合法路径生成同一集合 |
| [14909–14943](IBLP030.lean#L14909) | `starTrace030`、`allCopies030` 核对每个可达表的星号追溯和每次裸复制的合法性。`at030` 从 `Limit` 算出六行根 |
| [15126–15160](IBLP030.lean#L15126) | `initial030` 和 `initialFS030` 覆盖从任意首下标进入的整个初段。`initialWellOrder030` 和 `strictlyBelow030` 给出严格全序及良基性 |
| [15175–15264](IBLP030.lean#L15175) | `short_eq` 核对网页显示方向。`fallbackInvariant` 说明区间外的坏图案即使任选保留真前缀的后缀规则，也不能改变本初段 |
| [15277–15325](IBLP030.lean#L15277) | `iblp030`、`iblp030_strict`、`leastStandard030`、`unique030`、`noInfiniteDescending030`、`finiteTermination030` |

其中 `leastStandard030` 对任意非空子集给出最小图案，`unique030` 证明相同键在这个初段内唯一确定图案。`finiteTermination030` 直接量化 `f : Nat → Nat`，没有预设下标有界、可计算或满足某种增长率。

## 证明的关键

1. **把两个问题放进同一个归纳谓词。** `Sound X` 记录每一行的形状及星号的准确配对，要求每个下标都能复制，并在非空时对每个后继给出 `Sound`。由它得到 `Acc Child X`。空表是终止点。第 1 项截短的操作也要证明。
2. **在 Lean 中构造归纳所用的位置。** 从 [World](IBLP030.lean#L3198) 开始，用 `Low` 和 `High` 两种普通归纳树的严格后裔关系组成位置偏序。`Pos.wf` 从两种树的递归原理推出，`rankWF` 再加自然数格号。两种闭包及其坍塌只操作这些树、图和有限参数。两个分界点 `k` 与 `top` 是归纳类型的构造子。
3. **证明复制后仍能接入。** [Defense](IBLP030.lean#L4838) 用归纳树表示一次失败。一次提问只调用严格较低的供应状态，失败须覆盖所有可能回复。反射和保持引理给出实际回复。[Winning](IBLP030.lean#L7504) 把这套构造应用到带标记的整张表。切短的是证明里的可见路径，数值表仍完整。于是 [Single](IBLP030.lean#L8853) 可以对每一个原始复制块使用同一份前缀证书。
4. **处理星号与阶梯。** 一次展开先裸复制指定次数，再扫描原料。新成员不会重复扫描。[Grow](IBLP030.lean#L12888) 对可能增长的行作右界归纳。[Survey](IBLP030.lean#L13428) 对阶梯内的旧行归纳，证明每颗星确实读到相应间隙，并核对族内及跨族的相邻行。拼出的整表与实际扫描输出逐行相等。
5. **从空表构造根。** [Foundation](IBLP030.lean#L14034) 和 `Pool` 给出前五行。第六行的切点是 5，每个新块只复制旧第 5 行作为待扫描的原料。2、3 固定，4 的像是前块第 5 行的族底。每块产生一整座可接入的阶梯。[RootStep](IBLP030.lean#L14254) 因此可对任意块数归纳。
6. **恢复比较序和整个初段。** 对同一图案，下标较小的操作结果是较大结果的前缀。路径离开此前缀之前必先到达它。由此得到任意两个后代的可比性。每一步的首个改变行给出严格键下降。最后单独核对特殊的 `I[0]`，证明从更高入口也不会遗漏任何键不超过 `D` 的标准图案。

## 规则与范围

`op X 0` 删尾。切点为正时，`op X 1` 取一次展开的原宽前缀，`op X (n+2)` 是默认基本列的第 `n+1` 项。切点为零则直接删尾。行内点以升序存储，网页显示采用降序。下标、复制次数和表长使用自然数。源码处理的是数学规则，未对浏览器或 TypeScript 运行时作形式化。另有 [对照测试及结果](tests/README.zh-CN.md)。

结论止于 `I[0][3][0]`。没有假定更高图案全部良基，也没有在这里形式化与三阶算术 `Z₃` 的序型等式。
