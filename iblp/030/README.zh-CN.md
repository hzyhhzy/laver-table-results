# iBLP 的 030 初段与三阶算术 · [English](README.md)

[返回 IBLP 目录](../README.zh-CN.md) · [中文论文 PDF，65 页](paper/IBLP-030-Z3-equality.zh-CN.pdf) · [按章阅读](paper/README.md) · [Lean 复验](lean/README.zh-CN.md)

记 $D=I[0][3][0]$。这里的 $I$ 是 [Notation Explorer Rewritten](https://smilelee-lyx.github.io/ne-rewritten/) 中的 `Limit`，方括号采用 [DEN2 的 `op seq` 约定](https://github.com/SmileLee-lyx/ne-rewritten/blob/54c52155ffce858a5752fa25a839e857b529e3ea/src/notations/DEN/DEN2.ts)。$D$ 是六行图案，即上级目录的 $R$。本文用 $|D|$ 表示**严格低于 $D$ 的标准图案的序型**。行数另用“高度”表示。

| 结论 | 证明和范围 |
|---|---|
| $\lvert D\rvert=\lvert Z_3\rvert_{\mathrm{WO}}$ | [中文纸面证明](paper/IBLP-030-Z3-equality.zh-CN.pdf)。等式的两个方向尚未完整形式化，文稿尚未经独立审稿。 |
| 严格低于 $D$ 和不超过 $D$ 的标准图案都构成良序 | [`IBLP030.lean`](lean/IBLP030.lean#L15277) 在 Lean 4.33.1 中证明，无大基数假设。展开下标可以是任意自然数串。 |
| 含端点的良序恰好多一个最大元，且不能保序嵌回开初段 | [`successor030`](lean/Successor.lean#L44) 给出严格比较的见证。 |

## 纸面等式怎样得到

$Z_3$ 指经典三阶算术，三类对象为数、数集和数集的集。采用外延、数归纳和允许全部参数的完整概括，不加选择。$|T|_{\rm WO}$ 是 $T$ 可证为良序的原始递归线性序的序型上确界，允许原始递归子域。

- **上界**见[第五章](paper/05-upper.zh-CN.md)。对每个外部固定的 $k$，在 $Z_3$ 中分别证明从 $D[k]$ 开始的展开历史的 Kleene–Brouwer 序是良序。对这些序型取上确界即可。这里没有在 $Z_3$ 内对所有 $k$ 作统一断言。
- **下界**见[第八章](paper/08-lower.zh-CN.md)。固定 $r\ge 1$，把 $\Pi^2_r\text{-}\mathrm{CA}_0$ 的良序证明解释成在 $D[r+7]$ 以下运行的有限反驳树。每个 $Z_3$ 证明只用有限多个概括实例。[第九章](paper/09-equality.zh-CN.md)对这些片段取上确界，合并两个方向。

## 为什么可以对 Lean 写严格小于

[`initial030`](lean/IBLP030.lean#L15140) 证明，从 `Limit` 经任意非空有限操作串生成、且键不超过 $D$ 的图案，恰好是从 $D$ 可达的图案，包含 $D$ 自己。[`successor030`](lean/Successor.lean#L44) 证明，开初段原样嵌入闭初段，像恰好漏掉最后一点 $D$。若有反向严格保序映射，与包含映射复合就会把 $D$ 严格下移，违反良序归纳。

因此 Lean 已证明一个序型为 $|D|+1$ 的具体良序。以 $\lvert\mathrm{Lean}\rvert_{\mathrm{WO}}$ 表示在元理论中对 Lean 可证良序的有效表示取的上确界，就有

$$
  |D| < |D|+1 \le \lvert\mathrm{Lean}\rvert_{\mathrm{WO}}.
$$

若采用论文中的原始递归子域约定，可以给从 $D$ 出发的有限操作串附上逐步计算记录，包含空串。检查记录只需核对有限表和有限中间步骤。对每个末表只保留自然数码最小的合法记录，这一步只搜索比当前码小的码。把保留的码按末表的行键比较，就得到同型的原始递归表示。每个可达表都有记录，同键唯一性见 [`unique030`](lean/IBLP030.lean#L15299)。

这里的数码转换和对理论取上确界是元数学说明。Lean 文件直接证明图案上的良序和严格比较。它们不定义 Lean 自身的证明论序数，也不依赖论文的 $Z_3$ 等式。

## 在本地复验

安装 [`lean-toolchain`](lean/lean-toolchain) 指定的 Lean 4.33.1，在本目录执行

```sh
cd lean
python verify.py
```

脚本在空目录中编译两份源码，检查 23 条公理输出，并从空环境重放 `Successor` 及其全部导入。主文件只导入 `Std`。公理清单限于 `propext`、`Classical.choice`、`Quot.sound`。可查阅[完整输出](lean/verification.txt)、[证明路线](lean/README.zh-CN.md)和[与原程序的有限对照](lean/tests/README.zh-CN.md)。
