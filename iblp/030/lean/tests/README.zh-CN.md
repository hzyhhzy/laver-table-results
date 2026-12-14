# DEN2 程序对照

下表是这版 Lean 定义和 [DEN2.ts 原文件](https://github.com/SmileLee-lyx/ne-rewritten/blob/54c52155ffce858a5752fa25a839e857b529e3ea/src/notations/DEN/DEN2.ts) 的一次有限对照。原始 TypeScript 文件在本地转译，调用其公开的 `op seq`、`display.plain`、`compare` 以及[三种基本列](https://github.com/SmileLee-lyx/ne-rewritten/blob/54c52155ffce858a5752fa25a839e857b529e3ea/src/notations/notation_utils.ts#L90-L138)。脚本首先核对这两个源文件的 Git blob 摘要。

| 调用 | 核对次数 |
|---|---:|
| op seq | 332 |
| FS | 280 |
| FS_alter | 280 |
| FS_short | 280 |
| 合计 | 1,172 |

四条较长路径的所有前缀、不同 `Limit` 入口、六行根和短路径上的基本列都包含在内。相同前缀可能重复出现。对每个结果逐项核对步长、点、星号及两层比较键。总计 41,221 行，98,311 颗星，最大样例 186 行。样本大小只用于程序对照。主证明只导入 `Std`，不读取任何样本。

## 复算

从上一级目录运行以下命令，将 `NER_SRC`、`TYPESCRIPT_DIR` 分别替换为可信的本地 NER 仓库的 `src` 目录和 TypeScript 包目录。源文件版本为 `54c52155ffce858a5752fa25a839e857b529e3ea`。第三个参数是要新建的数据文件名，已有同名文件时脚本会停止。

```powershell
node --single-threaded --v8-pool-size=1 --max-old-space-size=2048 tests/reference.cjs NER_SRC TYPESCRIPT_DIR reference.tsv
$env:LEAN_NUM_THREADS = "1"
$env:LEAN_PATH = (Get-Location).Path
lean -j1 -M4096 -DwarningAsError=true -o IBLP030.olean IBLP030.lean
lean -j1 -M4096 -DwarningAsError=true --run tests/AgainstNER.lean reference.tsv
```

这次运行的输出和输入摘要如下。

```text
Matched 1172 outputs and their keys, 41221 rows, 98311 stars, largest diagram 186 rows.
IBLP030.lean SHA256 28b8869f9dbaaa5b11a345910c929b152cf422ac64396d96023313d407ccc146
reference.tsv SHA256 97145e279287a8ec4bd59b4b40e6ec6f99b6af86ee49b99ca70959799f84acb4
```
