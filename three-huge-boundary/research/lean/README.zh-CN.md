# 恢复各阶段的 Lean 源码 · [English](README.md)

[研究概览](../README.zh-CN.md) · [目录](../INDEX.md) · [正式版核验说明](../../VERIFICATION.md)

[联合定理](../../lean/Boundary.lean)有独立的工程与源码清单。这里存放中间研究用过的文件。同名模块可能在不同阶段有不同定义，恢复时请按下表选版本。与仓库中已有文件内容相同的源码只保留一份，因此笔记中的源码链接可能指向仓库的其他目录。

## 使用方法

在仓库根目录用 Python 3.10 或更高版本运行。第一条命令检查每个版本的本地依赖数量和 SHA-256 摘要。第二条把后三个入口恢复为一个独立的 Lake 工程。目标目录须尚未创建。

~~~sh
python -B three-huge-boundary/research/lean/restore.py
python -B three-huge-boundary/research/lean/restore.py roof --root JumpEnd --root TileBraid --root NormalizeFive --dest ../laver-notes
cd ../laver-notes
lake exe cache get
lake build Notebook
lake env lean --run InspectLate.lean
lake env leanchecker --fresh -v Notebook
~~~

当所选依赖包含这三个入口时，恢复工具也会生成 `localmodules.txt` 并复制[依赖检查程序](InspectLate.lean)。最后两条命令分别审计定理依赖并在新的内核环境中重放。若只恢复其中一个入口，跳过 `InspectLate.lean`。完整编译和重放可能耗时数小时。

前两条命令只处理本地源码。恢复出的工程沿用[正式版工具链](../../lean/lean-toolchain)和[固定的 mathlib 版本](../../lean/lakefile.toml)。省去所有 `--root` 参数可以恢复所选版本全部入口的依赖并集。也可用该版本中的任意单个模块作为入口。

| 版本 | 本地模块数 | 主要用途 |
| --- | ---: | --- |
| `roof` | 738 | 后期的证明长度和行比较，包括第 43、45、47、48 篇 |
| `fine` | 691 | 行比较、位移、早期反射图的改进 |
| `split` | 492 | 第 30 篇中辅助行的两次跳跃 |
| `narrow` | 224 | 第 12、13 篇的公开窗口和插值 |
| `t3` | 264 | 早期的六边图 |
| `q17-obstruction` | 589 | 在 4-huge 下处理第 17 项 |
| `q17-finite` | 573 | 第 17 项的有限表版本 |
| `diagonal` | 148 | 位伸展与有限对角估计 |
| `measure` | 59 | 第 1 篇引用的长链 |

## 核验范围

[恢复工具](restore.py)根据[版本目录](catalog.json)定位源码，优先使用所选版本指定的替换文件，其次用共享文件，最后用相邻正式工程中的同名源码。每份文件统一为 UTF-8 和 LF 换行后计算摘要，再按模块名排序计算整个依赖清单的摘要。上表只统计本地模块。单独复制某个子目录会漏掉依赖。

共享的源码以[基线版本 e293216](https://github.com/hzyhhzy/laver-table-results/tree/e293216d0d51591e1c216c9f0b91136f2c52d212)为准。若日后升级正式工程导致摘要变化，可从该提交核对共享文件。

[JumpEnd](roof/JumpEnd.lean)、[NormalizeFive](roof/NormalizeFive.lean) 与 [TileBraid](roof/TileBraid.lean) 的联合入口共需 692 个不同的本地模块。归档时逐一比对了恢复出的源码和已编译版本，同时导入三个入口并对四个指定定理运行 `#print axioms`，见[结果](../records/late-entries.txt)。[JumpEnd](../records/replayJumpEnd.log) 另有当时的独立内核重放记录。其他记录也仅对应当时列出的入口。单独校验摘要只能确认源码版本。

对这三个入口的[依赖审计](../records/late-audit.txt)遍历了 47,690 个本地定理的类型和证明体，未发现本地公理。四个入口定理合计使用了 60,472 个声明，公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。

三个入口合并成 `Notebook` 后，[独立内核重放](../records/replayNotebook.log)也已通过。重放使用与恢复源码逐项匹配的既有编译产物，用时 4,247.3 秒。

三项主结论另按[正式版核验说明](../../VERIFICATION.md)检查。编号底稿与试验脚本在该审计范围以外。源码的来源、[NOTICE](../../lean/Q5Bounds/Foundation/NOTICE) 和 [LICENSE](../../lean/Q5Bounds/Foundation/LICENSE) 沿用共享工程。
