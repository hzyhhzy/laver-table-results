# Finite-table checks · 有限表核对

[Overview](../README.md) · [当前结论](../README.zh-CN.md) · [Index · 笔记索引](../INDEX.md) · [Lean](../lean/README.md)

All eight checks below passed when the notes were archived. They check finite data and hypotheses used in the drafts. The [joint theorem](../../lean/Boundary.lean) uses none of these scripts.

归档时已逐项运行以下八个脚本。它们用于复核指定有限表中的读数和猜想的已测范围。联合定理的 Lean 证明不调用这些脚本。

## Run · 运行

Use Python 3.10 or later at the repository root. Keep assertions enabled. Only the standard library and the two adjacent helpers are needed.

在仓库根目录运行，使用 Python 3.10 或更新版本。保留断言，勿传入 `-O`。只需要标准库和本目录中的两个辅助文件。

~~~sh
python -B three-huge-boundary/research/checks/period_probe.py
python -B three-huge-boundary/research/checks/run_all.py
~~~

The first command runs the latest test alone. The second runs all eight sequentially with a separate time limit for each one.

第一条只运行最新的一步翻倍检验。第二条依次运行全部八项，每个脚本分别限时。

| Script · 脚本 | Scope · 检查范围 | Draft · 笔记 |
| --- | --- | --- |
| [period_probe.py](period_probe.py) | $A_1\to A_{17}$, 131,054 old rows and 1,304 doublings · 逐阶核对翻倍行与切换点 | [49](../notes/49-one-level.zh-CN.md) |
| [check28.py](check28.py) | Low inputs for the eighth threshold · 在 $A_{17}$ 核对第八项的低位输入 | [28](../notes/28-eighth-entry.zh-CN.md) |
| [check14.py](check14.py) | 296,136 products and 672 index readings · 二进制块内加法和下标读数 | [14](../notes/14-block-readings.zh-CN.md) |
| [check08.py](check08.py) | Low projections of a six-edge diagram · 六边图的 $A_{17}$ 投影 | [08](../notes/08-four-huge-localization.zh-CN.md) |
| [inspect13.py](inspect13.py) | Composition and images in $A_{17}$ · 交错轨道的合成和临界像 | [05](../notes/05-interleaving-q13.zh-CN.md) |
| [check17.py](check17.py) | $A_{16}, A_{17}$ and rows starting at 3840 in $A_{20}$ · 第 17 项早期构造的三个低阶检验 | [04](../notes/04-six-edges-q17.zh-CN.md) |
| [check_89.py](check_89.py) | Small row indices in $A_{17}$ · 3-huge 下若干小参数端点所需的投影 | [89](../background/89-three-huge-small-points.zh-CN.md) |
| [q_fourth_first_row_20261202.py](q_fourth_first_row_20261202.py) | 17 rounds, rows 7 through 4078 · 四重阈值的中间行不等式 | [Fourth iterate · 四重阈值](../background/q-fourth-first-row-20261202.zh-CN.md) |

[small.py](small.py) stores just one period of each row. [backward_oracle.py](backward_oracle.py) is used for three individual entries in $A_{21}$ and $A_{25}$. A zero in $A_s$ only gives a lower bound of $s$ on the valuation of a lift. In particular, the test in note 49 never sees a first-row period of 32. Its success leaves the general converse open.

[small.py](small.py) 每行只存一个周期。[backward_oracle.py](backward_oracle.py) 只供最后一项查询 $A_{21}$ 和 $A_{25}$ 的三个单项。投影到 $A_s$ 为零，只说明提升后的二进赋值至少为 $s$。第 49 篇的实验尚未到达首行周期 32，旧表递归判据的一般充分性仍待证明。
