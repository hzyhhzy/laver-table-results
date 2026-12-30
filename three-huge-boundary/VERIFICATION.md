# Checking the joint Lean theorem · 核验联合定理

[English overview](README.md) · [中文概览](README.zh-CN.md) · [Base theorem](lean/Boundary.lean)

This page covers the 697-module base proof. For the extension through $q(8)$, see [the additional audit and build instructions](doubling/README.md).

本页核验原有的 697 个模块。推到 $q(8)$ 的联合证明另见[附件审计与复现步骤](doubling/README.zh-CN.md)。

## Reproduction

Use [Lean 4.33.1](lean/lean-toolchain), the mathlib revision [eba3d887](https://github.com/leanprover-community/mathlib4/tree/eba3d887fc52c98627f4b81507c0efc3096e91b9) pinned in [lakefile.toml](lean/lakefile.toml) and Python 3.9 or later. The Python checker uses only the standard library. Start at the root of the repository.

~~~sh
cd three-huge-boundary/lean
python ../audit/check.py
lake exe cache get
lake env python ../audit/check.py --build --deps --replay
~~~

The first check needs no Lean installation. It verifies [SHA-256 digests](audit/source.sha256) after normalizing line endings to LF and checks that [the module list](audit/modules.txt) is exactly the local import closure of `Boundary`. The last command builds one file at a time under `lean/.lake/serial-check`. It removes the Lake build directory for this project from the serial import path. Each compilation has a 1,350-second timeout. A full serial build and kernel replay may take hours.

To repeat the checks on the compiled serial objects, use

~~~sh
lake env python ../audit/check.py --serial-objects --deps --replay
~~~

Alternatively, after obtaining the mathlib cache, use the standard Lake build. The audit and replay then load the Lake objects.

~~~sh
lake build Boundary
lake env python ../audit/check.py --deps --replay
~~~

## Checks and scope

[Dependencies.lean](audit/Dependencies.lean) traverses the types and values in the imported kernel environment, including opaque proof bodies. It rejects local axioms, unsafe or partial dependencies and all axioms other than `propext`, `Classical.choice` and `Quot.sound`. In particular a dependency on `sorryAx` fails the audit. The large-cardinal assumptions appear as hypotheses of the theorems.

The combined build and dependency audit gave the following counts.

| Check | Result |
| --- | ---: |
| Local modules imported | 697 |
| Local declarations | 67,181 |
| Local theorem declarations audited | 47,540 |
| Local axioms | 0 |
| Named entry points | 36 |
| Distinct dependencies including the 36 roots | 61,837 |

The audit separately checks that the upper bound from the tower avoids the full measure hypothesis and the old upper theorem, and that the descent proof avoids the period theorems listed in the script. The option `--replay` runs `leanchecker --fresh -v Boundary` as a separate kernel check. The Python script and the audit are outside the theorem's import closure.

The main results are [comparison](lean/Boundary.lean), [the least cardinals](lean/Boundary/Minima.lean), [period 32](lean/Almost/Conclusion.lean) and [the proof-length bound](lean/FinalNine.lean). The embedding interpretation and the last passage to a transitive model are explained in the papers. The budgets refer to the encoded Hilbert proofs, independently of the size of this Lean project.

## 中文核验说明

固定版本为 Lean 4.33.1 和上面链接的 mathlib 提交。使用 Python 3.9 或更新版本即可，脚本只用标准库。从仓库根目录执行第一组命令，先核对 LF 换行下的 SHA-256 摘要与整个导入图，再获取 mathlib 缓存，逐文件编译并检查依赖，最后用 `leanchecker --fresh -v Boundary` 在新内核环境中重放。串行编译的单文件时限为 1,350 秒，全程可能需要数小时。第二组命令复用串行产物，第三组命令可改用 Lake 的常规构建。

联合工程有 697 个本地模块、67,181 个声明。[依赖检查](audit/Dependencies.lean)遍历了 47,540 个本地定理的类型和证明体，单独检查了 36 个入口，未发现本地公理。允许的公理仅为 `propext`、`Classical.choice` 和 `Quot.sound`。大基数条件在定理中显式列为假设。脚本还分别排查了测度塔上界引用旧上界、基数比较引用周期结论的情况。

[联合定理](lean/Boundary.lean)使用集合形式的测度与测度塔。[纸面证明](DESCENT.zh-CN.md)说明初等嵌入的解释和最后取秩初段得到传递模型的步骤。文中的长度预算只针对指定的 Hilbert 演算，与 Lean 工程的源码长度无关。
