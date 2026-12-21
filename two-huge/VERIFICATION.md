# Verification and reproduction · 核验与复现

[English overview](README.md) · [中文总览](README.zh-CN.md) · [Lean](lean/Combined.lean)

## What to check · 核对入口

| File | Declaration | Scope |
| --- | --- | --- |
| [CertNatural](lean/CertNatural.lean) | `Q5Bounds.Membership.table_only` | The two table thresholds and both maxima |
| [CertNatural](lean/CertNatural.lean) | `Q5Bounds.Membership.table_barrier` | The five thresholds and three explicit barriers |
| [CertNatural](lean/CertNatural.lean) | `Q5Bounds.Membership.high_barrier` | A numerical bound in both cost conventions |
| [CertMembershipTheory](lean/CertMembershipTheory.lean) | `Q5Bounds.Membership.theory_image` | Axiom set under the signature inclusion |
| [CertMembershipSemantics](lean/CertMembershipSemantics.lean) | `Q5Bounds.Membership.theory_in_sets` | Ordinary sets model the object theory iff the 2-huge measure exists |
| [CertMembershipResult](lean/CertMembershipResult.lean) | `Q5Bounds.Membership.no_short_proofs` | Under 2-huge alone, short proofs of the three specific statements are excluded |
| [ThreeHuge](lean/ThreeHuge.lean) | `ThreeHuge.three_huge_q5` | One 3-huge cardinal ensures existence and uniqueness of the first period-32 order |
| [Combined](lean/Combined.lean) | `Q5Bounds.three_huge_pure` | Under 3-huge the three statements are true in the standard model and require long proofs |

The numeric inequality is conditional on a finite table event. The external 2-huge and 3-huge assumptions are ordinary arguments of the indicated theorems. The object theory in `Membership.Theory2` has an empty type of function symbols. Its Hilbert proof size and line cost are both defined inside Lean.

数值不等式只要求有限表事件。外部 2-huge、3-huge 假设以相应定理的参数出现。对象理论 `Membership.Theory2` 的函数符号类型为空，证明树和逐行证明的费用都在 Lean 内部定义。

## Toolchain · 版本

- [Lean 4.33.1](lean/lean-toolchain), release commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`
- [Mathlib revision](lean/lake-manifest.json) `eba3d887fc52c98627f4b81507c0efc3096e91b9`
- [Import inventory](audit/modules.txt) with 584 project modules and [direct external imports](audit/imports.txt)

## Reproducing the checks · 复现操作

The package contains source only. Start in its top directory. Use Lean via Elan and the pinned Lake manifest. The Python helper uses only the standard library.

压缩包只含源码和核验记录。从解压后的顶层目录开始，在 Elan 环境中使用项目固定的版本。辅助脚本只用 Python 标准库。

```sh
python audit/check.py
cd lean
lake exe cache get
lake build +Combined:olean
lake env lean --run ../audit/Dependencies.lean
lake env leanchecker --fresh Combined
```

The first command checks the [LF-normalized SHA-256 inventory](audit/source.sha256) and the import closure. The cache command obtains prebuilt library dependencies. The last two commands inspect the local proof graph and replay the entire imported environment in the kernel. To check just the original first-row bound without the order-17 certificate, build `+Q5Bounds:olean`. To check only the upper result, build `+ThreeHuge:olean`.

首条命令核验源码与配置的 SHA-256 值，并检查总入口的导入闭包。缓存命令获取依赖库。最后两步逐项检查本地证明依赖，再将整个导入环境交给空环境中的内核重放。只需核对首行下界时可构建 `+Q5Bounds:olean`，这一步不依赖 17 阶证书。只需核对上界时可构建 `+ThreeHuge:olean`。

For a memory-conscious serial build, use the following commands from `lean/` after obtaining dependencies. The independent build directory is `lean/.lake/serial-check`. Run `lake env python ../audit/check.py --serial-objects --deps --replay` to repeat the audits on those objects.

如需限制内存，可在准备好依赖后于 `lean/` 下改用以下串行命令。产物写在 `lean/.lake/serial-check` 中。需要再次核验这组产物时使用 `lake env python ../audit/check.py --serial-objects --deps --replay`。

```sh
lake env python ../audit/check.py --build --deps --replay
```

## How the checks differ · 核验层次

1. Lean elaborates the project sources and checks declarations as they are added. [A17Builder](lean/Two/A17Builder.lean) computes candidate natural-number data. [A17Core](lean/Two/A17Core.lean) and [the certificate blocks](lean/Two/A17Parts) check the data with kernel reduction. This step uses `decide +kernel`.
2. [Dependencies.lean](audit/Dependencies.lean) starts with the key declarations, then with every local theorem. It visits the constants in their types and bodies, including opaque bodies. It rejects missing, partial or unsafe dependencies, any local axiom, and any reachable axiom outside `propext`, `Classical.choice`, `Quot.sound`. It does not consult cached axiom reports.
3. `leanchecker --fresh Combined` replays the constants from `Combined` and all of its imports in a new kernel environment. This also checks the dependencies on which the project relies.

1. Lean 从源码生成并核对声明。[A17Builder](lean/Two/A17Builder.lean) 生成待核验的自然数数据。[A17Core](lean/Two/A17Core.lean) 和[分块证书](lean/Two/A17Parts) 用 `decide +kernel` 验证这些数据。
2. [Dependencies.lean](audit/Dependencies.lean) 分别从 关键声明及全部本地定理出发，逐项检查类型和证明体中出现的常量，包括不透明证明体。它拒绝缺失、部分定义或不安全依赖、任何本地公理，以及三条允许的常规公理以外的可达公理。遍历独立于缓存的公理报告。
3. `leanchecker --fresh Combined` 在新的内核环境里重放总入口及所有导入，覆盖项目所依赖的库。

## Local run · 本次核验

The local check uses the pinned Windows toolchain with isolated project objects. A transitive source digest is checked before any object is reused. The manifest and import checks run independently of the proof audit.

本地核验使用固定版本的 Windows 工具链和隔离的产物目录。复用产物以前核对源码及其全部依赖的传递哈希。清单与导入图的核验独立于证明依赖遍历。

All 584 modules compiled. The [dependency audit](audit/dependencies.txt) covers 45,861 local theorem declarations and 68,205 transitive constants including roots. No local axiom was declared. [Fresh kernel replay](audit/verification.txt) completed successfully in 2,685.7 seconds. The archive also includes [the 163 printed axiom lists](audit/axioms.txt) and [19 lint messages](audit/lint.txt).

全部 584 个模块编译成功。[依赖审计](audit/dependencies.txt)检查了 45,861 条本地定理，连同传递依赖共 68,205 个常量。项目没有新增公理。[全量内核重放](audit/verification.txt)通过，耗时 2,685.7 秒。另附 [Lean 打印的 163 条公理报告](audit/axioms.txt)和 [19 条风格检查提示](audit/lint.txt)。
