# F1Segments v30 修复记录

本记录针对曹知秋的完整 v30 工程。下列四个缺失模块都在 LTY_1 主定理的导入范围之外。复核 LTY_1 时直接使用仓库随附的 420 个模块即可。

完整 v30 的重建保留原有文件和原始验证记录。原包 SHA256 为 `cafebe82df48a5b4709823593e3b3022d671ad7c41d3b4716a9e1826698c1959`。

## 恢复了哪些代码

- `F1PA/OrdinaryPreTransport.lean` 从已有的 `Frame.Pre` 与 `Compose.Action` 重新证明观察结果的传递。
- `F1PA/ConcreteOpenCriticalOriginDense.lean`、`ConcreteOpenCriticalOriginSigns.lean` 和 `ConcreteOpenCriticalOriginArithmetic.lean` 依据包里平行的 Indexed 版证明重建。改用 Rooted 来源与实际的裁剪、推送引理。

四个补件没有用占位证明。原包所有现存文件保持原字节。本次没有找到四个缺件的作者原文。请将这些文件视为重建实现。

## 本次核验结果

使用 `leanprover/lean4:v4.34.1`。原项目的 `lake build F1Segments F1PA` 通过 1,675 项任务。核对 101 个生成文件的哈希、检查 1,014 项指定声明的公理依赖，均通过。`AllAxioms.lean` 检查了 16,221 条定理声明，其中 12,716 条来自项目源码，包含私有和自动生成的定理。允许的依赖为 `propext`、`Classical.choice` 和 `Quot.sound`。

原 README 报告 16,223 条、项目内 12,718 条。两项均相差两条，不能据现有材料认定补件与原版完全相同。此处的结果来自本次重建，原 `verification.txt` 只记录原作者的结果。

## 复核

若持有完整原包，可在 `lty-i3` 目录单独复核。下面的命令将完整工程生成到新目录，不会改动默认构建使用的 420 个模块。末尾的 `upstream.tar.gz` 是 Roger Hu 的固定源码包，联网运行时可省略。

```sh
python -X utf8 prepare.py F1Segments_Lean4_v30.zip upstream.tar.gz --output .vendor/recovery
cd .vendor/recovery/F1Segments
lake build F1Segments F1PA
python -X utf8 ../../../recovery/portable_audit.py .
```

若已解压单独的完整 v30 修复包，其中包含按原 `dependencies.sha256` 验过的 101 个依赖文件和 `portable_audit.py`。可直接在解出的 F1Segments 目录执行

```text
lake build F1Segments F1PA
python -X utf8 portable_audit.py .
```

Windows 的 pathlib 路径排序会对大小写做归一化，使 `DefTerm.lean` 和 `Definable.lean` 在原脚本中交换位置。辅助脚本核对原 audit.py 的 SHA256，生成只按 POSIX 路径排序的 audit_posix_order.py，再调用它与原来的 AllAxioms.lean。保留了原清单、哈希和全部依赖检查。

## 证明边界

反向 `F1PA.seg_to_tot` 已无额外前提。正向入口 `F1PA.of_columns` 仍接受 `F1PA.Labels.Cut.FromColumns`。这里的编译及审计没有证明这一前提。LTY_1 与 ZFC + I3 的严格比较由单独的联合工程给出，所用前提见该工程的 `bridge/YarnBridge/Conclusion.lean`。
