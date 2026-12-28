# Verifying LTY_1

**Paper proof by Zhiqiu Cao (曹知秋). Lean 4 formalization by Zhiqiu Cao and hzyhhzy.**

[Statement](../bridge/YarnBridge/Conclusion.lean) · [Test file](../bridge/VerifyLTY.lean) · [Recorded output](../reports/VerifyLTY.txt) · [中文复核说明](../README.zh-CN.md#复核)

## Clean build

Run these commands from a fresh checkout with Python 3.10 or later and Lean 4.34.1. Python uses only its standard library. All paths below are relative to the repository root.

```sh
cd lty-i3
python -X utf8 verify.py --full --fresh
```

For the shortest check, omit both flags. To use a local copy of the [pinned codeload tarball](https://codeload.github.com/Rogerhu12/laver-reflection/tar.gz/90b46bfe40481994ea73a3d79de9dd3b9ff8423b), pass `--hu /path/to/upstream.tar.gz`. This also allows a fresh offline build with the toolchain already installed. To check previously installed sources against the upstream archive, pass the same flag again.

[verify.py](../verify.py) checks import coverage, prepares the dependencies and runs the Lean commands. It does not read the recorded reports. The quick check uses [VerifyLTY.lean](../bridge/VerifyLTY.lean) to print theorem statements and axioms and to type-check examples with the exact expected types. A normal run ends with `Lean verification succeeded.`

## Which sources are used?

| Input | Identifier | Use |
|---|---|---|
| Lean | `leanprover/lean4:v4.34.1` | Toolchain fixed in the three Lake projects |
| F1Segments v30 | SHA-256 of [sources.sha256](../inputs/v30/sources.sha256) is `43a4c0abafb32c5788e1ae863e6f0b888cfd0d5103aaf37951bc84b0223a5f5d` | 407 F1PA modules, 13 F1Segments modules and five setup files, byte-for-byte from the original ZIP |
| [Roger Hu, laver-reflection](https://github.com/Rogerhu12/laver-reflection/tree/90b46bfe40481994ea73a3d79de9dd3b9ff8423b) | Commit `90b46bfe40481994ea73a3d79de9dd3b9ff8423b` | Arithmetic, syntax, model theory and forcing |
| Hu codeload tarball | SHA-256 `07328c60c3c8db74513307202e5aaffc0c3a1d4680549dff81d7660924456d7d` | Same input to both preparation scripts |
| Original `F1Segments_Lean4_v30.zip` | SHA-256 `cafebe82df48a5b4709823593e3b3022d671ad7c41d3b4716a9e1826698c1959` | Optional, for comparing the selected files or reconstructing the original, separate PA project |

1. [prepare.py](../prepare.py) verifies the selection, copies it to `.vendor/F1Segments` and calls the pinned [v30 preparation script](../inputs/v30/prepare.py). It checks all 101 generated files against [dependencies.sha256](../inputs/v30/dependencies.sha256), normalizing Windows newlines only when this recovers the exact expected hash.
2. [choice/prepare.py](../choice/prepare.py) extracts Roger Hu's Lean sources and build metadata into `choice/.vendor/lt`.
3. [bridge/prepare.py](../bridge/prepare.py) checks shared imports and declaration bodies and generates the needed additional imports under `bridge/.vendor/YarnHu`. It reuses 41 imports and links 1,448 modules, including the choice project. The linking step leaves both upstream directories intact.

The checked-in `inputs/v30` directory is the input for the comparison. Build from `lty-i3`. The optional [full v30 reconstruction](../recovery/RECOVERY.zh-CN.md) repairs four imports outside this dependency graph. To compare the selection with the complete original ZIP, use a separate output directory.

```sh
python -X utf8 prepare.py /path/to/F1Segments_Lean4_v30.zip /path/to/upstream.tar.gz --output .vendor/recovery
```

## Audits

| Project | Reachable sources | Modules with declarations | Declarations | Theorems | Report |
|---|---:|---:|---:|---:|---|
| YarnI3 | 432 | 431 | 8,658 | 5,074 | [Output](../reports/YarnI3.txt) |
| YarnChoice | 15 | 14 | 403 | 184 | [Output](../reports/YarnChoice.txt) |
| YarnBridge | 89 | 88 | 681 | 480 | [Output](../reports/YarnBridge.txt) |

Each entry module only imports other modules. This accounts for the difference of one in each row. Counts include generated and private declarations. Upstream modules fall outside these counts. The three [main](../Audit.lean), [choice](../choice/Audit.lean) and [bridge](../bridge/Audit.lean) audits follow axiom dependencies transitively, including dependencies that pass through external modules.

The only permitted Lean axioms are `propext`, `Classical.choice` and `Quot.sound`. Object-level choice is expressed separately in the set-theoretic language. The assumption about $T_1$ is an explicit argument to the theorem. One must read the type as well as the axiom list to see its scope.

`--fresh` uses the toolchain's own `leanchecker` to replay the chosen module and its transitive dependencies in a fresh Lean kernel environment. A successful replay checks the proof terms. The interpretation of the formal definitions still merits review. See [the comparison with the manuscripts](definitions.zh-CN.md).
