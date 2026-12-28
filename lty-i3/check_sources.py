"""Check project import coverage before packaging. Kernel dependency checks live in Audit.lean."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent


def check(root: Path, project: str) -> None:
    files = [root / (project + ".lean"), *(root / project).rglob("*.lean")]
    by_name = {".".join(p.relative_to(root).with_suffix("").parts): p for p in files}
    if len(by_name) != len(files) or len({k.casefold() for k in by_name}) != len(files):
        raise ValueError("Duplicate module path")
    done, visiting = set(), []

    def visit(name: str) -> None:
        if name in visiting:
            raise ValueError("Import cycle: " + " -> ".join([*visiting, name]))
        if name in done:
            return
        if name not in by_name:
            raise ValueError("Missing module " + name)
        visiting.append(name)
        src = by_name[name].read_text(encoding="utf-8-sig")
        flags = re.findall(r"^\s*(?:private\s+|noncomputable\s+)?(?:axiom|unsafe|opaque)\b|\b(?:sorryAx|sorry|admit|native_decide|implemented_by|extern)\b", src, re.M)
        if flags:
            raise ValueError(f"Review {name}: {flags}")
        for dep in re.findall(r"^(?:public\s+)?import\s+([\w.]+)", src, re.M):
            if dep == project or dep.startswith(project + "."):
                visit(dep)
        visiting.pop()
        done.add(name)

    visit(project)
    if done != set(by_name):
        raise ValueError(f"Unreachable modules: {sorted(set(by_name) - done)}")
    print(project, len(done), "reachable source modules, including root")


def main() -> None:
    check(ROOT, "YarnI3")
    check(ROOT / "choice", "YarnChoice")
    check(ROOT / "bridge", "YarnBridge")


if __name__ == "__main__":
    main()
