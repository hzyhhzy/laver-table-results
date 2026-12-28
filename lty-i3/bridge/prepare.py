"""Link v30 and the pinned Hu library without changing either input checkout.

Generate only the extra import closure under a new module root. Reuse the
shared arithmetic and set-theory constants. Check overlapping proof bodies
before suppressing duplicate declarations. Build the joint project with Lake.
"""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
MAIN = ROOT.parent
CAO = MAIN / ".vendor/F1Segments"
CHOICE = MAIN / "choice"
HU = CHOICE / ".vendor/lt"
OUT = ROOT / ".vendor/YarnHu"
IMPORT = re.compile(r"^((?:public\s+)?import[ \t]+)([\w.]+)", re.M)
SOURCE = "90b46bfe40481994ea73a3d79de9dd3b9ff8423b"


def path(base, name):
    return base / (name.replace(".", "/") + ".lean")


def read(base, name):
    return path(base, name).read_text(encoding="utf-8-sig")


def exact(body, text, code):
    if not body or body not in text:
        raise ValueError("Shared source differs at " + code)


def reconcile(name, text):
    def before(n):
        return "import " + n + "\n"

    if name == "LTF.Integration.Compare":
        t = read(CAO, "F1PA.HuBase")
        body = t[t.index("namespace LaverReflection"):].strip()
        exact(body, text, name)
        text = before("F1PA.HuBase") + text.replace(body, "", 1)
    elif name == "LTF.A.DirectBridge":
        t = read(CAO, "LTF.A.SlotLaws")
        body = t[t.index("namespace LTF.A.Model.Sequence"):t.rindex("end LTF.A.Model.Sequence")].rstrip()
        exact(body, text, name)
        # Preserve the section context of the next declaration (e_form).
        header = body[body.rindex("namespace LTF.A.Model.Sequence"):body.index("def records (t")]
        text = before("LTF.A.SlotLaws") + text.replace(body, header, 1)
    elif name == "LTF.H.WriteTruth":
        t = read(CAO, "LTF.H.Payload")
        for body in (t[t.index("def Payload ("):t.index("theorem Payload.trace")].strip(),
                     t[t.index("theorem Payload.trace"):t.index("end LTF.H")].strip()):
            exact(body, text, name)
            text = text.replace(body, "", 1)
        text = before("LTF.H.Payload") + text
    elif name == "LTF.H.Decode":
        t = read(CAO, name)
        body = t[t.index("/-- Definability with a variable base"):t.index("end LTF.H")].strip()
        exact(body, text, name)
        return before(name) + text.replace(body, "", 1)
    return text


def generate():
    seen = {}

    def link(name):
        if name in seen:
            return seen[name]
        if not name.startswith(("LTF.", "LT.", "YarnChoice")):
            return name
        if name != "LTF.H.Decode" and path(CAO, name).is_file():
            a, b = read(CAO, name), read(HU, name)
            if name == "LTF.B.FromTape.SourceRows":
                b = b.replace("import LTF.Integration.Compare", "import F1PA.HuBase")
            if name == "LTF.B.FromTape.SourceStable":
                b = b.replace("private theorem ", "theorem ")
            if a != b:
                raise ValueError("Different shared source " + name)
            seen[name] = name
            return name
        seen[name] = "YarnHu." + name
        src = read(CHOICE if name.startswith("YarnChoice") else HU, name)
        src = IMPORT.sub(lambda m: m[1] + link(m[2]), src)
        if name == "LTF.B.FromTape.Source":
            # SourceRows in v30 imports the template subset only. This
            # downstream file needs the full independent proof predicate.
            src = "import " + link("LTF.Integration.Compare") + "\n" + src
        src = reconcile(name, src)
        target = path(OUT, name)
        target.parent.mkdir(parents=True, exist_ok=True)
        if not target.exists() or target.read_text(encoding="utf-8") != src:
            target.write_text(src, encoding="utf-8", newline="\n")
        return seen[name]

    link("YarnChoice")
    for p in [ROOT / "YarnBridge.lean", *sorted((ROOT / "YarnBridge").rglob("*.lean"))]:
        for _, name in IMPORT.findall(p.read_text(encoding="utf-8-sig")):
            if name.startswith("YarnHu."):
                link(name[7:])
    generated = sorted(n for n, v in seen.items() if n != v)
    print(f"Linked {len(generated)} modules, reusing {len(seen)-len(generated)} shared imports")
    return [path(OUT, n) for n in generated]


if __name__ == "__main__":
    generate()
