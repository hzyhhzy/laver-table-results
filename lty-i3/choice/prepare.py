"""Verify and install the pinned source of Roger Hu's forcing development."""
import argparse
from hashlib import sha256
from pathlib import Path
import tarfile
from tempfile import TemporaryDirectory
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
REV = "90b46bfe40481994ea73a3d79de9dd3b9ff8423b"
DIGEST = "07328c60c3c8db74513307202e5aaffc0c3a1d4680549dff81d7660924456d7d"
SOURCE = "https://codeload.github.com/Rogerhu12/laver-reflection/tar.gz/" + REV


def prepare(tarball: Path | None, output: Path) -> None:
    output.mkdir(exist_ok=True, parents=True)
    target = output / "lt"
    with TemporaryDirectory(dir=output, prefix="install-") as tmp:
        base = Path(tmp).resolve()
        if tarball is None:
            tarball = base / "upstream.tar.gz"
            with urlopen(SOURCE, timeout=90) as response:
                tarball.write_bytes(response.read())
        if sha256(tarball.read_bytes()).hexdigest() != DIGEST:
            raise ValueError("Incorrect upstream tarball digest")
        prefix = "laver-reflection-" + REV + "/"
        dest = target if target.exists() else base / "lt"
        count = 0
        with tarfile.open(tarball, "r:gz") as archive:
            for item in archive:
                if not item.isfile() or not item.name.startswith(prefix):
                    continue
                name = item.name[len(prefix):]
                if not (name in ("lake-manifest.json", "lakefile.toml", "lean-toolchain", "LT.lean",
                                 "LTF.lean", "README.md", "README.zh-CN.md") or
                        name.startswith(("LT/", "LTF/")) and name.endswith(".lean")):
                    continue
                path = (dest/name).resolve()
                if not path.is_relative_to(dest.resolve()):
                    raise ValueError(name)
                raw = archive.extractfile(item).read()
                if dest == target:
                    if not path.is_file() or path.read_bytes() != raw:
                        raise FileExistsError(f"Changed dependency {path}")
                else:
                    path.parent.mkdir(exist_ok=True, parents=True)
                    path.write_bytes(raw)
                count += 1
        if count < 4000 or not (dest / "LTF/CHOICE/LiftMasterStep.lean").is_file():
            raise ValueError("Incomplete upstream sources")
        if dest != target:
            dest.rename(target)
        print(f"Verified {count} files from Rogerhu12/laver-reflection {REV} in {target}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tarball", nargs="?", type=Path)
    parser.add_argument("--output", type=Path, default=ROOT/".vendor")
    args = parser.parse_args()
    prepare(args.tarball, args.output.resolve())
