"""Verify the release files, or run a serial build and optional kernel checks.

Python 3.9+ with the standard library. See ../VERIFICATION.md for commands.
This script is outside the Lean import graph.
"""
import argparse
import hashlib
import os
import re
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SRC = ROOT / 'lean'
IMPORT = re.compile(r'^(?:(?:public|private|meta)\s+)*import\s+([\w.]+)', re.M)
FLAGS = ['-j1', '-M', '4850', '-s', '16384', '-DautoImplicit=false',
         '-DElab.async=false', '-DmaxRecDepth=16000', '-DmaxHeartbeats=1300000']


def read(path):
    return path.read_text(encoding='utf-8')


def verify_manifest():
    table = read(HERE / 'source.sha256').splitlines()
    recorded = set()
    for line in table:
        digest, filename = line.split('  ', 1)
        f = ROOT / filename
        if not f.is_file() or ROOT not in f.resolve().parents:
            raise SystemExit(f'Invalid release path {filename}')
        text = read(f).encode('utf-8')
        if hashlib.sha256(text).hexdigest() != digest:
            raise SystemExit(f'Checksum mismatch {filename}')
        recorded.add(filename)
    for f in SRC.rglob('*.lean'):
        if '.lake' not in f.parts and f.relative_to(ROOT).as_posix() not in recorded:
            raise SystemExit(f'Extra source file {f}')
    print(f'Checked {len(recorded)} SHA-256 digests (LF-normalized text).', flush=True)


def graph():
    names = set(read(HERE / 'modules.txt').splitlines())
    todo = {}
    for name in sorted(names):
        path = SRC.joinpath(*name.split('.')).with_suffix('.lean')
        todo[name] = (path, IMPORT.findall(read(path)))
    order = {}
    visiting = set()

    def visit(name):
        if name in order:
            return
        if name in visiting:
            raise SystemExit(f'Cyclic import at {name}')
        if name not in todo:
            if name.split('.')[0] not in {'Lean', 'Init', 'Mathlib', 'Batteries', 'Std'}:
                raise SystemExit(f'Unresolved local import {name}')
            return
        visiting.add(name)
        path, deps = todo[name]
        for dep in deps:
            visit(dep)
        visiting.remove(name)
        order[name] = path

    visit('Boundary')
    if set(order) != names:
        raise SystemExit('Modules outside the Boundary closure: ' + repr(sorted(names - set(order))))
    print(f'Boundary imports the full {len(order)}-module project.', flush=True)
    return order


def lean_env(build):
    if not os.environ.get('LEAN_PATH'):
        raise SystemExit('Run the Lean checks under lake env in the lean directory.')
    paths = [str(Path(p).resolve()) for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
    if build is not None:
        # Require project imports to come from the serial build.
        old = (SRC / '.lake' / 'build').resolve()
        paths = [p for p in paths if old not in Path(p).parents and Path(p) != old]
        paths.insert(0, str(build))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths), LEAN_NUM_THREADS='1')
    version = subprocess.check_output(['lean', '--version'], env=env, cwd=SRC, encoding='utf-8')
    print(version.strip(), flush=True)
    if 'version 4.33.1,' not in version:
        raise SystemExit('The pinned toolchain is Lean 4.33.1.')
    return env


def build_serial(order, out, env):
    for i, (name, src) in enumerate(order.items(), 1):
        print(f'{i}/{len(order)} {name}', flush=True)
        obj = (out / src.relative_to(SRC)).with_suffix('.olean')
        obj.parent.mkdir(exist_ok=True, parents=True)
        cmd = ['lean', *FLAGS, '-R', str(SRC), '-o', str(obj), str(src)]
        result = subprocess.run(cmd, env=env, cwd=SRC, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, encoding='utf-8', errors='replace', timeout=1350)
        obj.with_suffix('.log').write_text(result.stdout, encoding='utf-8')
        if result.returncode or re.search(r"uses 'sorry'|sorryAx|^.*error:", result.stdout, re.M):
            print(result.stdout)
            raise SystemExit(f'Build failed for {name}')
    print('Serial build complete.', flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--build', action='store_true', help='rebuild all source files serially')
    p.add_argument('--deps', action='store_true', help='audit the dependencies of all local theorems')
    p.add_argument('--replay', action='store_true', help='replay Boundary in a fresh kernel environment')
    p.add_argument('--serial-objects', action='store_true', help='reuse an earlier serial build for the audits')
    a = p.parse_args()
    verify_manifest()
    order = graph()
    if not (a.build or a.deps or a.replay):
        return
    out = SRC / '.lake' / 'serial-check' if a.build or a.serial_objects else None
    env = lean_env(out)
    if a.build:
        build_serial(order, out, env)
    if out is not None and not (out / 'Boundary.olean').is_file():
        raise SystemExit('Missing serial build. Use --build.')
    if a.deps:
        subprocess.run(['lean', '-j1', '-M', '6600', '-s', '32768', '--run',
                        str(HERE / 'Dependencies.lean')], env=env, cwd=SRC, check=True)
    if a.replay:
        subprocess.run(['leanchecker', '--fresh', '-v', 'Boundary'], env=env, cwd=SRC, check=True)
        print('Fresh kernel replay passed.', flush=True)


if __name__ == '__main__':
    main()
