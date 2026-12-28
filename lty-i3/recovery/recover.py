"""Reconstruct four imports missing in F1Segments v30. Never replace an original file."""
from pathlib import Path
import sys

root = Path(sys.argv[1]) / 'F1PA'
here = Path(__file__).resolve().parent
prefix = 'ConcreteOpenCritical'


def add(name, content):
    target = root / (name + '.lean')
    if target.exists():
        if target.read_text(encoding='utf-8') != content:
            raise FileExistsError(f'{target} differs, please use a fresh extraction')
        return
    target.write_text(content, encoding='utf-8', newline='\n')


add('OrdinaryPreTransport', (here/'OrdinaryPreTransport.lean').read_text(encoding='utf-8'))
for part in ['Dense', 'Signs', 'Arithmetic']:
    src = (root / (prefix + 'Indexed' + part + '.lean')).read_text(encoding='utf-8')
    for old, new in [
        ('ConcreteOpenCriticalNamedBank', 'ConcreteOpenCriticalOriginBank'),
        ('ConcreteOpenCriticalIndexedDense', 'ConcreteOpenCriticalOriginDense'),
        ('Critical.Indexed', 'Critical.Rooted'),
        (' {V : Sheet M}', ''),
        ('(V : Sheet M) ', ''),
        ('sheetFrom reserve i h n c k₀ names X.bound V Q', 'From R reserve i h n c k₀'),
        ('Read V reserve', 'Read reserve'),
        ('sheetCrop Q origin g G len (le_trans one (le_of_lt (lt_succ_self _))) one tail ret (le_trans rk (bound g.row)) init moves',
         'cropped origin len tail'),
        ('sheetPush Q origin g D G (le_trans (le_add_left ..) len) src_one one init image moves',
         'pushed origin D (le_trans (le_add_left ..) len) image (fun j u hj hu => (G.geom.1 j hj).inRange hu)'),
        ("sheetPush Q origin G D g' len one one' init coords moves",
         "pushed origin D len coords (fun j u hj hu => (g'.geom.1 j hj).inRange hu)"),
    ]:
        src = src.replace(old, new)
    if 'sheet' in src or 'Sheet' in src:
        raise ValueError('Unconverted sheet-dependent premise in ' + part)
    add(prefix + 'Origin' + part, src)
