"""Export only the 26 ordinary prefixes of each bound, plus the bound itself."""
from pathlib import Path
import sys
root=Path(__file__).resolve().parent
base=root.parent/'growth'
sys.path.insert(0,str(base))
from probe import m, raw, matrix, size, gain, rle, unpack, check, show, prefix
from verify import HI, replay, step, prune, independent, eqrow
from fast import data, shape, up, key, rebuild

def target(n):
    return replay(HI[n])
def write(n):
    p=target(n)
    rows=data(p)
    out=[str(size(p))]
    for u,l,d,b,q,e in rows[1:]:
        out.append(" ".join(map(str,[len(u),l,*u])))
    (root/(n+".in")).write_text("\n".join(out)+"\n",encoding="ascii")
if __name__=='__main__':
    for n in "CE":write(n)
