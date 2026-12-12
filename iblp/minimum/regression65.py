"""Negative controls from eight older operation strings and the path to U."""
import argparse
import json
from pathlib import Path
from verify65 import DEFAULT, HERE, Invalid, check, load, need, size, witness


def unpack(word):
    terms = [r.partition('^') for r in word.split(',')]
    return [int(k) for k, _, n in terms for _ in range(int(n or '1'))]


def diagnostic(p):
    try:
        check(p)
    except Invalid as ex:
        return ex.args[0]
    return None


def test(m, name, u, hist):
    q = hist[-1]
    order = m.compare_patterns(q, u)
    need(order == (0 if name == 'U' else 1), name, order)
    need(max(map(size,hist)) < 200000, name, 'trace cap')
    f,n,_,_,_,p,_ = m._f(q)
    hole = next((r,x) for r in range(p,n+1) for x in q.rows[r] if f(x) is None)
    try:
        m._copy_full(q)
    except RuntimeError as ex:
        need(str(ex) == 'copy undefined', name, ex)
    else:
        raise Invalid(('not bad',name))
    accepted = [i for i,p in enumerate(hist) if diagnostic(p) is None]
    need(not accepted, name, 'accepted state on a bad path', accepted)
    print(name, 'height',size(q),'ops',len(hist)-1,'vs U',order,
          'first hole',hole, 'passed deterministic check',len(accepted),flush=True)


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--module',type=Path,default=DEFAULT)
    args=ap.parse_args()
    m=load(args.module)
    u,_,hist=witness(m)
    test(m,'U',u,hist)
    need(diagnostic(hist[34]) == ('B/J start',5,23,15),'start endpoint')
    need(diagnostic(hist[35]) == ('A source barrier',5,30,15),'next source')
    for i in (16,34,35,36,37,38,64,172,173,174):
        print('V',i, 'n',size(hist[i]),'first failure',diagnostic(hist[i]))
    for name,word in json.loads((HERE/'older.json').read_text(encoding='utf-8')).items():
        steps=unpack(word)
        done,h,_=m.reconstruct_pattern_list(steps,True)
        need(done==steps,name,'not executed')
        test(m,name,u,h)


if __name__=='__main__':
    main()
