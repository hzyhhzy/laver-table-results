"""Direct finite check of the reachable prefix set with unmodified iblp.py.

Use a small H. The size grows rapidly. No row labels or colour criteria are
used. This also checks that two nonstandard examples have unreachable 7-row
prefixes. See experiments.zh-CN.md for the finite-height argument.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path

from regression import HAND7
from verify import DEFAULT_LIB, failures, height, module, require


def truncate(p,h):
    while height(p)>h:
        p.cut()
    return p


def explore(m,H):
    root = m.reconstruct_pattern_list([0,3,0],True)[1][-1]
    hand, err = m.parse_o_string(HAND7)
    require(not err, 'hand input')
    other = truncate(m._apply_number(hand,3,True)[0],7)
    forbidden = {m._pattern_sig(x) for x in (hand, other)}
    pending, seen = [root], {m._pattern_sig(root)}
    counts = Counter()
    transitions = 0
    while pending:
        p = pending.pop()
        n = height(p)
        counts[n] += 1
        if n == 7:
            require(m._pattern_sig(p) not in forbidden, 'reachable hand prefix', p.to_string())
        require(not failures(m,p), 'BAD',p.to_string())
        if not n:
            continue
        def visit(child):
            nonlocal transitions
            transitions += 1
            key = m._pattern_sig(child)
            if key not in seen:
                seen.add(key)
                pending.append(child.clone())
        visit(m._apply_number(p,0,True)[0])
        if p.is_succ():
            continue
        # Every positive operation, truncated to height H, occurs among
        # the prefixes of this one, by the nesting of the raw blocks.
        k = H-n+2
        long,actual = m._apply_number(p,k,True)
        require(actual == k and height(long) >= H,'large expansion',n,k)
        truncate(long,H)
        for j in range(1,k):
            v,actual = m._apply_number(p,j,True)
            require(actual == j,'smaller expansion',n,j)
            truncate(v,H)
            require(m._pattern_equal(v,truncate(long.clone(),height(v))),
                    'prefix property',n,j,k)
        while height(long)>=n:
            visit(long)
            long.cut()
    print('height',H,'distinct',len(seen),'transitions',transitions,
          'BAD=0', 'forbidden 7-row prefixes reached=0')
    print('by height', [counts[i] for i in range(H+1)])


if __name__ == '__main__':
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--module',type=Path,default=DEFAULT_LIB)
    ap.add_argument('--height',type=int,default=8,choices=[7,8,9])
    args = ap.parse_args()
    explore(module(args.module),args.height)
