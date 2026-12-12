"""Replay the finite branch argument from the row formulas, with no trace cap.

This file needs only U.txt and the standard library. Optional --against also
compares every intermediate row, step and mark to the user's original module.
This does not decide unbounded closure.
"""
from argparse import ArgumentParser
from pathlib import Path
from typing import NamedTuple
import re


class Row(NamedTuple):
    s: tuple
    L: int
    marks: frozenset = frozenset()

    def cutpoint(self):
        return self.s[-self.L-1]

    def key(self):
        return (self.s if self.L == 1 else self.s[:1]+self.s[self.L:])[::-1]


class Gap(Exception):
    pass


def require(ok, *at):
    if not ok:
        raise ValueError(at)


def read(text):
    text = ''.join(text.split())
    pieces = re.findall(r'\(([0-9*,]+)\)(\d+)', text)
    require(text == ''.join('('+line+')'+l for line,l in pieces), 'row syntax')
    pat = [None]
    for line, l in pieces:
        fields = line.split(',')[::-1]
        s = tuple(int(x.lstrip('*')) for x in fields)
        stars = frozenset(v for v,x in zip(s,fields) if x.startswith('*'))
        require(tuple(sorted(set(s))) == s and s[-1] == len(pat), 'order')
        pat.append(Row(s,int(l),stars))
    return pat


longest = 0


def trace(pat, row, b):
    global longest
    j = row.s.index(b)-row.L
    if j < 0:
        return ()
    x = row.s[j]
    trail = [b]
    while trail[-1] > x:
        v = pat[trail[-1]].cutpoint()
        require(0 <= v < trail[-1], 'nondecreasing pointer',trail[-1],v)
        trail.append(v)
    longest = max(longest,len(trail))
    return trail if trail[-1] == x else ()


def duplicate(pat, one=False):
    C = pat[-1]
    n, a, P = len(pat)-1, C.s[0], C.cutpoint()
    require(0 < P < n, 'limit')
    middle = dict(zip(C.s,C.s[C.L:]))
    out = pat[:-1]
    for i in range(P,P+1 if one else n+1):
        def f(x):
            if x < a:
                return x
            if x >= P:
                return x+n-P
            if x not in middle:
                raise Gap(i,x)
            return middle[x]

        row = pat[i]
        moved = tuple(map(f,row.s))
        require(tuple(sorted(set(moved))) == moved and moved[-1]==len(out), 'map',i)
        marks = set()
        for b in row.marks:
            t = trace(pat,row,b)
            if len(t)<2:
                continue
            keep = t[-2]>=P
            if not keep:
                v = next(v for v in t if v<P)
                keep = v<a or (f(v) in C.marks and f(t[-1])<=a)
            if keep:
                marks.add(f(b))
        out.append(Row(moved,row.L,frozenset(marks)))
    return out


def scan(pat, i):
    records = {}
    while i < len(pat):
        row = pat[i]
        for b in sorted(row.marks):
            t = trace(pat,row,b)
            if len(t)<2 or t[-2] not in records:
                continue
            if any(y+1 not in pat[x].s for x,y in zip(t,t[1:-1])):
                continue
            left = records[t[-2]]
            right = set(range(b+1,b+len(left)+1))
            s = tuple(sorted(set(row.s).union(left,right)))
            row = Row(s,row.L+len(left),row.marks.difference(left).union(right))
        pat[i] = row
        s, L = row.s, row.L
        d = len(s)-L
        if L==1:
            i += 1
            continue
        require(d in (L,L-1), 'row shape',i,row)
        path = [s[d]]
        while pat[path[-1]].s[-2] > s[d-1]:
            path.append(pat[path[-1]].s[-2])
        gap = tuple(path[:0:-1])
        g = len(gap)
        if not g:
            i += 1
            continue
        records[i] = gap
        # Direct family formula, without building the top and deleting down.
        family = []
        for j in range(g+1):
            mid = d == L
            center = (gap if mid else gap+(s[d],))[:j+1]
            points = s[:d]+center+s[L:-1]+tuple(range(i,i+j+1))
            family.append(Row(points,L+j+int(mid and j<g),
                              row.marks.union(range(i,i+j))))

        def shift(v):
            return v+g if v>i else v
        later = [Row(tuple(map(shift,r.s)),r.L,frozenset(map(shift,r.marks)))
                 for r in pat[i+1:]]
        pat[i:] = family+later
        i += g+1
    return pat


def limit(pat):
    return len(pat)>1 and pat[-1].s!=(0,len(pat)-1)


def apply(pat,k):
    if not k or not limit(pat):
        return pat[:-1] if len(pat)>1 else pat
    n = len(pat)-1
    if k==1:
        return scan(duplicate(pat,one=True),n)[:n+1]
    v = pat
    for j in range(k-1):
        v = duplicate(v)
    return scan(v[:-1],n)


def convert(pat):
    return [None]+[Row(tuple(pat.rows[i]),pat.rows[0][i-1],frozenset(pat.mask[i]))
                  for i in range(1,len(pat.rows))]


def replay(lib=None):
    U = read(Path(__file__).with_name('U.txt').read_text(encoding='utf-8'))
    I = read('(1,0)1(2,1,0)1(3,2,1,0)2(4,*3,2,1,0)2(5,4,3,2)2')
    route = ([0,3,1,2]+[0]*3+[2]+[0]*4+[3,1,1,1,2]+[0]*17+
             [2,1,1,2]+[0]*26+[1]*109+[2])
    require(len(route)==174 and len(U)==66, 'length')
    if lib:
        actual,hist,_ = lib.reconstruct_pattern_list(route,True)
        require(route==actual and len(hist)==175,'module route')
    v = I
    peak, alternatives, pos = 0,0,0
    for j,k in enumerate(route):
        if lib:
            require(v==convert(hist[j]),'state mismatch',j)
        n = len(v)-1
        peak = max(peak,n)
        require(limit(v),'limit',j)
        t = next(i for i in range(1,min(len(v),len(U))) if v[i]!=U[i])
        require(v[t].key()>U[t].key(),'comparison',j)
        require((k==0 and t<n) or (k>0 and t==n),'branch',j,n,t,k)
        bare = duplicate(v)
        if lib:
            require(bare==convert(lib._copy_full(hist[j])),'bare copy',j)
        for ell in range(k):
            side = apply(v,ell)
            require(len(side)<len(U) and side==U[:len(side)],'side',j,ell)
            if lib:
                orig,used = lib._apply_number(hist[j],ell,True)
                require(used==ell and side==convert(orig),'side mismatch',j,ell)
            alternatives += 1
            pos += int(ell>0)
        v = apply(v,k)
    require(v==U,'final rows')
    if lib:
        require(U==convert(hist[-1]),'final mismatch')
    for i in range(65):
        pref = U[:i+1]
        if limit(pref):
            copy = duplicate(pref)
            if lib:
                raw = lib.Pattern([hist[-1].rows[0][:i]]+hist[-1].rows[1:i+1],
                                  hist[-1].mask[:i+1])
                require(copy==convert(lib._copy_full(raw)),'prefix mismatch',i)
    for single in (False,True):
        try:
            duplicate(U,one=single)
        except Gap as exc:
            require(exc.args==(5,4),'wrong gap',exc.args)
        else:
            raise ValueError('no gap')
    print('uncapped steps',len(route),'peak',max(peak,len(U)-1),
          'smaller choices',alternatives,'positive',pos)
    print('strict prefixes',len(U)-1,'hole (5, 4) for both copies',
          'longest trace read',longest)
    print('OK finite replay', 'compared with original' if lib else 'standalone')


def compare_orbits(lib):
    """Optional extra differential tests, not needed for the finite certificate."""
    from verify65 import prefix, step, witness
    u, _, _ = witness(lib)
    count = 0
    for i in range(6,65):
        p = prefix(lib,u,i)
        while not p.is_succ():
            base = convert(p)
            for op in (1,2,3):
                v = step(lib,p,op)
                require(apply(base,op)==convert(v),'mismatch',i,p.to_string(),op)
                if op==1:
                    nextp = v
            p = nextp
            count += 1
    print('orbit positions',count,'comparisons',3*count,'longest trace read',longest)


if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('--against',action='store_true')
    ap.add_argument('--orbits',action='store_true')
    ap.add_argument('--module',type=Path)
    args=ap.parse_args()
    if args.against or args.module or args.orbits:
        from verify65 import load, DEFAULT
        lib = load(args.module or DEFAULT)
        replay(lib)
        if args.orbits:
            compare_orbits(lib)
    else:
        replay()
