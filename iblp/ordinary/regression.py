"""Stress cases and earlier countermodels. Run with the original iblp.py."""
import argparse
import json
from pathlib import Path

from check_transport import audit, stats
from invariant import inspect_pattern, InvariantError, require
from verify import DEFAULT_LIB, HERE, advance, failures, height, module


# These strings are deliberately not operation sequences from I.
# The last two are earlier countermodels to stronger relay/entry conjectures.
HAND7 = ('(1,0)1(2,1,0)1(3,2,1,0)2(4,3,2)1'
         '(5,4,2,1,0)3(6,*5,4,3,2,1,0)4(7,6,5,4,3,2)3')
LEAD = ('(1,0)1(2,1)1(3,2)1(4,3)1(5,4,2,1,0)3'
        '(6,*5,4,3,2,1,0)4(7,6)1(8,7,6,5,4)3(9,*8,7,6,5,4)3(10,9)1(11,10)1')
HAND18 = (LEAD + '(12,11,*8,7,4,3,2,1,0)5(13,12)1(14,13)1(15,14)1(16,15)1'
          '(17,16,9,8,7)3(18,*17,16,15,14,13,10,9,8,7,6,5,4)7')
HAND21 = (LEAD + '(12,11)1(13,12)1(14,13,6,5,4)3(15,*14,13,7,6,5,4)4'
          '(16,15)1(17,16,9,8,7)3(18,*17,16,15,*14,13,10,9,8,7,6,5,4)7'
          '(19,18)1(20,19,*8,7,4,3,2,1,0)5(21,18)1')

# Number of new prefix endpoints with an actual hole after the bare copy
# (work row removed), before either type of completion. Not a count of Bads.
RAW = {24: 5, 31: 0, 56: 5, 63: 2, 77: 0, 95: 2, 100: 6, 115: 0,
       164: 29, 166: 12, 362: 16, 524: 50, 766: 4}


def reject(name, p, tag):
    try:
        inspect_pattern(p)
    except InvariantError as e:
        require(e.args[0][0] == tag, 'unexpected rejection', name, e.args)
        print(name, 'outside invariant', e.args[0])
        return
    raise AssertionError(('expected rejection', name))


def countermodels(m, root):
    # A genuine boundary difference. R itself is the special initial case.
    for name, seq in [('I[0][3]', [0,3]), ('I[0][3][1]', [0,3,1]), ('R', [0,3,0])]:
        p = m.reconstruct_pattern_list(seq, True)[1][-1]
        reject(name, p, 'B left')
    for name, source in [('HAND7', HAND7), ('HAND18', HAND18), ('HAND21', HAND21)]:
        p, err = m.parse_o_string(source)
        require(not err and not failures(m,p), 'hand-built input', name)
        reject(name, p, 'staircase stars' if name == 'HAND7' else 'staircase return')
        if name == 'HAND7':
            q, actual = m._apply_number(p, 3, True)
            require(actual == 3 and height(q) == 24, 'hand-built child')
            for _ in range(11):
                q.cut()
            expected = (HERE/'nonstandard13.txt').read_text(encoding='utf-8').strip()
            require(q.to_string() == expected, 'nonstandard file')
            missing = failures(m,q)
            require(missing == [(12,9),(12,10),(12,11)] and
                    m.compare_patterns(q,root) < 0, 'hand-built bad', missing)
            print('NONSTANDARD', 'HAND7[3][0]^11', 'height', height(q), 'holes', missing)


def bad_endpoints(p, start):
    result = {}
    for r in range(start,height(p)+1):
        u = p.rows[r]
        a, pivot = u[0], u[-p.rows[0][r-1]-1]
        if not pivot:
            continue
        seen = set(u)
        for i in range(pivot,r):
            x = next((x for x in p.rows[i] if a <= x < pivot and x not in seen), None)
            if x is not None:
                result[r] = (i,x)
                break
    return result


def packet24(m,p,raw,out):
    # Source row 7, threshold 1, next source point 2, successor 3, head 6.
    info = inspect_pattern(p)
    require(info['traces'][7,6] == (6,1) and info['red'][3], 'active star')
    require(p.rows[24] == [0,1,2,3,4,18,21,23,24] and info['pivot'][24]==3, 'control')
    require(raw.rows[28] == [18,21,23,24,25,27,28] and
            raw.mask[28] == {27} and raw.rows[0][27] == 4, 'raw 28')
    require(bad_endpoints(raw,24)[28] == (23,22), 'gap in raw prefix')
    rec, r = {}, 24
    while r < 30:
        m._mark_completion(raw,r,rec)
        r += 1+m._native_completion(raw,r,rec)
    require(r == 30 and rec[28] == [22] and raw.rows[r] == [18,21,23,24,26,28,30]
            and raw.mask[r] == {28}, 'immediately before repair')
    m._mark_completion(raw,r,rec)
    require(raw.rows[r] == out.rows[r] == [18,21,22,23,24,26,28,29,30]
            and raw.mask[r] == out.mask[r] == {28,29} and out.rows[0][r-1] == 5,
            'repair')


def stresses(m, root):
    datasets = json.loads((HERE / 'stress.json').read_text(encoding='utf-8'))
    require(set(map(int,datasets)) == set(RAW), 'stress cases')
    for key,runs in datasets.items():
        n = int(key)
        ks = [k for k,count in runs for _ in range(count)]
        require(ks[:3] == [0,3,0], key, 'start')
        p, labels = root.clone(), list(range(7))
        for k in ks[3:]:
            if k == 1:
                # Avoid also expanding [2] thousands of times in a long [1] run.
                pivot = p.rows[-1][-p.rows[0][-1]-1]
                p, actual = m._apply_number(p,1,True)
                require(actual == 1, 'fallback', key)
                labels[-1] = labels[pivot]
            else:
                p, labels = advance(m,p,labels,k)
        require(height(p)==n and m.compare_patterns(p,root)<0 and not failures(m,p), key)
        inspect_pattern(p,labels)
        raw = m._copy_full(p)
        raw.cut()
        before = bad_endpoints(raw,n)
        require(len(before) == RAW[n], 'raw counts', key)
        out, newlabels = advance(m,p,labels,2,audit)
        inspect_pattern(out,newlabels)
        after = bad_endpoints(out,n)
        require(not after and not failures(m,out), 'after scan', key, after)
        print('standard', n, 'operations', len(ks), 'raw', len(before),
              'completed', len(after), 'height after [2]', height(out))
        if n == 24:
            packet24(m,p,raw,out)
        if n == 95:
            hand = p.clone()
            hand.rows[-1] = list(range(28,57))+[59,61,62,63,64,65,69,70,71,72,73,
                                                76,81,82,83,87,89,90,92,93,94,95]
            hand.rows[0][-1], hand.mask[-1] = 26, {70,72}
            reject('HAND95',hand,'primary interval')
        if n == 766:
            hand = p.clone()
            while height(hand)>55:
                hand.cut()
            hand.rows[-1] = [0,1,2,3,4,5,6,47,48,49,50,52,55]
            hand.rows[0][-1], hand.mask[-1] = 7, {48,49,50}
            reject('HAND55',hand,'child of hot row')
    print('OK stress tests',len(datasets),'raw endpoints',sum(RAW.values()))
    print('Transport OK',dict(stats))


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--module',type=Path,default=DEFAULT_LIB)
    m = module(ap.parse_args().module)
    root = m.reconstruct_pattern_list([0,3,0],True)[1][-1]
    countermodels(m,root)
    stresses(m,root)
