"""Replay real operation sequences with the original IBLP code, read only.

python -B verify.py [--module /path/to/iblp.py] [--trials 100] [--seed 3030]
"""
import argparse
from collections import Counter
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
from random import Random

from invariant import inspect_pattern, require
from certificate import certificate

HERE = Path(__file__).resolve().parent
DEFAULT_LIB = HERE.parent / "code" / "iblp_original.py"
DIGEST = "b8ffa27818ba6104dbb8fd110581c9898930ebf29e00b2c50065b0bbf7a137a3"


def module(path):
    digest = sha256(path.read_bytes()).hexdigest()
    print("module SHA256", digest)
    require(digest == DIGEST, "different iblp.py revision", path)
    spec = spec_from_file_location("original_iblp", path)
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def height(p):
    return len(p.rows)-1


def failures(m, p):
    if p.is_zero() or p.is_succ():
        return []
    f, n, _, _, _, pivot, _ = m._f(p)
    holes = [(r, x) for r in range(pivot, n+1) for x in p.rows[r] if f(x) is None]
    try:
        m._copy_full(p)
    except RuntimeError as ex:
        require(str(ex) == 'copy undefined' and holes, "unexpected error", ex)
    else:
        require(not holes, "copy unexpectedly succeeded")
    return holes


def advance(m, p, labels, number, audit=None):
    target, actual = m._apply_number(p, number, True)
    n = height(p)
    if p.is_zero() or p.is_succ() or not number:
        require(actual == 0, "cut", number, actual)
        return target, labels[:max(1,n)]
    require(actual == number, "fallback", n, number, actual)
    pivot = p.rows[n][-p.rows[0][-1]-1]
    if number == 1:
        first, _ = m._apply_number(p, 2, True)
        while height(first)>n:
            first.cut()
        require(m._pattern_equal(first, target), "[1] prefix", n)
        return target, labels[:n]+[labels[pivot]]
    q = p
    for _ in range(number-1):
        q = m._copy_full(q)
    q.cut()
    record, r = {}, n
    result = labels[:n]
    starts = {}
    for block in range(1,number):
        for i in range(pivot,n):
            starts[block,i] = r
            m._mark_completion(q,r,record)
            width = m._native_completion(q,r,record)
            result.extend([labels[i]]*(width+1))
            r += width+1
    require(r == len(q.rows) and m._pattern_equal(q,target), "scan disagreement", number)
    if audit is not None:
        audit(m,p,labels,target,result,number,starts,record)
    return target, result


def check_state(m, p, labels, counts):
    require(not failures(m,p), 'BAD', height(p), p.to_string())
    data = inspect_pattern(p, labels)
    counts['checked'] += 1
    counts['rows'] += height(p)
    counts['stars'] += len(data['traces'])
    counts['max_height'] = max(counts['max_height'], height(p))
    return data


def examples(m, root, counts, audit=None):
    cases = json.loads((HERE/'cases.json').read_text('utf-8'))
    for name, ops in cases.items():
        if name.startswith('Above'):
            executed, pats, _ = m.reconstruct_pattern_list(ops, silent=True)
            p = pats[-1]
            require(executed == ops and m.compare_patterns(p,root) > 0, name)
            holes = failures(m, p)
            require(holes and height(p) == int(name[5:]), name)
            require(holes[0] == ((59,58) if name == 'Above64' else (5,4)), holes[0])
            print(name, "ABOVE R", "BAD", "first missing (row, point)", holes[0])
            continue
        require(ops[:3] == [0,3,0], name)
        p, labels = root.clone(), list(range(7))
        for k in ops[3:]:
            p, labels = advance(m,p,labels,k,audit)
            data = check_state(m,p,labels,counts)
        require(height(p) == int(name[1:]) and m.compare_patterns(p,root) < 0, name)
        require(certificate(p)['ok'], 'one-step certificate', name)
        recovered, replayed, _ = m._read_find_pattern(p)
        require(m._pattern_equal(recovered,p) and replayed == ops, 'inverse', name)
        if name == 'Q29':
            require(('Q',29,27,28) in data['broken'], name)
        elif name == 'P33':
            require(('P',33,31,31,28,29) in data['broken'], name)
        print(name, 'BELOW R', 'copy defined', 'operations', len(ops),
              'broken relays', data['broken'])


def random_sequences(m, root, counts, trials, seed, audit=None):
    rng = Random(seed)
    for _ in range(trials):
        p, labels = root.clone(), list(range(7))
        for j in range(rng.randint(5,15)):
            if p.is_zero() or p.is_succ() or height(p)>185:
                break
            n = height(p)
            k = rng.choice([0,1,1,2,2,2,2,3,3,4,5,6] if n < 40 else [0,1,1,2,2,2,3])
            p, labels = advance(m,p,labels,k,audit)
            check_state(m,p,labels,counts)
            if height(p)>n:
                desired = rng.randint(n,min(height(p),220))
                if desired < height(p):
                    while height(p)>desired:
                        p.cut()
                        labels.pop()
                    check_state(m,p,labels,counts)


def main(audit=None):
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--module', type=Path, default=DEFAULT_LIB)
    ap.add_argument('--trials', type=int, default=0)
    ap.add_argument('--seed', type=int, default=3030)
    args = ap.parse_args()
    m = module(args.module)
    root = m.reconstruct_pattern_list([0,3,0],silent=True)[1][-1]
    require(height(root) == 6 and not failures(m,root), 'start')
    counts = Counter()
    examples(m,root,counts,audit)
    for k in range(12):
        child, labels = advance(m,root,list(range(7)),k,audit)
        check_state(m,child,labels,counts)
    random_sequences(m,root,counts,args.trials,args.seed,audit)
    print('OK', dict(counts), 'random paths',args.trials,'seed',args.seed)


if __name__ == '__main__':
    main()
