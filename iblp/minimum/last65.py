"""Follow the missing star and contrast the last scan with a nonstandard edit."""
from argparse import ArgumentParser
from pathlib import Path
from uncapped65 import apply, convert
from verify65 import DEFAULT, load, need, size, witness


def compare_last_scan(m, v, u, add_mark):
    v = v.clone()
    if add_mark:
        v.mask[30].add(29)
    work = m._copy_full(v)
    work.cut()
    pos, table = 31, {}
    for row in range(5,31):
        if row == 30:
            need(pos==65, 'final position')
            need(work.mask[pos] == ({56,63} if add_mark else {56}), 'marks')
            if add_mark:
                tr = m._tr(work,pos,work.rows[pos].index(63)+1)
                need(tr==[63,44,36,3], 'counterfactual trace')
        m._mark_completion(work,pos,table)
        width = m._native_completion(work,pos,table)
        if row in (9,14,29):
            print('source',row,'start',pos,'central gap',table.get(pos))
        pos += width+1
    w, used = m._apply_number(v,2,True)
    need(used==2 and size(work)==65 and m._pattern_equal(work,w), 'scan')
    need(convert(work)==apply(convert(v),2), 'formula agreement')
    need(table[36]==[4] and table[44]==[37] and table[63]==[45], 'records')
    print('added star in input',add_mark,'last row','('+work.to_string().rsplit('(',1)[1])
    if not add_mark:
        need(m._pattern_equal(work,u),'original')
        return
    need(work.rows[-1]==[0,1,2,3,4,5,31,47,56,62,63,64,65] and
         work.mask[-1]=={56,63,64} and work.rows[0][-1]==7,'marked case')
    need(work.rows[1:65]==u.rows[1:65] and work.rows[0][:64]==u.rows[0][:64],
         'unchanged earlier points and steps')
    need([r for r in range(1,65) if work.mask[r]!=u.mask[r]]==[30],'changed marks')
    m._copy_full(work)
    print('edited input is artificial, its result admits a full copy')


def run(m):
    u, _, hist = witness(m)
    for i, old, lo, P, threshold in [(35,14,6,15,25),(36,25,24,26,9),(37,9,6,10,3)]:
        v = hist[i]
        f,n,_,_,_,cut,a = m._f(v)
        t = m._tr(v,P,v.rows[P].index(old)+1)
        need((a,cut)==(lo,P) and old in v.mask[P] and f(old)==29 and
             f(t[-1])==threshold and t[-2]<P and lo<=old<P,'source',i)
        control_star = 29 in v.mask[n]
        need(control_star==(i==35) and 29 not in hist[i+1].mask[30],'loss',i)
        print('V',i,'source row',P,'star',old,'image 29','trace',t,'new threshold',
              threshold,'minimum',lo,'control star',control_star)
    need(all(29 not in hist[i].mask[30] for i in range(36,174)),'missing 29')
    for add in (False,True):
        compare_last_scan(m,hist[173],u,add)


if __name__=='__main__':
    ap=ArgumentParser()
    ap.add_argument('--module',type=Path,default=DEFAULT)
    run(load(ap.parse_args().module))
