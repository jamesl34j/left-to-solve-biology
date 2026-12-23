"""Reproducible partition of the 372-guard C search. Run with Python 3.10+."""
import argparse
import hashlib
import subprocess
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
import time
import re

def generate():
    src = Path('batch.c').read_text(encoding='utf8')
    assert hashlib.sha256(src.encode()).hexdigest() == 'e7afc65b9053fb7b03e0d93320c2c9d9dfadf8c177a6d2b0c1e814129c9bdafd'
    def replace(a,b):
        nonlocal src
        assert src.count(a)==1
        src=src.replace(a,b)
    replace('static int bound,', 'static long long seq; static int part,parts;\nstatic int bound,')
    replace('    assert(t+1<DEP);','''    assert(t+1<DEP);
    if (t==12 && (seq++ % parts)!=part) return;''')
    replace('    assert(argc==4 || (argc==5 && !strcmp(argv[4],"sym")));\n    symmetry=argc==5;', '''    assert(argc==6);
    part=atoi(argv[4]); parts=atoi(argv[5]);
    assert(0<=part && part<parts);
    symmetry=1;''')
    replace('    long long total=0,improved=0;', '''    printf("partition %d of %d over %lld roots\\n",part,parts,seq);
    long long total=0,improved=0;''')
    replace('t<DEP && visits[t]', 't<DEP')
    replace('cycles++;', 'if (t>=12 || part==0) cycles++;')
    Path('split.c').write_bytes(src.encode())
    subprocess.run(['gcc','-std=c11','-Wall','-Wextra','-march=native','-O3','split.c','-o','split'],check=True)
    return hashlib.sha256(src.encode()).hexdigest()

def parse(file,index,N,K):
    lines=file.read_text().splitlines()
    start=next(j for j,l in enumerate(lines) if l.startswith('partition '))
    m=re.fullmatch(f'partition {index} of {N} over ([0-9]+) roots', lines[start])
    assert m
    rows=[list(map(int,l.split())) for l in lines[start+1:-2]]
    assert len(rows)==66 and all(i==r[0] and len(r)==4 and r[1]>=r[2]>=0 and not r[3] for i,r in enumerate(rows))
    assert lines[-1]==f'closed budget {K} width 1 extra 0 visits {sum(r[1] for r in rows)} improved 0'
    assert lines[-2].startswith('eligible cyclic batches discarded ')
    return int(m[1]),rows,int(lines[-2].split()[-1])

def run(K,N,workers):
    start=time.monotonic()
    sha=generate()
    dest=Path(f'run-{K}-{N}-{sha[:10]}')
    dest.mkdir(exist_ok=True)
    print('program',sha, 'budget',K, 'parts',N,flush=True)
    def piece(i):
        f=dest/f'{i:04}.txt'
        if not f.exists():
            tmp=f.with_suffix('.work')
            with tmp.open('w') as stream:
                subprocess.run(['./split',str(K),'1','0',str(i),str(N)],check=True,stdout=stream)
            parse(tmp,i,N,K)
            tmp.rename(f)
        return i,parse(f,i,N,K)
    with ThreadPoolExecutor(workers) as pool:
        items={}
        for future in as_completed([pool.submit(piece,i) for i in range(N)]):
            i,data=future.result()
            items[i]=data
            print(f'{len(items)}/{N}',i, data[0],sum(r[1] for r in data[1][12:]),int(time.monotonic()-start),flush=True)
    roots,total,_=items[0]
    assert set(items)==set(range(N))
    for i in range(1,N):
        count,rows,_=items[i]
        assert roots==count and rows[:12]==total[:12]
        for d in range(12,66):
            for col in (1,2):
                total[d][col]+=rows[d][col]
    assert roots<=total[12][1]<=6*roots
    last=max(d for d in range(66) if total[d][1])
    assert total[last][2]==0
    print('partitioned calls at depth 12',roots)
    for row in total[:last+1]: print(*row)
    print('eligible cyclic batches discarded',sum(v[2] for v in items.values()))
    print(f'closed budget {K} width 1 extra 0 visits {sum(r[1] for r in total)} improved 0')

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('budget',type=int)
    parser.add_argument('parts',type=int)
    parser.add_argument('workers',type=int)
    args=parser.parse_args()
    assert 1<=args.workers<=args.parts<=1024
    run(args.budget,args.parts,args.workers)
