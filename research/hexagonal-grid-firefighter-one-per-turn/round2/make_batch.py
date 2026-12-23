"""Apply the simultaneous-exchange test after make_prune2.py. Python 3."""
from pathlib import Path
from hashlib import sha256

src = Path("prune2.c").read_text(encoding="utf8")
assert sha256(src.encode()).hexdigest() == "d02dba18d7d80944bea97d98a35109914946062a3f83b9d80b345dfaca458233"

def substitute(a, b):
    global src
    assert src.count(a) == 1
    src = src.replace(a, b)

substitute("static long long calls,deep;", "static long long cycles,calls,deep;")
substitute("        f->size[g]=good?tail:0;", """        if (good && tail >= 3 && f->guards.n+tail <= t+1) {
            /* All chosen guards have the same deadline t+1. Each has
               one earlier contact, leaving two forward neighbours.
               Strict expansion forces more targets than guards. */
            int targets = 0;
            assert(tick < INT64_MAX);
            ++tick;
            for (int a=0; a<tail; a++) {
                int v=f->pool.a[q[a]];
                for(int j=0;j<3;j++){
                    int y=to(v,j);
                    if(!occ[y] && mark[y]!=tick){
                        mark[y]=tick;
                        targets++;
                    }
                }
            }
            assert(targets<=2*tail);
            if(targets<=tail){
                good=0;
                cycles++;
            }
        }
        f->size[g]=good?tail:0;""")
substitute("    printf(\"closed budget", '    printf("eligible cyclic batches discarded %lld\\n",cycles);\n    printf("closed budget')
Path("batch.c").write_bytes(src.encode())
print(sha256(src.encode()).hexdigest())
