"""Independent accounting check. No compilation, external source, or network needed."""
from pathlib import Path
import json
import re
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
sha = "392c2340dde610c9f8617dd732cc1177554a9212564304694d8c0666244aac45"

def check(budget, count, records, summary, serial, deepest, expected):
    assert len(records) == count
    lines = Path(summary).read_text().splitlines() if not sys.argv[1:] else Path(sys.argv[1]).read_text().splitlines()
    assert lines[0] == f"program {sha} budget {budget} parts {count}"
    roots = int(lines[count+1].split()[-1])
    assert lines[count+1] == f"partitioned calls at depth 12 {roots}"
    schedule = {}
    for step in range(1, count+1):
        seq, part, size, subtotal, seconds = lines[step].split()
        assert seq == f"{step}/{count}" and int(size) == roots and int(seconds) >= 0
        schedule[int(part)] = int(subtotal)
    assert sorted(schedule) == list(range(count))
    rows = [[d, 0, 0, 0] for d in range(66)]
    for i, record in enumerate(records):
        data = record.splitlines()
        prefix = data[:-69]
        for j, msg in enumerate(prefix, 1):
            assert re.fullmatch(f"calls {j*1000000} at depth [0-9]+, max=[0-9]+", msg)
        assert data[-69] == f"partition {i} of {count} over {roots} roots"
        sub = 0
        below = 0
        for d, row in enumerate(data[-68:-2]):
            level, visits, alive, improvements = map(int, row.split())
            assert d == level and visits >= alive >= 0 and improvements == 0
            if d < 12 and i:
                assert rows[d][1:3] == [visits, alive]
            else:
                rows[d][1] += visits
                rows[d][2] += alive
            if d == 12:
                assigned = len(range(i, roots, count))
                assert assigned <= visits <= 6*assigned
            if d >= 12:
                below += visits
            sub += visits
        assert below == schedule[i]
        assert data[-2] == "eligible cyclic batches discarded 0"
        assert data[-1] == f"closed budget {budget} width 1 extra 0 visits {sub} improved 0"
    total = sum(r[1] for r in rows)
    assert total == expected and rows[0] == [0,1,1,0]
    assert all(rows[d][2] > 0 for d in range(deepest))
    assert rows[deepest][1] > 0 and all(r[2] == 0 for r in rows[deepest:])
    assert all(r[1] == 0 for r in rows[deepest+1:])
    table = [" ".join(map(str, r)) for r in rows[:deepest+1]]
    end = f"closed budget {budget} width 1 extra 0 visits {total} improved 0"
    assert lines[count+2:] == table + [data[-2], end]
    if serial:
        old = Path(serial).read_text().splitlines()
        assert [x for x in old if re.fullmatch(r"\d+ \d+ \d+ \d+", x)] == table
        assert old[-1] == end
    print(f"K={budget}, {count} parts, {roots} roots, {total:,} weighted visits, last row {table[-1]}. OK")

for k, n, file, control, depth, visits in [
    (160,12,"control160.txt","checked160.txt",15,13079),
    (372,37,"case372.txt","replay372.txt",39,314881991),
    (425,128,"case425.txt",None,45,3503013441)
]:
    if sys.argv[1:]:
        if len(sys.argv) != 3:
            raise SystemExit("usage: audit.py [summary.txt run-directory]")
        root = Path(sys.argv[2])
        if not root.name.startswith(f"run-{k}-"):
            continue
        assert root.name == f"run-{k}-{n}-{sha[:10]}"
        logs = [(root / f"{j:04}.txt").read_text() for j in range(n)]
    else:
        logs = json.loads(Path(f"parts{k}.json").read_text())
    check(k,n,logs,file,control,depth,visits)
    if sys.argv[1:]:
        break
else:
    if sys.argv[1:]:
        raise SystemExit("unexpected run directory")
