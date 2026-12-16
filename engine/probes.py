from bulk_newton import generate,old
import json,time,statistics
for k in (20,22):
    n=2**k-1; expected=old.reference(n)
    runs={r:[] for r in (1,3,4)}
    for seq in [(1,3,4),(3,4,1),(4,1,3)]:
        for r in seq:
            t=time.perf_counter()
            out,stats=generate(n,105,r,'wheel-rows','probe')
            elapsed=1000*(time.perf_counter()-t)
            assert out==expected
            runs[r].append(elapsed)
            print(json.dumps(dict(wall=elapsed,**stats)),flush=True)
            del out
    print(json.dumps({'k':k,'medians':{r:round(statistics.median(v),2) for r,v in runs.items()}}))
