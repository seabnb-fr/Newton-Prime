import os,platform,sys,json,time,statistics
from bulk_newton import generate,old,np
print(json.dumps(dict(system=platform.platform(),cpu=next((x.strip() for x in open('/proc/cpuinfo') if 'model name' in x),''),python=sys.version,numpy=np.__version__)))
for k in [20,22]:
 N=2**k-1;expected=old.reference(N)
 cases=['python','native','rank','compressed','sieve']
 times={c:[] for c in cases}
 for r in range(3):
  for c in cases[r:]+cases[:r]:
   os.environ['U7_PYTHON_WINDOWS']=str(int(c=='python'))
   t=time.perf_counter()
   if c=='sieve': p,info=old.reference(N),{}
   else:p,info=generate(N,105,3 if c=='compressed' else 4,'wheel-rows','rank' if c=='rank' else 'log',2**(k//2+1))
   ms=1000*(time.perf_counter()-t)
   assert p==expected
   print(json.dumps(dict(case=c,rep=r,wall=ms,limit=N,**info)),flush=True);times[c].append(ms)
   del p
 print(json.dumps({'k':k,'medians':{c:round(statistics.median(v),2) for c,v in times.items()}}),flush=True)
