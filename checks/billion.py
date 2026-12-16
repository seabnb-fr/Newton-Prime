"""Segmented numpy sieve compared elementwise to the binary ordered stream."""
import numpy as np,subprocess,tempfile,pathlib,math,hashlib
N=10**9
with tempfile.TemporaryDirectory() as d:
 exe=d+'/sieve'
 subprocess.run(['g++','-O3','-march=native','-std=c++20','-pthread','u7_sieve.cpp','-o',exe],check=True)
 a=np.ones(math.isqrt(N)+1,bool);a[:2]=False
 for p in range(2,math.isqrt(len(a))+1):
  if a[p]:a[p*p::p]=False
 primes=np.flatnonzero(a).tolist()
 for threads in [1,4]:
  fn=d+'/out'
  subprocess.run([exe,'binary',str(N),fn,str(threads)],check=True)
  data=np.memmap(fn,dtype=np.uint32,mode='r')
  pos=0
  for lo in range(0,N+1,10000000):
   hi=min(N+1,lo+10000000)
   flags=np.ones(hi-lo,bool)
   if not lo:flags[:2]=False
   for p in primes:
    if p*p>=hi:break
    flags[max(p*p-lo,(-lo)%p)::p]=False
   truth=np.flatnonzero(flags)+lo
   assert np.array_equal(data[pos:pos+len(truth)],truth)
   pos+=len(truth)
  assert pos==len(data)
  print(threads,N,pos,hashlib.sha256(data).hexdigest(),flush=True)
  del data
