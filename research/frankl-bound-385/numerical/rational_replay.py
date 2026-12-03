#!/usr/bin/env python3
"""Independent solver-free verification of a re-fitted union-closed .385 score.
Reads only the checked NPZ and certificate JSON. No other certificate code or optimizer.
"""
import sys, json, argparse, hashlib
from pathlib import Path
from fractions import Fraction as F
import numpy as np
S=10_000_000; C=100_000_000
L=F('2.75413261'); MU=F('3.850534806'); s=F('0.615'); radius=F(1,10**9); z=F('0.22')
mHi=F(123423,200000); smallQLo=smallQHi=F(23423,100000)
QLo=F(162355864102,10**12); QHi=F(162355864103,10**12)
f=tuple(F(t)/10**9 for t in (0,0,961495658,1624166973,1956499970,2772314989,1950223385,1937796432,797502593,0,0,0))
u=tuple(map(F,('.2','.2','.2','.23','.23','.23','.23','.2','.2','.2','.2','.2')))
v=tuple([F('.16')]*12)
def constants():
 assert sum(f)==12 and min(f+u+v)>=0
 # Cell integral t(1-t) dt, cubic q.
 cV=sum(f[i]*v[i]**2*(F((i+1)**2-i**2,2*12**2)-F((i+1)**3-i**3,3*12**3)) for i in range(12))
 return cV
cV=constants()
def weights(node,low,high,params,flow):
 j=node//2; right=node%2; t=F(j+right,12); x0=F(j,12);dx=F(1,12)
 # Density+information integral corrections. q_lo, q_hi multiply the signed increments separately.
 ff=f[j]; uv=u[j]; vv=v[j]; surv=(sum(f[:j])+ff*right)/12
 corrected=[f[b]*v[b]*F(2*b+1,2*12**2) for b in range(j)]
 corrected.append(ff*vv*((t*t-x0*x0)/2-dx**2/8))
 kGain=2*sum((smallQLo if n>=0 else smallQHi)*n for n in corrected)
 indepLoss=ff*uv**2*(t*(1-t)+dx**2/4)
 rho,a,b,k,ell,rr,mean=params
 assert 0<=rho<=MU and 0<=a<=1 and 0<=b<=1 and k>=0 and ell>=0 and rr>=0 and abs(mean)<=100
 ar=MU-rho+surv/2
 co=[F(0)]*25
 # base: - (lambda+rho) Dbar, Dbar <= Q_hi[(low+high)Ephi-low*high]-low*Ed
 w=L+rho
 co[0]+=w*QHi*low*high
 co[3]-=w*QHi*(low+high);co[4]+=w*low
 co[2]+=L*(2*s-1)-2*MU*(mHi-s)
 # tangent gain for knot/arc two options
 co[0]-=rho*QLo*a*a+ar*b*b
 co[7]+=2*rho*QLo*a;co[8]+=2*ar*b
 # perturb/early potentials
 co[5]+=ff*(1-t);co[6]+=surv
 co[0]-=indepLoss+smallQHi*cV
 co[9]+=2*ff*uv*t*(1-t);co[10]+=kGain
 # strip/mean/entropy multipliers
 co[0]+=k*z+ell*low-rr*high-mean*s;co[1]+=mean;co[2]-=k;co[3]+=rr-ell
 for a in range(14):
  co[11+a]+=(flow[14*j+a] if j<11 else 0)-(flow[14*(j-1)+a] if j>0 else 0)
 return co
def floor(v):return v.numerator//v.denominator
def ceiling(v):return -floor(-v)
def minimize(co,lo,hi):
 aa=[floor(w*C) for w in co];bb=[ceiling(w*C) for w in co]; caps=np.maximum(np.abs(lo).max(axis=0),np.abs(hi).max(axis=0)).tolist()
 assert sum(max(abs(y),abs(a))*int(z) for y,a,z in zip(aa,bb,caps)) < 2**63
 aa=np.array(aa,dtype=np.int64);bb=np.array(bb,dtype=np.int64)
 def run(l,h):
  # Fractional coefficients handled before signs of features; four minimizing corners.
  q=np.minimum(l*aa,l*bb); p=np.minimum(h*aa,h*bb);return np.minimum(q,p).sum(axis=1)
 G=64
 coarse=run(lo.reshape(-1,G,25).min(axis=1),hi.reshape(-1,G,25).max(axis=1))
 w0=int(np.argmin(coarse)); upper=min(run(lo[w0*G:(w0+1)*G],hi[w0*G:(w0+1)*G]))
 select=(np.flatnonzero(coarse<=upper)[:,None]*G+np.arange(G)).ravel()
 res=run(lo[select],hi[select]);k=int(np.argmin(res));return F(int(res[k]),C*S),int(select[k])
def verify(plane_path,feature_path,quick=False):
 ZZ=np.load(feature_path,allow_pickle=False);l,h=ZZ['lo'],ZZ['hi'];assert l.shape==h.shape==(38400,25)
 assert np.issubdtype(l.dtype,np.integer) and np.issubdtype(h.dtype,np.integer) and np.all(l<=h)
 assert np.all(l[:,0]==S) and np.all(h[:,0]==S)
 cert=json.loads(plane_path.read_text());assert F(cert['target'])==F(77,200) and cert['scale_coeff']==C and cert['scale_feature']==S
 flow=tuple(map(F,cert['flow']));assert len(flow)==154 and min(flow)>=0
 endpoints=cert['endpoints'];assert list(sorted(map(int,endpoints)))==list(range(24))
 total=F(0);count=0
 for j in range(24):
  rows=sorted(endpoints[str(j)],key=lambda x:F(x['a']));assert rows and F(rows[0]['a'])==F(61,320) and F(rows[-1]['b'])==1
  assert all(F(x['b'])==F(y['a']) for x,y in zip(rows,rows[1:]))
  best=None
  for row in rows:
   a,b=F(row['a']),F(row['b']);assert F(61,320)<=a<b<=1
   p=tuple(map(F,row['p']));assert len(p)==7
   exact_idx=minimize(weights(j,a,b,p,flow),l,h); declared=F(row['lower'])
   assert exact_idx[0]==declared,(j,a,b,exact_idx,declared)
   if best is None or declared<best:best=declared
   count+=1
   if quick:return ('sample',str(declared))
  total+=best
 core=total/24
 # Actual |s_i-.615| <=1e-9 permits |M|eps+2(lambda+mu)eps (> x entropy bound h<=1).
 meanerr=radius*(100+2*(L+MU))
 # Actual tail coefficient Dbar/e bound using sharpened independent scalar.
 s_low=s-radius;s_high=s+radius
 ent_cut=1-s_low+F(9,4)*z
 cost=(F(13,2))/(ent_cut/(4*F(167,200))+F(111,40)/MU)
 tail=L*(2*s_low-1)-mHi-2*MU*(mHi-s_low)-max(0,L+MU-cost)*(s_high/4+F(7,25)*z)
 result={'sha256':hashlib.sha256(plane_path.read_bytes()).hexdigest(),'boxes':len(l),'planes':count,'no_solver':True,'core_raw':str(core),'meanerr':str(meanerr),'core_after_mean':str(core-meanerr),'core_if_arc_0.0008':str(core-meanerr-(MU+F(1,2))*F(1,1250)),'tail':str(tail)}
 assert tail>0
 return result
if __name__=='__main__':
 p=argparse.ArgumentParser();p.add_argument('planes',type=Path);p.add_argument('features',type=Path);p.add_argument('--one',action='store_true');args=p.parse_args()
 print(json.dumps(verify(args.planes,args.features,args.one),indent=2))

