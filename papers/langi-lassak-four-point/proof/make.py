"""Generate exact upper-bound certificates. Floating LP only finds dual supports; verifier uses integers."""
import json,itertools,sys,os
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
from sympy import Matrix
from verify import setup,branch,pairs,faces,testdual,ratio
data={};cnt=0;worst=Q(0);witness=None
for yp in itertools.permutations(range(4)):
    s=''.join(map(str,yp));rows,rhs=setup(yp)
    def dfs(pref,A,b):
        global cnt,worst,witness
        cnt+=1
        if pref:
            res=linprog([0]*8+[-1],A_ub=A,b_ub=b,bounds=[(None,None)]*9,method='highs-ds')
            if not res.success:raise RuntimeError(res.message)
            if -res.fun<=float(ratio)+3e-8:
                ids=[i for i,v in enumerate(res.ineqlin.marginals) if -v>1e-10]
                naive=[Q(float(-res.ineqlin.marginals[i])).limit_denominator(10000000) for i in ids]
                cert=[(i,x.numerator,x.denominator) for i,x in zip(ids,naive)]
                if not testdual(A,b,cert):
                    sol=Matrix([A[i] for i in ids]).T.gauss_jordan_solve(Matrix([0]*8+[1]))[0]
                    cert=[(i,int(x.p),int(x.q)) for i,x in zip(ids,sol)]
                assert testdual(A,b,cert), (pref,cert)
                data[s+':'+pref]=cert
                if len(pref)==6 and witness is None and abs(-res.fun-float(ratio))<1e-8:
                    vv=[Q(float(v)).limit_denominator(1000000) for v in res.x]
                    if vv[-1]==ratio and all(sum(v*u for v,u in zip(row,vv))<=bb for row,bb in zip(A,b)): witness=[[x.numerator,x.denominator] for x in vv]
                return
            if len(pref)==6:
                print('possible larger solution:',s,pref,-res.fun,res.x,flush=True)
                raise SystemExit(1)
        for f in range(3):
            a,c=branch(yp,len(pref),f)
            dfs(pref+str(f),A+[a],b+[c])
    dfs('',rows,rhs)
    print(s,len(data),flush=True)
with open(os.path.join(os.path.dirname(__file__),'dual.json'),'w') as f:json.dump(data,f,separators=(',',':'),sort_keys=True)
print('visited',cnt,'dual leaves',len(data),'witness',witness,flush=True)
