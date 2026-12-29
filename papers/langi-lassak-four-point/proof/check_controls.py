"""Non-floating sharpness, metric and corrupt-proof controls."""
from fractions import Fraction as F
import itertools,json,tempfile,pathlib,subprocess,sys,shutil
import verify as v
X=[(-8,0),(8,0),(0,8),(0,F(32,13))]
def dist(P,Q):
    x,y=abs(P[0]-Q[0]),abs(P[1]-Q[1]);return max(F(a*x+b*y,c) for a,b,c in v.faces)
assert all(max(abs(x)-8*y-8,4*abs(x)+3*y-32,4*abs(x)+5*y-40)<=0 for x,y in X)
assert [dist(X[i],X[j]) for i,j in itertools.combinations(range(4),2)]==[2,2,F(16,13),2,F(16,13),F(16,13)]
assert F(16,13) < F(247,200) and F(447,200)**2<5
print('PASS: sharp lower witness; three distances 2, three distances 16/13; any smaller upper bound fails.')
# Verify difference-body formula using its explicitly generated extreme points rather than source edge normals.
def hull(ps):
    pts=sorted(set(ps))
    def half(seq):
        ret=[]
        for x,y in seq:
            while len(ret)>=2:
                (a,b),(c,d)=ret[-2:];k=(c-a)*(y-b)-(d-b)*(x-a)
                if k>0:break
                ret.pop()
            ret.append((x,y))
        return ret
    return half(pts)[:-1]+half(pts[::-1])[:-1]
vs=hull([(F(x-X,2),F(y-Y,2)) for x,y in v.P for X,Y in v.P])
assert len(vs)==12
for p,q in zip(vs,vs[1:]+vs[:1]):
    assert dist((0,0),p)==dist((0,0),q)==dist((0,0),tuple((p[i]+q[i])/2 for i in [0,1]))==1
print('PASS: all vertices and all facet midpoints of the explicit 12-vertex half-difference body have unit gauge.')
f=pathlib.Path(__file__).resolve().parent
for mode in ('missing','corrupt'):
    with tempfile.TemporaryDirectory() as d:
        d=pathlib.Path(d);shutil.copy(f/'verify.py',d);j=json.loads((f/'dual.json').read_text());key=next(iter(j))
        if mode=='missing':del j[key]
        else:j[key][0][1]+=1
        (d/'dual.json').write_text(json.dumps(j))
        p=subprocess.run([sys.executable,str(d/'verify.py')],capture_output=True)
        assert p.returncode!=0
    print('PASS: '+mode+' proof rejected.')
