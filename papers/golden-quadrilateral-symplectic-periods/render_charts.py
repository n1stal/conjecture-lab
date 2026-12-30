"""Render the six exact seed-orbit tilings. Fractions become floats only for drawing."""
import contextlib, io, runpy
from datetime import datetime, timezone
with contextlib.redirect_stdout(io.StringIO()):
    g=runpy.run_path("verify_seeds.py")
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle,Patch
from math import sqrt
P,ss,step,un=g['P'],g['ss'],g['stepbox'],g['unordered']
def dec(x):return (x.a+sqrt(5)*x.b)/x.d
pairs=[(0,1),(1,2),(2,0),(2,3),(3,0),(3,1)]
fig,axes=plt.subplots(2,3,figsize=(6.1,3.98))
fig.subplots_adjust(left=.015,right=.985,hspace=.22,wspace=.07,top=.925,bottom=.12)
col=['#f7cf71','#e6875c','#90c7aa','#6f99b3','#9b83b5']
colors=dict(zip([12,36,156,196,236],col))
for pair,ax in zip(pairs,axes.flat):
    ax.set(xlim=(0,1),ylim=(0,1),aspect='equal',title=f'Chart {pair[0]}{pair[1]}')
    ax.tick_params(length=0); ax.set_xticks([]); ax.set_yticks([])
    ax.title.set_fontsize(9)
for (a,b,c,d),m,n in zip(ss,[3,9,39,98,59],[12,36,156,196,236]):
    B=R=(0,1,(a,b),(c,d));hit={}
    for t in range(n):
        i,j,x,y,z,w=un(R)
        if t<m:
            ax=axes.flat[pairs.index((i,j))]
            ax.add_patch(Rectangle((dec(x),dec(z)),dec(y-x),dec(w-z),facecolor=colors[n],edgecolor='white',linewidth=.28))
        for h,U in enumerate(R[2:]):
            for e,v in enumerate(U):
                if v==0 or v==1:hit.setdefault(((h+t)%2,e),t)
        R=step(P,R)
    print(m,[hit[(p,e)] for p in (0,1) for e in (0,1)])
fig.legend(handles=[Patch(facecolor=colors[n],label=str(n)) for n in [12,36,156,196,236]],loc="lower center",ncol=5,frameon=False,bbox_to_anchor=(.5,0),fontsize=8,title="Least period away from tile centers",title_fontsize=8,handlelength=1)
fig.savefig('charts.pdf',metadata={'CreationDate':datetime(2026,12,30,tzinfo=timezone.utc),'Title':'The golden quadrilateral: all positive phase charts'})

