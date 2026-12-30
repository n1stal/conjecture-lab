"""Illustration; not needed by either mathematical certificate."""
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from fractions import Fraction as Q
from matplotlib.ticker import FixedLocator
fig,(ax,bx)=plt.subplots(1,2,figsize=(7.1,2.50),gridspec_kw={'width_ratios':[1.55,1]},layout='constrained')
navy='#134965';red='#ab432c';ink='#263b44';gray='#697c7f'; teal='#c6e8df';yellow='#f8eed5'
x=np.linspace(1,3.8,400)
ax.fill_between(x,x,x+1,color=teal);ax.fill_between(x,x+1,4.7,color=yellow)
ax.plot(x,x,color='#61817c',lw=0.8);ax.plot(x,x+1,color=ink,lw=1.5)
ax.scatter([2],[3],color=red,s=21,zorder=5);ax.annotate('10 at (2, 3)',(2,3),xytext=(2.18,3.83),fontsize=8,color=red,arrowprops=dict(arrowstyle='-',color=red,lw=.8))
ax.text(1.33,1.52,'6',fontsize=12,color=navy,weight='bold');ax.text(1.28,3.85,'3',fontsize=12,color=navy,weight='bold');ax.text(1.40,2.48,'7',fontsize=8,color=ink,rotation=34);ax.text(2.84,3.91,'9',fontsize=8,color=ink,rotation=34)
ax.set(xlim=(1,3.75),ylim=(1,4.70),xlabel='$a$',ylabel='$b$');ax.set_title('A. Shortest period',fontsize=9,loc='left',fontweight='bold'); ax.set_xticks([1,2,3]);ax.set_yticks([1,2,3,4]);ax.spines[['top','right']].set_visible(False);ax.tick_params(labelsize=8);ax.set_aspect('auto')
vs=np.array([[0,0],[1,0],[2,3],[0,1]])
w=list(map(int,'2012312301'));ss=list(map(Q,'1/2 7/9 2/3 1/6 2/3 2/3 5/6 2/3 1/3 1/9'.split()))
p=np.array([vs[j]+float(s)*(vs[(j+1)%4]-vs[j]) for j,s in zip(w,ss)])
bx.fill(*vs.T,color='#f3f5f3');bx.plot(*np.vstack([vs,vs[:1]]).T,color=ink,lw=1.6);bx.plot(*np.vstack([p,p[:1]]).T,color=red,lw=.95,alpha=.85);bx.scatter(*p.T,color=red,s=10,zorder=3);bx.scatter(*p[0],s=22,facecolor='white',edgecolor=red,zorder=5);bx.set_aspect('equal');bx.set_axis_off();bx.set_title('B. The ten-period extremizer',fontsize=9,loc='left',fontweight='bold');fig.savefig('periods.pdf',metadata={'Title':'Least period and the exceptional regular decagon','Creator':'Conjecture Lab','CreationDate':None,'ModDate':None})

