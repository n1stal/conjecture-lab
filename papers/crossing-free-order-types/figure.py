from pathlib import Path
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from verify import P, MOVES
colors=['#0f766e','#1d4ed8','#9d174d','#a16207','#6d28d9','#c2410c']
fig, axs=plt.subplots(1,2,figsize=(6.1,2.4),gridspec_kw={'width_ratios':[1.26,1]})
for ax in axs:
 for s in ax.spines.values():s.set_visible(False)
 ax.set_aspect('equal'); ax.set_xticks([]);ax.set_yticks([])
 left=(-3.0,19.5); ax.set_xlim(*left);ax.set_ylim(-1.9,18.3)
 ax.scatter(*zip(*P),s=11,c='#151821',zorder=8)
 for i,(x,y) in enumerate(P):
  dx,dy={0:(-0.8,0.3),1:(0.35,0.53),2:(0.39,-0.27),3:(0.4,-0.58),4:(0.52,0.45),5:(-1.0,0.15),6:(-0.7,0.5),7:(0.45,0.2),8:(-1.0,0.03),9:(0.48,0.06),10:(0.47,-0.3)}[i]
  ax.text(x+dx,y+dy,str(i),color='#222735',fontsize=8,fontfamily='DejaVu Sans',zorder=9,
          bbox=dict(boxstyle='round,pad=0.11',fc='white',ec='none',alpha=.83))
for k,(t,j,q) in enumerate(MOVES):
 ring=t+t[:1]; axs[0].plot(*zip(*(P[i] for i in ring)),color=colors[k],lw=1.2,alpha=.76)
for e in ((0,6),(3,4)):
 axs[1].plot(*zip(*(P[i] for i in e)),color='#0f766e',lw=1.85)
t,j,q=MOVES[0];r=list(P);r[j]=q; ring=t+t[:1]
axs[1].plot(*zip(*(r[i] for i in ring)),c='#a16207',linestyle='--',linewidth=1.0,alpha=.87)
axs[1].scatter(*q,c='#a16207',s=17,zorder=8)
axs[1].annotate('0′',q,xytext=(-16,-5),textcoords='offset points',color='#a16207',fontsize=8,weight='semibold')
axs[0].set_title('Six forced triangles',fontsize=11,color='#202635',loc='left')
axs[1].set_title('A crossing and one mutation',fontsize=11,color='#202635',loc='left')
fig.subplots_adjust(left=.012,right=.997,bottom=.01,top=.88,wspace=.04)
fig.savefig('figure.pdf')
