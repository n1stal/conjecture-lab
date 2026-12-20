// SPDX-License-Identifier: GPL-3.0-only
#pragma once
#include "code.h"
#include "tensors.h"
namespace wc {
// Causal per-tensor center. Only the leading bits and residual sign
// warrant an adaptive model on this small set of BF16/F32 high words.
template<bool E> void auxiliary(Code<E> c,Tensor* ts,u8* params){
    Node tree[84][16][4],tails[84][8];
    auto residual=[&](int ctx,int x,int nbits){
        unsigned z=x<0?-2*x-1:2*x,h=0;
        for(int s=nbits-1;s>=0;s--){
            int bit=(z>>s)&1;
            if(h<4) bit=c.adaptive(bit,tree[ctx][s][h]);
            else if(s==0) bit=c.adaptive(bit,tails[ctx][std::min(7,31-__builtin_clz(h))]);
            else bit=c.fixed(bit,1);
            h=h*2+bit;
        }
        return h&1?-int(h/2)-1:int(h/2);
    };
    for(int k=0;k<NPARAM;k++) params[k]=u8(residual(70+k%7,int8_t(params[k]),8));
    if constexpr(E)std::fprintf(stderr,"beta %.1f\n",c.bytes());
    Node flags[92][3],flip[92][4];
    double per[70]={};
    for(int k=0;k<NA;k++){
        Tensor t=ts[k]; if(t.kind==6) continue;
        int group=t.id;
        int shift=t.kind==8?1:3;
        bool conv=t.cols==4&&t.kind==10;
        int sum[4]={},num[4]={},prevSign=0,lasttiny=0,prevErr=0;
        double sx[4]{},sxx[4]{},sxy[4]{},pxx[4]{},pxy[4]{};
        double start=c.bytes();
        for(int i=0;i<t.count();i++){
            int j=conv?i%4:0;
            int v=t.bf(i),cc=conv?52+group+j:group;
            if(v>1) assert(!(v&((1<<shift)-1)));
            if(c.adaptive(v<=1,flags[cc][j&&lasttiny?2:0])){
                t.setbf(i,c.adaptive(v==1,flags[cc][1]));
                lasttiny=1;prevErr=0;continue;
            }
            lasttiny=0;
            int m=(v&32767)>>shift;
            double center=num[j]?double(sum[j])/num[j]:((shift==1?15424:15600)>>shift);
            double scale=conv?std::clamp(((ts[k-2].bf(i/4)&32767)-15400)/2,-120,120):0;
            if(conv&&num[j])center+=(scale-sx[j]/num[j])*(sxy[j]-sx[j]*center)/(10000+sxx[j]-sx[j]*sx[j]/num[j]);
            // Regress the tap error on the previous tap's causal error.
            int guess=int(center+.5+(j?prevErr*pxy[j]/(5000+pxx[j]):0));
            int x=guess+residual(conv?80+j:cc,m-guess,16-shift);
            assert(x>=0&&x<(32768>>shift));
            int err=x-int(center+.5);
            int ctx=j?(err<0)+2*(prevErr<0):0;
            pxx[j]+=prevErr*prevErr;pxy[j]+=prevErr*err;
            prevErr=std::clamp(err,-48,48);
            int side=j?prevSign:0;
            prevSign=side^c.adaptive((v>>15)^side,flip[cc][ctx]);
            t.setbf(i,(prevSign<<15)+(x<<shift));
            sum[j]+=x;num[j]++;
            if(group<37&&!conv&&num[j]>=6){sum[j]/=2;num[j]/=2;}
            sx[j]+=scale;sxx[j]+=scale*scale;sxy[j]+=scale*x;
        }
        per[group]+=c.bytes()-start;
    }
    if constexpr(E){
        for(int i=0;i<70;i++)if(per[i])std::fprintf(stderr,"aux %d %.1f\n",i,per[i]);
        std::fprintf(stderr,"side_and_beta %.1f\n",c.bytes());
    }
}
}
