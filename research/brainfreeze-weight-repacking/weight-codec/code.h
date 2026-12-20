// SPDX-License-Identifier: GPL-3.0-only
#pragma once
#include "range.h"
#include <cmath>
namespace wc {
struct Node {
    u32 a=1,b=1;
};
template<bool E> struct Code {
    Writer* w; Reader* r;
    double bytes() const{
        if constexpr(E) return w->buf.size()+w->pending-1+(32-std::log2(w->range))/8;
        return 0;
    }
    // Cumulative distribution with integer weights. Requires at most 2^24 total.
    int sym(int target,const u32* freq,int count,u32 total){
        u32 span=E?w->range:r->range;
        u32 lo=0;
        int k=0;
        if constexpr(E) {
            k=target;
            for(int j=0;j<k;j++)lo+=freq[j];
        }else{
            u32 v=((u64(r->code)+1)*total-1)/span;
            while(k<count&&lo+freq[k]<=v)lo+=freq[k++];
        }
        if(k>=count||total>TOP)std::abort();
        u32 left=u64(span)*lo/total,right=u64(span)*(lo+freq[k])/total;
        if constexpr(E)w->interval(left,right);
        else r->interval(left,right);
        return k;
    }
    int fixed(int target,int bits){
        u32 n=1u<<bits,span=E?w->range:r->range;
        u32 k=E?u32(target):u32((((u64(r->code)+1)<<bits)-1)/span);
        if(k>=n) std::abort();
        u32 left=(u64(span)*k)>>bits,right=(u64(span)*(k+1))>>bits;
        if constexpr(E)w->interval(left,right);else r->interval(left,right);
        return k;
    }
    int bit(int target,u32 p1,u32 total){
        u32 span=E?w->range:r->range;
        u32 split=u64(span)*(total-p1)/total;
        int b=E?target:r->code>=split;
        u32 lo=b?split:0,hi=b?span:split;
        if constexpr(E) w->interval(lo,hi); else r->interval(lo,hi);
        return b;
    }
    int adaptive(int target,Node& n,int step=2){
        int b=bit(target,n.b,n.a+n.b);
        (b?n.b:n.a)+=step;
        return b;
    }
    int logistic(int target,double z){
        int p=int(8388608/(1+std::exp(-z))+0.5);
        return bit(target,std::clamp(p,1,8388607),8388608);
    }
};
}
