// SPDX-License-Identifier: GPL-3.0-only
// Differential checks are deliberately separate from the full model comparison.
#include "codec.h"
#include <random>

namespace {
using namespace wc;
constexpr int count = 150000;

// A seeded trace covers carry propagation, uneven bins and zero-bit fields.
template<bool E> void trace(Code<E> coder){
    std::mt19937 random(75435729);
    Node counts[64];
    for(int i=0;i<count;i++){
        int got=-1,expected=-1;
        switch(i%4){
        case 0:{
            int n=(i/4)%24;
            expected=random()&((1u<<n)-1);
            got=coder.fixed(E?expected:0,n);
            break;
        }
        case 1:{
            unsigned total=2+random()%8388607;
            unsigned one=1+random()%(total-1);
            expected=random()&1;
            got=coder.bit(E?expected:0,one,total);
            break;
        }
        case 2:{
            expected=random()%17==0;
            got=coder.adaptive(E?expected:0,counts[random()%64]);
            break;
        }
        default:{
            u32 weights[15],total=0;
            for(u32& v:weights){v=1+random()%1000000;total+=v;}
            expected=random()%15;
            got=coder.sym(E?expected:0,weights,15,total);
        }
        }
        assert(got==expected);
    }
}

void vector_math(){
    std::mt19937 random(98393);
    for(int trial=0;trial<4096;trial++){
        int xx[216],yy[216],zz[216];
        int* x=xx+(trial%8),*y=yy+((trial/8)%8);
        int n=(1+random()%26)*8;
        int a=int(random()%15)-7,scalar=0;
        for(int i=0;i<n;i++){
            x[i]=int(random()%15)-7;
            y[i]=int(random()%100353)-50176;
            scalar+=x[i]*y[i];
            zz[i]=y[i]+a*x[i];
        }
        assert(dot8(x,y,n)==scalar);
        axpy8(y,x,a,n);
        assert(std::equal(y,y+n,zz));
    }
    for(int i=-56000;i<=56000;i++){
        double x=i*.001;
        assert(std::abs(wc::ex(x)/std::exp(x)-1.)<5.e-6);
    }
}

void calibrator(){
    Writer w;
    Calibrator first{},second{};
    first.load(Code<true>{&w,nullptr});
    w.finish();
    Reader r(w.buf.data(),w.buf.size());
    second.load(Code<false>{nullptr,&r});
    r.finish();
    assert(std::memcmp(&first,&second,sizeof first)==0);
    std::mt19937 random(13579);
    for(int trial=0;trial<2048;trial++){
        int8_t x[NI];
        for(auto& v:x)v=int(random()%255)-127;
        float scalar[NO]={},fast[NO]={};
        first.run(x,fast);
        for(int j=0;j<NH;j++){
            int dot=0;
            for(int i=0;i<NI;i++)dot+=x[i]*first.input[i][j];
            float h=std::clamp(dot*first.a/32,0.f,6.f)*first.b;
            for(int i=0;i<NO;i++)scalar[i]+=h*first.output[j][i];
        }
        assert(std::equal(fast,fast+NO,scalar));
    }
}
}
int main(){
    wc::Writer w;
    trace(wc::Code<true>{&w,nullptr});
    w.finish();
    wc::Reader r(w.buf.data(),w.buf.size());
    trace(wc::Code<false>{nullptr,&r});
    r.finish();
    vector_math();
    calibrator();
    std::puts("Passed 150000 range operations, 4096 vector checks, 112001 exponential checks and 2048 calibrator checks.");
}
