// SPDX-License-Identifier: GPL-3.0-only
// CPU-only, one thread, one explicitly charged network for one checkpoint.
#include "calibrate.h"
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cassert>
#include <cstdint>
#include <random>
#include <chrono>
#include <vector>
#include <numeric>
using namespace wc;
static_assert(NH==16&&NO==16);
constexpr int N=(NI+NO)*NH;
struct alignas(64) Model {
    float a[NI][NH],b[NH][NO];
};
static_assert(sizeof(Model)==N*4);
inline float expo(float z){
    float t=std::min(16.f,std::max(-16.f,z));
    int k=int(t*1.44269504f+32.5f)-32;
    float x=t-k*.69314718f;
    unsigned bits=unsigned(k+127)<<23;
    float f;memcpy(&f,&bits,4);
    return f*(1+x*(1+x*(.5f+x*(1.f/6+x*(1.f/24+x/120)))));
}
template<bool learning> inline float step(const Model& m,Model& g,const Point& sample){
    alignas(64) float h[NH]={},z[NH]={},o[NO]={},grad[NO]={};
    for(int i=0;i<NI;i++){
        float f=sample.x[i]*(1.f/32);
        for(int k=0;k<NH;k++)z[k]+=m.a[i][k]*f;
    }
    for(int k=0;k<NH;k++){
        h[k]=std::clamp(z[k],0.f,6.f);
        for(int j=0;j<NO;j++)o[j]+=h[k]*m.b[k][j];
    }
    float p[NO]={};for(int j=0;j<15;j++)p[j]=sample.p[j];
    float sum=0,base=0;
    for(int j=0;j<NO;j++){
        base+=p[j]*p[j];grad[j]=p[j]*p[j]*expo(o[j]);sum+=grad[j];
    }
    const float inv=1/sum;
    if constexpr(learning){
        for(int j=0;j<NO;j++)grad[j]*=inv;
        grad[sample.y]-=1;
        float dh[NH];
        for(int k=0;k<NH;k++){
            float s=0;
            for(int j=0;j<NO;j++){
                s+=grad[j]*m.b[k][j];g.b[k][j]+=h[k]*grad[j];
            }
            dh[k]=z[k]>0&&z[k]<6?s:0;
        }
        for(int i=0;i<NI;i++){
            float f=sample.x[i]*(1.f/32);
            for(int k=0;k<NH;k++)g.a[i][k]+=f*dh[k];
        }
    }
    return (o[sample.y]+std::log(base*inv))*(1.44269504f/8);
}
void update(Model& m,Model& g,Model& u,Model& v,float lr,int b,int t){
    float alpha=lr*std::sqrt(1-std::pow(.995,t))/(1-std::pow(.9,t));
    auto upd=[&](float& a,float& d,float& x,float& y){
        float grad=d/b+a*.00001f;d=0;
        x=.9f*x+.1f*grad;y=.995f*y+.005f*grad*grad;
        a-=alpha*x/(std::sqrt(y)+1e-8f);
    };
    for(int i=0;i<NI;i++)for(int j=0;j<NH;j++)upd(m.a[i][j],g.a[i][j],u.a[i][j],v.a[i][j]);
    for(int i=0;i<NH;i++)for(int j=0;j<NO;j++)upd(m.b[i][j],g.b[i][j],u.b[i][j],v.b[i][j]);
}
int main(int argc,char** argv){
    int epochs=argc>1?std::atoi(argv[1]):28;
    int batch=argc>2?std::atoi(argv[2]):4096;
    if(epochs<=0||batch<=0)return 2;
    auto start=std::chrono::steady_clock::now();
    auto sec=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
    FILE* f=fopen("build/points.bin","rb");assert(f);
    if(fseek(f,0,SEEK_END)||ftell(f)!=9186640L*sizeof(Point))return 2;
    constexpr int n=9186640;
    rewind(f);
    std::vector<Point>a(n);
    if(fread(a.data(),sizeof(Point),n,f)!=size_t(n))return 2;
    fclose(f);
    std::vector<int> perm(n);std::iota(perm.begin(),perm.end(),0);
    std::mt19937 rng(575737);
    Model m{},u{},v{},g{};int t=0;
    for(auto& row:m.a)for(float& q:row)q=(int(rng()%2049)-1024)*.00014f;
    for(int ep=1;ep<=epochs;ep++){
        std::shuffle(perm.begin(),perm.end(),rng);
        double loss=0;
        for(int i=0;i<n;i+=batch){
            int end=std::min(n,i+batch);
            for(int j=i;j<end;j++){
                if(j+20<n)__builtin_prefetch(&a[perm[j+20]]);
                loss+=step<true>(m,g,a[perm[j]]);
            }
            float p=(ep-1+double(i)/n)/epochs;
            float lr=.00008f+.002f*(1+std::cos(p*3.1415926536));
            update(m,g,u,v,lr,end-i,++t);
        }
        printf("epoch=%d train_gain=%.1f elapsed=%.2f\n",ep,loss,sec());fflush(stdout);
        if(ep==1||ep%6==0||ep==epochs){
            for(int bits:{32,8}){
                Model w=m;FILE* out=bits==8?fopen(argc>3?argv[3]:"build/net.bin","wb"):nullptr;
                if(bits==8&&!out)return 3;
                auto quant=[&](auto&mat){
                    float mx=0;for(auto&r:mat)for(auto x:r)mx=std::max(mx,std::abs(x));
                    float scale=mx/127;
                    if(out&&fwrite(&scale,4,1,out)!=1)std::abort();
                    for(auto&r:mat)for(auto& x:r)if(out){
                        int8_t c=std::lround(x/scale);
                        if(fwrite(&c,1,1,out)!=1)std::abort();
                        x=c*scale;
                    }
                    return mx;
                };
                double ma=quant(w.a),mb=quant(w.b);if(out&&fclose(out))return 3;
                double gain=0,grp[128]={};
                for(auto& p:a){double inc=step<false>(w,g,p);gain+=inc;grp[p.group]+=inc;}
                printf("  %d gain=%.1f max=%.3f,%.3f seconds=%.2f\n",bits,gain,ma,mb,sec());
                if(bits==8){for(int i=0;i<128;i++)if(grp[i])printf(" %d:%.0f",i,grp[i]);printf("\n");}
                fflush(stdout);
            }
        }
    }
}
