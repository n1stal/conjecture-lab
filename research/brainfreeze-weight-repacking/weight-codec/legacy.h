// SPDX-License-Identifier: GPL-3.0-only
// C++ translation and adaptation of Riley Leff's train/repack_bfsga002.py,
// Ivanov / Woelk's weights_compress_v3.py and np2_container.py.
// Modified 2026-12-20 by Codex (OpenAI). Rebuilds the legacy A, M, S streams
// from reconstructed values, template decisions and the original signed betas.
#pragma once
#include "tensors.h"
#include "kernels.h"
namespace wc {
struct Count {
    u16 z=1,o=1;
    void bit(Writer& w,int b,int limit){
        w.binary(std::clamp(2048*z/(z+o),1,2047),b);
        (b?o:z)++;
        if(z+o>limit){z=std::max(1,z/2);o=std::max(1,o/2);}
    }
};
template<class T> void tree(Writer& w,T* a,int nb,int v,int limit=0){
    int i=1;
    for(int k=nb-1;k>=0;k--){
        int b=(v>>k)&1;
        if constexpr(sizeof(T)==2){ // shift-5 tree
            int p=a[i]; w.binary(p,b); a[i]=b?p-(p>>5):p+((2048-p)>>5);
        }else a[i].bit(w,b,limit);
        i=2*i+b;
    }
}
struct HeaderTrace {
    bool active=false;
    Store<u16,65536> decisions;
    size_t ends[NA]{};
    void add(u32 p0,int bit){if(active)decisions.push_back(u16(p0*2+bit));}
    void play(Writer& w,int i)const{
        for(size_t j=i?ends[i-1]:0;j<ends[i];j++) w.binary(decisions[j]>>1,decisions[j]&1);
    }
};
inline HeaderTrace trace;
struct OldWriter {
    Writer a,m,s;
    Count zt,mt[288][8],st[8*33];
    bool filled[77]{};
    Count fhi[76][5*256];
    void aux(const Tensor& t){
        bool f32=t.kind==10;
        int slot=t.kind==8?t.id:t.kind==2?76:75;
        static u16 bf[77][257*256];
        auto& b=bf[slot];
        if(!filled[slot]){std::fill_n(b,257*256,1024);filled[slot]=true;}
        auto& h=fhi[t.id];

        int lb=t.key||t.kind==2?8:f32?5:7;
        for(int i=0;i<t.count();i++){
            int v=t.bf(i),hi=v>>8;
            if(f32) tree(a,&h[std::min(i%t.cols,4)*256],8,hi,255);
            else tree(a,b,8,hi);
            assert(!(v&((1<<(8-lb))-1)));
            tree(a,&b[256+hi*256],lb,(v&255)>>(8-lb));
        }
    }
    void magnitude(const Tensor& t){
        const int R=t.rows,C=t.cols;
        int role=t.id==54?0:t.id==57?1:t.layer>=0?2:3;
        int cs[1024]={},co[1024]={},live[1024];
        for(int i=0;i<R;i++){
            int nonzero=0;
            for(int j=0;j<C;j++) nonzero|=t.q()[i*C+j];
            zt.bit(m,!nonzero,1023);
            live[i]=nonzero!=0;
        }
        u64 total=0,seen=0,n=0;
        for(int i=0;i<R;i++)if(live[i]){
            int rs=0,ro=0;
            for(int j=0;j<C;j++){
                int v=std::abs(t.q()[i*C+j]);
                u64 mean=std::max<u64>(1,(65536*total+64*190054)/(seen+64));
                u64 rr=(65536LL*rs+64*mean)/(j+64);
                u64 cc=(65536LL*cs[j]+64*mean)/(n+64);
                int bucket=std::clamp(int(8*rr*cc/(65536*mean))-8,0,23);
                int odd=ro*64/(j+16)+co[j]*64/(n+16);
                tree(m,mt[3*(24*role+bucket)+(odd>=4)+(odd>=16)],3,4*(v&1)+v/2,2047);
                rs+=v;cs[j]+=v;total+=v;seen++;ro+=v&1;co[j]+=v&1;
            }
            n++;
        }
    }
    void signs(const Tensor& t,const Tensor* peer,const int8_t* beta){
        int R=std::max(t.rows,t.cols),D=std::min(t.rows,t.cols);
        int gram[208*208]={},col[208]={},pc[208]={};
        int x[192*1024],p[192*1024]={};
        for(int i=0;i<R;i++)for(int j=0;j<D;j++){
            int k=t.rows<t.cols?j*R+i:i*D+j;
            x[i*D+j]=t.q()[k];
            if(peer)p[i*D+j]=peer->q()[t.id==57?i*D+j:k];
        }
        auto div=[](int a,int b){return a/b-(a%b<0);};
        auto clip=[](int a){return std::clamp(a,-256,256);};
        for(int r=0;r<R;r+=32){
            int end=std::min(r+32,R),rs[32]={},pr[32]={};
            for(int z=0;z<D;z+=8){
                int z1=std::min(D,z+8);
                for(int i=r;i<end;i++){
                    int sum=0,pair=0;
                    for(int j=z;j<z1;j++){
                        int a=x[i*D+j],b=p[i*D+j];
                        if(!a)continue;
                        int g=dot8(x+i*D,gram+j*D,z);
                        int f=clip(div(8*g,r+64))*beta[0]+clip(div(64*col[j],r+32))*beta[1]
                             +clip(div(64*rs[i-r],z+32))*beta[2]+8*b*beta[3]
                             +clip(b*div(4*pc[j],r+32))*beta[4]
                             +clip(b*div(4*pr[i-r],z+32))*beta[5]+16*beta[6];
                        int pred=std::clamp(div(f*std::abs(a),768),-16,16);
                        st[33*std::abs(a)+pred+16].bit(s,a>0,4095);
                        sum+=a;pair+=a*b;
                    }
                    rs[i-r]+=sum;pr[i-r]+=pair;
                }
            }
            for(int i=r;i<end;i++)for(int j=0;j<D;j++){
                int v=x[i*D+j];
                col[j]+=v;pc[j]+=v*p[i*D+j];
                if(v)axpy8(gram+j*D,x+i*D,v,D);
            }
        }
    }
    void rebuild(const Tensor* seq,const u8* params,const u8* tail,size_t ntail,FILE* out){
        const Tensor* prev[76]={};
        int n=0;
        for(int i=0;i<NA;i++){
            const Tensor& t=seq[i];
            trace.play(a,i);
            if(t.kind==6){
                magnitude(t);
                int id=t.id==57?54:t.id==29?25:t.id==33?29:0;
                const Tensor* peer=id?prev[id]:nullptr;
                if(peer&&peer->count()!=t.count())peer=nullptr;
                signs(t,peer,reinterpret_cast<const int8_t*>(params)+7*n++);
                prev[t.id]=&t;
            }else aux(t);
        }
        a.finish();m.finish();s.finish();assert(n==NQ);
        u32 fields[]={597,NA,u32(a.buf.size()-1),20349,u32(m.buf.size()),u32(s.buf.size())};
        auto send=[out](const void* p,size_t nbytes){if(fwrite(p,1,nbytes,out)!=nbytes)std::abort();};
        send("BFSGA002",8);send(fields,sizeof fields);
        send(a.buf.data()+1,fields[2]);send(m.buf.data(),fields[4]);send(s.buf.data(),fields[5]);
        send(params,NPARAM);send(tail,ntail);
    }
};
}
