// SPDX-License-Identifier: GPL-3.0-only
#pragma once
#include "code.h"
#include "kernels.h"
#include "fit.h"
#include "calibrate.h"
#include "tensors.h"
namespace wc {
inline double clamp(double a,double b=5){return std::clamp(a,-b,b);}
inline double ex(double a){
    // base-2 reduction and fifth-order polynomial on [-ln(2)/2,ln(2)/2]
    a=clamp(a,56);
    int k=int(a*1.4426950408889634+128.5)-128;
    double x=a-k*0.6931471805599453;
    uint64_t bits=uint64_t(k+1023)<<52;
    double f; std::memcpy(&f,&bits,sizeof f);
    return f*(1+x*(1+x*(.5+x*(1./6+x*(1./24+x/120)))));
}
// The optional training pass uses the smaller feature set on which the
// calibration model was fitted. The main encoder and both decoders agree.
#ifdef WC_COLLECT
constexpr int KERNELS=8;
#else
constexpr int KERNELS=16;
#endif
constexpr int NS=24+3*KERNELS,NW=13,NF=NS+2*NW;
using Vec=DVec<NF>;
#include "match.h"
struct Sample{
    float s[NS],w[NW],prior[8];
    int y,group,row,col;
    // Use the same feature sums for the base distribution and calibration.
    double scores_base(const Vec& beta,double* p,double& u,double& v,double& l)const{
        u=v=l=0;
        for(int j=0;j<NS;j++)u+=s[j]*beta[j];
        for(int j=0;j<NW;j++){v+=w[j]*beta[NS+j];l+=w[j]*beta[NS+NW+j];}
        double signed_tilt=u/3,width_tilt=v/9;
        // The odd and even sublattices have different occupancies.
        double sum=p[7]=prior[0]*2;
        for(int m=1;m<=7;m++){
            double b=m*m*width_tilt+((m&1)?l:0.);
            p[7-m]=prior[m]*ex(b-m*signed_tilt);
            p[7+m]=prior[m]*ex(b+m*signed_tilt);
            sum+=p[7-m]+p[7+m];
        }
        return sum;
    }
    double probs(const Vec& beta,double* p)const{
        double u,v,l;
        return scores_base(beta,p,u,v,l);
    }
    double scores(const Vec& beta,double* p)const{
        double u,v,l;
        double tot=scores_base(beta,p,u,v,l);
#ifdef WC_COLLECT
        record(s,w,u,v,l,p,tot,y,group);
#else
        int8_t features[NI];float correction[NO]={};
        int flip=flip_inputs(s,w,u,v,l,p,tot,group,features);
        net.run(features,correction);tot=0;
        for(int j=0;j<15;j++){p[j]*=ex(correction[7+(j-7)*flip]);tot+=p[j];}
#endif
        return tot;
    }
    template<bool E> int transmit(Code<E> c,const Vec& beta,const Match& match)const{
        double p[15],tot=scores(beta,p);
        for(int i=0;i<match.count;i++)tot=Match::adjust(p,tot,match.lev[i],match.tilt[i][col]);
        double mult=8388608/tot;
        u32 freq[15],total=0;
        for(int j=0;j<15;j++){
            freq[j]=u32(p[j]*mult+0.5)+1;total+=freq[j];
        }
        return c.sym(y+7,freq,15,total)-7;
    }
};
inline Vec optimize(const std::vector<Sample>& a,Vec& strength){
    Vec diag{},ridge{};
    for(int j=0;j<NF;j++){
        bool odd=j>=NS+NW;
        ridge[j]=diag[j]=odd?.75:12;
    }
    double odd=0;
    for(const auto& f:a)odd+=std::abs(f.y)&1;
    odd=(odd+10)/(a.size()+200);
    for(const auto& f:a){
        for(int j=0;j<NS;j++)diag[j]+=f.s[j]*f.s[j];
        for(int j=0;j<NW;j++){
            double u=f.w[j]*f.w[j];
            diag[NS+j]+=u*1.5;diag[NS+NW+j]+=u*odd;
        }
    }
    auto loss=[&](const Vec& b,Vec& g){
        double cost=0;
        for(int j=0;j<NF;j++){g[j]=ridge[j]*b[j];cost+=.5*g[j]*b[j];}
        for(const auto& f:a){
            double p[15],z=f.probs(b,p),mu=0,m2=0,od=0;
            cost+=std::log(z/p[7+f.y]);
            for(int m=1;m<=7;m++){
                double pair=p[7+m]+p[7-m];
                mu+=m*(p[7+m]-p[7-m]);m2+=m*m*pair;if(m&1)od+=pair;
            }
            double du=(mu/z-f.y)/3,dv=(m2/z-f.y*f.y)/9,dl=od/z-(std::abs(f.y)&1);
            for(int j=0;j<NS;j++)g[j]+=du*f.s[j];
            for(int j=0;j<NW;j++){ g[NS+j]+=dv*f.w[j];g[NS+NW+j]+=dl*f.w[j]; }
        }
        return cost;
    };
    constexpr int steps=36;
    Vec beta=fit<NF>(diag,loss,steps);
    for(int j=0;j<NF;j++)strength[j]=beta[j]*beta[j]*diag[j];
    return beta;
}
struct Matrix {
    Tensor t,scale;
    int offset,R,D;
    bool transpose;
    const int* order=nullptr;
    int rowid(int i)const{return (order?order[i]:i)+offset;}
    int idx(int i,int j)const{return transpose?j*t.cols+rowid(i):rowid(i)*t.cols+j;}
    int get(int i,int j)const{return t.data?t.q()[idx(i,j)]:0;}
    void set(int i,int j,int y)const{t.q()[idx(i,j)]=int8_t(y);}
    double center=0,dev=1;
    void norm(){
        if(!scale.data)return;
        double sum=0,q=0;int n=0;
        for(int i=0;i<t.rows;i++){
            int v=scale.bf(i)&32767;
            if(v<14000)continue;
            sum+=v;q+=v*v;n++;
        }
        if(n){center=sum/n;dev=std::sqrt(std::max(16.,q/n-center*center));}
    }
    double sc(int i,int j)const{
        return scale.data?clamp(((scale.bf(transpose?j:rowid(i))&32767)-center)/dev,3):0;
    }
};
#include "moments.h"
#include "bank.h"
#include "neighbors.h"
struct Running {
    int sum=0,ma=0,odd=0,dot[3]{},pow[3]{};
    void add(int v,int* p){
        sum+=v;ma+=std::abs(v);odd+=std::abs(v)&1;
        for(int k=0;k<3;k++){dot[k]+=v*p[k];pow[k]+=p[k]*p[k];}
    }
};
struct Predictor {
    Matrix x,p[3];
    Tensor* lookup;
    bool* active;
    const float* prior;
    Matrix* by;
    const Vec* decoded=nullptr;
    template<class Next> void walk(Next next){
        int R=x.R,D=x.D;
        int gram[208][208]={},gpx[208][208]={},gxp[208][208]={},gpp[208][208]={};
        Running col[208]{};
        bool have=p[0].t.data;
        int freq[8]={26,1,39,1,19,1,12,2},cnt=101,mag=248,odd=5;
        Moments moments;
        moments.start(x,by,p[0],decoded);
        int n=0;
        double pm=0,po=0;
        for(int i=0;i<R;i++)for(int j=0;j<D;j++){
            int m=std::abs(p[0].get(i,j));
            pm+=m;po+=m&1;
        }
        pm/=R*D;po/=R*D;
        for(int i=0;i<R;i++){
            if(!x.transpose&&!active[x.rowid(i)])continue;
            int hist[208]={},pp[208]={},len=0;Running row;
            moments.beginRow(i);
            if(have)for(int j=0;j<D;j++)pp[j]=p[0].get(i,j);
            double rm=0,ro=0,conv=0;
            for(int j=0;j<D;j++){int m=std::abs(p[0].get(i,j));rm+=m;ro+=m&1;}
            rm=clamp((rm/D-pm)*4);ro=clamp((ro/D-po)*40);
            if(x.t.layer>=0&&x.t.layer%4!=3){
                int id=x.t.id;
                auto bv=[&](int role,int j){uint32_t val=uint32_t(lookup[role].bf(x.rowid(i)*4+j))<<16;
                    float z;std::memcpy(&z,&val,4);return z;};
                if(id==29)for(int j=0;j<4;j++)conv+=bv(28,j)*bv(32,j)*80;
                if(id==51)conv=bv(36,3)*10;
                conv=clamp(conv);
            }
            for(int j=0;j<D;j++){
                if(x.transpose&&!active[j])continue;
                int a[3];for(int k=0;k<3;k++)a[k]=p[k].get(i,j);
                double b=a[0]/3.;
                int g=dot8(hist,gram[j],D);
                double m=double(mag)/cnt,o=double(odd)/cnt;
                double rw=clamp((row.ma-len*m)*8/(len+48));
                double cw=clamp((col[j].ma-n*m)*8/(n+48));
                Sample f{};
                if(D==192){
                    double proj=0;const float* gr=prior+j*(j-1)/2;
                    for(int z=0;z<j;z++)proj+=hist[z]*gr[z];
                    f.s[16]=clamp(proj/30);
                    if(have){
                        double z=0;
                        for(int k=0;k<j;k++)z+=pp[k]*gr[k];
                        f.s[23]=clamp(z/30);
                    }
                }
                f.y=x.get(i,j);f.row=i;f.col=j;f.group=x.t.id+64*(x.t.layer%4==3&&x.t.id<54);
                for(int k=0;k<8;k++)f.prior[k]=freq[k];
                auto s=f.s;auto w=f.w;
                if(have){
                    int px=dot8(pp,gpx[j],D),xp=dot8(pp,gxp[j],D),pq=dot8(pp,gram[j],D);
                    int xx=dot8(hist,gpx[j],D),xy=dot8(hist,gxp[j],D),ppx=dot8(hist,gpp[j],D);
                    double scale=1./(24.*(n+128));
                    s[17]=clamp(px*scale);s[18]=clamp(xp*scale);s[19]=clamp(pq*scale);
                    s[20]=clamp(xx*scale);s[21]=clamp(xy*scale);s[22]=clamp(ppx*scale);
                }
                s[0]=1;s[1]=clamp(6.*col[j].sum/(n+48));s[2]=clamp(6.*row.sum/(len+48));
                s[3]=clamp(g/(24.*(n+128)));
                for(int k=0;k<3;k++){
                    s[4+k]=a[k]/3.;
                    s[7+k]=clamp(a[k]*2.*row.dot[k]/(row.pow[k]+200));
                }
                s[10]=clamp(a[0]*2.*col[j].dot[0]/(col[j].pow[0]+300));
                s[11]=clamp(b*p[0].sc(i,j));s[12]=clamp(b*rm);
                s[13]=clamp(b*conv);
                s[14]=clamp(b*rw);s[15]=clamp(b*ro);
                w[12]=1;w[0]=x.sc(i,j);w[1]=p[0].sc(i,j);
                w[2]=rw;w[3]=cw;
                w[4]=clamp((row.odd-len*o)*80/(len+80));
                w[5]=clamp((col[j].odd-n*o)*80/(n+80));
                w[6]=rm;w[7]=ro;
                if(p[0].t.data)w[8]=(a[0]*a[0]-10)/10.;
                if(p[1].t.data)w[9]=(a[1]*a[1]-10)/10.;
                w[10]=a[0]*a[1]/10.;w[11]=clamp(s[7]*s[7]);
                moments.features(j,s+24);
                int y=next(f);
                moments.update(j,y);
                x.set(i,j,y);hist[j]=y;len++;
                row.add(y,a);col[j].add(y,a);
                freq[std::abs(y)]++;cnt++;mag+=std::abs(y);odd+=std::abs(y)&1;
            }
            for(int j=0;j<D;j++){
                axpy8(gram[j],hist,hist[j],D);
                if(have){
                    axpy8(gpx[j],pp,hist[j],D);
                    axpy8(gxp[j],hist,pp[j],D);
                    axpy8(gpp[j],pp,pp[j],D);
                    gram[j][j]=gpx[j][j]=gxp[j][j]=gpp[j][j]=0;
                }
            }
            moments.addRow(i,hist);
            n++;
        }
    }
};
#ifndef WC_COLLECT
#include "choose.h"
#endif
struct Coeff {
#ifndef WC_COLLECT
#include "refine.h"
#endif
    Node nodes[NF][10][8];
    template<bool E> Vec transmit(Code<E> c,const Vec& b,double unit=1){
        Vec out{};
        for(int j=0;j<NF;j++){
            double scale=(j>=NS+NW?6:1)*unit;
            int z=std::min(511,int(std::sqrt(64+8192*std::abs(b[j])/scale)-7.5));
            int symbol=z*2-(z&&b[j]<0),v=0;
            for(int bit=9;bit>=0;bit--){
                int t=(symbol>>bit)&1;
                v=2*v+(v<8?c.adaptive(t,nodes[j][bit][v]):c.fixed(t,1));
            }
            z=(v+1)/2;
            out[j]=scale*(v&1?-1:1)*z*(z+16)/8192.;
        }
        return out;
    }
};
template<bool E> void weights(Code<E> c,Tensor* ts){
    GramBank bank;Neighbors neighbors;
#ifndef WC_COLLECT
    net.load(c);
#endif
    Coeff model;Node live[76][2];
    Tensor lookup[76]={};
    Matrix by[78]={};
    double coeff=0,matrix=0,zero=0;
#if !defined(WC_ORDER_FIT) && !defined(WC_COLLECT)
    FILE* orders=nullptr;
    double traversal=0;
    if constexpr(E){orders=std::fopen("build/orders.bin","rb");if(!orders)std::abort();}
#endif
    for(int k=0;k<NA;k++){
        Tensor t=ts[k];int id=t.id;
        lookup[id]=t;
        if(k==0||ts[k-1].layer!=t.layer) for(int j=k;j<NA&&ts[j].layer==t.layer;j++) lookup[ts[j].id]=ts[j];
        if(t.kind!=6)continue;
        bool mqa=t.layer>=0&&t.layer%4==3;
        bool tr=(t.cols!=192&&t.rows==192)||(id==51)||(t.rows<t.cols&&t.cols!=192);
        int R=tr?t.cols:t.rows,D=tr?t.rows:t.cols;
        int parts=(id==25||id==51||(!mqa&&(id==29||id==33)))?3:1;
        Tensor sc=k+1<NA?ts[k+1]:Tensor{};
        bool active[1024]={};
        double start=c.bytes();
        for(int i=0;i<t.rows;i++){
            int v=0;if constexpr(E)for(int j=0;j<t.cols;j++)v|=t.q()[i*t.cols+j];
            active[i]=c.adaptive(v!=0,live[id][sc.data&&(sc.bf(i)&32767)<14000]);
        }
        zero+=c.bytes()-start;
        Matrix prev[3]{};
        for(int part=0;part<parts;part++){
            int size=R/parts;
            Matrix x{t,sc,part*size,size,D,tr};x.norm();
            GramBank::Gram prior{};
#if defined(WC_COLLECT) || defined(WC_ORDER_FIT)
            prior=bank.choose(c,x);
#endif
            Predictor gen{x,{},lookup,active,prior.data(),by};
            if(id==57)gen.p[0]=by[54];
            if(id==29){for(int j=0;j<(mqa?3:1);j++){gen.p[j]=by[25];gen.p[j].offset=64*j;}}
            if(id==33)gen.p[0]=by[29];
            if(id==51)gen.p[0]=by[33];
            if(id==40||id==47)gen.p[0]=by[id-3];
            if(!mqa&&parts>1&&gen.p[0].t.data)gen.p[0].offset=part*size;
            if(part&&mqa){
                for(int j=0;j<part;j++)gen.p[j]=prev[part-j-1];
                if(id==51)gen.p[part]=by[33];
            }
            for(auto& p:gen.p)if(p.t.data)assert(x.D==p.D&&x.R==p.R);
#ifndef WC_COLLECT
            // A two-bit field selects identity, reversal or one of two
            // Fisher-Yates orders. It changes traversal, never stored row IDs.
            unsigned seed=0;
#ifdef WC_ORDER_FIT
            const char* setting=std::getenv("ROW_ORDER");
            if(!setting||setting[0]<'0'||setting[0]>'3'||setting[1])std::abort();
            seed=setting[0]-'0';
#else
            if constexpr(E)seed=std::fgetc(orders);
            double at=c.bytes();
            // The real stream sends the traversal before the covariance
            // commands. The encoder chooses those after its provisional walk.
            seed=c.fixed(seed,2);
            if constexpr(!E)prior=bank.choose(c,x);
            traversal+=c.bytes()-at;
#endif
            int order[1024];
            assert(size<=1024);
            for(int i=0;i<size;i++)order[i]=seed==1?size-1-i:i;
            if(seed>1)for(int i=1;i<size;i++){
                seed=seed*1664525u+1013904223u;
                int j=(uint64_t(seed)*(i+1))>>32;
                std::swap(order[i],order[j]);
            }
            gen.x.order=order;
            for(auto& q:gen.p)q.order=order;
#endif
            std::vector<Sample> samples;
            Vec b{};
            if constexpr(E){
                samples.reserve(x.R*x.D);
                gen.walk([&](Sample& f){samples.push_back(f);return f.y;});
                Vec strength{};
#if !defined(WC_COLLECT) && !defined(WC_ORDER_FIT)
                choose_prior(bank,c,gen,samples,prior);
#endif
                b=optimize(samples,strength);
#if defined(WC_COLLECT) || defined(WC_ORDER_FIT)
                for(int j=0;j<NF;j++)if(strength[j]<7.5)b[j]=0;
#else
                b=model.refine(samples,b,strength,std::sqrt(196608./(R*D/parts)));
#endif
            }
            double begin=c.bytes();
            auto beta=model.transmit(c,b,std::sqrt(196608./(R*D/parts)));
            double bits=c.bytes();
            Match match;
#if !defined(WC_COLLECT) && !defined(WC_ORDER_FIT)
            // The sparse dictionary must follow the same logical order as
            // gen.walk. Using the physical x here would expose future rows.
            neighbors.begin<E>(gen.x);
            bool full=D==192&&(!tr||std::all_of(active,active+t.rows,[](bool v){return v;}));
#endif
            if constexpr(!E)gen.decoded=&beta;
            auto emit=[&](Sample& f){
#if !defined(WC_COLLECT) && !defined(WC_ORDER_FIT)
                if(full&&f.col==0)match=neighbors.select(c,f.row,f.group,&f,beta);
#endif
                return f.transmit(c,beta,match);
            };
            if constexpr(E){for(auto&f:samples)emit(f);}
            else gen.walk(emit);
            if constexpr(E){
                coeff+=bits-begin;matrix+=c.bytes()-bits;
                std::fprintf(stderr,"mat %3d %2d %2d %d %8.1f %5.1f",k,id,t.layer,part,c.bytes()-bits,bits-begin);
                for(double u:beta)std::fprintf(stderr," %.4f",u);
                std::fprintf(stderr,"\n");
            }
            bank.append(gen.x,gen.p[0]);
            if(id==57){
                // Slots 72..77 keep older down projections for nonlinear prediction.
                for(int h=77;h>72;h--)by[h]=by[h-1];
                by[72]=by[57];
            }
            prev[part]=x;if(!part)by[id]=x;
        }
    }
#if !defined(WC_ORDER_FIT) && !defined(WC_COLLECT)
    if constexpr(E){
        if(std::fgetc(orders)!=EOF||std::ferror(orders))std::abort();
        std::fclose(orders);
        std::fprintf(stderr,"row_order %.1f\n",traversal);
    }
#endif
    if constexpr(E)std::fprintf(stderr,"matches %d bytes %.1f estimated_gain %.1f\n",neighbors.chosen,neighbors.bits,neighbors.rawgain);
    if constexpr(E)std::fprintf(stderr,"coeff %.1f matrix %.1f zero %.1f bank %.1f\n",coeff,matrix,zero,bank.cost);
}
}
