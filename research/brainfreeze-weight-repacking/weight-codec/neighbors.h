// SPDX-License-Identifier: GPL-3.0-only
// Sparse reference rows for down projections and residual-stream features.
struct Neighbors {
    struct Entry {
        const int8_t* addr;
        int stride;
        int at(int j)const{return addr[j*stride];}
        double scale()const{int e=0;for(int j=0;j<192;j++)e+=at(j)*at(j);return std::sqrt(192./std::max(1,e));}
    };
    template<int K> struct Histogram{
        u32 h[K],n=K;
        Histogram(){std::fill_n(h,K,1);}
        double price(int k)const{return std::log2(double(n)/h[k]);}
        template<bool E> int code(Code<E> c,int t){int q=c.sym(t,h,K,n);h[q]+=2;n+=2;return q;}
    };
    struct alignas(32) Unit {int16_t q[192];float inv;};
    Store<Entry,50000> refs;
    Store<Unit,50000> units;
    Node present[256],sg[128];
    Histogram<16> bucket[128];
    Histogram<8> strength;
    int first=0,chosen=0;
    double bits=0,rawgain=0;
    template<bool E> void begin(Matrix x){
        if(x.D!=192)return;
        if(!refs.capacity()){refs.reserve(50000);if constexpr(E)units.reserve(50000);}
        first=int(refs.size());
        for(int i=0;i<x.R;i++){
            Entry e{x.t.q()+x.idx(i,0),x.transpose?x.t.cols:1};
            refs.push_back(e);
            if constexpr(E){
                Unit u{};u.inv=e.scale();for(int j=0;j<192;j++)u.q[j]=e.at(j);units.push_back(u);
            }
        }
    }
    template<bool E> Match select(Code<E> c,int row,int group,const Sample* data,const Vec& beta){
        int n=first+row;
        Match match;
        if(!n)return match;
        double costBefore=c.bytes();
        double base[192][15],tot[192];
        if constexpr(E)for(int j=0;j<192;j++){
            assert(data[j].row==row&&data[j].col==j);
            // Logical traversal must agree with the reference dictionary.
            // Otherwise a reordered encoder could see an undelivered row.
            assert(refs[n].at(j)==data[j].y);
            tot[j]=data[j].scores(beta,base[j]);
        }
        for(int pass=0;pass<Match::MAX;pass++){
            Node& model=present[group+(pass?128:0)];
            auto& length=bucket[group];
            int bestlev=-1,index=0,sgn=0;
            if constexpr(E){
                int16_t err[192]={};
                double loss=0;
                for(int j=0;j<192;j++){
                    double mu,inv=Match::moments(base[j],tot[j],mu);
                    err[j]=int16_t(clamp((data[j].y-mu)*inv,5)*512);
                    loss+=std::log2(tot[j]/base[j][7+data[j].y]);
                }
                double best=0,bestGain=0;
                for(int k=0;k<n;k++){
                    const auto& u=units[k];
                    int dot=0;
                    for(int j=0;j<192;j++)dot+=err[j]*u.q[j];
                    double link=dot*u.inv/(512*192.);
                    if(std::abs(link)<.31)continue;
                    int width=31-__builtin_clz(n-k);
                    double cost=std::log2(double(model.a)/model.b)+length.price(width)+width
                               +std::log2(double(sg[group].a+sg[group].b)/(link<0?sg[group].b:sg[group].a));
                    int initial=std::clamp(int((std::abs(link)-.35)/.075+.5),0,7);
                    double mult=(link<0?-1:1)*refs[k].scale();
                    for(int l=std::max(0,initial-2);l<=std::min(7,initial+2);l++){
                        double used=0;
                        for(int j=0;j<192;j++){
                            double p[15];std::memcpy(p,base[j],sizeof p);
                            double t=Match::adjust(p,tot[j],l,u.q[j]*mult);
                            used+=std::log2(t/p[7+data[j].y]);
                        }
                        double delta=loss-used-cost-strength.price(l);
                        if(delta>best){best=delta;bestlev=l;index=k;sgn=link<0;bestGain=loss-used;}
                    }
                }
                rawgain+=bestGain/8;
                if(bestlev>=0)std::fprintf(stderr,"ref %d %d %d %d %d %d %.3f %d\n",first,row,group,index,sgn,bestlev,bestGain,pass);
            }
            if(!c.adaptive(bestlev>=0,model))break;
            int width=length.code(c,31-__builtin_clz(n-index));
            int dist=(1<<width)+c.fixed(n-index-(1<<width),width);
            index=n-dist;
            if(index<0||index>=n)std::abort();
            sgn=c.adaptive(sgn,sg[group]);
            match.lev[pass]=strength.code(c,bestlev);
            double scale=(sgn?-1:1)*refs[index].scale();
            for(int j=0;j<192;j++){
                match.tilt[pass][j]=scale*refs[index].at(j);
                if constexpr(E)tot[j]=Match::adjust(base[j],tot[j],match.lev[pass],match.tilt[pass][j]);
            }
            ++chosen;match.count++;
        }
        bits+=c.bytes()-costBefore;
        return match;
    }
};
