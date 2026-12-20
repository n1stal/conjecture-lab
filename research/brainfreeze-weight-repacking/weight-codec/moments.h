// SPDX-License-Identifier: GPL-3.0-only
// Hermite projections on previously decoded residual-stream directions.
struct Moments {
    using Lane=float __attribute__((vector_size(32)));
    static constexpr int K=KERNELS, MAXV=1280;
    static inline Lane sources[192][MAXV];
    // Materialize the already-known partner once for fast row dot products.
    static inline int peers[1024][192];
    Lane dots[MAXV],peer_dot[128];
    int low[K],high[K],count;
    bool enabled=false,paired=false,self=false;
    float norm=0;
    int seen=0;
    static float factor(int energy){
        return float(std::sqrt(1920./(.8*energy+.2*1920)));
    }
    void start(Matrix x,Matrix* by,Matrix peer,const Vec* beta){
        enabled=x.D==192;if(!enabled)return;
        auto needed=[&](int t){
            int k=24+3*t;
            return !beta||(*beta)[k]!=0||(*beta)[k+1]!=0||(*beta)[k+2]!=0;
        };
        self=needed(K-2);paired=peer.t.data&&needed(K-1);
        if(paired)for(int i=0;i<x.R;i++)for(int j=0;j<192;j++)peers[i][j]=peer.get(i,j);
        count=0;
        constexpr int source[]={57,51,0,72,73,54,25,29,33,20,37,40,44,47};
        for(int t=0;t<K-2;t++){
            low[t]=count;
            // The value projection benefits from older down directions.
            Matrix v=by[t>=10&&x.t.id==33?t+64:source[t]];
            if(needed(t)&&v.t.data){
                assert(v.D==192&&v.offset==0);
                int r=v.transpose?v.t.cols:v.t.rows;
                // Earlier heads of this matrix are available up to x.offset.
                if(v.t.data==x.t.data)r=K==8?0:x.offset;
                assert(r%8==0&&count+r/8<=MAXV);
                for(int i=0;i<r;i++){
                    int energy=0;
                    for(int j=0;j<192;j++){int a=v.get(i,j);energy+=a*a;}
                    float gain=factor(energy);
                    for(int j=0;j<192;j++)sources[j][count+i/8][i%8]=gain*v.get(i,j);
                }
                count+=r/8;
            }
            high[t]=count;
        }
        low[K-2]=low[K-1]=count;
        int back=(x.R+7)/8;
        assert(count+back<=MAXV);
        for(int j=0;j<192;j++)std::memset(sources[j]+count,0,back*sizeof(Lane));
    }
    void beginRow(int i){
        if(!enabled)return;
        high[K-2]=count+(self?(i+7)/8:0);
        high[K-1]=count+(paired?(i+7)/8:0);
        std::memset(dots,0,high[K-2]*sizeof(Lane));
        std::memset(peer_dot,0,(high[K-1]-count)*sizeof(Lane));
        norm=0;seen=0;
        if(paired){
            for(int k=0;k<i;k++)
                peer_dot[k/8][k%8]=dot8(peers[i],peers[k],192)/(10*std::sqrt(192.));
        }
    }
#if defined(WC_HOT)
    __attribute__((optimize("O2,no-unroll-loops,no-tree-slp-vectorize")))
#endif
    void features(int j,float* out){
        if(!enabled)return;
        float coef=1.f/std::sqrt(800.+10*(.75*norm+2.5*seen));
        for(int t=0;t<K;t++){
            int n=high[t]-low[t];if(!n)continue;
            Lane a{},b{},c{};
            for(int k=low[t];k<high[t];k++){
                Lane z=t==K-1?peer_dot[k-count]:dots[k]*coef;
                Lane x=sources[j][k],z2=z*z;
                a+=x*(z2-1.f);
                b+=x*z*(z2-3.f);
                c+=x*z*((z2-10.f)*z2+15.f);

            }
            double q=0,r=0,h=0;
            for(int k=0;k<8;k++){q+=a[k];r+=b[k];h+=c[k];}
            double inv=1./(6*std::sqrt(8*n+16.));
            out[3*t]=clamp(q*inv);out[3*t+1]=clamp(r*inv);out[3*t+2]=clamp(h*inv*.14);

        }
    }
#if defined(WC_HOT)
    __attribute__((optimize("O2,no-unroll-loops,no-tree-slp-vectorize")))
#endif
    void update(int j,int y){
        if(!enabled)return;
        for(int k=0;k<high[K-2];k++)dots[k]+=sources[j][k]*float(y);
        norm+=y*y;seen++;
    }
    void addRow(int i,const int* a){
        if(!enabled)return;
        float gain=factor(int(norm));
        for(int j=0;j<192;j++)sources[j][count+i/8][i%8]=a[j]*gain;
    }
};
