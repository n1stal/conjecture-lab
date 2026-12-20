// SPDX-License-Identifier: GPL-3.0-only
// Cross-layer covariance dictionary. Input rows stay in their original order.
struct GramBank {
    static constexpr int D=192, L=D*(D-1)/2;
    using Gram=std::array<float,L>;
    Store<Gram,560> past;
    Node more[16],bits[8];
    double cost=0;
    static double dot(const Gram& a,const Gram& b){
        double u[16]={};
        static_assert(L%16==0);
        for(int i=0;i<L;i+=16)for(int j=0;j<16;j++)u[j]+=a[i+j]*b[i+j];
        double sum=0;for(auto v:u)sum+=v;
        return sum;
    }
    static void normalize(Gram& g){
        double scale=std::sqrt(L/std::max(1.e-10,dot(g,g)));
        for(auto&v:g)v*=scale;
    }
    static Gram cross(Matrix x,Matrix y){
        Gram g{};
        int sx[D]={},sy[D]={};
        for(int i=0;i<x.R;i++){
            int q[D],z=0;
            for(int j=0;j<D;j++){
                int v=x.get(i,j);q[j]=y.get(i,j);sx[j]+=v;sy[j]+=q[j];
                for(int k=0;k<j;k++)g[z++]+=q[k]*v;
            }
        }
        int z=0;
        for(int j=0;j<D;j++)for(int k=0;k<j;k++)g[z++]-=float(double(sx[j])*sy[k]/x.R);
        normalize(g);
        return g;
    }
    static Gram gram(Matrix x){return cross(x,x);}
    template<bool E> Gram choose(Code<E> c,Matrix x,const Gram* basis=nullptr,int limit=12){
        Gram pred{},res;
        if(x.D!=D||past.empty())return pred;
        double before=c.bytes();
        float C[D][D]={};
        Gram direction;
        if constexpr(E){
            res=basis?*basis:gram(x);
            int sums[D]={};double energy=0;
            for(int i=0;i<x.R;i++){
                int a[D];for(int j=0;j<D;j++){
                    int y=a[j]=x.get(i,j);energy+=y*y;sums[j]+=y;
                    for(int z=0;z<=j;z++)C[j][z]+=y*a[z];
                }
            }
            for(int j=0;j<D;j++)for(int z=0;z<=j;z++){
                double q=(C[j][z]-double(sums[j])*sums[z]/x.R)/(energy/D);
                C[j][z]=C[z][j]=float(q);
            }
        }
        for(int k=0;k<12;k++){
            double best=0;
            int id=0;
            if constexpr(E){
                for(int h=0;h<int(past.size());h++){
                    double b=dot(past[h],res)/L;
                    if(std::abs(b)>std::abs(best)){best=b;id=h;}
                }
            }
            double benefit=0;
            if constexpr(E){
                int z=0;
                for(int j=0;j<D;j++){
                    float a[D]={};
                    for(int r=0;r<j;r++){
                        float b=past[id][z+r];
                        for(int l=0;l<j;l++)a[l]+=b*C[r][l];
                    }
                    for(int l=0;l<j;l++)direction[z++]=a[l];
                }
                double denom=std::max(.15,dot(direction,past[id])/L);
                benefit=std::abs(best)/std::sqrt(denom);
                best/=denom;
            }
            if(!c.adaptive(k<limit&&benefit>.046&&std::abs(best)>.016,more[k]))break;
            int n=0;while((1u<<n)<past.size())n++;
            id=c.fixed(id,n);
            if(id>=int(past.size()))std::abort();
            int sign=c.fixed(best<0,1)?-1:1;
            int a=std::clamp(int(48*std::abs(best)+.5),1,32)-1,b=0;
            for(int j=4;j>=0;j--)b=2*b+c.adaptive((a>>j)&1,bits[j]);
            float w=sign*(b+1)/48.f;
            for(int j=0;j<L;j++){
                float d=w*past[id][j];
                pred[j]+=d;if constexpr(E)res[j]-=w*direction[j];
            }
        }
        normalize(pred);cost+=c.bytes()-before;return pred;
    }
    void append(Matrix x, Matrix y){
        if(x.D!=D)return;
        past.reserve(560);
        past.push_back(gram(x));
#ifndef WC_COLLECT
        if(y.t.data){
            Gram a=cross(x,y),b=cross(y,x);
            for(int j=0;j<L;j++)a[j]+=b[j];
            normalize(a);
            past.push_back(a);
        }
#endif
    }
};
