// SPDX-License-Identifier: GPL-3.0-only
// This is included in Coeff. Only the encoder uses it. Approximate a
// full conditional likelihood Hessian, then pay the actual prefix cost
// when moving one quantized coefficient at a time.
double price(int j,int symbol)const{
    double cost=0;
    for(int k=9,v=0;k>=0;k--){
        int b=(symbol>>k)&1;
        if(v<8){
            const Node& n=nodes[j][k][v];
            cost+=std::log(double(n.a+n.b)/(b?n.b:n.a));
        }else cost+=.6931471805599453;
        v=v*2+b;
    }
    return cost;
}
static double from_symbol(int symbol,double scale){
    int q=(symbol+1)/2;
    return scale*(symbol&1?-1:1)*q*(q+16)/8192.;
}
static int nearest(double v,double scale){
    int q=std::min(511,int(std::sqrt(64+8192*std::abs(v)/scale)-7.5));
    return q*2-(q&&v<0);
}
Vec refine(const std::vector<Sample>& a,const Vec& optimum,const Vec& strength,double unit)const{
    double H[NF][NF]={};Vec g{},cur{},scale{},old{};
    int idx[]={0,NS,NS+NW,NF};
    for(const Sample& f:a){
        double p[15],sum=f.scores(optimum,p);
        double mu[3]={},mom[3][3]={};
        for(int k=-7;k<=7;k++){
            double z[]={k/3.,k*k/9.,double(std::abs(k)&1)};
            double prob=p[k+7]/sum;
            for(int i=0;i<3;i++){
                double t=z[i]*prob;mu[i]+=t;
                for(int j=0;j<=i;j++)mom[i][j]+=t*z[j];
            }
        }
        double residual[]={mu[0]-f.y/3.,mu[1]-f.y*f.y/9.,mu[2]-(std::abs(f.y)&1)};
        const float* fs[]={f.s,f.w,f.w};
        for(int i=0;i<3;i++){
            int n=idx[i+1]-idx[i];
            for(int r=0;r<n;r++)g[idx[i]+r]+=fs[i][r]*residual[i];
            for(int j=0;j<=i;j++){
                double v=mom[i][j]-mu[i]*mu[j];
                int d=idx[j+1]-idx[j];
                for(int r=0;r<n;r++)if(fs[i][r]){
                    double factor=fs[i][r]*v;
                    double* h=H[idx[i]+r]+idx[j];
                    for(int s=0;s<d;s++)h[s]+=factor*fs[j][s];
                }
            }
        }
    }
    for(int j=0;j<NF;j++){
        for(int k=0;k<j;k++)H[k][j]=H[j][k];
        scale[j]=unit*(j>=NS+NW?6:1);
        H[j][j]+=j>=NS+NW?.3:4;
        old[j]=cur[j]=strength[j]<7.5?0:from_symbol(nearest(optimum[j],scale[j]),scale[j]);
    }
    auto shift=[&](int j,double delta){for(int k=0;k<NF;k++)g[k]+=H[j][k]*delta;};
    for(int j=0;j<NF;j++)shift(j,cur[j]-optimum[j]);
    for(int pass=0;pass<15;pass++){
        int changes=0;
        for(int k=0;k<NF;k++){
            int j=pass&1?NF-1-k:k;
            double m=cur[j]-g[j]/H[j][j];
            int b=nearest(m,scale[j]);double best=1.e30,x=0;
            auto test=[&](int symbol){
                double z=from_symbol(symbol,scale[j]);
                double loss=.5*H[j][j]*(z-m)*(z-m);
                if(loss>=best)return;
                loss+=price(j,symbol);
                if(loss<best){best=loss;x=z;}
            };
            for(int u=0;u<5;u++)test(u);
            test(nearest(cur[j],scale[j]));
            for(int u=std::max(0,b-10);u<=std::min(1022,b+10);u++)test(u);
            if(x!=cur[j]){shift(j,x-cur[j]);cur[j]=x;changes++;}
        }
        if(!changes)break;
    }
    auto cost=[&](const Vec& b){
        double loss=0;
        for(int k=0;k<NF;k++)loss+=price(k,nearest(b[k],scale[k]));
        for(const auto& f:a){
            double p[15];double sum=f.scores(b,p);
            loss+=std::log(sum/p[7+f.y]);
        }
        return loss;
    };
    return cost(cur)<cost(old)?cur:old;
}
