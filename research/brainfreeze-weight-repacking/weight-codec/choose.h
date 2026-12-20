// SPDX-License-Identifier: GPL-3.0-only
// Encoder-only choice of a covariance model, with trial commands charged
// under the same prefix counts that the real model would use.
inline void choose_prior(GramBank& bank,Code<true> c,Predictor& gen,
                         std::vector<Sample>& a,GramBank::Gram& prior){
    using Gram=GramBank::Gram;
    Matrix x=gen.x;
    if(x.D!=192||bank.past.empty())return;
    Vec strength{};
    Vec base=optimize(a,strength);
    Gram raw=GramBank::gram(x),r{},w{};
    struct Prices {float g,h;};
    std::vector<Prices> work;
    work.reserve(a.size());
    bool have=gen.p[0].t.data;
    for(auto& f:a){
        double p[15],sum=f.scores(base,p),expect=0,square=0;
        for(int j=0;j<15;j++){
            expect+=(j-7)*p[j]/sum;
            square+=(j-7)*(j-7)*p[j]/sum;
        }
        float weight=f.y-expect;
        int off=f.col*(f.col-1)/2;
        for(int k=0;k<f.col;k++){
            r[off+k]+=weight*x.get(f.row,k);
            if(have)w[off+k]+=weight*gen.p[0].get(f.row,k);
        }
        work.push_back({weight,float(square-expect*expect)});
    }
    GramBank::normalize(r);
    if(have)GramBank::normalize(w);
    auto evaluate=[&](const Gram& g,bool apply){
        double aa=10,bb=10,ab=0,ga=0,gb=0;
        int i=0;
        for(auto& f:a){
            const float* t=g.data()+f.col*(f.col-1)/2;
            double m=0,n=0;
            for(int k=0;k<f.col;k++){
                m+=t[k]*x.get(f.row,k);
                if(have)n+=t[k]*gen.p[0].get(f.row,k);
            }
            m=clamp(m/30);n=clamp(n/30);
            if(apply){f.s[16]=m;f.s[23]=n;continue;}
            const Prices& p=work[i++];
            ga+=p.g*m;gb+=p.g*n;
            aa+=p.h*m*m;bb+=p.h*n*n;ab+=p.h*m*n;
        }
        return .5*(ga*ga*bb+gb*gb*aa-2*ga*gb*ab)/(aa*bb-ab*ab);
    };
    Node more[16],bits[8];
    double before=bank.cost;
    std::memcpy(more,bank.more,sizeof more);std::memcpy(bits,bank.bits,sizeof bits);
    double best=-1.e12;
    int winner=0;
    int count=have?7:4;
    int limit[]={12,12,12,0,12,12,12};
    auto residual=[&](int i){
        Gram g;
        for(int k=0;k<GramBank::L;k++)
            g[k]=i==0?raw[k]:i==1?r[k]:i==2?r[k]+raw[k]*.5f:i==4?w[k]:i==5?r[k]+w[k]:r[k]-w[k];
        GramBank::normalize(g);return g;
    };
    for(int i=0;i<count;i++){
        Writer dry;
        Code<true> trial{&dry,nullptr};
        Gram basis=residual(i);
        Gram pred=bank.choose(trial,x,&basis,limit[i]);
        double value=evaluate(pred,false)-trial.bytes()*5.545177444479562;
        std::memcpy(bank.more,more,sizeof more);std::memcpy(bank.bits,bits,sizeof bits);
        bank.cost=before;
        if(value>best){best=value;winner=i;}
    }
    Gram basis=residual(winner);
    prior=bank.choose(c,x,&basis,limit[winner]);
    evaluate(prior,true);
    std::fprintf(stderr,"choice %d %d %d %.3f\n",x.t.id,x.t.layer,winner,best);
}
