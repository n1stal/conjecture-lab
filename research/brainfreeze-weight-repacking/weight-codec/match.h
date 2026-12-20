// SPDX-License-Identifier: GPL-3.0-only
// Sparse reference rows for down projections and residual-stream features.
struct Match {
    static constexpr int MAX=4;double tilt[MAX][192]={};
    int lev[MAX]={},count=0;
    static double rho(int k){return .35+.075*k;}
    static double moments(const double* p,double total,double& mean){
        double m=0,q=0;
        for(int j=0;j<15;j++){m+=(j-7)*p[j];q+=(j-7)*(j-7)*p[j];}
        mean=m/total;return 1/std::sqrt(std::max(2.,q/total-mean*mean));
    }
    static double adjust(double* p,double tot,int level,double source){
        double mu,r=rho(level),inv=moments(p,tot,mu);tot=0;
        for(int j=0;j<15;j++){
            double z=(j-7-mu)*inv;
            p[j]*=ex(r*z*(source-.5*r*z)/(1-r*r));
            tot+=p[j];
        }
        return tot;
    }
};
