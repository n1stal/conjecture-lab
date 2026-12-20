// SPDX-License-Identifier: GPL-3.0-only
// Encoder-only penalized BFGS with per-variable diagonal preconditioning.
#pragma once
#include <array>
#include <cmath>
#include <cstdlib>
#include <algorithm>
namespace wc {
template<int N> using DVec=std::array<double,N>;
template<int N,class Loss> DVec<N> fit(const DVec<N>& diag,Loss loss,int steps){
    using V=DVec<N>;
    V x{},g{},p{},s{},y{},hy{},trial{},gt{};
    std::array<V,N> H{};
    for(int k=0;k<N;k++)H[k][k]=1/diag[k];
    auto dot=[](const V& a,const V& b){double s=0; for(int j=0;j<N;j++)s+=a[j]*b[j]; return s;};
    double fx=loss(x,g);
    for(int it=0;it<steps;it++){
        for(int k=0;k<N;k++)p[k]=-dot(H[k],g);
        double slope=dot(p,g);
        if(slope>=-0.02)break;
        double alpha=1,ft;
        do{
            for(int k=0;k<N;k++)trial[k]=x[k]+alpha*p[k];
            ft=loss(trial,gt);
            if(ft<=fx+0.02*alpha*slope)break;
            alpha*=0.5;
        }while(alpha>0.0001);
        if(ft>=fx)break;
        for(int k=0;k<N;k++){s[k]=trial[k]-x[k];y[k]=gt[k]-g[k];}
        double sy=dot(s,y);
        if(sy>1e-9){
            for(int k=0;k<N;k++)hy[k]=dot(H[k],y);
            double gamma=1+dot(hy,y)/sy;
            for(int k=0;k<N;k++)for(int j=0;j<N;j++)H[k][j]+=(gamma*s[k]*s[j]-s[k]*hy[j]-hy[k]*s[j])/sy;
        }
        double improvement=fx-ft;
        x=trial;g=gt;fx=ft;
        if(improvement<0.01)break;
    }
    return x;
}
}
