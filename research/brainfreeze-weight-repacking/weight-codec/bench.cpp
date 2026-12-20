// SPDX-License-Identifier: GPL-3.0-only
#include "data.h"
#include "codec.h"
#include <chrono>
int main(int argc,char**argv){
    if(argc<2)return 2;
    auto a=load_tensors();
    ifstream f(argv[1],ios::binary);
    uint8_t beta[wc::NPARAM]; f.seekg(32+75024+2311985+835541);f.read((char*)beta,sizeof beta);assert(f);
    wc::Tensor t[wc::NA];
    for(int i=0;i<wc::NA;i++){
        auto&q=a[i]; t[i]={q.ci,q.blk,q.npkey,q.enc,q.R,q.C,(uint8_t*)q.v.data()};
    }
#ifdef WC_COLLECT
    wc::train_file=fopen("build/points.bin","wb");assert(wc::train_file);
#endif
    wc::Writer writer;
    auto start=chrono::steady_clock::now();
    wc::codec<true>(t,beta,&writer,nullptr);
    writer.finish();
    double sec=chrono::duration<double>(chrono::steady_clock::now()-start).count();
    printf("PAYLOAD %zu TOTAL %zu SAVED %lld SEC %.3f\n",writer.buf.size(),writer.buf.size()+1721,3223848LL-1721-(long long)writer.buf.size(),sec);
}
