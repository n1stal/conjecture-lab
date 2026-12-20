// SPDX-License-Identifier: GPL-3.0-only
// Experimental residual calibrator. Inputs are available before the next code.
#pragma once
#include "code.h"
#if defined(WC_FAST) && defined(__AVX2__) && !defined(WC_SCALAR_NET)
#include <immintrin.h>
#endif
#include <cstdint>
#include <cstdio>
#include <cmath>
#include <algorithm>
namespace wc {
// Only 15 output logits are used. Lane 16 is stored and charged too.
constexpr int NI=32, NH=16, NO=16;
struct alignas(32) Point {
    int8_t x[NI];
    uint16_t p[15];
    uint8_t y,group;
};
static_assert(sizeof(Point)==64);
inline int flip_inputs(const float* s,const float* w,double u,double v,double o,const double* prior,
                       double cnt,int group,int8_t* out){
    int flip=u<0?-1:1,t=0;
    auto put=[&](double z){out[t++]=int8_t(std::clamp(int(32*z),-127,127));};
    put(1);put(u*flip*4);put(v*5);put(o);
    for(int k=0;k<8;k++)put(w[k]);
    for(int k=1;k<=10;k++)put(flip*s[k]);
    put(flip*s[16]);put(flip*s[17]);
    put(flip*s[13]);put(w[11]);
    put(8*prior[7]/cnt-2);
    double odd=0;for(int m=0;m<15;m+=2)odd+=prior[m];
    put(8*std::sqrt(odd/cnt)-1);
    put(10*std::sqrt((prior[0]+prior[14])/cnt)-1);
    put(group==54);put(group==57);put(group>=64);
    assert(t==NI);
    return flip;
}
#ifndef WC_COLLECT
struct Calibrator {
    float a;
    int8_t input[NI][NH];
    float b;
    int8_t output[NH][NO];
    template<bool E> void load(Code<E> c){
        if constexpr(E){
            FILE* f=std::fopen("build/net.bin","rb");
            if(!f||std::fread(this,1,sizeof(*this),f)!=sizeof(*this))std::abort();
            std::fclose(f);
        }
        u8* p=reinterpret_cast<u8*>(this);
        for(size_t i=0;i<sizeof(*this);i++)p[i]=c.fixed(p[i],8);
    }
    void run(const int8_t* v,float* out)const{
#if defined(WC_FAST) && defined(__AVX2__) && !defined(WC_SCALAR_NET)
        // Each eight-byte slice is extended with one AVX2 load instruction.
        // Keep both halves in registers. Products in the first layer are exact.
        auto load=[](const int8_t* p){
            return _mm256_cvtepi8_epi32(_mm_loadl_epi64(reinterpret_cast<const __m128i*>(p)));
        };
        __m256i z0=_mm256_setzero_si256(),z1=z0;
        for(int i=0;i<NI;i++){
            __m256i x=_mm256_set1_epi32(v[i]);
            z0=_mm256_add_epi32(z0,_mm256_mullo_epi32(x,load(input[i])));
            z1=_mm256_add_epi32(z1,_mm256_mullo_epi32(x,load(input[i]+8)));
        }
        alignas(32) int z[16];
        _mm256_store_si256(reinterpret_cast<__m256i*>(z),z0);
        _mm256_store_si256(reinterpret_cast<__m256i*>(z+8),z1);
        __m256 y0=_mm256_setzero_ps(),y1=y0;
        for(int i=0;i<NH;i++){
            __m256 h=_mm256_set1_ps(std::clamp(z[i]*a/32,0.f,6.f)*b);
            y0=_mm256_add_ps(y0,_mm256_mul_ps(h,_mm256_cvtepi32_ps(load(output[i]))));
            y1=_mm256_add_ps(y1,_mm256_mul_ps(h,_mm256_cvtepi32_ps(load(output[i]+8))));
        }
        _mm256_storeu_ps(out,y0);
        _mm256_storeu_ps(out+8,y1);
#else
        int z[NH]={};
        for(int i=0;i<NI;i++)
            for(int j=0;j<NH;j++)z[j]+=v[i]*input[i][j];
        for(int j=0;j<NH;j++){
            float h=std::clamp(z[j]*a/32,0.f,6.f)*b;
            for(int k=0;k<NO;k++)out[k]+=h*output[j][k];
        }
#endif
    }
};
static_assert(sizeof(Calibrator)==776);
inline Calibrator net{};
#endif
#ifdef WC_COLLECT
inline FILE* train_file=nullptr;
inline void record(const float* s,const float* w,double u,double v,double o,const double* p,
                   double tot,int target,int group){
    Point f;
    int flip=flip_inputs(s,w,u,v,o,p,tot,group,f.x);
    f.y=7+target*flip;f.group=group;
    for(int i=0;i<15;i++)f.p[i]=uint16_t(std::sqrt(p[7+(i-7)*flip]/tot)*65535+.5);
    if(fwrite(&f,1,sizeof f,train_file)!=sizeof f)std::abort();
}
#endif
}
