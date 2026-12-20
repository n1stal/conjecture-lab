// SPDX-License-Identifier: GPL-3.0-only
// Integer dot products stay within int32_t for the pinned model.
// All vector lengths are multiples of eight.
#pragma once
namespace wc {
#if defined(WC_FAST) && defined(__AVX2__)
using Lane8=int __attribute__((vector_size(32)));
inline Lane8 load8(const int* p){
    Lane8 x;
    __builtin_memcpy(&x,p,32);
    return x;
}
#endif
inline __attribute__((noinline)) int dot8(const int* x,const int* y,int n){
    int sum=0;
#if defined(WC_FAST) && defined(__AVX2__)
    Lane8 a{};
    for(int k=0;k<n;k+=8)a+=load8(x+k)*load8(y+k);
    for(int k=0;k<8;k++)sum+=a[k];
#else
    for(int k=0;k<n;k++)sum+=x[k]*y[k];
#endif
    return sum;
}
inline __attribute__((noinline)) void axpy8(int* y,const int* x,int a,int n){
#if defined(WC_FAST) && defined(__AVX2__)
    for(int k=0;k<n;k+=8){
        Lane8 r=load8(y+k)+a*load8(x+k);
        __builtin_memcpy(y+k,&r,32);
    }
#else
    for(int k=0;k<n;k++)y[k]+=a*x[k];
#endif
}
}
