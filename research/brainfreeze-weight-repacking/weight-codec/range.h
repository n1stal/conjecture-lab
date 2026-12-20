// SPDX-License-Identifier: GPL-3.0-only
// Derived from Ivanov / Woelk / Leff, weights_compress_v3.py (LZMA-style range coder).
// Modified 2026-12-20 by Codex (OpenAI). C++ implementation, general CDF interface.
#pragma once
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
namespace wc {
using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
// Static single-model buffers for the self-contained Linux filter. The
// usual tools and embeddable loader use separate instances on the heap.
#ifdef WC_BARE
template<class T,size_t N> struct Store {
    static inline T items[N];
    size_t n=0;
    bool empty()const{return n==0;}
    size_t size()const{return n;}
    size_t capacity()const{return N;}
    void reserve(size_t count){if(count>N)std::abort();}
    void push_back(const T& item){if(n==N)std::abort();items[n++]=item;}
    T& operator[](size_t i){return items[i];}
    const T& operator[](size_t i)const{return items[i];}
};
struct Bytes {
    static inline u8 storage[3][2400000];
    static inline int slots=0;
    u8* p;
    size_t n=0;
    Bytes(){if(slots>=3)std::abort();p=storage[slots++];}
    u8* data(){return p;}
    size_t size()const{return n;}
    void push_back(u8 b){if(n>=sizeof(storage[0]))std::abort();p[n++]=b;}
    u8& operator[](size_t i){return p[i];}
};
#else
template<class T,size_t>using Store=std::vector<T>;
using Bytes = std::vector<u8>;
#endif
constexpr u32 TOP = 1u << 24;
struct Writer {
    Bytes buf;
    u64 low=0;
    u32 range=~u32(0),cache=0,pending=1;
    void shift(){
        if(low<0xff000000||low>>32){
            u32 carry=low>>32;
            buf.push_back(u8(cache+carry));
            for(u32 k=1;k<pending;k++)buf.push_back(u8(255+carry));
            cache=u8(low>>24); pending=0;
        }
        pending++;
        low=u32(low<<8);
    }
    void interval(u32 lo,u32 hi){
        assert(lo<hi && hi<=range);
        low+=lo;
        range=hi-lo;
        while(range<TOP){ range<<=8;shift(); }
    }
    void binary(u32 p0,int bit){ // legacy 11-bit split, rounded down as in BFSGA002
        u32 split=(range>>11)*p0;
        interval(bit?split:0,bit?range:split);
    }
    void finish(){for(int i=0;i<5;i++)shift();assert(buf[0]==0);}
};
struct Reader {
    const u8* p;
    const u8* end;
    u32 range=~u32(0), code=0;
    u32 get(){ if(p==end) std::abort(); return *p++; }
    Reader(const u8* ptr,size_t n,bool has_cache=true):p(ptr),end(ptr+n){
        if(has_cache&&get()!=0)std::abort();
        for(int i=0;i<4;i++) code=code*256+get();
    }
    void interval(u32 lo,u32 hi){
        if(!(lo<=code && code<hi && hi<=range))std::abort();
        code-=lo;range=hi-lo;
        while(range<TOP){ range<<=8;code=code*256+get(); }
    }
    void finish(){if(p!=end||code) std::abort();}
};
}
