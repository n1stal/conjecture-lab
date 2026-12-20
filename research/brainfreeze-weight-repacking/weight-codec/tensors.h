// SPDX-License-Identifier: GPL-3.0-only
#pragma once
#include "range.h"
namespace wc {
// Lightweight view passed by the Brainfreeze loader, in file order.
struct Tensor {
    int id,layer,key,kind,rows,cols;
    u8* data;
    int8_t* q() const {return reinterpret_cast<int8_t*>(data);}
    int count()const{return rows*cols;}
    u16 bf(int i)const{
        u16 x; std::memcpy(&x,data+(kind==10?i*4+2:i*2),2);
        return x;
    }
    void setbf(int i,u16 x)const{ std::memcpy(data+(kind==10?i*4+2:i*2),&x,2); }
};
constexpr int NA=583, NQ=154, NPARAM=NQ*7;
}
