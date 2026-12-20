// SPDX-License-Identifier: GPL-3.0-only
#pragma once
#include "aux.h"
#include "joint.h"
namespace wc {
template<bool E> void codec(Tensor* t,u8* params,Writer* out,Reader* in){
    Code<E> c{out,in};
    auxiliary(c,t,params);
    weights(c,t);
}
}
