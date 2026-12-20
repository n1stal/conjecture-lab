// SPDX-License-Identifier: GPL-3.0-only
// Research helpers for the single pinned Brainfreeze model.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <map>
#include <numeric>
#include <string>
#include <vector>
using namespace std;
struct Tensor {
    int i,ci,blk,npkey,enc,dtype,R,C,left_side,left_mag,left_sign;
    string name;
    vector<int8_t> v;
    int operator()(int r,int c) const {return v[r*C+c];}
    float scale(int r)const {
        uint16_t b; memcpy(&b,v.data()+r*2,2);
        uint32_t t=uint32_t(b)<<16;
        float z; memcpy(&z,&t,4); return z;
    }
};
inline vector<Tensor> load_tensors(){
    ifstream f("build/tensors.txt"), bin("build/tensors.bin", ios::binary);
    vector<Tensor>a;
    Tensor t;
    while(f>>t.i>>t.ci>>t.blk>>t.npkey>>t.enc>>t.dtype>>t.R>>t.C>>t.left_side>>t.left_mag>>t.left_sign>>t.name){
        assert(t.i==int(a.size()));
        int nb=t.enc==4||t.enc==5 ? 0:t.R*t.C*(t.dtype==0?1:t.dtype==1?2:4);
        t.v.resize(nb); bin.read((char*)t.v.data(), nb);
        assert(bin);
        a.push_back(std::move(t));
    }
    assert(a.size()==597&&bin.peek()==EOF);
    return a;
}
