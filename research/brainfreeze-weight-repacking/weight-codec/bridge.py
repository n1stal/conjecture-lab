# SPDX-License-Identifier: GPL-3.0-only
"""Build a local loader variant, always from the pinned unmodified reference."""
from pathlib import Path
import hashlib
import sys

mode, root = sys.argv[1:]
assert mode in ('baseline','pack','rebuild','direct')
src=Path(root,'src/tf1/weights_io_compressed.cpp').read_text()
assert hashlib.sha256(src.encode()).hexdigest()=='54e560fc88e8274278bf7299189f65b782c03ef0ff844e7ae5c4692350f9bb4a'
def sub(a,b):
    global src
    assert src.count(a)==1, a
    src=src.replace(a,b)
def splice(a,b,new):
    global src
    i=src.index(a)
    src=src[:i]+new+src[src.index(b,i):]
pack=mode=='pack'
legacy=mode in ('pack','rebuild')
custom=mode!='baseline'
sub('#include "../meld.h"', '''// Adapted for local research on 2026-12-20 by Codex (OpenAI).
#include "../meld.h"\n''' + ('#include "codec.h"\n' if custom else '') + ('#include "legacy.h"\n' if legacy else ''))
# Packing and exact reconstruction need only stream A. Record each name
# and shape decision while leaving the reference template model unchanged.
if legacy:
    sub('  if (n_cn != size_t(kNamenN) || fnv != std::integral_constant<unsigned long long, namen::Fnv()>::value)',
        '  if (n_cn != 66)') # only A was traversed
    sub('    if (bit) n->n1++; else n->n0++;',
        '    wc::trace.add(p,bit);\n    if (bit) n->n1++; else n->n0++;')
    sub('    size_t ci;','    wc::trace.active=i<nA;\n    size_t ci;')
    sub('    WTensor& t = wf.T(int(ci), blk);','''    wc::trace.active=false;
    if (i<nA) wc::trace.ends[i]=wc::trace.decisions.size();
    WTensor& t = wf.T(int(ci), blk);''')
if custom:
    sub('  int t_prev = -1, t_prev_blk = -1;',
        '  wc::Tensor seq[wc::NA];\n  int t_prev = -1, t_prev_blk = -1;')
    sub('    switch (encoding) {','''    if(i<nA) seq[i]={int(ci),blk,npkey,encoding,int(rows),int(cols),t.data};
''' + ('' if pack else '    if(i<nA) continue;\n')+'    switch (encoding) {')
if pack:
    sub('    if (i == nA) {','''    if (i == nA) {
      wc::Writer meta,payload;
      for(int k=0;k<int(nA);k++)wc::trace.play(meta,k);
      meta.finish();
      wc::u8 betas[wc::NPARAM]; std::memcpy(betas,par-wc::NPARAM,wc::NPARAM);
      wc::codec<true>(seq,betas,&payload,nullptr);
      payload.finish();
      const uint8_t* rest=reinterpret_cast<const uint8_t*>(par);
      uint32_t fields[]={n_tensors,nA,uint32_t(meta.buf.size()-1),K,uint32_t(payload.buf.size()),uint32_t(r.p+r.left-rest)};
      std::fprintf(stderr,"metadata=%u payload=%u tail=%u total=%u\\n",fields[2],fields[4],fields[5],32+fields[2]+fields[4]+fields[5]);
      auto send=[](const void* p,size_t n){if(fwrite(p,1,n,stdout)!=n)std::abort();};
      send("BFWCP001",8);send(fields,sizeof fields);
      send(meta.buf.data()+1,fields[2]);send(payload.buf.data(),fields[4]);send(rest,fields[5]);
      break;''')
# Decode A descriptors before any values. The tiny alternate decoder in
# tiny.cpp independently parses those descriptors without the upstream loader.
if mode in ('rebuild','direct'):
    splice('static inline int32_t bfsga_fdiv','WeightsFile LoadId','')
    splice('  const uint32_t lenM = r.u32()', '  const size_t nx = K / 4', '''  const uint32_t lenP=r.u32(),lenTail=r.u32();
  if(n_tensors!=597||nA!=wc::NA||size_t(lenA)+lenP+lenTail!=r.left||K!=20349) msg_stop(207);
  BinDecoder dec(r.p-1,size_t(lenA)+1);
  const uint8_t* par=r.p+lenA+lenP;
''')
    splice('        if (i < nA) {','        // one zero-row flag per row','')
    splice('  std::free(bfsga_mt);','  std::free(m);','')
    sub('    if (i == nA) {','''    if (i == nA) {
      wc::Reader payload(r.p+lenA,lenP);
      wc::u8 betas[wc::NPARAM]={};
      wc::codec<false>(seq,betas,nullptr,&payload);
      payload.finish();
''' + ('''      wc::OldWriter{}.rebuild(seq,betas,par,lenTail,stdout);
      break;''' if legacy else '''      // B inherits the plain BF16 trees, even though its BF16C and F32 trees reset.
      auto replay=[](uint16_t* p,int b){
        for(int i=7,node=1;i>=0;i--){
          int bit=(b>>i)&1,old=p[node];
          p[node]=bit?old-(old>>5):old+((2048-old)>>5); node=node*2+bit;
        }
      };
      for(auto& d:seq) {
        if(d.key) NpZiffern(wf.T(d.id,d.layer),d.key,x,nx);
        if(d.kind==ENC_BF16) for(int j=0;j<d.count();j++){
          int v=d.bf(j); replay(m->bf16_hi,v>>8);
          replay(m->bf16_lo+(v&0xff00),v&255);
        }
      }'''))
    sub('  if (h != 0xd9a7e2cfa83ce2c0ULL)','''  if(n<32||std::memcmp(buf,"BFWCP001",8)) msg_stop(207);
#ifndef WC_FNV
#error Compile against the measured packed-file fingerprint
#endif
  if(h!=WC_FNV)''')
src += '''
#ifndef WC_LIBRARY
int main(int argc,char** argv){
    if(argc!=2)return 1;
    auto wf=fx2::WeightsFile::load_compressed(argv[1]);
'''
if mode in ('baseline','direct'):
    src+='''    for(int k=0;k<76*17;k++){
        auto& t=wf.t[k];
        if(!t.data) continue;
        size_t bytes=t.numel*(t.dtype==0?1:t.dtype==1?2:4);
        std::fwrite(&k,4,1,stdout);
        std::fwrite(&t.dtype,1,1,stdout);
        std::fwrite(&t.ndim,1,1,stdout);
        std::fwrite(t.shape,4,t.ndim,stdout);
        if(std::fwrite(t.data,1,bytes,stdout)!=bytes)return 2;
    }
'''
src+='''    return std::fflush(stdout)!=0;
}
#endif
'''
Path(f'build/{mode}.cpp').write_text(src)
