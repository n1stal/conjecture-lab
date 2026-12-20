#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-only
"""Measure an integrated compressor and its archive layout with a fixed payload.

No assumption about the compatibility of the released payload is made by
this script. Only an independently checked full encode and decode can verify
a contest entry. Program bytes always come from local source builds.
"""
from pathlib import Path
import argparse,hashlib,json,sys,struct
ROOT=Path(__file__).resolve().parents[1]
ASSETS=ROOT.parent/'assets'
REFERENCE=92_377_889
GOAL=REFERENCE*99//100

def require(test,what):
    if not test: raise ValueError(what)
def block(s): return dict(bytes=len(s),sha256=hashlib.sha256(s).hexdigest())
def read(name,expected):
    full=(ROOT/'build'/name/'comp9').read_bytes()
    hints,order,weights=struct.unpack_from('<III',full,-12)
    start,stream,decoded,image,cut,keep = struct.unpack_from('<IIIIII',full,120)
    require(min(hints,order,weights,keep)>0 and 0<cut<image==decoded and keep<stream,'metadata')
    split=start+stream
    require(split+hints+order+weights+12==len(full),'program accounting')
    parts=dict(code=full[:split],hints=full[split:split+hints],
               order=full[split+hints:split+hints+order],model=full[-12-weights:-12],trailer=full[-12:])
    require(parts['model']==expected.read_bytes(),'wrong model')
    # The archive has exactly one model. Only its embedded decoder prefix
    # differs from the compressor executable, as in the submitted runner.
    decoder=bytearray(full[:start+keep])
    struct.pack_into('<II',decoder,124,keep,cut)
    return full,parts,bytes(decoder)

def layout(decoder,model,payload):
    trailer=struct.pack('<II',len(payload),len(model))
    return dict(decoder=decoder,model=model,payload=payload,trailer=trailer)

def comparison(name,emit=False):
    base,a,da=read('stock',ASSETS/'upstream/weights-poc8m_w2048_tf2t3_pruned_v5k_np2.c5')
    require(base==(ASSETS/'comp9').read_bytes(),'stock release reproduction failed')
    archive=(ASSETS/'archive9').read_bytes()
    n,m=struct.unpack_from('<II',archive,-8)
    payload=archive[-8-n:-8]
    require(n==85_467_995 and m==3_223_848 and len(payload)==n,'reference fields')
    require(payload[0]==128 and int.from_bytes(payload[1:5],'big')==501_062_281,'source length')
    order=layout(da,a['model'],payload)
    require(archive==b''.join(order.values()),'stock archive reconstruction failed')
    require(len(archive)+len(base)==REFERENCE,'reference total')
    variant,b,db=read(name,ROOT.parent/'weight-codec/build/model.wc')
    require(b['hints']==a['hints'] and b['order']==a['order'],'non-model input changed')
    require(b['model'][:8]==b'BFWCP001','unrecognized storage format')
    same=layout(db,b['model'],payload)
    test=b''.join(same.values())
    total=len(variant)+len(test)
    savings=len(a['model'])-len(b['model'])
    encoder=len(b['code'])-len(a['code'])
    decoder=len(db)-len(da)
    require(total==REFERENCE-2*savings+encoder+decoder,'crosscheck failed')
    args=(ASSETS/'upstream/comp9.args').read_bytes()
    require(not args,'additional arguments')
    info=dict(scope='measured paired program sizes with the published payload held fixed',
          new_full_encode=False,new_full_decode=False,qualifying_score=False,
          source='d793f0b97684193c74e43c39b58636a5fb874191',variant=name,
          release_compressor=block(base),release_archive=block(archive),
          release_parts={k:block(v) for k,v in a.items()},release_decoder=block(da),
          local_compressor=block(variant),fixed_payload_archive=block(test),
          local_parts={k:block(v) for k,v in b.items()},local_decoder=block(db),
          payload=block(payload),argument_bytes=len(args),storage_saving_per_copy=savings,
          encoder_program_delta=encoder,decoder_program_delta=decoder,reference_S=REFERENCE,
          fixed_payload_total=total,paired_saving_B=REFERENCE-total,percent_of_reference_saving=100*(REFERENCE-total)/REFERENCE,
          needed_for_one_percent=total-GOAL,reference_minus_one_percent_ceiling=GOAL)
    if emit:
        dst=ROOT/'build'/name/'fixed-payload'
        dst.mkdir(exist_ok=True)
        for file in ('archive9',):
            output=dst/file
            output.write_bytes(test)
            output.chmod(0o600)
    path=ROOT/'results'/(name+'-ledger.json')
    path.write_text(json.dumps(info,indent=2)+'\n')
    print(path)
    print(json.dumps({k:v for k,v in info.items() if not isinstance(v,dict)},indent=2))
if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('variant',choices=['wc'])
    p.add_argument('--write-fixed-payload-test',action='store_true')
    a=p.parse_args()
    comparison(a.variant,a.write_fixed_payload_test)
