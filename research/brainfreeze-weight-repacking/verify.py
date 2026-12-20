#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-only
"""Cross-check every tensor, embedded payload and physical program size."""
from pathlib import Path
import argparse
import hashlib
import json
import math
import struct
import sys

ROOT = Path(__file__).resolve().parent
PACK = ROOT / 'weight-codec/build'
MATCH = ROOT / 'matched'
RECEIPTS = ROOT / 'receipts'
EXPECTED = json.loads((RECEIPTS / 'paired.json').read_text())


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(value, message):
    if not value:
        raise ValueError(message)


def tensors(raw):
    """The two independent harnesses dump a slot, kind, shape and raw data."""
    items = {}
    pos = 0
    while pos < len(raw):
        slot, dtype, rank = struct.unpack_from('<IBB', raw, pos)
        pos += 6
        require(slot < 76*17 and slot not in items, 'invalid tensor index')
        require(dtype < 4 and rank <= 8, 'invalid descriptor')
        dims = struct.unpack_from(f'<{rank}I',raw,pos)
        pos += 4*rank
        end = pos+math.prod(dims)*(1,2,4,4)[dtype]
        require(pos <= end <= len(raw), 'truncated values')
        items[slot] = (dtype,dims,sha(raw[pos:end]))
        pos = end
    return items


def verify_model():
    first = (PACK / 'base.raw').read_bytes()
    second = (PACK / 'new.raw').read_bytes()
    a, b = tensors(first), tensors(second)
    require(a == b and len(a) == 597, 'tensor mismatch')
    require(first == second and sha(first) == '63bc252112f59d6c12c6c8d79d72a9f9c3ea979db314a843234785d2d88ecd73',
            'tensor dump mismatch')
    model = (PACK / 'model.wc').read_bytes()
    old = (PACK / 'restored.c5').read_bytes()
    for data, key in [(old,'release_parts'), (model,'local_parts')]:
        require({'bytes':len(data), 'sha256':sha(data)} == EXPECTED[key]['model'],key)
    require(old == (ROOT / 'assets/upstream/weights-poc8m_w2048_tf2t3_pruned_v5k_np2.c5').read_bytes(),
            'reconstruction mismatch')
    require(model[:8] == b'BFWCP001', 'model header')
    print(f'{len(a)} tensors agree, {len(first):,} bytes in each dump')
    print(f'{len(old):,} input bytes fully recovered from {len(model):,}')


def verify_pair():
    actual = json.loads((MATCH/'results/wc-ledger.json').read_text())
    require(actual == EXPECTED,'measurement differed from this edition')
    payloads=[]
    scores=[]
    for key, program, archive in [
        ('release', MATCH/'build/stock/comp9', ROOT/'assets/archive9'),
        ('local', MATCH/'build/wc/comp9', MATCH/'build/wc/fixed-payload/archive9'),
    ]:
        exe, blob = program.read_bytes(), archive.read_bytes()
        n, m = struct.unpack_from('<II', blob, len(blob)-8)
        offset = len(blob)-n-8
        data = blob[offset:-8]
        payloads.append(data)
        require(sha(data) == EXPECTED['payload']['sha256'], 'payload checksum')
        require(sha(blob[:offset-m]) == EXPECTED[key+'_decoder']['sha256'], 'decoder checksum')
        require(m == struct.unpack_from('<I',exe,len(exe)-4)[0], 'model size')
        require(blob[offset-m:offset] == exe[-12-m:-12], 'unequal weight copies')
        require(sha(exe) == EXPECTED[key+'_compressor']['sha256'], 'compressor checksum')
        require(sha(blob) == EXPECTED['release_archive' if key=='release' else 'fixed_payload_archive']['sha256'],
                'archive checksum')
        require(n == len(data) and (int.from_bytes(data[:5],'big') & (2**39-1)) == 501_062_281,
                'wrong stream header')
        scores.append(len(exe)+len(blob))
        print(f'{key} pair, {len(exe):,} + {len(blob):,} = {scores[-1]:,} bytes')
    require(not (ROOT/'assets/upstream/comp9.args').read_bytes(), 'nonempty arguments')
    require(payloads[0] == payloads[1] and scores[0]-scores[1] == 104_946,
            'payload or paired size mismatch')
    print('104,946 fewer bytes with the original payload supplied.')
    print('A complete new encode and decode would be required for a score.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--weights', action='store_true',help='check only the two model loaders')
    args = parser.parse_args()
    verify_model()
    if not args.weights:
        verify_pair()
