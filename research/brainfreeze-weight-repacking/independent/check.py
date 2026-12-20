#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-only
# December 2026. Jaime Nistal with OpenAI Codex. See ../NOTICE.md.
# Format logic follows Riley Leff, Marcus Wölk and Vladimir Ivanov’s
# Brainfreeze sources. See ../UPSTREAM-NOTICE.md for the full lineage.
"""Read bytes as data. No code from the measured packages is loaded or invoked.
Independent audit of saved files for the Brainfreeze v1.0 fixed-payload pair.
Python 3.11+ standard library. See AUDIT.md for scope and sources.
"""

import argparse
from bisect import bisect_left
from collections import Counter, defaultdict
from hashlib import sha1, sha256
import json
from math import log2, prod
from pathlib import Path
import re
from struct import Struct, unpack_from


# Release asset digests also appear in the earlier study, evidence/release.json.
CONTROL = {
    'comp9': '8f131584ada52e09e65375004ac5f8b14ffc25232ece9054e61ab8ffef2e1131',
    'archive9': '93074c96f6515808d5fc5785f39c6276449576ebff34fe558a6af0b604d823d0',
}
SOURCE = 'd793f0b97684193c74e43c39b58636a5fb874191'
TREE = 'a1c0132ca467868ddfff9eeb64220f58a41d772f'
MODEL = 'weights-poc8m_w2048_tf2t3_pruned_v5k_np2.c5'
DUMP = '63bc252112f59d6c12c6c8d79d72a9f9c3ea979db314a843234785d2d88ecd73'
SIZES = (1, 2, 4, 4)  # upstream src/tf1/weights_io.h
TYPE = ('i8', 'bf16', 'f32', 'i32')
BLOCK = 512 * 1024


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def digest(blob):
    return {'bytes': len(blob), 'sha256': sha256(blob).hexdigest()}


def same(stream, n):
    chunk = stream.read(n)
    check(len(chunk) == n, f'Unexpected end of {stream.name}')
    return chunk


def summary(parts):
    return {name: digest(raw) for name, raw in parts.items()}


def program(path, model):
    """Find the weight block by literal search, then check both file headers."""
    raw = path.read_bytes()
    marker = model[:8]
    check(raw.count(marker) == 1, 'Ambiguous compressor magic')
    w = raw.index(marker)
    check(raw[w:-12] == model, 'Incorrect embedded compressor model')
    h, a, n = unpack_from('<iii', raw, len(raw)-12)
    start, compressed, length, image, dec_len, dec_bytes = unpack_from('<6I', raw, 120)
    end = start + compressed
    check((h > 0 and a > 0 and n == len(model) and 144 <= start < end and
           0 < dec_bytes < compressed and 0 < dec_len < length == image and
           end + h + a == w), 'Compressor header inconsistent')
    check(raw[:4] == b'\x7fELF' and raw[56:58] == b'\x01\0', 'ELF layout')
    pieces = dict(code=raw[:end], hints=raw[end:end+h], order=raw[end+h:w],
                  model=model, trailer=raw[-12:])
    check(sum(map(len, pieces.values())) == len(raw), 'Compressor sizes')
    return raw, pieces


def archive_start(stream, code, model):
    """Recover inventory from the actual archive, not from a hypothetical length."""
    size = stream.seek(0, 2)
    stream.seek(-8, 2)
    tail = same(stream, 8)
    payload, embedded = unpack_from('<ii', tail)
    stream.seek(0)
    # The archived decoder advertises its own compressed length.
    head = same(stream, 144)
    off, decoder_len, decoded, image, cut, keep = unpack_from('<6I', head, 120)
    check(144 <= off and 0 < decoder_len == keep and 0 < decoded == cut < image,
          'Invalid standalone decoder header')
    d = off + decoder_len
    check(embedded == len(model) and payload > 5 and size == d+embedded+payload+8,
          'Archive trailer and standalone decoder size disagree')
    decoder = head + same(stream, d-len(head))
    # Upstream self_extract.h:84-103. Just the two length words may differ.
    check(decoder[:124] == code[:124] and decoder[132:] == code[132:d],
          'Decoder not the compressor prefix')
    check(same(stream, embedded) == model, 'Incorrect embedded archive model')
    return payload, decoder, tail


def pair_inventory(root, old, new):
    work = root/'matched'
    stock, wc = work/'build/stock', work/'build/wc'
    a, b = root/'assets', wc/'fixed-payload'
    check((stock/'comp9').read_bytes() == (a/'comp9').read_bytes(),
          'Rebuilt stock compressor differs from release')
    for folder in (a/'upstream', work/'inputs/stock', work/'inputs/wc'):
        check((folder/'comp9.args').read_bytes() == b'', 'Unexpected arguments')
    info, parts, tops, totals = {}, {}, {}, {}
    for key, path, weights in [('release', a, old), ('local', wc, new)]:
        raw, pieces = program(path/'comp9', weights)
        check((work/'inputs'/('stock' if key == 'release' else 'wc')/MODEL).read_bytes() == weights,
              'Weights differ from build input')
        parts[key] = pieces
        info[key+'_compressor'] = digest(raw)
        info[key+'_parts'] = summary(pieces)
        totals[key] = len(raw)
    for k in ('hints', 'order'):
        check(parts['local'][k] == parts['release'][k], 'Changed '+k)
    with (a/'archive9').open('rb') as left, (b/'archive9').open('rb') as right:
        for key, stream in [('release',left), ('local',right)]:
            p = parts[key]
            n, dec, trailer = archive_start(stream, p['code'], p['model'])
            info[key+'_decoder'] = digest(dec)
            tops[key] = (n, dec, trailer, sha256(dec+p['model']))
        n = tops['release'][0]
        check(n == tops['local'][0], 'Payload lengths differ')
        payload, arith = sha256(), sha256()
        for i in range(0, n, BLOCK):
            chunk = same(left, min(BLOCK, n-i))
            check(same(right, len(chunk)) == chunk, f'Payload differs in block at {i}')
            payload.update(chunk)
            for _, _, _, state in tops.values():
                state.update(chunk)
            if i == 0:
                header = chunk[:5]
                check(header == b'\x80' + (501_062_281).to_bytes(4, 'big'), 'Stream header')
                chunk = chunk[5:]
            arith.update(chunk)
        for key, stream in [('release', left), ('local', right)]:
            _, dec, trailer, state = tops[key]
            check(same(stream,8) == trailer and stream.read(1) == b'', 'Archive framing')
            state.update(trailer)
            name = 'release_archive' if key == 'release' else 'fixed_payload_archive'
            info[name] = dict(bytes=stream.tell(), sha256=state.hexdigest())
            totals[key] += stream.tell()
    check(info['release_compressor']['sha256'] == CONTROL['comp9'] and
          info['release_archive']['sha256'] == CONTROL['archive9'], 'Unrecognized release')
    info['payload'] = dict(bytes=n, sha256=payload.hexdigest())
    info['argument_bytes'] = 0
    base, actual = totals['release'], totals['local']
    storage = len(old) - len(new)
    compressor = len(parts['local']['code'])-len(parts['release']['code'])
    decoder = len(tops['local'][1])-len(tops['release'][1])
    check(base-actual == 2*storage-compressor-decoder, 'Incomplete decomposition')
    required = (base+99)//100  # integer byte saving at least one percent
    info.update(storage_saving_per_copy=storage, encoder_program_delta=compressor,
                decoder_program_delta=decoder, reference_S=base, fixed_payload_total=actual,
                paired_saving_B=base-actual, percent_of_reference_saving=100*(base-actual)/base,
                needed_for_one_percent=required-(base-actual),
                reference_minus_one_percent_ceiling=base-required)
    detail = dict(stream_header=digest(header), arithmetic=dict(bytes=n-5,sha256=arith.hexdigest()),
                  release_archive_trailer=digest(tops['release'][2]),
                  local_archive_trailer=digest(tops['local'][2]),
                  gross_saving=2*storage, code_increase=compressor+decoder,
                  required_for_hypothetical_one_percent=required)
    return info, detail


def raw_records(folder):
    """Compare every field and every value byte in ascending API slot order."""
    records, count, value_size = {}, Counter(), Counter()
    sha, headers = sha256(), 0
    fixed = Struct('<IBB')
    with (folder/'base.raw').open('rb') as a, (folder/'new.raw').open('rb') as b:
        def equal(n):
            data = same(a,n)
            check(data == same(b,n), f'Different tensor dumps at {a.tell()-n}')
            sha.update(data)
            return data
        prev = -1
        length = (folder/'base.raw').stat().st_size
        while a.tell() < length:
            slot, kind, rank = fixed.unpack(equal(fixed.size))
            check(prev < slot < 76*17 and kind < 4 and 0 < rank <= 8, f'Descriptor {slot}')
            dims = unpack_from(f'<{rank}I', equal(4*rank))
            n = prod(dims)*SIZES[kind]
            check(0 < n <= 20_000_000 and n <= length-a.tell(), f'Bad tensor size at {slot}')
            headers += fixed.size + 4*rank
            records[slot] = (kind, dims, equal(n))
            prev = slot
            count[TYPE[kind]] += 1
            value_size[TYPE[kind]] += n
        check(not b.read(1) and len(records) == 597, 'Record count or trailing bytes')
    check(sha.hexdigest() == DUMP, 'Unrecognized tensor digest')
    rotary = 0
    for role in [72,73]:
        kind, dims, data = records[role*17]
        check((kind,dims) == (2,(131072,32)), 'Unexpected generated rotary table')
        rotary += len(data)
    total = sum(value_size.values())
    check(length == headers+total, 'Incomplete tensor dump accounting')
    return records, dict(bytes=length, sha256=sha.hexdigest(), tensors=len(records),
                         tensors_per_type=count, value_bytes_per_type=value_size,
                         descriptor_bytes=headers, values=total, rotary_value_bytes=rotary,
                         other_value_bytes=total-rotary)


class Prefix:
    """Only the model metadata and side-information prefix, never text or full weights.

    Format references: Leff, Wölk and Ivanov's upstream weights_io_compressed.cpp
    and Nistal/Codex's range.h, code.h, aux.h and calibrate.h.
    """

    def __init__(self, data, legacy=False):
        self.data = data
        self.legacy = legacy
        self.width = (1 << 32)-1
        self.counts = defaultdict(lambda: [1,1])
        self.start = 0 if legacy else 1
        check(not self.start or data[0] == 0, 'Initial cache byte')
        self.used = self.start + 4
        self.index = int.from_bytes(data[self.start:self.used], 'big')

    def advance(self, low, high):
        check(0 <= low <= self.index < high <= self.width, 'Invalid interval')
        self.index -= low
        self.width = high-low
        while self.width < 1<<24:
            check(self.used < len(self.data), 'Prefix ends early')
            self.index = (self.index << 8) | self.data[self.used]
            self.width <<= 8
            self.used += 1

    def symbol(self, size):
        # Uniform alphabet. Index within the interval, including rounding.
        choice = ((self.index+1)*size-1)//self.width
        self.advance(self.width*choice//size, self.width*(choice+1)//size)
        return choice

    def bit(self, key):
        freq = self.counts[key]
        total = sum(freq)
        if self.legacy:
            split = (self.width >> 11)*(2048*freq[0]//total)
        else:
            split = self.width*freq[0]//total
        value = int(self.index >= split)
        self.advance(split if value else 0, self.width if value else split)
        freq[value] += 1 if self.legacy else 2
        if self.legacy and total >= 255:
            freq[:] = [max(1,x//2) for x in freq]
        return value

    def tree(self, category):
        codeword = 1
        while codeword < 256:
            codeword = 2*codeword+self.bit((category,codeword))
        return codeword-256

    def offset(self):
        return self.used-self.start-4 + (32-log2(self.width))/8

    def signed(self, role, n):
        bits = 0
        for position in reversed(range(n)):
            if bits < 4:
                digit = self.bit(('lead',role,position,bits))
            elif position == 0:
                digit = self.bit(('tail',role,min(7,bits.bit_length()-1)))
            else:
                digit = self.symbol(2)
            bits = bits*2+digit
        return (bits >> 1)^-(bits & 1)


def descriptors(block, count, records):
    """The 583 A descriptors come from the actual alternative model file."""
    stream = Prefix(block, legacy=True)
    prior_meta = 0
    def meta():
        nonlocal prior_meta
        prior_meta = stream.tree(prior_meta)
        return prior_meta

    results = []
    role_ids, next_role, shapes = {}, {}, {}
    last_name, last_layer = None, -1
    for _ in range(count):
        layer = -1
        if stream.bit('repeat-name'):
            name = next_role[last_name]
            if name.startswith('blocks.#.'):
                layer = last_layer + 1 - stream.bit('repeat-layer')
        else:
            s = bytearray(b'\0\0')
            for _ in range(meta()):
                s.append(stream.tree(('name',s[-2],s[-1])))
            name = s[2:].decode('ascii')
            prefix = re.match(r'^blocks\.(\d+)\.', name)
            if prefix:
                layer = int(prefix[1])
                name = 'blocks.#.'+name[prefix.end():]
        role = role_ids.setdefault(name, len(role_ids))
        check(-1 <= layer < 16 and role < 76, 'Bad name or layer')
        if not stream.bit('repeat-shape'):
            dtype, rank = meta(), meta()
            check(0 < rank <= 8 and dtype < 4, 'Invalid A descriptor')
            dims = unpack_from(f'<{rank}I',bytes(meta() for _ in range(4*rank)))
            shapes[name] = dtype,dims,meta()
        dtype,dims,flags = shapes[name]
        slot = 17*role+layer+1
        check((dtype,dims) == records[slot][:2], f'Wrong descriptor for {name} at {slot}')
        results.append((slot,flags & 96,flags & 31,name))
        next_role[last_name] = name
        last_name = name
        if layer >= 0:
            last_layer = layer
    check((len(role_ids),len({r[0] for r in results}),stream.used,stream.index) ==
          (66,count,len(block),0), 'A descriptor stream incomplete')
    return results


def auxiliary(data, records, desc, reference_coeffs, net, order):
    """Extract the side data down through the first traversal command."""
    r = Prefix(data)
    saved = bytes(r.signed(70+i%7,8) % 256 for i in range(len(reference_coeffs)))
    check(saved == reference_coeffs, 'Auxiliary coefficients do not match BFSGA002')
    beta_pos = r.offset()
    total = 0
    groups = 0
    for k,(slot,key,enc,name) in enumerate(desc):
        dtype, shape, raw = records[slot]
        role, shifted_layer = divmod(slot,17)
        if enc == 6:
            groups += 3 if (role in (25,51) or
                            (role in (29,33) and shifted_layer % 4)) else 1
            continue
        check((dtype,enc) in ((1,8),(2,10),(1,2)), f'Unexpected side tensor {name}')
        shift = 1 if enc == 8 else 3
        conv = enc == 10 and len(shape) > 1 and prod(shape[1:]) == 4
        # Per-tap values: count, magnitude sum, sum of scales, squares and
        # cross products, then the previous-error squares and cross products.
        history = [[0]*7 for _ in range(4)]
        prev_err = sign = tiny = 0
        for i in range(prod(shape)):
            total += 1
            j = i%4 if conv else 0
            ctx = role+52+j if conv else role
            tiny = r.bit(('tiny',ctx,2 if j and tiny else 0))
            if tiny:
                word = r.bit(('tiny',ctx,1))
                prev_err = 0
            else:
                num, acc, sx, xx, xy, ee, ey = history[j]
                base = acc/num if num else (15424 if shift==1 else 15600)>>shift
                x = 0
                if conv:
                    prior = records[desc[k-2][0]][2]
                    qscale = unpack_from('<H',prior,2*(i//4))[0] & 32767
                    x = max(-120,min(120,int((qscale-15400)/2)))
                    if num:
                        base += (x-sx/num)*(xy-sx*base)/(10000+xx-sx*sx/num)
                adjusted = base+0.5+(prev_err*ey/(5000+ee) if j else 0)
                mag = int(adjusted)+r.signed(80+j if conv else ctx,16-shift)
                check(0 <= mag < (32768>>shift), 'Magnitude out of range')
                err = mag-int(base+0.5)
                sign_ctx = (err < 0)+2*(prev_err < 0) if j else 0
                sign = (sign if j else 0)^r.bit(('sign',ctx,sign_ctx))
                word = (sign<<15)+(mag<<shift)
                acc += mag
                num += 1
                if role < 37 and not conv and num >= 6:
                    num, acc = num//2, acc//2
                history[j] = [num,acc,sx+x,xx+x*x,xy+x*mag,ee+prev_err**2,ey+prev_err*err]
                prev_err = max(-48,min(48,err))
            expect = word.to_bytes(2,'little')
            if dtype == 2:
                expect = b'\0\0' + expect
            check(raw[i*len(expect):(i+1)*len(expect)] == expect, f'Aux word {slot} {i}')
    last_aux = r.offset()
    check(len(net)==776 and bytes(r.symbol(256) for _ in net)==net, 'Calibrator not in stream')
    last_net = r.offset()
    check(groups == len(order) and max(order) < 4, 'Wrong traversal count')
    # The first block has no preceding covariance commands. Subsequent
    # selections are interleaved with coded values, so stop after the first.
    slot = desc[0][0]
    _, (rows, cols), first = records[slot]
    second = records[desc[1][0]][2]
    for j in range(rows):
        low_scale = (unpack_from('<H',second,j*2)[0] & 32767) < 14000
        flag = r.bit(('row-active',slot//17,low_scale))
        check(flag == any(first[j*cols:(j+1)*cols]), 'First matrix row activity')
    check(r.symbol(4) == order[0], 'First traversal')
    return dict(legacy_coefficients=len(saved), coefficient_cost=round(beta_pos,6),
                aux_values=total, coefficients_plus_aux_cost=round(last_aux,6),
                calibrator=digest(net), calibration_cost=round(last_net-last_aux,6),
                expected_traversal_count=groups, nominal_traversal_bits=groups*2,
                directly_checked_traversals=1, initial_active_row_flags=rows,
                joint_bytes_read_including_lookahead=r.used)


def carried_bytes(desc, records, size):
    """Fold row ranks in a single Python integer instead of 32-bit words."""
    carrier, by_width = 0, Counter()
    for slot,flag,_,_ in desc:
        if not flag:
            continue
        _,shape,raw = records[slot]
        stride = len(raw)//shape[0]
        n = 64 if flag == 96 else shape[0]
        width = 64 if flag & 32 else n
        check(n%width==0 and n<=shape[0], 'NP2 dimensions')
        for start in range(0,n,width):
            by_width[width] += 1
            rows = [raw[j*stride:(j+1)*stride] for j in range(start,start+width)]
            check(len(set(rows))==width, 'Tied row rank in NP2')
            available = sorted(rows)
            for row in rows:
                digit = bisect_left(available,row)
                carrier = carrier*len(available)+digit
                available.pop(digit)
    return (carrier % (1 << (size*8))).to_bytes(size,'little'), dict(by_width)

def model_checks(root, old, new, records):
    folder = root/'weight-codec/build'
    check((folder/'restored.c5').read_bytes()==old, 'Restored checkpoint differs')
    header = Struct('<8s6I')
    magic,n,na,la,k,lm,ls = header.unpack_from(old)
    alt,nn,an,meta,carry,qsize,tail = header.unpack_from(new)
    check(magic==b'BFSGA002' and alt==b'BFWCP001' and
          (n,na,k)==(nn,an,carry)==(597,583,20349), 'Wrong model format')
    check(header.size+meta+qsize+tail==len(new), 'Wrong model lengths')
    index = header.size+meta
    desc = descriptors(new[header.size:index],na,records)
    matrix_count = sum(enc==6 for slot,key,enc,name in desc)
    orders = (root/'weight-codec/row-order.bin').read_bytes()
    net = (root/'weight-codec/calibration.bin').read_bytes()
    check((folder/'orders.bin').read_bytes()==orders and (folder/'net.bin').read_bytes()==net,
          'Encoder inputs differ from the supplied data')
    start = header.size+la+lm+ls
    expected_beta = old[start:start+7*matrix_count]
    check(old[start+len(expected_beta):]==new[index+qsize:] and
          matrix_count==154 and len(expected_beta)==1078, 'Stream B suffix or A count')
    source = {'header':header.size,'side':la,'magnitude':lm,'sign':ls,
              'legacy_sign_coefficients':len(expected_beta),'B_suffix':tail}
    packed = {'header':header.size,'A_metadata':meta,'joint':qsize,'B_suffix':tail}
    check(sum(source.values())==len(old) and sum(packed.values())==len(new),
          'Physical model decomposition')
    prefix = auxiliary(new[index:index+qsize],records,desc,expected_beta,net,orders)
    embedded, groups = carried_bytes(desc,records,k)
    return dict(BFSGA002=source,BFWCP001=packed,stream_A_descriptors=len(desc),
                quantized_in_A=matrix_count,NP2_groups=groups,NP2_implicit=digest(embedded),
                joint_prefix=prefix, traversal_input=digest(orders),
                input_selector_counts=dict(Counter(orders)))


def object_id(kind, data):
    """Compute conventional read-only Git object identifiers for local source files."""
    return sha1(kind + b' ' + str(len(data)).encode() + b'\0' + data).digest()


def source_tree(folder):
    entries = []
    for p in folder.iterdir():
        if p.name == '.git':
            continue
        check(not p.is_symlink(), 'Unexpected linkage in source tree')
        mode = p.stat().st_mode
        if p.is_file():
            obj = object_id(b'blob',p.read_bytes())
            code = b'100755' if mode & 0o111 else b'100644'
            order = p.name
        else:
            check(p.is_dir(), 'Nonregular source file')
            code,obj,order = b'40000',source_tree(p),p.name+'/'
        entries.append((order,code+b' '+p.name.encode()+b'\0'+obj))
    return object_id(b'tree',b''.join(o for _,o in sorted(entries)))


def source_checks(root, kit):
    """Check the supplied code and local staging. This is not a fresh rebuild."""
    work = root/'matched'
    stock, wc = work/'inputs/stock', work/'inputs/wc'
    check(source_tree(stock).hex()==TREE, 'Staged stock source differs from pinned tree')
    upstream = root/'assets/upstream'
    if not upstream.is_symlink():
        check(source_tree(upstream).hex()==TREE, 'Upstream working tree differs from pin')
    check((kit/'LICENSE').read_bytes()==(stock/'LICENSE').read_bytes(), 'License changed')
    check((kit/'UPSTREAM-NOTICE.md').read_bytes()==(stock/'NOTICE.md').read_bytes(),
          'Upstream notice changed')
    def paths(folder):
        return {p.relative_to(folder).as_posix() for p in folder.rglob('*') if p.is_file()}
    common = paths(stock)
    local = paths(wc)
    check(common<=local, 'A stock file went missing')
    mods = sorted(k for k in common if (stock/k).read_bytes() != (wc/k).read_bytes())
    bridges = ['src/transformer.h', 'src/tf1/weights_io.h']
    reader = 'src/tf1/weights_io_compressed.cpp'
    check(mods == sorted([MODEL, reader]+bridges), 'Unexpected staged changes')
    for name in bridges:
        same_header = (stock/name).read_bytes().replace(b'0xd9a7e2cfa83ce2c0ULL',
                                                      b'0x08a2a60b6501788fULL')
        check(same_header == (wc/name).read_bytes(), 'Change outside model fingerprint')
    extra = local-common
    extra.remove('WEIGHT-NOTICE.md')
    check(len(extra)==15, 'Unexpected storage header count')
    for name in extra:
        p = wc/name
        check(p.parent==wc/'src/tf1/storage' and p.suffix=='.h', 'Extra candidate file')
        check(p.read_bytes()==(kit/'weight-codec'/p.name).read_bytes(), 'Storage source differs')
    base = (root/'weight-codec/build/baseline.cpp').read_text()
    generated = (root/'weight-codec/build/direct.cpp').read_text()
    pristine = (stock/reader).read_text()
    stop = '#ifndef WC_LIBRARY\n'
    baseline,_,driver = base.partition(stop)
    check(driver and driver == generated.partition(stop)[2], 'Tensor harnesses differ')
    def normalized(text):
        return [s.strip() for s in text.splitlines() if s.strip() and
                not s.startswith('// Adapted for local research ')]
    check(normalized(baseline) == normalized(pristine), 'Baseline loader code differs')
    code = generated.encode()
    check(code==(work/'build/direct.cpp').read_bytes(), 'Two saved generated loaders differ')
    body = code.split(b'#ifndef WC_LIBRARY\n')[0].replace(b'"codec.h"',b'"storage/codec.h"')
    staged = (wc/reader).read_bytes()
    check(staged.endswith(body) and b'#define WC_FNV 0x08a2a60b6501788fULL\n' in staged[:250]
          and b'#define WC_FAST\n#define WC_LIBRARY\n' in staged[:250], 'Integrated loader')
    check((work/'pin/Dockerfile').read_bytes()==(kit/'matched/pin/Dockerfile').read_bytes(),
          'Toolchain recipe differs')
    check((work/'pin/install.sh').read_bytes()==(stock/'install.sh').read_bytes(),
          'Toolchain installer differs')
    # Treat manifest contents as input data only. Never invoke their verifier.
    verified = set()
    for line in (kit/'SOURCES.sha256').read_text().splitlines():
        expected,name = line.split(maxsplit=1)
        p = Path(name)
        check(not p.is_absolute() and '..' not in p.parts, 'Nonlocal manifest entry')
        check(p not in verified and sha256((kit/p).read_bytes()).hexdigest()==expected,
              'Kit manifest mismatch for '+name)
        verified.add(p)
        if p.parts[0]=='weight-codec' and p.name!='Makefile':
            check((root/p).read_bytes()==(kit/p).read_bytes(), 'Changed codec source '+name)
    check(all(Path(k) in verified for k in ('matched/tools/stage.py','matched/tools/account.py',
          'matched/tools/build.sh','prepare.sh','verify.py','receipts/paired.json')),
          'Kit lacks tracked source')
    return dict(reference_tree=TREE, source_revision=SOURCE, source_changes=mods,
                storage_headers=len(extra), checked_kit_members=len(verified),
                kit_manifest=digest((kit/'SOURCES.sha256').read_bytes()))


def audit(root):
    root = root.resolve()
    kit = root/'release/kit' if (root/'release/kit').is_dir() else root
    folder = root/'weight-codec/build'
    old = (root/'assets/upstream'/MODEL).read_bytes()
    new = (folder/'model.wc').read_bytes()

    sizes, detail = pair_inventory(root, old, new)
    records, tensor_stats = raw_records(folder)
    models = model_checks(root, old, new, records)
    del records
    code = source_checks(root, kit)

    # Read the supplied receipt last, after doing the measurement.
    expected = json.loads((kit/'receipts/paired.json').read_text())
    for name,value in sizes.items():
        check(expected[name]==value, f'Receipt disagreement in {name}')
    for flag in ['new_full_encode','new_full_decode','qualifying_score']:
        check(expected[flag] is False, 'Unwarranted completion flag '+flag)
    check(expected['source']==SOURCE and expected['variant']=='wc','Receipt source')
    return {
        'scope':'Saved file comparison and partial independent model parsing, no text run',
        'pair':sizes, 'additional_accounting':detail, 'tensor_dumps':tensor_stats,
        'models':models, 'source_only_kit':code, 'receipt_measurement_fields':len(sizes)
    }


def reference_prefix(archive, count, candidate):
    """Digest a payload prefix, optionally comparing a separate raw packet."""
    h, full = sha256(), sha256()
    with archive.open('rb') as z:
        end = z.seek(-8, 2)
        n, m = unpack_from('<ii', same(z,8))
        check(0 < count <= n < end and 0 < m < end-n, 'Prefix or trailer length')
        start = end-n
        z.seek(0)
        while data := z.read(BLOCK):
            full.update(data)
        check(full.hexdigest()==CONTROL['archive9'], 'Not the pinned release archive')
        z.seek(start)
        for left in range(count,0,-BLOCK):
            data = same(z,min(BLOCK,left))
            h.update(data)
            if candidate is not None:
                check(data==same(candidate,len(data)), f'Packet mismatch starting in block {count-left}')
    return dict(reference_packet_offset=start, bytes=count, includes_header=count >= 5,
                sha256=h.hexdigest(), separate_file_compared=candidate is not None)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', nargs='?', type=Path, default=Path(__file__).resolve().parents[1],
                        help='Populated kit directory, default is the parent of independent/')
    parser.add_argument('--reference-archive', type=Path,
                        help='Only check this Brainfreeze v1.0 archive and its packet prefix')
    parser.add_argument('--packet', type=Path,
                        help='Also compare a separate raw packet starting at its five-byte header')
    parser.add_argument('--prefix-bytes', type=int, default=2_000_000,
                        help='Length of packet prefix, counting the header')
    args = parser.parse_args()
    if args.reference_archive:
        result, release = {}, args.reference_archive
    else:
        result, release = audit(args.root), args.root/'assets/archive9'
    if args.packet:
        with args.packet.open('rb') as packet:
            prefix = reference_prefix(release,args.prefix_bytes,packet)
    else:
        prefix = reference_prefix(release,args.prefix_bytes,None)
    result['reference_packet_prefix'] = prefix
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
