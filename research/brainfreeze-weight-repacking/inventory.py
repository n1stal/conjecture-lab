#!/usr/bin/env python3
# SPDX-License-Identifier: GPL-3.0-only
"""List loader records without distributing any model values."""

from collections import Counter
import json
from pathlib import Path
import math
import re
import sys

from verify import PACK, RECEIPTS, ROOT, require, sha, tensors

KINDS = ('int8', 'bfloat16', 'float32', 'int32')
WIDTHS = (1, 2, 4, 4)
EXPECTED = '63bc252112f59d6c12c6c8d79d72a9f9c3ea979db314a843234785d2d88ecd73'


def inventory():
    data = (PACK / 'base.raw').read_bytes()
    require(sha(data) == EXPECTED and data == (PACK / 'new.raw').read_bytes(),
            'the two full loader outputs must agree with the reference')
    header = (ROOT / 'assets/upstream/src/tf1/weights_io.h').read_text()
    names = re.search(r'kNamen\[\] = \{(.+?)\};', header)
    table = json.loads('[' + names[1] + ']')
    require(len(table) == len(set(table)) == 76, 'unexpected name table')
    rows = []
    observed = set()
    for slot, (kind, shape, digest) in tensors(data).items():
        name, layer = divmod(slot, 17)
        key = table[name]
        require(bool(layer) == ('#' in key), 'unexpected block index')
        key = key.replace('#', str(layer - 1))
        require(key not in observed, 'duplicate name')
        observed.add(key)
        rows.append([slot, key, KINDS[kind], list(shape), math.prod(shape)*WIDTHS[kind], digest])
    require(len(rows) == 597, 'incomplete tensor directory')
    require(sum(row[4] for row in rows) == 43051922, 'unexpected decoded byte count')
    return rows


if __name__ == '__main__':
    rows = inventory()
    out = '[\n' + ',\n'.join('  '+json.dumps(row, separators=(',',':')) for row in rows) + '\n]\n'
    if sys.argv[1:] == ['--print']:
        sys.stdout.write(out)
    elif not sys.argv[1:]:
        require(out == (RECEIPTS / 'records.json').read_text(), 'record inventory differs')
        print(f'{len(rows)} matching records')
        for kind, count in Counter(row[2] for row in rows).items():
            print(f'{kind}: {count}')
    else:
        sys.exit('usage: python3 -B inventory.py [--print]')
