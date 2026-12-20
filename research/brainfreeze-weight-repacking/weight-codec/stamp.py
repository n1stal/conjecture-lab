# SPDX-License-Identifier: GPL-3.0-only
"""Model fingerprint used by the local trusted-input loaders."""
from pathlib import Path
import sys
h=14695981039346656037
for v in Path(sys.argv[1]).read_bytes():
    h=((h^v)*1099511628211)&((1<<64)-1)
print(f'0x{h:016x}ULL')
