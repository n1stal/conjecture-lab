# SPDX-License-Identifier: GPL-3.0-only
"""Generate a local extraction hook in the pinned GPL reference loader. Read-only upstream."""
from pathlib import Path
import hashlib, sys
root = Path(sys.argv[1] if len(sys.argv)>1 else '../assets/upstream')
src = (root / 'src/tf1/weights_io_compressed.cpp').read_text()
assert hashlib.sha256(src.encode()).hexdigest() == '54e560fc88e8274278bf7299189f65b782c03ef0ff844e7ae5c4692350f9bb4a'
carry = '      std::memcpy(bufB + 1, x, K);'
assert src.count(carry) == 1
src = src.replace(carry, carry + r'''
      // Diagnostic output only. No codec program reads this file.
      FILE* output = std::fopen("build/np2.bin", "wb");
      if (!output || std::fwrite(x, 1, K, output) != K || std::fclose(output)) std::abort();
''')
needle = '    if (npkey) NpZiffern(t, npkey, x, nx);'
assert src.count(needle) == 1
hook = r'''
    std::fprintf(stderr,"%u %zu %d %u %u %u %zu %zu %zu %zu %zu %.*s\n",
                 i,ci,blk,npkey,encoding,t.dtype,rows,cols,
                 size_t(dec.end-dec.p),size_t(mag_dec.end-mag_dec.p),
                 size_t(sign_dec.end-sign_dec.p),int(tmpl[ci].cnlen),tmpl[ci].cn);
    if (encoding != ENC_ROPE_SIN && encoding != ENC_ROPE_COS)
        if (std::fwrite(t.data,1,bytes,stdout) != bytes) std::abort();
'''
source = '// Research extraction hook added by Codex (OpenAI), 2026-12-20.\n' + src.replace(needle,needle+hook)
source += '\nint main(int argc, char **argv){if(argc!=2) return 1; auto wf=fx2::WeightsFile::load_compressed(argv[1]);}\n'
Path('build/extract.cpp').write_text(source)
