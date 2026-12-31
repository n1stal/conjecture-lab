"""Focused exact replay of the finite checks used in the spectral paper.

The original exploratory checks.py remains byte-for-byte unchanged.
Run without Python -O, which disables its assertions.
"""
from checks import (
    check_spectrum, partitions, dimension, d8, cshift, trace_raw,
)

def main():
    for n in (30, 31):
        ps = [p for p in partitions(n) if max(p[0], len(p)) <= n - 8]
        assert min(dimension(p) for p in ps) == d8(n)
        print("dimension base", n, len(ps), "min", d8(n))
    assert min(cshift([-1904, 607, -48, 1], 32)) > 0
    assert min(cshift([41400, -199500, 40150, 324539, -281421,
                       89635, -13081, 774], 26)) > 0
    assert trace_raw(26) < d8(52)
    print("trace threshold ratio", str(trace_raw(26) / d8(52)))
    count = sum(check_spectrum(k) for k in range(11, 26))
    assert count == 9157
    print("total exact spectral shapes", count)
    print("PASS")

if __name__ == "__main__":
    main()
