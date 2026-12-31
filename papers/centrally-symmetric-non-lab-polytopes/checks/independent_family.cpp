#include <array>
#include <cstdint>
#include <iostream>

#include <cstdlib>
#include <vector>
constexpr int M = 200, R = 807, W = (M + 63) / 64;
using B = std::array<uint64_t, W>;
static uint64_t state = 0x9e3779b97f4a7c15ULL;
uint64_t next64() {
  uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
  return z ^ (z >> 31);
}
int main() {
  std::vector<B> cols(R);
  for (auto &c : cols) {
    for (auto &u : c)
      u = next64();
    c[W - 1] &= (1ULL << (M % 64)) - 1;
  }
  const B mask = {~0ULL, ~0ULL, ~0ULL, (1ULL << (M % 64)) - 1};
  uint64_t triples = 0, patterns = 0;
  for (int a = 0; a < R; ++a)
    for (int b = a + 1; b < R; ++b) {
      B I[4];
      for (int w = 0; w < W; ++w) {
        auto x = cols[a][w], y = cols[b][w];
        I[0][w] = ~x & ~y & mask[w];
        I[1][w] = ~x & y;
        I[2][w] = x & ~y;
        I[3][w] = x & y;
      }
      for (int c = b + 1; c < R; ++c) {
        for (int p = 0; p < 4; ++p) {
          bool z = false, o = false;
          for (int w = 0; w < W && !(z && o); ++w) {
            o = o || bool(I[p][w] & cols[c][w]);
            z = z || bool(I[p][w] & ~cols[c][w]);
          }
          if (!z || !o) {
            std::cerr << "FAIL " << a << " " << b << " " << c << " " << p
                      << "\n";
            return 1;
          }
          patterns += 2;
        }
        ++triples;
      }
    }
  std::cerr << "m=" << M << " r=" << R << " triples=" << triples
            << " patterns=" << patterns << " N=" << 2 * R
            << " dimension_upper=" << 4 * M + 6 << "\n";
  auto &f = std::cout;
  for (const auto &c : cols) {
    for (int i = 0; i < M; ++i)
      f << int((c[i / 64] >> (i % 64)) & 1);
    f << '\n';
  }
  f.flush();
  if (!f)
    return 2;
}
