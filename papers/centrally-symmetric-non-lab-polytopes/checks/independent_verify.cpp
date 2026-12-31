#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
int main(int argc, char **argv) {
  if (argc != 2) {
    std::cerr << "usage: independent_verify family.txt\n";
    return 1;
  }
  constexpr size_t M = 200, R = 807, W = (M + 63) / 64;
  using A = std::array<uint64_t, W>;
  const A mask{~0ull, ~0ull, ~0ull, 255ull};
  std::ifstream in(argv[1]);
  if (!in) {
    std::cerr << "input missing\n";
    return 2;
  }
  std::vector<std::array<A, 2>> c;
  std::string line;
  while (std::getline(in, line)) {
    if (line.size() != M || line.find_first_not_of("01") != std::string::npos) {
      std::cerr << "bad row\n";
      return 3;
    }
    std::array<A, 2> v{};
    for (size_t t = 0; t < M; ++t)
      v[line[t] - '0'][t / 64] |= 1ull << (t % 64);
    for (size_t w = 0; w < W; ++w)
      if ((v[0][w] | v[1][w]) != mask[w] || (v[0][w] & v[1][w]))
        return 4;
    c.push_back(v);
  }
  if (c.size() != R)
    return 5;
  size_t triples = 0, patterns = 0, mincount = M;
  for (size_t i = 0; i < R; ++i)
    for (size_t j = i + 1; j < R; ++j) {
      std::array<A, 4> p{};
      for (size_t b = 0; b < 4; ++b)
        for (size_t w = 0; w < W; ++w)
          p[b][w] = c[i][b / 2][w] & c[j][b % 2][w];
      for (size_t k = j + 1; k < R; ++k) {
        size_t sum = 0;
        for (size_t b = 0; b < 4; ++b)
          for (size_t t = 0; t < 2; ++t) {
            size_t cnt = 0;
            for (size_t w = 0; w < W; ++w)
              cnt += __builtin_popcountll(p[b][w] & c[k][t][w]);
            if (cnt == 0) {
              std::cerr << "zero pattern " << i << ' ' << j << ' ' << k << ' '
                        << b << ' ' << t << '\n';
              return 6;
            }
            sum += cnt;
            mincount = std::min(mincount, cnt);
            ++patterns;
          }
        if (sum != M)
          return 7;
        ++triples;
      }
    }
  if (triples != R * (R - 1) * (R - 2) / 6 || patterns != triples * 8)
    return 8;
  std::cout << "PASS direct sign intersections m=" << M << " r=" << R
            << " triples=" << triples << " patterns=" << patterns
            << " mincount=" << mincount << '\n';
}
