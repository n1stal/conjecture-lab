#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
constexpr int M = 200, R = 807, W = (M + 63) / 64;
using B = std::array<uint64_t, W>;
static int pc(uint64_t x) { return __builtin_popcountll(x); }
int main(int argc, char **argv) {
  if (argc != 2) {
    std::cerr << "Pass the binary family file as the sole argument.\n";
    return 5;
  }
  std::ifstream f(argv[1]);
  std::vector<B> col;
  std::string s;
  while (std::getline(f, s)) {
    if (s.size() != M || s.find_first_not_of("01") != std::string::npos)
      return 1;
    B x{};
    for (int i = 0; i < M; ++i)
      if (s[i] == '1')
        x[i / 64] |= 1ULL << (i % 64);
    col.push_back(x);
  }
  if (col.size() != R)
    return 2;
  std::vector<int> cnt(R), pairs(R * R);
  for (int i = 0; i < R; ++i) {
    for (int w = 0; w < W; ++w)
      cnt[i] += pc(col[i][w]);
    for (int j = 0; j < i; ++j)
      for (int w = 0; w < W; ++w)
        pairs[i * R + j] += pc(col[i][w] & col[j][w]);
  }
  int mincount = M;
  uint64_t T = 0;
  for (int a = R - 1; a >= 0; --a)
    for (int b = a - 1; b >= 0; --b)
      for (int c = b - 1; c >= 0; --c) {
        int A = cnt[a], B = cnt[b], C = cnt[c], AB = pairs[a * R + b],
            AC = pairs[a * R + c], BC = pairs[b * R + c], ABC = 0;
        for (int w = 0; w < W; ++w)
          ABC += pc(col[a][w] & col[b][w] & col[c][w]);
        int n[8] = {M - A - B - C + AB + AC + BC - ABC,
                    C - AC - BC + ABC,
                    B - AB - BC + ABC,
                    BC - ABC,
                    A - AB - AC + ABC,
                    AC - ABC,
                    AB - ABC,
                    ABC};
        int sum = 0;
        for (int x : n) {
          if (x <= 0)
            return 3;
          sum += x;
          mincount = std::min(mincount, x);
        }
        if (sum != M)
          return 4;
        ++T;
      }
  std::cout << "checked saved matrix: " << T << " triples, " << 8 * T
            << " sign patterns, min pattern count " << mincount << "\n";
}
