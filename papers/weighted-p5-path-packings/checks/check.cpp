#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using std::vector;
int pop(int x) { return __builtin_popcount(static_cast<unsigned>(x)); }
int low(int x) { return __builtin_ctz(static_cast<unsigned>(x)); }
int cloud(const vector<int> &a, int mask, int seed) {
  int c = 1 << seed, f = c;
  while (f) {
    int h = 0;
    for (int p = f; p; p &= p - 1)
      h |= a[low(p)];
    f = h & mask & ~c;
    c |= f;
  }
  return c;
}
bool p5free(const vector<int> &a, const vector<int> &five) {
  for (int m : five) {
    int d1 = 0, d2 = 0;
    for (int p = m; p; p &= p - 1) {
      int d = pop(a[low(p)] & m);
      d1 += (d == 1);
      d2 += (d == 2);
    }
    if (d1 == 2 && d2 == 3 && cloud(a, m, low(m)) == m)
      return false;
  }
  return true;
}

struct Stats {
  long long graphs = 0, weights = 0, masks = 0;
};
void check(const vector<int> &a, Stats &st) {
  int n = a.size(), all = (1 << n) - 1;
  vector<int> ends(all + 1), slots(all + 1, n + 1), best(n + 1);
  slots[0] = 0;
  for (int m = 1; m <= all; m++) {
    for (int q = m; q; q &= q - 1) {
      int i = low(q), u = m ^ (1 << i);
      if (!u || (a[i] & ends[u]))
        ends[m] |= 1 << i;
    }
    if (ends[m])
      slots[m] = 1;
    else {
      int v = m & -m;
      for (int u = (m - 1) & m; u; u = (u - 1) & m)
        if ((u & v) && ends[u])
          slots[m] = std::min(slots[m], 1 + slots[m ^ u]);
    }
    best[slots[m]] = std::max(best[slots[m]], pop(m));
  }
  st.graphs++;
  for (int pat = 0; pat <= (n <= 6 ? all + 3 : 0); pat++) {
    vector<int> val(n, 1), mass(all + 1);
    if (pat <= all) {
      for (int i = 0; i < n; i++)
        val[i] = 1 + ((pat >> i) & 1);
    } else if (pat == all + 1) {
      for (int i = 0; i < n; i++)
        val[i] = 1 << i;
    } else if (pat == all + 2) {
      for (int i = 0; i < n; i++)
        val[i] = 1 << (n - i - 1);
    } else {
      for (int i = 0; i < n; i++)
        val[i] = 1 + pop(a[i]);
    }
    std::fill(best.begin(), best.end(), 0);
    for (int m = 1; m <= all; m++) {
      int i = low(m);
      mass[m] = mass[m ^ (1 << i)] + val[i];
      best[slots[m]] = std::max(best[slots[m]], mass[m]);
    }
    for (int k = 1; k <= n; k++)
      best[k] = std::max(best[k], best[k - 1]);
    int single = all;
    for (int m = 1; m <= all; m++)
      if (mass[m] == best[slots[m]]) {
        // If mask is optimal for any permissible k, it is optimal at its
        // minimum slot count.
        st.masks++;
        single &= m;
      }
    assert(single != 0);
    st.weights++;
  }
}
int main() {
  std::cout << "n labeled connected_P5_free weight_assignments "
               "distinct_optimal_masks_summed\n";
  for (int n = 1; n <= 7; n++) {
    int all = (1 << n) - 1;
    vector<int> five;
    for (int m = 1; m <= all; m++)
      if (pop(m) == 5)
        five.push_back(m);
    vector<std::pair<int, int>> es;
    for (int i = 0; i < n; i++)
      for (int j = 0; j < i; j++)
        es.push_back({i, j});
    int N = 1 << es.size(), prev = 0;
    vector<int> a(n);
    Stats stats;
    for (int it = 0; it < N; it++) {
      int gray = it ^ (it >> 1);
      if (it) {
        auto [i, j] = es[low(gray ^ prev)];
        a[i] ^= 1 << j;
        a[j] ^= 1 << i;
      }
      prev = gray;
      if (cloud(a, all, 0) == all && p5free(a, five))
        check(a, stats);
    }
    std::cout << n << " " << N << " " << stats.graphs << " " << stats.weights
              << " " << stats.masks << std::endl;
  }
}
