#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using U = uint32_t;
mt19937_64 rng(20261230);
int n;
U all, adj[32];
int pc(U x) { return __builtin_popcount(x); }
int bit(U x) { return __builtin_ctz(x); }
int rnd(int k) { return rng() % k; }
void edge(int a, int b, bool x) {
  adj[a] = (adj[a] & ~(1u << b)) | (U(x) << b);
  adj[b] = (adj[b] & ~(1u << a)) | (U(x) << a);
}
bool e(int a, int b) { return adj[a] >> b & 1; }
void clear(int N) {
  n = N;
  all = (1u << n) - 1;
  fill(adj, adj + n, 0);
}
bool con(U M) {
  if (!M)
    return true;
  U Q = M & -M, R = Q;
  while (Q) {
    int v = bit(Q);
    Q ^= 1u << v;
    U x = adj[v] & M & ~R;
    Q |= x;
    R |= x;
  }
  return R == M;
}
bool recp(int v, U earlier, int len) {
  if (len == 5)
    return true;
  U poss = adj[v] & ~(earlier | 1u << v);
  for (U x = earlier; x; x &= x - 1)
    poss &= ~adj[bit(x)];
  while (poss) {
    int w = bit(poss);
    poss &= poss - 1;
    if (recp(w, earlier | 1u << v, len + 1))
      return true;
  }
  return false;
}
bool p5() {
  for (int i = 0; i < n; ++i)
    if (recp(i, 0, 1))
      return true;
  return false;
}
bool prime() {
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++) {
      U R = (1u << i) | (1u << j);
      while (1) {
        U S = 0;
        for (U y = all ^ R; y; y &= y - 1) {
          int z = bit(y);
          U N = adj[z] & R;
          if (N && N != R)
            S |= 1u << z;
        }
        if (!S)
          break;
        R |= S;
      }
      if (R != all)
        return false;
    }
  return true;
}
struct Result {
  int L;
  U inter, nonDom;
};
Result paths() {
  vector<U> D(1 << n);
  int L = 0;
  U inter = 0, nonDom = 0;
  for (U M = 1; M <= all; M++) {
    if (!(M & (M - 1)))
      D[M] = M;
    else
      for (U x = M; x; x &= x - 1) {
        int i = bit(x);
        if (D[M ^ (1u << i)] & adj[i])
          D[M] |= 1u << i;
      }
    if (D[M]) {
      int k = pc(M);
      bool nd = false;
      if (k >= L) {
        for (U x = all ^ M; x; x &= x - 1)
          if (adj[bit(x)] & (all ^ M)) {
            nd = true;
            break;
          }
      }
      if (k > L) {
        L = k;
        inter = M;
        nonDom = nd ? M : 0;
      } else if (k == L) {
        inter &= M;
        if (nd)
          nonDom = M;
      }
    }
  }
  return {L, inter, nonDom};
}
void print(string tag, Result R) {
  cout << tag << " n=" << n << " L=" << R.L << " common=" << R.inter
       << " nd=" << R.nonDom << " edges=";
  for (int i = 0; i < n; i++)
    for (int j = i + 1; j < n; j++)
      if (e(i, j))
        cout << i << "-" << j << ",";
  cout << "\n";
  cout.flush();
}
