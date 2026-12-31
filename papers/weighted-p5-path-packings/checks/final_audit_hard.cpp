#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include "graph.hpp"
long long graphs = 0, ntg = 0, weights = 0, hard = 0, cert = 0;
vector<U> HQ, bag;
vector<int> which;
int hn;
U expand(U L) {
  U R = 0;
  for (U x = L; x; x &= x - 1)
    R |= bag[bit(x)];
  return R;
}
U comp(U M) {
  if (!M)
    return 0;
  U R = M & -M, Q = R;
  while (Q) {
    int v = bit(Q);
    Q ^= 1u << v;
    U x = adj[v] & M & ~R;
    Q |= x;
    R |= x;
  }
  return R;
}
U label(U M) {
  U L = 0;
  for (U x = M; x; x &= x - 1)
    L |= 1u << which[bit(x)];
  return L;
}
int binc(U D) {
  int i = which[bit(D)];
  return pc(expand(HQ[i]));
}
bool trial(int trials, int rep, int template_index) {
  if (!con(all) || p5()) {
    cerr << "bad G\n";
    exit(2);
  }
  graphs++;
  vector<U> D(1 << n);
  vector<int> C(1 << n, 100);
  C[0] = 0;
  for (U M = 1; M <= all; M++) {
    if (!(M & (M - 1)))
      D[M] = M;
    else
      for (U x = M; x; x &= x - 1) {
        int i = bit(x);
        if (D[M ^ (1u << i)] & adj[i])
          D[M] |= 1u << i;
      }
    if (D[M])
      C[M] = 1;
    else {
      U a = M & -M, R = M ^ a;
      for (U S = R;; S = (S - 1) & R) {
        U P = S | a;
        if (D[P]) {
          C[M] = min(C[M], 1 + C[M ^ P]);
          if (C[M] == 2)
            break;
        }
        if (!S)
          break;
      }
    }
  }
  if (C[all] == 1)
    return false;
  ntg++;
  vector<U> comps;
  U maxD = 0;
  int maxb = -1;
  for (U M : bag)
    while (M) {
      U K = comp(M);
      M ^= K;
      comps.push_back(K);
      if (binc(K) > maxb)
        maxb = binc(K), maxD = K;
    }
  for (int q = 0; q < trials; q++) {
    weights++;
    vector<int> w(n), W(1 << n);
    for (int i = 0; i < n; i++)
      w[i] = q == 0 ? 1
                    : (q % 4 == 0 ? (which[i] >= 4 ? 20 + rnd(10) : 1 + rnd(2))
                       : q % 3 == 0 ? 1 + rnd(2)
                       : q % 3 == 1 ? 1 + rnd(10)
                                    : 1 + rnd(100));
    auto failure = [&]() {
      cerr << "\nrep=" << rep << " template=" << template_index
           << " weight_trial=" << q << " weights=";
      for (int v : w)
        cerr << v << ",";
      cerr << "\n";
      return true;
    };
    for (U M = 1; M <= all; M++) {
      U a = M & -M;
      W[M] = W[M ^ a] + w[bit(a)];
    }
    int best[32] = {};
    U I[32] = {}, Qmask = 0;
    int qbudget = 0;
    for (U M = 1; M <= all; M++) {
      int k = C[M];
      if (W[M] > best[k])
        best[k] = W[M], I[k] = M;
      else if (W[M] == best[k])
        I[k] &= M;
    }
    for (int k = 2; k <= n; k++) {
      if (best[k] < best[k - 1])
        best[k] = best[k - 1], I[k] = I[k - 1];
      else if (best[k] == best[k - 1])
        I[k] &= I[k - 1];
    }
    U common = all;
    for (int k = 1; k <= n; k++)
      common &= I[k];
    if (!common) {
      print("COUNTEREXAMPLE final", paths());
      cout << "w=";
      for (int x : w)
        cout << x << ",";
      cout << "\n";
      return failure();
    }
    for (U M = 1; M <= all; M++)
      if (!(M & maxD) && W[M] == best[C[M]]) {
        Qmask = M;
        qbudget = C[M];
        break;
      }
    if (!Qmask)
      continue;
    hard++;
    U UC = comp(all ^ Qmask); // find omitted comp containing maxD
    U OM = all ^ Qmask;
    while (UC && !(UC & maxD)) {
      OM ^= UC;
      UC = comp(OM);
    }
    if (!UC || (UC & maxD) != maxD) {
      cerr << "bad C";
      return failure();
    }
    U UL = label(UC), TL = 0;
    for (U x = UL; x; x &= x - 1)
      TL |= HQ[bit(x)];
    TL &= ~UL;
    U XL = ((1u << hn) - 1) ^ (UL | TL);
    if (UC != expand(UL) || (Qmask & expand(TL)) != expand(TL)) {
      cerr << "whole bag assertion";
      return failure();
    }
    int maxp = -1;
    U K = 0;
    for (U comp0 : comps)
      if (comp0 & expand(XL)) {
        int p = 0;
        for (U S = comp0; S; S = (S - 1) & comp0)
          if (D[S])
            p = max(p, W[S]);
        if (p > maxp)
          maxp = p, K = comp0;
      }
    if (!K) {
      cerr << "no exterior";
      return failure();
    }
    int t = -1;
    U Ft = 0;
    int Umass = -1;
    int lx = which[bit(K)];
    for (U x = TL; x; x &= x - 1) {
      int h = bit(x);
      U F = HQ[h] & XL;
      if (!(F >> lx & 1))
        continue;
      int z = pc(expand(HQ[h] & UL));
      if (t < 0 || pc(F) > pc(Ft) || (F == Ft && z > Umass))
        t = h, Ft = F, Umass = z;
    }
    if (t < 0 || (common & bag[t]) != bag[t]) {
      print("CERTIFICATE FAILURE", paths());
      cout << qbudget << " Q=" << Qmask << " t=" << t << " Ft=" << Ft
           << " K=" << K << " U=" << UL << " T=" << TL << " X=" << XL
           << " common=" << common << "\n";
      return failure();
    }
    cert++;
  }
  return false;
}
int main() {
  vector<pair<int, vector<pair<int, int>>>> templates = {
      {6, {{0, 1}, {0, 2}, {0, 3}, {2, 4}, {2, 5}, {3, 4}}},
      {6, {{0, 5}, {1, 2}, {2, 4}, {2, 5}, {3, 4}, {4, 5}}},
      {7, {{0, 1}, {0, 2}, {1, 2}, {0, 3}, {1, 4}, {2, 5}, {1, 6}, {2, 6}}},
      {8,
       {{0, 2},
        {0, 3},
        {0, 6},
        {1, 2},
        {1, 3},
        {1, 5},
        {1, 6},
        {1, 7},
        {2, 3},
        {2, 6},
        {2, 7},
        {3, 4},
        {3, 5}}},
      {5, {{0, 1}, {1, 2}, {2, 3}, {3, 4}, {4, 0}}}};
  for (int rep = 0; rep < 60; rep++) {
    const int template_index = 2;
    auto T = templates[template_index];
    hn = T.first;
    clear(hn);
    for (auto [i, j] : T.second)
      edge(i, j, true);
    if (!con(all) || p5() || !prime()) {
      cerr << "bad quotient " << template_index << "\n";
      return 2;
    }
    HQ.assign(adj, adj + hn);
    vector<int> s = {1, 1, 1, 5, 2, 2, 2};
    int N = 14 + rnd(4);
    for (int j = 14; j < N; j++)
      s[3 + rnd(4)]++;
    clear(N);
    bag.assign(hn, 0);
    which.clear();
    for (int i = 0; i < hn; i++)
      for (int j = 0; j < s[i]; j++) {
        bag[i] |= 1u << which.size();
        which.push_back(i);
      }
    vector<int> ty(hn);
    for (int &x : ty)
      x = 1;
    ty[3] = 0;
    for (int i = 0; i < n; i++)
      for (int j = i + 1; j < n; j++) {
        bool x;
        if (which[i] != which[j])
          x = HQ[which[i]] >> which[j] & 1;
        else if (ty[which[i]] == 0)
          x = 0;
        else if (ty[which[i]] == 1)
          x = 1;
        else
          x = rnd(2);
        edge(i, j, x);
      }
    if (p5())
      continue;
    if (trial(100, rep, template_index)) {
      cout << "template=" << template_index << " sizes=";
      for (int x : s)
        cout << x << ",";
      cout << "\n";
      return 1;
    }
    if (rep % 20 == 0)
      cerr << "graphs=" << graphs << " nt=" << ntg << " weights=" << weights
           << " hard=" << hard << " certs=" << cert << "\n";
  }
  cerr << "PASS graphs=" << graphs << " nt=" << ntg << " weights=" << weights
       << " hard=" << hard << " certs=" << cert << "\n";
}
