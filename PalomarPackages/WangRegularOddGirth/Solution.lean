module
public import WangLimitJoin
public import WangUpperLimit
public import WangFourierEval
public import WangPhaseBound
@[expose] public section
namespace WangRegular
open Filter
open scoped Topology

/-- Chen Wang's conjectured sharp leading constant for finite regular graphs,
with odd girth tending to infinity along odd integers. -/
theorem wang_regular_sharp_limit :
    Tendsto (fun m:ℕ=>((2*m+1:ℕ):ℝ)^3*regularGamma (2*m+1)) atTop
      (𝓝 (Real.pi^2)) :=
  wang_limit_of_fourier phase_bound
    (fun m hm j=>cone_fourier_eval m (by omega) j)
    upper_limit_pair.1 upper_limit_pair.2

#print axioms wang_regular_sharp_limit
end WangRegular
