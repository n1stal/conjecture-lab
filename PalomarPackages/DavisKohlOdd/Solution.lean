module
public import DKFinal
@[expose] public section
namespace DK
open Finset BigOperators PowerSeries
theorem davis_kohl_conjecture_odd {n:ℕ} (hN:4≤n+1) (hn:Even n) :
    stableHStar (n+1)=pSeries (n+1)+X^(n/2+1) := davis_kohl_odd_source hN hn
#print axioms davis_kohl_conjecture_odd
end DK
