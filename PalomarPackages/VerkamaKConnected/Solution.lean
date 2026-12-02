module

public import KConnectMain
public import KConnectSharp

@[expose] public section

set_option autoImplicit false

namespace VerkamaKConnected
open VerkamaOptimal

theorem result (n k : ℕ) (hk : 1 ≤ k) (π : Equiv.Perm (Fin n))
    (hconn : KConnected (valueGraph π) k) : (k+1)*n ≤ 2*invCount π+2*k :=
  VerkamaOptimal.bound n k hk π hconn

theorem sharpness (k : ℕ) (hk : 1 ≤ k) :
    ∃ π : Equiv.Perm (Fin (2*k)), KConnected (valueGraph π) k ∧ invCount π=k*k :=
  VerkamaOptimal.sharpness k hk

end VerkamaKConnected
#print axioms VerkamaKConnected.result
#print axioms VerkamaKConnected.sharpness
