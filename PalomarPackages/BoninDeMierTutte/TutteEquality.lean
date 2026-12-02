module
public import RankBridge
public import TutteModel
@[expose] public section
namespace BoninTutte
open Finset Matroid
noncomputable section
theorem M0_rank : M0.eRank.toNat=4 := by
  rw [Matroid.eRank_def,matroid0_path.1,←Finset.coe_univ,rank0_exact]
  decide
theorem M1_rank : M1.eRank.toNat=4 := by
  rw [Matroid.eRank_def,matroid1_path.1,←Finset.coe_univ,rank1_exact]
  decide
theorem tutte_eq : tuttePolynomial M0=tuttePolynomial M1 := by
  unfold tuttePolynomial
  apply Finset.sum_equiv switchEquiv (by simp)
  intro B _
  rw [M0_rank,M1_rank,rank0_exact,rank1_exact]
  change _= (MvPolynomial.X (0:Fin 2)-1)^(4-fastRank1 (switch B))*
    (MvPolynomial.X (1:Fin 2)-1)^((switch B).card-fastRank1 (switch B))
  rw [(switch_ok B).1,(switch_ok B).2.1]
#print axioms tutte_eq
end
end BoninTutte
