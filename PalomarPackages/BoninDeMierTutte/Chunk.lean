module
public import RankCertificate
@[expose] public section
namespace BoninTutte
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 10000
def lo5:Finset E:={0,1,2,3,4}
def hi5:Finset E:={5,6,7,8,9}
theorem lo_hi_cover : lo5∪hi5=univ := by decide
theorem split_all (P:Finset E→Prop)
    (h:∀ A∈lo5.powerset,∀ C∈hi5.powerset,P (A∪C)) : ∀ B,P B := by
  intro B
  have hA:B∩lo5∈lo5.powerset:=mem_powerset.mpr inter_subset_right
  have hC:B∩hi5∈hi5.powerset:=mem_powerset.mpr inter_subset_right
  have he:(B∩lo5)∪(B∩hi5)=B:=by rw [←inter_union_distrib_left,lo_hi_cover,inter_univ]
  rw [←he];exact h _ hA _ hC
theorem low_cases_sub : ∀ a:↥lo5.powerset,let A:=a.val;A=∅ ∨ A={0} ∨ A={1} ∨ A={0,1} ∨ A={2} ∨ A={0,2} ∨ A={1,2} ∨ A={0,1,2} ∨ A={3} ∨ A={0,3} ∨ A={1,3} ∨ A={0,1,3} ∨ A={2,3} ∨ A={0,2,3} ∨ A={1,2,3} ∨ A={0,1,2,3} ∨ A={4} ∨ A={0,4} ∨ A={1,4} ∨ A={0,1,4} ∨ A={2,4} ∨ A={0,2,4} ∨ A={1,2,4} ∨ A={0,1,2,4} ∨ A={3,4} ∨ A={0,3,4} ∨ A={1,3,4} ∨ A={0,1,3,4} ∨ A={2,3,4} ∨ A={0,2,3,4} ∨ A={1,2,3,4} ∨ A={0,1,2,3,4} := by decide
end BoninTutte
