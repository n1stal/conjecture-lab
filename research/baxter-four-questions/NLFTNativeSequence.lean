module
public import NLFTListGeometry
public import NLFTAntiEval
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

def nativePotential : List (ℤ × ℂ)→Laurent
  | []=>0
  | x::L=>mono x.1 x.2+nativePotential L

lemma nativePotential_absent (L:List (ℤ × ℂ))(k:ℤ)(h:∀x∈L,x.1≠k):
    coef (nativePotential L) k=0 := by
  induction L with
  | nil => simp [nativePotential]
  | cons x L ih =>
    change coef (mono x.1 x.2+nativePotential L) k=0
    rw [coef_add,coef_mono,ite_eq_right (h x (by simp)),ih (fun y hy=>h y (by simp [hy])),add_zero]

lemma nativePotential_member (L:List (ℤ × ℂ))(hL:OrderedL L)(x:ℤ × ℂ)(hx:x∈L):
    coef (nativePotential L) x.1=x.2 := by
  induction L with
  | nil => simp at hx
  | cons y L ih =>
    have hh:=List.pairwise_cons.mp hL
    rcases List.mem_cons.mp hx with h|h
    · subst y
      change coef (mono x.1 x.2+nativePotential L) x.1=x.2
      rw [coef_add,coef_mono,ite_eq_left rfl,nativePotential_absent _ _ (fun z hz=>ne_of_gt (hh.1 z hz)),add_zero]
    · change coef (mono y.1 y.2+nativePotential L) x.1=x.2
      rw [coef_add,coef_mono,ite_eq_right (ne_of_lt (hh.1 x h)),ih hh.2 h,zero_add]

lemma Wnorm_disjoint_mono (p:Laurent)(k:ℤ)(c:ℂ)(hk:coef p k=0):
    Wnorm (mono k c+p)=‖c‖+Wnorm p := by
  classical
  by_cases hc:c=0
  · simp [hc]
  · have hnot:k∉supp p:=by simp [hk]
    have hs:supp (mono k c+p)=insert k (supp p) := by
      ext j
      by_cases he:k=j
      · subst j
        simp [mem_supp_iff,hk,hc]
      · simp [mem_supp_iff,coef_mono,he,Ne.symm he]
    unfold Wnorm
    rw [hs,Finset.sum_insert hnot,coef_add,coef_mono,ite_eq_left rfl,hk,add_zero]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have he:k≠j:=by intro h;subst j;exact hnot hj
    rw [coef_add,coef_mono,ite_eq_right he,zero_add]

theorem nativePotential_mass (L:List (ℤ × ℂ))(hL:OrderedL L):
    Wnorm (nativePotential L)=listMass L := by
  induction L with
  | nil => simp [nativePotential,listMass]
  | cons x L ih =>
    have hh:=List.pairwise_cons.mp hL
    change Wnorm (mono x.1 x.2+nativePotential L)=‖x.2‖+listMass L
    rw [Wnorm_disjoint_mono _ _ _ (nativePotential_absent _ _ (fun y hy=>ne_of_gt (hh.1 y hy))),ih hh.2]

lemma nativePeak (L:List (ℤ × ℂ))(hL:OrderedL L)(cap:ℝ)(hcap:0<cap)
    (h:∀ x∈L,‖x.2‖<cap):∀ k:ℤ,‖coef (nativePotential L) k‖<cap := by
  intro k
  by_cases hex:∃ x∈L,x.1=k
  · obtain ⟨x,hx,rfl⟩:=hex
    rw [nativePotential_member L hL x hx]
    exact h x hx
  · rw [nativePotential_absent L k (fun x hx he=>hex ⟨x,hx,he⟩),norm_zero]
    exact hcap

/-- The sequence itself has finite integer-index support; no omitted
nonzero coordinate is allowed in a native ordered product. -/
def Represents (F:Laurent)(L:List (ℤ × ℂ)):Prop :=
  OrderedL L ∧ (∀x∈L,coef F x.1=x.2) ∧
    (∀k:ℤ,(∀x∈L,x.1≠k)→coef F k=0)

/-- Literal finite nonlinear Fourier transform of the original sequence,
represented by its increasing native entries (zero entries may be
inserted, since their transfer is exactly the identity). -/
def ActualFiniteNLFT (s:Mode)(F:Laurent)(P:LoopPair):Prop :=
  ∃ L:List (ℤ × ℂ),Represents F L ∧
    (∀x∈L,Admissible s x.2) ∧ P=finiteProduct s L

lemma native_represents (L:List (ℤ × ℂ))(hL:OrderedL L):
    Represents (nativePotential L) L :=
  ⟨hL,nativePotential_member L hL,nativePotential_absent L⟩

theorem finite_l1_actual (F:Laurent): (∑' k:ℤ,‖coef F k‖)=Wnorm F := by
  rw [tsum_eq_sum (s:=supp F) (fun k hk=>by rw [coef_eq_zero_of_notMem hk,norm_zero])]
  rfl

theorem finite_l2_actual (F:Laurent):Summable (fun k:ℤ=>‖coef F k‖^2) := by
  apply summable_of_ne_finset_zero (s:=supp F)
  intro k hk
  rw [coef_eq_zero_of_notMem hk,norm_zero,zero_pow (by decide : (2:ℕ)≠0)]


#print axioms nativePotential_mass
#print axioms native_represents
#print axioms finite_l1_actual
#print axioms finite_l2_actual
end BaxterNLFT
end
