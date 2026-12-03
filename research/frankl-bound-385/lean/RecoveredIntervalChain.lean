import RecoveredIntervalTests
open FranklMaxCert
noncomputable section
namespace FranklRecovery.IBox
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000
def guarded (p:QBox→Bool)(a b:ℚ):Bool:=decide (0≤a ∧ b≤1) && p ⟨a,b⟩
def chain (p:QBox→Bool)(a b:ℚ):List ℚ→Bool
  | []=>guarded p a b
  | m::rs=>guarded p a m && chain p m b rs
theorem guarded_lift {P:ℝ→Prop}{g:QBox→Bool}
    (hb:∀ {X:QBox} {x:ℝ},0≤X.lo→X.hi≤1→X.Mem x→g X=true→P x)
    {a b:ℚ}(hg:guarded g a b=true):∀x:ℝ,(a:ℝ)≤x→x≤(b:ℝ)→P x:=by
  simp only [guarded,Bool.and_eq_true,decide_eq_true_eq] at hg
  intro x ax xb
  exact hb (X:=⟨a,b⟩) hg.1.1 hg.1.2 ⟨ax,xb⟩ hg.2
theorem chain_lift {P:ℝ→Prop}{g:QBox→Bool}
    (hb:∀ {X:QBox} {x:ℝ},0≤X.lo→X.hi≤1→X.Mem x→g X=true→P x)
    (a b:ℚ)(cells:List ℚ)(h:chain g a b cells=true):
    ∀x:ℝ,(a:ℝ)≤x→x≤(b:ℝ)→P x:=by
  induction cells generalizing a with
  | nil=>exact guarded_lift hb h
  | cons m rest ih=>
    simp only [chain,Bool.and_eq_true] at h
    exact interval_join (guarded_lift hb h.1) (ih m h.2)
#print axioms chain_lift
end FranklRecovery.IBox

