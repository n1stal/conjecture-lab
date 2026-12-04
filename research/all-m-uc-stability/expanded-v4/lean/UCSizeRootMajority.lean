import UCSizeLocalize
import UCSizeRootGeometry
import EcclesElementaryJoin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith.Frontend

/-! Linear concentration at one **genuine interval root**, from hereditary
isoperimetry and the already checked actual rooted compression/Harris lemmas.
This is a source draft only. No EKL axiom is assumed. -/
namespace UCSizeStability
open Finset EcclesDimensionFree EcclesDimensionFree.Elem
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]

def rootLoss (B:Family α):ℕ := colexWeight B.card+B.card-weight B
def rootRate : ℕ := 129+8*Hered.scale

private theorem edge_true : EdgeBound α := fun B=>colex_edges_le B

theorem rootLoss_add {B:Family α} (hB:SimplyRooted B) :
    weight B+rootLoss B=colexWeight B.card+B.card := by
  have hs:=full_shadow_deficit B hB edge_true
  have h₀: (0:ℝ)≤delta B := (Nat.cast_nonneg _).trans hs
  have hh : (weight B:ℝ)≤colexWeight B.card+B.card := by unfold delta at h₀; linarith
  have hn : weight B≤colexWeight B.card+B.card := by exact_mod_cast hh
  unfold rootLoss
  omega

theorem rootLoss_cast {B:Family α} (hB:SimplyRooted B) :
    (rootLoss B:ℝ)=delta B := by
  have h:=rootLoss_add hB
  have hr : (weight B:ℝ)+rootLoss B=colexWeight B.card+B.card := by exact_mod_cast h
  unfold delta
  linarith

theorem down_deficit_le {B:Family α} (hB:SimplyRooted B) (l:List α)
    (hall:∀ i:α,i∈l) : Hered.deficit (downImage B l)≤rootLoss B := by
  have hh:=compression_weight_identity hB l
  have hw:=Hered.weight_add_deficit (final_downset B l hall)
  rw [downImage_card, W_eq_colex] at hw
  have hr:=rootLoss_add hB
  omega

omit [Fintype α] in
private theorem restricted_count {A D:Family α} (hs:A⊆D) (Q:Family α) :
    A.card≤(A∩Q).card+(D\Q).card := by
  have h : A\Q⊆D\Q := by
    intro X hx
    obtain ⟨ha,hn⟩:=mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hs ha,hn⟩
  have hi:=card_sdiff_add_card_inter A Q
  have hc:=card_le_card h
  omega

private theorem imbalance_arith (m cap a b u x y ell Δ:ℝ)
    (hm:0<m) (hcap:0≤cap) (hΔ:0≤Δ) (hell:0≤ell)
    (hu:u≤Δ) (hs:a+b+u=m) (hba:b-a≤cap)
    (hord:a≤b) (hx:0≤x) (ha:a≤x+ell) (hb:b≤y+ell)
    (hprod:x*y≤8*m*Δ) : m-cap≤129*Δ+8*ell := by
  by_cases hu' : m≤2*u
  · linarith
  by_cases hl' : m≤8*ell
  · linarith
  have hy : m/8≤y := by linarith
  have hM : m*x≤m*(64*Δ) := by
    nlinarith only [hprod,mul_nonneg hx (sub_nonneg.mpr hy)]
  have hX : x≤64*Δ := le_of_mul_le_mul_left hM hm
  linarith

/-- At least all but rootRate times the exact optimum deficit have one
common designated root x within the prescribed support. -/
theorem actual_majority_root (J:Finset α) (hJ:J.Nonempty) (B:Family α)
    (hB:SimplyRooted B) (hs:Hered.support B J) :
    ∃ x∈J,B.card≤(rootFamily B x).card+rootRate*rootLoss B := by
  classical
  obtain ⟨x,hx,hmax⟩:=J.exists_max_image (fun i=>(rootFamily B i).card) hJ
  refine ⟨x,hx,?_⟩
  by_cases hp:B.Nonempty
  · let m:ℝ:=B.card
    let cap:ℝ:=(rootFamily B x).card
    let p:=cap/m
    let Δ:ℝ:=rootLoss B
    have hm:0<m:=Nat.cast_pos.mpr (card_pos.mpr hp)
    have hΔ:0≤Δ:=Nat.cast_nonneg _
    have hcap:0≤cap:=Nat.cast_nonneg _
    have hpm:p*m=cap:=div_mul_cancel₀ cap hm.ne'
    have hid: delta B=Δ:=(rootLoss_cast hB).symm
    have hmax' (i:α) : (rootFamily B i).card≤(rootFamily B x).card := by
      by_cases hi:i∈J
      · exact hmax _ hi
      · have h0:rootFamily B i=∅ := eq_empty_iff_forall_notMem.mpr (by
          intro A hA
          obtain ⟨ha,hr⟩:=mem_filter.mp hA
          exact hi (hs A ha hr.1))
        simp [h0]
    have hR (i:α) : ((rootFamily B i).card:ℝ)≤p*B.card := by
      change ((rootFamily B i).card:ℝ)≤p*m
      rw [hpm]
      exact (Nat.cast_le (α:=ℝ)).mpr (hmax' i)
    obtain ⟨R⟩:=actual_root_split B p (div_nonneg hcap hm.le) hB hR
    let l:=(univ:Finset α).toList
    have hall (i:α) : i∈l := by simp [l]
    let D:=downImage B l
    let U:=downImage R.C l
    let V:=downImage R.E l
    have hD : IsLower D := final_downset B l hall
    have hU : IsLower U := final_downset R.C l hall
    have hV : IsLower V := final_downset R.E l hall
    have hDj : Hered.support D J := down_preserves_support hs l
    have hDcard: D.card=B.card := downImage_card B l
    have hDn:D.Nonempty:=card_pos.mp (by rw [hDcard];exact card_pos.mpr hp)
    obtain ⟨Q,_,_,hq,hout⟩:=Hered.localize J hD hDj hDn
    let ell:ℝ:=(D\Q.powerset).card
    let u:ℝ:=(U∩Q.powerset).card
    let v:ℝ:=(V∩Q.powerset).card
    let o:ℝ:=(U∩V).card
    have hq' : (Q.powerset.card:ℝ)≤2*m := by
      rw [card_powerset]
      rw [hDcard] at hq
      dsimp only [m]
      exact_mod_cast hq.le
    have he: ell≤(Hered.scale:ℝ)*Δ := by
      have hh := Nat.mul_le_mul_left Hered.scale (down_deficit_le hB l hall)
      have hv : (D\Q.powerset).card≤Hered.scale*rootLoss B := hout.trans hh
      dsimp only [ell,Δ]
      simpa only [Nat.cast_mul] using (Nat.cast_le (α:=ℝ)).mpr hv
    have hou : o≤4*Δ := by
      rw [←hid]
      exact compressed_overlap hB R.rootedC R.rootedE R.subC R.subE R.commonShadow edge_true l hall
    have he₀ : (R.empty:ℝ)≤Δ := by
      rw [←hid]
      exact ((Nat.cast_le (α:=ℝ)).mpr R.empty_le).trans (full_shadow_deficit B hB edge_true)
    have ha : (R.a:ℝ)≤u+ell := by
      have hh:=restricted_count (downImage_monotone R.subC l) Q.powerset
      rw [downImage_card] at hh
      dsimp only [u,ell,U,D]
      simpa only [Nat.cast_add] using (Nat.cast_le (α:=ℝ)).mpr (R.a_le.trans hh)
    have hb : (R.b:ℝ)≤v+ell := by
      have hh:=restricted_count (downImage_monotone R.subE l) Q.powerset
      rw [downImage_card] at hh
      dsimp only [v,ell,V,D]
      simpa only [Nat.cast_add] using (Nat.cast_le (α:=ℝ)).mpr (R.b_le.trans hh)
    have hxy:=origin_restricted_harris hU hV Q
    have hmulp : u*v≤8*m*Δ := by
      have hh : (Q.powerset.card:ℝ)*o≤(2*m)*(4*Δ):=
        mul_le_mul hq' hou (Nat.cast_nonneg _) (by linarith)
      nlinarith only [hxy,hh]
    have hsum : (R.a:ℝ)+R.b+R.empty=m := R.sum
    have h₁ : (R.a:ℝ)-R.b≤cap := R.diff₁.trans hpm.le
    have h₂ : (R.b:ℝ)-R.a≤cap := R.diff₂.trans hpm.le
    have hh : m-cap≤129*Δ+8*ell := by
      rcases le_total (R.a:ℝ) R.b with hab|hba
      · exact imbalance_arith m cap R.a R.b R.empty u v ell Δ hm hcap hΔ
          (Nat.cast_nonneg _) he₀ hsum h₂ hab (Nat.cast_nonneg _) ha hb hmulp
      · exact imbalance_arith m cap R.b R.a R.empty v u ell Δ hm hcap hΔ
          (Nat.cast_nonneg _) he₀ (by linarith) h₁ hba (Nat.cast_nonneg _) hb ha
            (by simpa only [mul_comm v u] using hmulp)
    have hfin : m≤cap+((129:ℝ)+8*Hered.scale)*Δ := by nlinarith only [hh,he]
    apply (Nat.cast_le (α:=ℝ)).mp
    dsimp only [m,cap,Δ] at hfin
    simpa only [rootRate,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using hfin
  · have hz:B.card=0:=by rw [not_nonempty_iff_eq_empty.mp hp,card_empty]
    omega

#print axioms actual_majority_root
end
end UCSizeStability
