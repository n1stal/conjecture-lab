module
public import UniCesaroConcentrationLaw

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset
open scoped BigOperators Classical
set_option maxHeartbeats 400000

def occurrence {I : Type*} [DecidableEq I] {k : ℕ} (f : Fin k → I) (i : I) : ℕ :=
  (Finset.univ.filter (fun j=>f j=i)).card

def survivingWords (I : Type*) [Fintype I] [DecidableEq I] (p : ℕ) :
    Finset (Fin (2*p)→I) :=
  Finset.univ.filter (fun f=>∀ i, occurrence f i≠1)

theorem surviving_image_le {I : Type*} [Fintype I] [DecidableEq I]
    {p : ℕ} {f : Fin (2*p)→I} (hf : f∈survivingWords I p) :
    ((Finset.univ : Finset (Fin (2*p))).image f).card ≤ p := by
  classical
  let R := (Finset.univ : Finset (Fin (2*p))).image f
  have hf' : ∀ i,occurrence f i≠1 := (Finset.mem_filter.mp hf).2
  have ht : ∑ i∈R,occurrence f i = 2*p := by
    have h := Finset.card_eq_sum_card_image f (Finset.univ : Finset (Fin (2*p)))
    simpa only [R,occurrence,Finset.card_univ,Fintype.card_fin] using h.symm
  have hi : ∀ i∈R,2 ≤ occurrence f i := by
    intro i hi
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp hi
    have hnon : 0 < occurrence f i := by
      apply Finset.card_pos.mpr
      exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    have hne := hf' i
    omega
  have hc : R.card*2 ≤ ∑ i∈R,occurrence f i := by
    simpa using Finset.sum_le_sum hi
  change R.card ≤ p
  omega

/-- Every surviving word factors through p labels, so at most
|I| ^p p^(2p) words contribute to the even moment. No asymptotic
count or probability independence estimate is assumed here. -/
theorem survivingWords_card {I : Type*} [Fintype I] [DecidableEq I]
    [Nonempty I] (p : ℕ) :
    (survivingWords I p).card ≤ (Fintype.card I)^p * p^(2*p) := by
  classical
  let Q : Finset ((Fin p→I)×(Fin (2*p)→Fin p)) := Finset.univ
  let comp : ((Fin p→I)×(Fin (2*p)→Fin p)) → (Fin (2*p)→I) :=
    fun v j=>v.1 (v.2 j)
  have hsub : survivingWords I p ⊆ Q.image comp := by
    intro f hf
    let R := (Finset.univ : Finset (Fin (2*p))).image f
    let e : R ≃ Fin R.card := R.equivFin
    have hcard : R.card≤p := surviving_image_le hf
    let z : I := Classical.choice inferInstance
    let g : Fin p→I := fun k=>if hk:k.val<R.card then (e.symm ⟨k.val,hk⟩:R).val else z
    let h : Fin (2*p)→Fin p := fun j=>Fin.castLE hcard (e ⟨f j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩)
    refine Finset.mem_image.mpr ⟨(g,h),Finset.mem_univ _,?_⟩
    funext j
    let a : R := ⟨f j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩
    change g (Fin.castLE hcard (e a)) = f j
    have he : (e a).val<R.card := (e a).isLt
    simp only [g,Fin.val_castLE,dite_eq_left he]
    exact congrArg Subtype.val (e.symm_apply_apply a)
  calc
    _ ≤ (Q.image comp).card := Finset.card_le_card hsub
    _ ≤ Q.card := Finset.card_image_le
    _ = _ := by simp [Q,Fintype.card_prod]

theorem occurrence_sum {I : Type*} [Fintype I] [DecidableEq I]
    {k : ℕ} (f : Fin k→I) : ∑ i,occurrence f i = k := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
    (t := (Finset.univ : Finset I)) (f := f) (fun _ _=>Finset.mem_univ _)
  simpa only [occurrence,Finset.card_univ,Fintype.card_fin] using h.symm

end Erdos1991Cesaro.Uniform
