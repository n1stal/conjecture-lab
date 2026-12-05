module
public import CentroidEndpoints
@[expose] public section
noncomputable section

namespace Erdos1976Centroid
open Polynomial Finset
open scoped BigOperators Classical

private theorem prod_pair_erase {n : ℕ} (i j : Fin n) (hij : i≠j) (f : Fin n→ℝ) :
    ∏ k, f k = f i*f j*∏ k∈((Finset.univ.erase i).erase j),f k := by
  have hj : j∈(Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.2 ⟨hij.symm,Finset.mem_univ j⟩
  rw [←Finset.mul_prod_erase _ f (Finset.mem_univ i),←Finset.mul_prod_erase _ f hj]
  ring

private theorem sum_pair_erase {n : ℕ} (i j : Fin n) (hij : i≠j) (f : Fin n→ℝ) :
    ∑ k, f k = f i+f j+∑ k∈((Finset.univ.erase i).erase j),f k := by
  have hj : j∈(Finset.univ : Finset (Fin n)).erase i :=
    Finset.mem_erase.2 ⟨hij.symm,Finset.mem_univ j⟩
  rw [←Finset.add_sum_erase _ f (Finset.mem_univ i),←Finset.add_sum_erase _ f hj]
  ring

theorem repeated_root_improves {n : ℕ} {x : Fin n→ℝ} {a b : ℝ}
    (h : Feasible n x a b) (ha : ∀i,a<x i) (hb : ∀i,x i<b)
    (hlev : distProd x b=1) (hninj : ¬Function.Injective x) :
    ∃ y : Fin n→ℝ, ∃ b' : ℝ, b<b' ∧ Feasible n y a b' := by
  classical
  obtain ⟨i,j,heq,hne⟩ := Function.not_injective_iff.mp hninj
  let r := x i
  let S : Finset (Fin n) := (Finset.univ.erase i).erase j
  let H : ℝ → ℝ := fun t => ∏ k∈S, |t-x k|
  have hH : Continuous H := by unfold H; fun_prop
  obtain ⟨t₀,ht₀,hmax⟩ := (isCompact_Icc : IsCompact (Set.Icc a b)).exists_isMaxOn
    ⟨a,⟨le_rfl,h.ordered⟩⟩ hH.continuousOn
  have hHmax : ∀t∈Set.Icc a b,H t≤H t₀ := isMaxOn_iff.mp hmax
  have hHnonneg (t : ℝ) : 0≤H t := by
    unfold H; exact Finset.prod_nonneg (fun k _ => abs_nonneg _)
  have hM : 0≤H t₀ := hHnonneg _
  let ε : ℝ := min (min ((r-a)/2) ((b-r)/2)) (1/(2*(H t₀+1)))
  have he : 0<ε := by
    dsimp [ε,r]
    exact lt_min (lt_min (by linarith [ha i]) (by linarith [hb i])) (by positivity)
  have hel : ε≤(r-a)/2 := (min_le_left _ _).trans (min_le_left _ _)
  have her : ε≤(b-r)/2 := (min_le_left _ _).trans (min_le_right _ _)
  have hem : ε≤1/(2*(H t₀+1)) := min_le_right _ _
  have he1 : ε≤1 := hem.trans (by apply (div_le_iff₀ (by positivity)).2; linarith)
  have heM : ε^2*H t₀<1 := by
    have hh := (le_div_iff₀ (show 0<2*(H t₀+1) by positivity)).mp hem
    have hh2 := mul_nonneg he.le (sub_nonneg.mpr he1)
    have hp := mul_le_mul_of_nonneg_right (show ε^2≤ε by nlinarith) hM
    nlinarith
  let y : Fin n→ℝ := fun k => if k=i then r-ε else if k=j then r+ε else x k
  have hyi : y i=r-ε := by simp [y]
  have hyj : y j=r+ε := by simp [y,hne.symm]
  have hother (k : Fin n) (hk : k∈S) : y k=x k := by
    have hkj := (Finset.mem_erase.mp hk).1
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [y,hki,hkj]
  have hs : (∑ k∈S,y k)=∑ k∈S,x k := Finset.sum_congr rfl hother
  have hym : ∑ k,y k=0 := by
    rw [sum_pair_erase i j hne y,hyi,hyj,hs]
    have hh := h.mean_zero
    rw [sum_pair_erase i j hne x] at hh
    dsimp [r]
    linarith
  have hyroots : ∀ k,y k∈Set.Icc a b := by
    intro k
    by_cases hki:k=i
    · subst k; rw [hyi]; dsimp [r] at hel her ⊢; constructor <;> linarith [ha i,hb i]
    · by_cases hkj:k=j
      · subst k; rw [hyj]; dsimp [r] at hel her ⊢; constructor <;> linarith [ha i,hb i]
      · simpa [y,hki,hkj] using h.roots k
  have horig (t : ℝ) : distProd x t=(t-r)^2*H t := by
    unfold distProd H
    rw [prod_pair_erase i j hne (fun k => |t-x k|),←heq,←abs_mul]
    change |(t-r)*(t-r)| * _ = _
    rw [←pow_two,abs_of_nonneg (sq_nonneg _)]
  have hnew (t : ℝ) : distProd y t=|(t-r)^2-ε^2| * H t := by
    unfold distProd H
    rw [prod_pair_erase i j hne (fun k => |t-y k|),hyi,hyj,←abs_mul]
    have hh : ∏ k∈S,|t-y k| = ∏ k∈S,|t-x k| := by
      apply Finset.prod_congr rfl; intro k hk; rw [hother k hk]
    rw [hh]
    have heq' : (t-(r-ε))*(t-(r+ε))=(t-r)^2-ε^2 := by ring
    rw [heq']
  have hybound : ∀ t∈Set.Icc a b,distProd y t≤1 := by
    intro t ht
    rw [hnew]
    by_cases hlarge : ε^2/2≤(t-r)^2
    · have habs : |(t-r)^2-ε^2|≤(t-r)^2 := by
        apply abs_le.mpr
        constructor <;> nlinarith [sq_nonneg ε]
      exact (mul_le_mul_of_nonneg_right habs (hHnonneg t)).trans
        (by rw [←horig]; exact h.bound t ht)
    · have habs : |(t-r)^2-ε^2|≤ε^2 := by
        apply abs_le.mpr
        constructor <;> nlinarith [sq_nonneg (t-r),sq_nonneg ε]
      have h₁:=mul_le_mul_of_nonneg_right habs (hHnonneg t)
      have h₂:=mul_le_mul_of_nonneg_left (hHmax t ht) (sq_nonneg ε)
      exact (h₁.trans h₂).trans heM.le
  have hF : Feasible n y a b := ⟨hym,h.ordered,hyroots,hybound⟩
  have horigB := horig b
  rw [hlev] at horigB
  have hHpos : 0<H b := by
    by_contra! hnp
    have heq0 : H b=0 := le_antisymm hnp (hHnonneg b)
    rw [heq0,mul_zero] at horigB
    norm_num at horigB
  have hsq : 0<(b-r)^2-ε^2 := by
    have hbr : 0<b-r := by dsimp [r]; linarith [hb i]
    have hp := mul_pos (show 0<b-r-ε by linarith) (show 0<b-r+ε by linarith)
    nlinarith
  have hstrict : distProd y b<1 := by
    rw [hnew,abs_of_pos hsq]
    have hlt := mul_pos (sq_pos_of_ne_zero (ne_of_gt he)) hHpos
    nlinarith
  obtain ⟨b',hb',hf'⟩:=extend_right_of_lt hF hstrict
  exact ⟨y,b',hb',hf'⟩

end Erdos1976Centroid
