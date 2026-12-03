module
public import Parallelogram

@[expose] public section
namespace GillBell
open scoped BigOperators
noncomputable section
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def cutD (C : A→B→ℝ) (u:A→ℝ) (v:B→ℝ) (i:A) (j:B) : ℝ :=
  C i j*(u i-v j)^2

omit [DecidableEq B] in theorem cutD_zero_row (C:A→B→ℝ) (u:A→ℝ) (v:B→ℝ)
    (hu:∀ i,u i=0∨u i=1) (hv:∀ j,v j=0∨v j=1)
    (hpsd:∀ x y,0≤lapQ C x y) (hz:lapQ C u v=0) :
    ∀ i, (∑ j,cutD C u v i j)=0 := by
  intro i
  have ht (j:B):cutD C u v i j=(2*u i-1)*(C i j*(u i-v j)) := by
    rcases hu i with h|h <;> rcases hv j with g|g <;> norm_num [cutD,h,g]
  simp_rw [ht,←Finset.mul_sum,lapQ_zero_row C u v hpsd hz i,mul_zero]

omit [DecidableEq A] in theorem cutD_zero_col (C:A→B→ℝ) (u:A→ℝ) (v:B→ℝ)
    (hu:∀ i,u i=0∨u i=1) (hv:∀ j,v j=0∨v j=1)
    (hpsd:∀ x y,0≤lapQ C x y) (hz:lapQ C u v=0) :
    ∀ j,(∑ i,cutD C u v i j)=0 := by
  have hs (x:B→ℝ) (y:A→ℝ):lapQ (fun j i=>C i j) x y=lapQ C y x := by
    unfold lapQ
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  intro j
  have h:=cutD_zero_row (fun j i=>C i j) v u hv hu
    (fun x y=>by rw [hs]; exact hpsd y x) (by rw [hs]; exact hz) j
  have he (i:A):cutD (fun j i=>C i j) v u j i=cutD C u v i j := by unfold cutD;ring
  simpa only [he] using h

/-- A negative saturated edge of a cut in a signed bipartite PSD Laplacian
must be strictly dominated by the total available magnitudes of the other
crossing edges. Equality is excluded using both row and column stationarity. -/
theorem psd_cut_strict_dominance (C M:A→B→ℝ) (u:A→ℝ) (v:B→ℝ)
    (hu:∀ i,u i=0∨u i=1) (hv:∀ j,v j=0∨v j=1)
    (hpsd:∀ x y,0≤lapQ C x y)
    (hM:∀ i j,0≤M i j) (hD:∀ i j,cutD C u v i j≤M i j)
    (i:A) (j:B) (hne:0<M i j) (he:cutD C u v i j= -M i j) :
    2*M i j < ∑ k,∑ l,M k l := by
  let D:=cutD C u v
  let E:A×B→ℝ:=fun p=>M p.1 p.2-D p.1 p.2
  have hE (p:A×B):0≤E p := sub_nonneg.mpr (hD p.1 p.2)
  have hEi:E (i,j)=2*M i j := by simp [E,D,he];ring
  by_contra! hm
  have hd:0≤∑ k,∑ l,D k l := hpsd u v
  have hsum:(∑ p:A×B,E p)=(∑ k,∑ l,M k l)-(∑ k,∑ l,D k l) := by
    simp [E,Finset.sum_sub_distrib,Fintype.sum_prod_type]
  have hrest : (∑ p∈(Finset.univ.erase (i,j):Finset (A×B)),E p)+E (i,j)=∑ p:A×B,E p := by
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have hnon : 0≤∑ p∈(Finset.univ.erase (i,j):Finset (A×B)),E p := Finset.sum_nonneg (fun p _=>hE p)
  have hzero : ∑ p∈(Finset.univ.erase (i,j):Finset (A×B)),E p=0 := by linarith
  have hz:lapQ C u v=0 := by change (∑ k,∑ l,D k l)=0;linarith
  have hdnon (k:A) (l:B) (h:(k,l)≠(i,j)):0≤D k l := by
    have hh:=Finset.single_le_sum (f:=E) (fun p _=>hE p) (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
    rw [hzero] at hh
    change M k l-D k l≤0 at hh
    linarith [hM k l]
  have hr:=cutD_zero_row C u v hu hv hpsd hz
  have hc:=cutD_zero_col C u v hu hv hpsd hz
  have hother (k:A) (hk:k≠i):D k j=0 := by
    have hrow:∑ l,D k l=0 := hr k
    have hnon' (l:B):0≤D k l := hdnon k l (fun h=>hk (congrArg Prod.fst h))
    have hh:=Finset.single_le_sum (f:=D k) (fun l _=>hnon' l) (Finset.mem_univ j)
    rw [hrow] at hh
    linarith [hnon' j]
  have hcol:∑ k,D k j=0 := hc j
  have hsrest : ∑ k∈(Finset.univ.erase i:Finset A),D k j=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    exact hother k (Finset.ne_of_mem_erase hk)
  have hh:=Finset.sum_erase_add (s:=Finset.univ) (f:=fun k=>D k j) (a:=i) (Finset.mem_univ i)
  change (∑ k∈(Finset.univ.erase i:Finset A),D k j)+D i j=∑ k,D k j at hh
  rw [hsrest,hcol] at hh
  change D i j= -M i j at he
  linarith

#print axioms psd_cut_strict_dominance
end
end GillBell
