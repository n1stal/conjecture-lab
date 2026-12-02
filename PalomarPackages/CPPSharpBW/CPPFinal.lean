module
public import CPPDeletion
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
@[expose] public section
namespace CPP
open Finset
universe u
section
variable {V:Type u} [hF:Fintype V] [hE:DecidableEq V] [hP:PartialOrder V]

noncomputable def principalSize (S:Finset V) (x:V) : ℕ := by
  classical exact (S.filter (fun y=>x≤y)).card

noncomputable def maximalIn (S:Finset V) : Finset V := by
  classical exact S.filter (fun x=>∀y∈S,x≤y→x=y)

def factor (t b:ℕ) : ℚ := if b=1 then t else (t:ℚ)/b+1/2

omit [Fintype V] in
lemma principalSize_eq {S:Finset V} {x:V} (hx:x∈S) :
    principalSize S x=(above S x).card+1 := by
  classical
  unfold principalSize
  have he:S.filter (fun y=>x≤y)=insert x (above S x) := by
    ext y
    simp only [mem_filter,mem_insert,mem_above]
    constructor
    · intro h
      by_cases hxy:y=x
      · exact Or.inl hxy
      · exact Or.inr ⟨hxy,h.1,h.2⟩
    · rintro (rfl|h)
      · exact ⟨hx,le_rfl⟩
      · exact ⟨h.2.1,h.2.2⟩
  rw [he,card_insert_of_notMem]
  exact fun hx=> (mem_above.mp hx).1 rfl

lemma principalSize_one_iff {S:Finset V} {x:V} (hx:x∈S) :
    principalSize S x=1 ↔ x∈maximalIn S := by
  classical
  rw [principalSize_eq hx]
  simp only [Nat.add_eq_right]
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  unfold maximalIn
  simp only [mem_filter,hx,true_and,mem_above]
  constructor
  · intro h y hy hxy
    by_contra hne
    exact h y ⟨Ne.symm hne,hy,hxy⟩
  · intro h y hy
    exact hy.1 (h y hy.2.1 hy.2.2).symm

omit [Fintype V] in
lemma principalSize_erase {S:Finset V} {x y:V} (hx:minimalIn S x) (hy:y∈S.erase x) :
    principalSize (S.erase x) y=principalSize S y := by
  classical
  unfold principalSize
  congr 1
  ext z
  simp only [mem_filter,mem_erase]
  constructor
  · exact fun h=>⟨h.1.2,h.2⟩
  · intro h
    refine ⟨⟨?_,h.1⟩,h.2⟩
    intro he
    subst z
    exact (mem_erase.mp hy).1 (hx.2 y (mem_erase.mp hy).2 h.2)

lemma factor_nonneg (t b:ℕ) : 0≤factor t b := by
  unfold factor
  split <;> positivity

lemma local_factor {S:Finset V} {x:V} {t:ℕ} [NeZero t] (hx:minimalIn S x) :
    factor t (principalSize S x)*(omegaOn (t:=t) (S.erase x):ℚ)≤(omegaOn (t:=t) S:ℚ) := by
  rw [principalSize_eq hx.1]
  have h:=local_bound (t:=t) hx
  by_cases h0:(above S x).card=0
  · simp only [h0,zero_add,ite_true] at h
    rw [factor,h0,zero_add,ite_eq_left rfl]
    exact_mod_cast h.ge
  · simp only [h0,ite_false] at h
    have hn:(above S x).card+1≠1:=by omega
    rw [factor,ite_eq_right hn]
    have hpos:(0:ℚ)<((above S x).card:ℚ)+1:=by positivity
    push_cast
    have hq : (2*(t:ℚ)+(above S x).card+1)*(omegaOn (t:=t) (S.erase x):ℚ) ≤
        2*((above S x).card+1:ℚ)*(omegaOn (t:=t) S:ℚ) := by exact_mod_cast h
    have he : ((t:ℚ)/((above S x).card+1)+1/2)*((omegaOn (t:=t) (S.erase x):ℚ)) =
        ((2*(t:ℚ)+(above S x).card+1)*(omegaOn (t:=t) (S.erase x):ℚ))/(2*((above S x).card+1)) := by
      field_simp
      ring
    rw [he]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm ((omegaOn (t:=t) S:ℚ))] using hq)

theorem omegaOn_product (t:ℕ) [NeZero t] (S:Finset V) :
    (∏ x∈S,factor t (principalSize S x))≤(omegaOn (t:=t) S:ℚ) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs:S.Nonempty
    · obtain ⟨x,hx⟩:=exists_minimal_of_wellFoundedLT (fun x=>x∈S) hs
      have hm:minimalIn S x:=⟨hx.1,fun y hy hle=>hx.eq_of_le hy hle⟩
      have hlt:S.erase x⊂S:=erase_ssubset hm.1
      have hi:=ih (S.erase x) hlt
      calc
        _=factor t (principalSize S x)*∏ y∈S.erase x,factor t (principalSize S y) := by
          calc
            _=∏ y∈insert x (S.erase x),factor t (principalSize S y) := by rw [insert_erase hm.1]
            _=_ := prod_insert (notMem_erase _ _)
        _=factor t (principalSize S x)*∏ y∈S.erase x,factor t (principalSize (S.erase x) y) := by
          congr 1
          exact prod_congr rfl (fun y hy=>by rw [principalSize_erase hm hy])
        _≤factor t (principalSize S x)*(omegaOn (t:=t) (S.erase x):ℚ):=
          mul_le_mul_of_nonneg_left hi (factor_nonneg _ _)
        _≤_:=local_factor hm
    · rw [not_nonempty_iff_eq_empty.mp hs]
      simp [omegaOn_empty]

theorem strengthened_bw_on (t:ℕ) [NeZero t] (S:Finset V) :
    (t:ℚ)^(maximalIn S).card * (∏ x∈S\maximalIn S,((t:ℚ)/(principalSize S x)+1/2))
      ≤(omegaOn (t:=t) S:ℚ) := by
  classical
  have hsub:maximalIn S⊆S:=filter_subset _ _
  have hDisj:Disjoint (maximalIn S) (S\maximalIn S):=Finset.disjoint_left.mpr (fun x hx hy=>(mem_sdiff.mp hy).2 hx)
  have hUnion:maximalIn S∪(S\maximalIn S)=S:=union_sdiff_of_subset hsub
  have hprod : ∏ x∈S,factor t (principalSize S x)=
      (t:ℚ)^(maximalIn S).card * (∏ x∈S\maximalIn S,((t:ℚ)/(principalSize S x)+1/2)) := by
    calc
      _=∏ x∈maximalIn S ∪ (S\maximalIn S),factor t (principalSize S x):=by rw [hUnion]
      _=(∏ x∈maximalIn S,factor t (principalSize S x))*(∏ x∈S\maximalIn S,factor t (principalSize S x)):=prod_union hDisj
      _=_:=by
        congr 1
        · calc
            _ = ∏ x∈maximalIn S,(t:ℚ) := by
              apply prod_congr rfl
              intro x hx
              simp [factor,(principalSize_one_iff (hsub hx)).mpr hx]
            _ = _:=by simp
        · apply prod_congr rfl
          intro x hx
          rw [factor,ite_eq_right (fun h=> (mem_sdiff.mp hx).2 ((principalSize_one_iff (mem_sdiff.mp hx).1).mp h))]
  rw [←hprod]
  exact omegaOn_product t S

noncomputable def maxVertices : Finset V := by
  classical exact univ.filter (fun x=>∀ y:V,x≤y→x=y)

noncomputable def nonmaxVertices : Finset V := by
  classical exact univ.filter (fun x=>¬∀ y:V,x≤y→x=y)

lemma maximalIn_univ : maximalIn (univ:Finset V)=maxVertices := by
  classical simp [maximalIn,maxVertices]

lemma nonmaxVertices_eq : (univ:Finset V)\maximalIn univ=nonmaxVertices := by
  classical
  ext x
  simp [maximalIn,nonmaxVertices]

theorem sharpened_order_polynomial (t:ℕ) (ht:0<t) :
    (t:ℚ)^(maxVertices (V:=V)).card *
      (∏ x∈nonmaxVertices (V:=V),((t:ℚ)/(principalSize univ x)+1/2))
      ≤(omega (V:=V) t:ℚ) := by
  let : NeZero t := ⟨Nat.ne_of_gt ht⟩
  have X:=strengthened_bw_on (V:=V) t univ
  rw [nonmaxVertices_eq (V:=V),maximalIn_univ (V:=V),omegaOn_univ] at X
  exact X

#print axioms sharpened_order_polynomial
end
end CPP
