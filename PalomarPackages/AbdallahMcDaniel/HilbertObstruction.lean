module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section


/-! General obstruction from the literal Hilbert polynomial in Eq. (1.2).
The established Hilbert-dimension identity is the only external bridge used in
the general dimension theorem. The proof does not assume any Lefschetz property. -/
namespace AbdallahMcDaniel

open scoped BigOperators
open Finset

def wt {m n : ℕ} (a : Fin n → Fin m) : ℕ :=
  ∑ i, (i.val+1)*(a i).val

def socle (m n : ℕ) : ℕ := ∑ i : Fin n, (i.val+1)*(m-1)

abbrev Degree (m n k : ℕ) := {a : Fin n → Fin m // wt a = k}

noncomputable def hilbertProduct (m n : ℕ) : Polynomial ℕ :=
  ∏ i : Fin n, ∑ j : Fin m, Polynomial.X ^ ((i.val+1)*j.val)

lemma coeff_hilbertProduct (m n k : ℕ) :
    (hilbertProduct m n).coeff k = Fintype.card (Degree m n k) := by
  classical
  unfold hilbertProduct
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_pow_eq_pow_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  change (∑ a : Fin n → Fin m, if k = wt a then 1 else 0) = Fintype.card (Degree m n k)
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Fintype.card_subtype (fun a : Fin n → Fin m => wt a = k)]
  have heq : (Finset.univ.filter (fun a : Fin n → Fin m => k = wt a)) =
      Finset.univ.filter (fun a : Fin n → Fin m => wt a = k) := by
    ext a
    simp [eq_comm]
  rw [heq]
  simp

def flip {m n : ℕ} (hm : 0<m) (a : Fin n → Fin m) : Fin n → Fin m :=
  fun i => ⟨m-1-(a i).val, by omega⟩

lemma flip_flip {m n : ℕ} (hm : 0<m) (a : Fin n → Fin m) : flip hm (flip hm a)=a := by
  funext i
  apply Fin.ext
  simp only [flip]
  omega

lemma wt_flip_add {m n : ℕ} (hm : 0<m) (a : Fin n → Fin m) :
    wt (flip hm a) + wt a = socle m n := by
  unfold wt socle
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [flip]
  rw [← Nat.mul_add]
  congr 1
  omega

lemma card_degree_flip (m n k : ℕ) (hm : 0<m) (hk : k≤socle m n) :
    Fintype.card (Degree m n (socle m n-k)) = Fintype.card (Degree m n k) := by
  apply Fintype.card_congr
  refine { toFun := fun a => ⟨flip hm a.val, ?_⟩
           invFun := fun a => ⟨flip hm a.val, ?_⟩
           left_inv := ?_
           right_inv := ?_ }
  · have h:=wt_flip_add hm a.val; have h' := a.property; omega
  · have h:=wt_flip_add hm a.val; have h' := a.property; omega
  · intro a; apply Subtype.ext; exact flip_flip hm a.val
  · intro a; apply Subtype.ext; exact flip_flip hm a.val

lemma first_bound {m n : ℕ} (hm : 2≤m) (he : Even m) (a : Degree m (n+3) 2) :
    (a.val 0).val+1<m := by
  have ha := a.property
  have hsum : (a.val 0).val + ∑ i : Fin (n+2), (i.val+2)*(a.val i.succ).val = 2 := by
    simpa [wt, Fin.sum_univ_succ] using ha
  have h0 : (a.val 0).val≤2 := by omega
  by_cases hm4 : 4≤m
  · omega
  have hm2 : m=2 := by obtain ⟨c,hc⟩ := he; omega
  subst m
  by_contra h
  have ha0 : (a.val 0).val=1 := by omega
  have htail : (∑ i : Fin (n+2), (i.val+2)*(a.val i.succ).val)=1 := by omega
  have hz : ∀ i : Fin (n+2), (a.val i.succ).val=0 := by
    intro i
    have hle : (i.val+2)*(a.val i.succ).val ≤
        ∑ j : Fin (n+2), (j.val+2)*(a.val j.succ).val :=
      Finset.single_le_sum (f := fun j : Fin (n+2) => (j.val+2)*(a.val j.succ).val) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    rw [htail] at hle
    by_contra hnon
    have hp : 1≤(a.val i.succ).val := by omega
    have hh := Nat.mul_le_mul_left (i.val+2) hp
    omega
  have hzero : (∑ i : Fin (n+2), (i.val+2)*(a.val i.succ).val)=0 :=
    Finset.sum_eq_zero (fun i _ => by rw [hz i,mul_zero])
  omega

def bump {m n : ℕ} (hm : 2≤m) (he : Even m) (a : Degree m (n+3) 2) :
    Degree m (n+3) 3 := by
  let b : Fin (n+3) → Fin m := Function.update a.val 0
    ⟨(a.val 0).val+1,first_bound hm he a⟩
  refine ⟨b,?_⟩
  have h := a.property
  unfold wt at h ⊢
  rw [Fin.sum_univ_succ] at h ⊢
  have heq : ∀ i : Fin (n+2), b i.succ=a.val i.succ := fun i =>
    Function.update_of_ne i.succ_ne_zero ..
  simp only [heq]
  simp only [b,Function.update_self,Fin.val_zero,zero_add,one_mul]
  simp only [Fin.val_zero,zero_add,one_mul] at h
  omega

lemma bump_inj {m n : ℕ} (hm : 2≤m) (he : Even m) :
    Function.Injective (bump (n:=n) hm he) := by
  intro a b h
  apply Subtype.ext
  funext i
  have hi := congrArg (fun x : Degree m (n+3) 3 => x.val i) h
  by_cases h0 : i=0
  · subst i; apply Fin.ext
    have hj := congrArg Fin.val hi
    simp [bump] at hj
    omega
  · simpa [bump,Function.update_of_ne h0] using hi

def deg3NoFirst {m n : ℕ} (hm : 2≤m) : Degree m (n+3) 3 := by
  let b : Fin (n+3) → Fin m := Function.update (fun _=>⟨0,by omega⟩) 2 ⟨1,by omega⟩
  refine ⟨b,?_⟩
  unfold wt
  rw [Finset.sum_eq_single (2 : Fin (n+3))]
  · simp [b]
  · intro i hi hn
    simp [b,Function.update_of_ne hn]
  · simp

lemma bump_not_surj {m n : ℕ} (hm : 2≤m) (he : Even m) :
    ¬ Function.Surjective (bump (n:=n) hm he) := by
  intro h
  obtain ⟨a,ha⟩:=h (deg3NoFirst hm)
  have hz:=congrArg (fun x : Degree m (n+3) 3 => (x.val 0).val) ha
  have h02 : (0:Fin (n+3))≠2 := by
    intro h
    have hh := congrArg Fin.val h
    change 0 = 2 at hh
    omega
  simp [bump,deg3NoFirst,Function.update_of_ne h02] at hz

theorem degree3_gt_degree2 (m n : ℕ) (hm : 2≤m) (he : Even m) :
    (hilbertProduct m (n+3)).coeff 2 < (hilbertProduct m (n+3)).coeff 3 := by
  rw [coeff_hilbertProduct,coeff_hilbertProduct]
  exact Fintype.card_lt_of_injective_not_surjective _ (bump_inj hm he) (bump_not_surj hm he)

lemma socle_ge_six (m n : ℕ) (hm:2≤m) : 6≤socle m (n+3) := by
  unfold socle
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [Fin.val_zero,Fin.val_succ]
  have h : 1≤m-1 := by omega
  have h1 := Nat.mul_le_mul_left 1 h
  have h2 := Nat.mul_le_mul_left 2 h
  have h3 := Nat.mul_le_mul_left 3 h
  omega

theorem hilbert_dim_obstruction (m n : ℕ) (hm : 2≤m) (he : Even m) :
    (hilbertProduct m (n+3)).coeff (socle m (n+3)-2) <
      (hilbertProduct m (n+3)).coeff 3 := by
  have hd:=socle_ge_six m n hm
  rw [coeff_hilbertProduct,card_degree_flip m (n+3) 2 (by omega) (by omega),
    ←coeff_hilbertProduct]
  exact degree3_gt_degree2 m n hm he

/-- Applies to the actual graded pieces of A(m,n) upon the source's
established Eq. (1.2): their dimensions equal these literal coefficients.
In particular it applies to every primitive degree-three multiplication map.
No such map can have zero kernel, for every even m≥2 and every n≥3. -/
theorem no_injective_primitive3 (m n : ℕ) (hm : 2≤m) (he : Even m)
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (hV : Module.finrank ℚ V = (hilbertProduct m (n+3)).coeff 3)
    (hW : Module.finrank ℚ W =
      (hilbertProduct m (n+3)).coeff (socle m (n+3)-2))
    (L : V →ₗ[ℚ] W) : ¬ Function.Injective L := by
  intro h
  have hle:=LinearMap.finrank_le_finrank_of_injective h
  rw [hV,hW] at hle
  exact (not_lt_of_ge hle) (hilbert_dim_obstruction m n hm he)

theorem exists_nonzero_primitive3 (m n : ℕ) (hm : 2≤m) (he : Even m)
    {V W : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module ℚ W] [FiniteDimensional ℚ W]
    (hV : Module.finrank ℚ V = (hilbertProduct m (n+3)).coeff 3)
    (hW : Module.finrank ℚ W =
      (hilbertProduct m (n+3)).coeff (socle m (n+3)-2))
    (L : V →ₗ[ℚ] W) : ∃ v : V, v≠0 ∧ L v=0 := by
  by_contra! h
  apply no_injective_primitive3 m n hm he hV hW L
  intro x y hxy
  have hz : L (x-y)=0 := by rw [map_sub,hxy,sub_self]
  apply sub_eq_zero.mp
  by_contra hn
  exact (h (x-y) hn) hz

lemma socle_twice (m n : ℕ) : 2*socle m n = (m-1)*n*(n+1) := by
  induction n with
  | zero => simp [socle]
  | succ n ih =>
    unfold socle at ih ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    nlinarith

lemma socle_formula (m n : ℕ) : socle m n = (m-1)*n*(n+1)/2 := by
  have h := socle_twice m n
  omega

#print axioms hilbert_dim_obstruction
#print axioms no_injective_primitive3
#print axioms exists_nonzero_primitive3
#print axioms socle_formula
end AbdallahMcDaniel
