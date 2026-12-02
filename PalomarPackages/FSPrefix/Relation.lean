module
public import Algebra
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
@[expose] public section
open Finset
namespace FSPrefix

theorem positive_integer_collision {ι κ : Type} [Fintype ι] [Fintype κ]
    (w : κ→ι→ℚ) (hc:Fintype.card κ<Fintype.card ι) :
    ∃ m n : ι→ℕ, (∀ i,0<m i ∧ 0<n i) ∧ m≠n ∧
      ∀ j, (∑ i,(m i:ℚ)*w j i)=∑ i,(n i:ℚ)*w j i := by
  classical
  let f : (ι→ℚ)→ₗ[ℚ](κ→ℚ) := Matrix.mulVecLin (fun j i=>w j i)
  have hker : ∃ x:ι→ℚ,x≠0 ∧ f x=0 := by
    by_contra! H
    have hinj : Function.Injective f := by
      intro x y hxy
      apply sub_eq_zero.mp
      by_contra hne
      exact H _ hne (by rw [map_sub,hxy,sub_self])
    have h:=LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi,Module.finrank_pi] at h
    omega
  obtain ⟨x,hx,hfx⟩:=hker
  let D := ∏ i,(x i).den
  have hD:0<D := by
    have hn : D≠0 := prod_ne_zero_iff.mpr (fun i _=>(Rat.den_pos (x i)).ne' )
    omega
  have hdiv (i:ι) :(x i).den∣D := dvd_prod_of_mem _ (mem_univ i)
  let z : ι→ℤ := fun i=>((D/(x i).den:ℕ):ℤ)*(x i).num
  have hcast (i:ι) : (z i:ℚ)=(D:ℚ)*x i := by
    unfold z
    rw [Int.cast_mul,Int.cast_natCast]
    conv_rhs => rw [←Rat.num_div_den (x i)]
    have hmul : ((x i).den:ℚ)*(D/(x i).den:ℕ)=(D:ℚ) := by
      exact_mod_cast Nat.mul_div_cancel' (hdiv i)
    have hden : ((x i).den:ℚ)≠0 := by exact_mod_cast (Rat.den_pos (x i)).ne'
    field_simp [hden]
    calc
      _ = ((x i).num:ℚ)*(((x i).den:ℚ)*(D/(x i).den:ℕ)) := by ring
      _ = _ := by rw [hmul]
  let m : ι→ℕ:=fun i=>(z i).toNat+1
  let n : ι→ℕ:=fun i=>(-z i).toNat+1
  have hmn (i:ι) : (m i:ℚ)-(n i:ℚ)=(D:ℚ)*x i := by
    rw [←hcast]
    dsimp [m,n]
    have h := Int.toNat_sub_toNat_neg (z i)
    exact_mod_cast (show ((z i).toNat:ℤ)+1-(((-z i).toNat:ℤ)+1)=z i by linarith)
  refine ⟨m,n,fun i=>⟨by simp [m],by simp [n]⟩,?_,?_⟩
  · intro he
    apply hx
    funext i
    have hi:=hmn i
    rw [he,sub_self] at hi
    have hd : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
    exact (mul_eq_zero.mp hi.symm).resolve_left hd
  · intro j
    have hsum : ∑ i,x i*w j i=0 := by
      have h:=congrFun hfx j
      change (∑ i,w j i*x i)=0 at h
      simpa only [mul_comm] using h
    apply sub_eq_zero.mp
    rw [←sum_sub_distrib]
    have he : (∑ i,((m i:ℚ)*w j i-(n i:ℚ)*w j i))=
        (D:ℚ)*∑ i,x i*w j i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [←sub_mul,hmn]
      ring
    rw [he,hsum,mul_zero]

noncomputable def constraint (c:ℕ) (j:Fin 3 ⊕ Fin c ⊕ Fin c) (i:Fin (2*c+4)) : ℚ :=
  match j with
  | .inl k => if k.val=0 then 1 else if k.val=1 then (i.val+1:ℕ) else lengthAt i.val
  | .inr (.inl k) => PowerSeries.coeff k.val (LD i.val)
  | .inr (.inr k) => PowerSeries.coeff k.val ((p i.val)⁻¹)

theorem all_prefix_collision (c:ℕ) :
    ∃ m n:Fin (2*c+4)→ℕ,
      (∀ i,0<m i ∧ 0<n i) ∧ m≠n ∧
      (∑ i,m i)=(∑ i,n i) ∧
      (∑ i,lengthAt i.val*m i)=(∑ i,lengthAt i.val*n i) ∧
      Jet c (FaceSeries m) (FaceSeries n) := by
  classical
  obtain ⟨m,n,hpos,hne,he⟩:=positive_integer_collision (constraint c)
    (by simp [Fintype.card_sum]; omega)
  have hs : (∑ i,m i)=(∑ i,n i) := by
    have h:=he (.inl 0)
    simp [constraint] at h
    exact_mod_cast h
  have hp : (∑ i,(i.val+1)*m i)=(∑ i,(i.val+1)*n i) := by
    have h:=he (.inl 1)
    simp [constraint] at h
    have hn : (∑ i,m i*(i.val+1))=(∑ i,n i*(i.val+1)) := by exact_mod_cast h
    simpa only [mul_comm] using hn
  have hN : (∑ i,lengthAt i.val*m i)=(∑ i,lengthAt i.val*n i) := by
    have h:=he (.inl 2)
    simp [constraint] at h
    have hn : (∑ i,m i*lengthAt i.val)=(∑ i,n i*lengthAt i.val) := by exact_mod_cast h
    simpa only [mul_comm] using hn
  have hl:Jet c (logSum m) (logSum n) := by
    intro k hk
    have h:=he (.inr (.inl ⟨k,hk⟩))
    simp only [constraint] at h
    simp [logSum,map_sum]
    exact h
  have hi:Jet c (invSum m) (invSum n) := by
    intro k hk
    have h:=he (.inr (.inr ⟨k,hk⟩))
    simp only [constraint] at h
    simp [invSum,map_sum]
    exact h
  exact ⟨m,n,hpos,hne,hs,hN,face_jet m n hs hp hl hi⟩

end FSPrefix
