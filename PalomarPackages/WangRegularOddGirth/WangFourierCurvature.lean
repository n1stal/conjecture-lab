module
public import WangProfileCurvature
@[expose] public section
open Finset
open scoped BigOperators
namespace WangRegular
theorem weighted_shift (m:ℕ)(q:Fin (2*m+1)→ℝ)(j:Fin (2*m+1)):
    ∑i,phase m i*(q (i+j):ℂ) =
      phase m (-j)*∑i,phase m i*(q i:ℂ):=by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight j) _ _ ?_
  intro i
  change phase m i*(q (i+j):ℂ)=phase m (-j)*(phase m (i+j)*(q (i+j):ℂ))
  rw [←mul_assoc,←phase_add,show -j+(i+j)=i by abel]
noncomputable def antileft (m:ℕ):Fin (2*m+1):=⟨m,by omega⟩
noncomputable def antiright (m:ℕ)(hm:1≤m):Fin (2*m+1):=⟨m+1,by omega⟩
theorem antileft_neg (m:ℕ)(hm:1≤m):-(antileft m)=antiright m hm:=by
  have H:antileft m+antiright m hm=0:=by
    apply Fin.ext
    rw [Fin.val_add,Fin.val_zero]
    change (m+(m+1))%(2*m+1)=0
    rw [show m+(m+1)=2*m+1 by omega,Nat.mod_self]
  exact (neg_eq_iff_add_eq_zero).mpr H
theorem curvature_weighted (m:ℕ)(hm:1≤m):
    let S:=∑i,phase m i*(centered m i:ℂ)
    (2+phase m (-1)+phase m 1)*S =
      2+(((-1:ℝ)^(m-1)):ℂ)*(phase m (antileft m)+phase m (antiright m hm)):=by
  dsimp only
  let g:=2*m+1
  let p:=centered m
  have hu:antileft m ≠ 0:=by
    intro h
    have hh:=congrArg Fin.val h
    change m=0 at hh
    omega
  have hv:antiright m hm ≠ 0:=by
    intro h
    have hh:=congrArg Fin.val h
    change m+1=0 at hh
    omega
  have huv:antileft m≠antiright m hm:=by
    intro h
    have hh:=congrArg Fin.val h
    change m=m+1 at hh
    omega
  have C (i:Fin g):2*p i+p (i+1)+p (i-1)=
      (if i=0 then 2 else 0)+(if i=antileft m then (-1:ℝ)^(m-1) else 0)+
      (if i=antiright m hm then (-1:ℝ)^(m-1) else 0):=by
    rw [profile_curvature m hm]
    have e0:(i=0) ↔ i.val=0:=by rw [Fin.ext_iff,Fin.val_zero]
    have e1:(i=antileft m) ↔ i.val=m:=by rw [Fin.ext_iff];rfl
    have e2:(i=antiright m hm) ↔ i.val=m+1:=by rw [Fin.ext_iff];rfl
    simp only [←e0,←e1,←e2]
    by_cases h0:i=0
    · subst i;simp [hu.symm,hv.symm]
    by_cases h1:i=antileft m
    · subst i;simp [hu,huv]
    by_cases h2:i=antiright m hm
    · subst i;simp [hv,huv.symm]
    simp [h0,h1,h2]
  have H : ∑i:Fin g,phase m i*((2*p i+p (i+1)+p (i-1):ℝ):ℂ) =
       2+(((-1:ℝ)^(m-1)):ℂ)*(phase m (antileft m)+phase m (antiright m hm)) :=by
    simp [C,Complex.ofReal_add,apply_ite Complex.ofReal,mul_add,Finset.sum_add_distrib,mul_ite,phase_zero]
    ring
  have E : ∑i:Fin g,phase m i*((2*p i+p (i+1)+p (i-1):ℝ):ℂ) =
      (2+phase m (-1)+phase m 1)*∑i,phase m i*(p i:ℂ) :=by
    push_cast
    simp only [mul_add,Finset.sum_add_distrib]
    have left : ∑i:Fin g,phase m i*(2*(p i:ℂ))=2*∑i,phase m i*(p i:ℂ):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [left,weighted_shift m p 1]
    simp only [sub_eq_add_neg]
    have R:=weighted_shift m p (-1)
    rw [neg_neg] at R
    rw [R]
    ring
  rw [E] at H
  exact H
#print axioms curvature_weighted
end WangRegular
