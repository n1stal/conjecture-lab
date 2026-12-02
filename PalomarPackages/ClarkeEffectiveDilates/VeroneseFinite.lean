module
public import VeroneseActual
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section
namespace ClarkeDilates
open scoped BigOperators
noncomputable section

def vertexBound {d:ℕ}(V:Finset (Fin d→ℤ)):ℕ :=
  ∑v:V,∑i:Fin d,(v.val i).natAbs

theorem vertexBound_ge {d:ℕ}(V:Finset (Fin d→ℤ))(v:V)(i:Fin d):
    (v.val i).natAbs≤vertexBound V := by
  have h1:(v.val i).natAbs≤∑j:Fin d,(v.val j).natAbs :=
    Finset.single_le_sum (f:=fun j:Fin d=>(v.val j).natAbs) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  have h2:(∑j:Fin d,(v.val j).natAbs)≤vertexBound V :=
    Finset.single_le_sum (f:=fun w:V=>∑j:Fin d,(w.val j).natAbs) (fun _ _=>Nat.zero_le _) (Finset.mem_univ v)
  omega

theorem pointsBound {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (hV:∀v∈V,v height=1)(k:ℕ)(z:pointsAt V height k)(i:Fin d):
    -(k*vertexBound V:ℕ) ≤ z.val i ∧ z.val i≤(k*vertexBound V:ℕ) := by
  obtain ⟨a,ha,hz⟩:=z.property.1
  have hsum:(∑v:V,a v)=(k:ℝ) := by
    have hh:=hz height
    rw [z.property.2] at hh
    have h1:∀v:V,(v.val height:ℝ)=1:=by intro v; exact_mod_cast hV _ v.property
    simpa [h1] using hh.symm
  have hb (v:V):|(v.val i:ℝ)|≤(vertexBound V:ℝ) := by
    have hv:=vertexBound_ge V v i
    have hAbs:|(v.val i:ℝ)|=(v.val i).natAbs := by
      rw [Nat.cast_natAbs,Int.cast_abs]
    rw [hAbs]
    exact_mod_cast hv
  have h : |(z.val i:ℝ)|≤(k:ℝ)*(vertexBound V:ℝ) := by
    rw [hz i]
    calc
      _≤∑v:V,|a v*(v.val i:ℝ)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑v:V,a v*(vertexBound V:ℝ):=by
        apply Finset.sum_le_sum
        intro v _
        rw [abs_mul,abs_of_nonneg (ha v)]
        exact mul_le_mul_of_nonneg_left (hb v) (ha v)
      _ = _ := by rw [←Finset.sum_mul,hsum]
  have h' := abs_le.mp h
  constructor
  · exact_mod_cast h'.1
  · exact_mod_cast h'.2

theorem finite_pointsAt {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (hV:∀v∈V,v height=1)(k:ℕ):Finite (pointsAt V height k) := by
  let B:=k*vertexBound V
  let f (z:pointsAt V height k):Fin d→Fin (2*B+1) := fun i=>
    ⟨(z.val i+(B:ℤ)).toNat,by
      have h:=pointsBound V height hV k z i
      change -(B:ℤ)≤z.val i ∧ z.val i≤(B:ℤ) at h
      omega⟩
  apply Finite.of_injective f
  intro z w h
  apply Subtype.ext
  funext i
  have hz:=pointsBound V height hV k z i
  have hw:=pointsBound V height hV k w i
  have he:=congrArg Fin.val (congrFun h i)
  change (z.val i+(B:ℤ)).toNat=(w.val i+(B:ℤ)).toNat at he
  change -(B:ℤ)≤z.val i ∧ z.val i≤(B:ℤ) at hz
  change -(B:ℤ)≤w.val i ∧ w.val i≤(B:ℤ) at hw
  omega

theorem finite_fixedAt {d:ℕ}(V:Finset (Fin d→ℤ))(height:Fin d)
    (hV:∀v∈V,v height=1)(σ:Matrix (Fin d) (Fin d) ℤ)(k:ℕ):
    Finite (fixedAt V height σ k) := by
  have := finite_pointsAt V height hV k
  unfold fixedAt
  infer_instance

end
end ClarkeDilates
