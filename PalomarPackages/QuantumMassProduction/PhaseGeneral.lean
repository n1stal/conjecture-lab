module
public import PhaseTelescoping
public import BitEncoding
public import Mathlib.Analysis.Complex.Circle
@[expose] public section
namespace MassProduction
noncomputable section
variable {G:Type*} [CommGroup G]

def phaseRatioAt {D:ℕ} (f:Fin D→G) (v:Fin D):G :=
  if h:0<v.val then f ⟨v.val-1,by omega⟩/f v else 1

def phaseConstantAt {D:ℕ} (hD:0<D) (f:Fin D→G):G :=
  f ⟨D-1,by omega⟩^D / ∏ v:Fin D,(phaseRatioAt f v)^v.val

theorem phase_sorted_ranks_at {D:ℕ} (hD:0<D) (f:Fin D→G) (x:Fin D→Fin D)
    (σ:Equiv.Perm (Fin (2*D))) (hs:Monotone (keys x ∘ σ)) :
    (∏ i:Fin D,f (x i)) = phaseConstantAt hD f *
      ∏ v:Fin D,phaseRatioAt f v ^ (σ.symm (leftIndex D v)).val := by
  cases D with
  | zero=>omega
  | succ n=>
    have hh : ∀ j:Fin n,phaseRatioAt f j.succ=phaseRatio f j:=by
      intro j
      unfold phaseRatioAt phaseRatio
      rw [dite_eq_left (by exact Nat.succ_pos _)]
      rfl
    have h0:phaseRatioAt f (0:Fin (n+1))=1:=by simp [phaseRatioAt]
    have hc:phaseConstantAt hD f=phaseConstant f:=by
      unfold phaseConstantAt phaseConstant
      rw [Fin.prod_univ_succ,h0,one_pow,one_mul]
      congr 1
    rw [hc]
    conv_rhs => rw [Fin.prod_univ_succ,h0,one_pow,one_mul]
    simpa [hh] using phase_sorted_ranks f x σ hs

theorem prod_bit_pow {G:Type*} [CommGroup G] (z:G) (a:ℕ) (w:ℕ) (ha:a<2^w) :
    (∏ i:Fin w,if a.testBit i.val then z^(2^i.val) else 1) = z^a := by
  have h:=keyValue_sum (Nat.testBit a) w
  rw [testBit_value a w ha] at h
  conv_rhs => rw [h,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i hi
  split <;> simp

#print axioms phase_sorted_ranks_at
end
end MassProduction
