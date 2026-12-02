module
public import FMPCutCount
@[expose] public section
open Finset
namespace FMPInverse
open scoped Classical

theorem cast_card_subtype_indicator {α:Type*}[Fintype α](p:α→Prop)
    [Fintype {x:α//p x}]:
    (Fintype.card {x:α//p x}:ℤ) = ∑x:α,if p x then 1 else 0 := by
  classical
  rw [Fintype.card_subtype]
  rw [← Finset.sum_filter]
  simp

abbrev Survivor (u m:ℕ→ℕ)(lo N K:ℕ) :=
  {x:Fin N→Fin K // ValidCut u m lo N (valAt x) 0 ∧ (N=0 ∨ valAt x 0<lo)}

noncomputable instance (u m:ℕ→ℕ)(lo N K:ℕ):Fintype (Survivor u m lo N K) := Fintype.ofFinite _

theorem signed_cut_count (u m:ℕ→ℕ)(lo N K:ℕ)
    (hU:Antitone u)(hM:∀i,m i≤lo):
    (∑ h∈range (N+1),(-1:ℤ)^(N-h)*
      (Fintype.card (WeakSeq lo (u h) h K):ℤ)*
      (Fintype.card (DescSeq u m h (N-h) K):ℤ)) =
      (-1:ℤ)^N*(Fintype.card (Survivor u m lo N K):ℤ) := by
  classical
  have h:∀ h∈range (N+1),(-1:ℤ)^(N-h)*
      (Fintype.card (WeakSeq lo (u h) h K):ℤ)*
      (Fintype.card (DescSeq u m h (N-h) K):ℤ)=
      ∑x:Fin N→Fin K,if ValidCut u m lo N (valAt x) h then (-1:ℤ)^(N-h) else 0 := by
    intro h hh
    rw [mul_assoc,←Nat.cast_mul,←card_cutSet u m lo N K h (by simpa using hh)]
    rw [cast_card_subtype_indicator]
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    split <;> simp_all
  rw [sum_congr rfl h,sum_comm]
  have he:∀ x:Fin N→Fin K,
      (∑h∈range (N+1),if ValidCut u m lo N (valAt x) h then (-1:ℤ)^(N-h) else 0) =
      if ValidCut u m lo N (valAt x) 0 ∧ (N=0∨valAt x 0<lo) then (-1:ℤ)^N else 0 := by
    intro x
    rw [←sum_filter]
    exact signed_cut_convolution u m lo N (valAt x) hU hM
  rw [sum_congr rfl (fun x _=>he x),cast_card_subtype_indicator,mul_sum]
  apply sum_congr rfl
  intro x hx
  split <;> simp_all

#print axioms signed_cut_count
end FMPInverse
