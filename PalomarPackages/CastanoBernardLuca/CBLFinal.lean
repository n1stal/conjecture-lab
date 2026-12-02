module
public import CBLArithmetic
public import CBLSource
@[expose] public section
namespace CBL

theorem extension_logconvex : ExtensionExists := by
  intro W hW hlen N
  obtain ⟨M,n,L,hMsum,hN,hL,hM,hlo,hhi,hconv⟩:=transition_logconvex W hW hlen N
  refine ⟨M,n,L,hMsum,hN,hL,hM,hlo,hhi,?_⟩
  have h1:((n-L:ℕ):ℤ)<2*(M:ℤ):=by omega
  have h2:((n+L:ℕ):ℤ)<2*(M:ℤ):=by exact_mod_cast hhi
  have h3:(n:ℤ)<2*(M:ℤ):=by omega
  rw [block_identity W M _ (by omega) h1,block_identity W M _ (by omega) h2,
    block_identity W M _ (by omega) h3]
  exact hconv

theorem castano_bernard_luca_false :
    ∃ A:Set ℕ, 1∈A ∧ (∀ a∈A,0<a) ∧ (∀ j:ℕ,PropertyP A (j+1)) ∧
      ¬∃ N:ℕ, ∀ n≥N, rhoZero A (n+1)<rhoZero A n :=
  ratio_counterexample extension_logconvex

#print axioms extension_logconvex
#print axioms castano_bernard_luca_false
end CBL
