module
public import FieldGeometry
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
@[expose] public section
namespace DowlingExtensions
open Finset Submodule Module
noncomputable section
variable {K : Type*} [Field K]
theorem pair_map_surj {n:ℕ} {f g:KV K n} {p q:Fin n}
    (hdet:f p*g q-f q*g p≠0) : Function.Surjective ((knormal f).prod (knormal g)) := by
  intro u
  let d := f p*g q-f q*g p
  let a := (u.1*g q-f q*u.2)/d
  let b := (f p*u.2-u.1*g p)/d
  refine ⟨Pi.single p a+Pi.single q b,?_⟩
  apply Prod.ext
  · change knormal f (Pi.single p a+Pi.single q b)=u.1
    rw [map_add,knormal_single,knormal_single]
    dsimp [a,b]
    rw [←mul_div_assoc,←mul_div_assoc,←add_div]
    have h : f p * (u.1 * g q - f q * u.2) + f q * (f p * u.2 - u.1 * g p) = u.1*d := by
      dsimp [d]; ring
    rw [h,mul_div_cancel_right₀ _ hdet]
  · change knormal g (Pi.single p a+Pi.single q b)=u.2
    rw [map_add,knormal_single,knormal_single]
    dsimp [a,b]
    rw [←mul_div_assoc,←mul_div_assoc,←add_div]
    have h : g p * (u.1 * g q - f q * u.2) + g q * (f p * u.2 - u.1 * g p) = u.2*d := by
      dsimp [d]; ring
    rw [h,mul_div_cancel_right₀ _ hdet]
theorem pair_ker_finrank {n:ℕ} {f g:KV K n} {p q:Fin n}
    (hdet:f p*g q-f q*g p≠0) :
    finrank K ↥((knormal f).ker ⊓ (knormal g).ker)+2=n := by
  have h := LinearMap.finrank_range_add_finrank_ker ((knormal f).prod (knormal g))
  rw [LinearMap.range_eq_top.mpr (pair_map_surj hdet),finrank_top,Module.finrank_prod,
    Module.finrank_self,LinearMap.ker_prod,Module.finrank_pi_fintype] at h
  simp at h
  omega
theorem pair_ker_spanned {n:ℕ} {f g:KV K n} {p q:Fin n}
    (hdet:f p*g q-f q*g p≠0)
    (hdir:∀i:Fin n,∃ r:Fin n, (r=p ∨ r=q) ∧ ∃c:K,f i=c*f r ∧ g i=c*g r) :
    ksparse ((knormal f).ker ⊓ (knormal g).ker)=((knormal f).ker ⊓ (knormal g).ker) := by
  classical
  choose r hr c hf hg using hdir
  let U := (knormal f).ker ⊓ (knormal g).ker
  apply le_antisymm (ksparse_le U)
  intro x hx
  have hfg : knormal f x=0 ∧ knormal g x=0 := hx
  let a : Fin n→KV K n := fun i=>Pi.single i (1:K)-c i•Pi.single (r i) (1:K)
  have ha : ∀i,a i∈ksparse U := by
    intro i
    apply ksparse_mem (ksparse_adjust i (r i) _)
    change knormal f (a i)=0∧knormal g (a i)=0
    dsimp [a]
    constructor
    · rw [map_sub,map_smul,knormal_single,knormal_single,mul_one,mul_one]
      change f i-c i*f (r i)=0
      rw [hf i,sub_self]
    · rw [map_sub,map_smul,knormal_single,knormal_single,mul_one,mul_one]
      change g i-c i*g (r i)=0
      rw [hg i,sub_self]
  let d : KV K n := x-∑ i,x i•a i
  have hdU : d∈U := sub_mem hx (ksparse_le U (sum_mem fun i _=>smul_mem _ _ (ha i)))
  have hd : knormal f d=0∧knormal g d=0 := hdU
  have hform : d=∑ i,(x i*c i)•Pi.single (r i) (1:K) := by
    dsimp [d,a]
    simp_rw [smul_sub,smul_smul,sum_sub_distrib,coordinate_expand]
    rw [sub_sub_cancel]
  have hzero : ∀k,k≠p→k≠q→d k=0 := by
    intro k hp hq
    rw [hform,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    rcases hr i with h|h <;> simp [h,Pi.single_eq_of_ne hp,Pi.single_eq_of_ne hq]
  have hpq : p≠q := by intro h; apply hdet; simp [h]
  have hsplit : d=Pi.single p (d p)+Pi.single q (d q) := by
    funext i
    by_cases h:i=p
    · subst i; simp [Pi.single_eq_of_ne hpq]
    by_cases h':i=q
    · subst i; simp [Pi.single_eq_of_ne hpq.symm]
    · simp [hzero _ h h',Pi.single_eq_of_ne h,Pi.single_eq_of_ne h']
  rw [hsplit,map_add,map_add,knormal_single,knormal_single,knormal_single,knormal_single] at hd
  have hdp : d p=0 := by
    apply (mul_eq_zero.mp (show (f p*g q-f q*g p)*d p=0 by linear_combination g q*hd.1-f q*hd.2)).resolve_left hdet
  have hdq : d q=0 := by
    apply (mul_eq_zero.mp (show (f p*g q-f q*g p)*d q=0 by linear_combination f p*hd.2-g p*hd.1)).resolve_left hdet
  have hd0 : d=0 := by rw [hsplit,hdp,hdq,Pi.single_zero,Pi.single_zero,add_zero]
  have he : x=∑ i,x i•a i := sub_eq_zero.mp hd0
  rw [he]
  exact sum_mem fun i _=>smul_mem _ _ (ha i)
end
end DowlingExtensions
