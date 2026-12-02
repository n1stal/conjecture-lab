module
public import SubclassBridge
@[expose] public section
namespace DowlingExtensions
open Finset Submodule Module
theorem knormal_add {n:ℕ} (f g:Vec n) (x:Vec n) :
    knormal (f+g) x=knormal f x+knormal g x := by
  change (∑ i, (f i+g i)*x i)=(∑ i,f i*x i)+(∑ i,g i*x i)
  simp [add_mul,sum_add_distrib]
theorem knormal_neg {n:ℕ} (f x:Vec n) :
    knormal (-f) x= -knormal f x := by
  change (∑ i, -(f i)*x i)= -(∑ i,f i*x i)
  simp
theorem neg_ker {n:ℕ} (f:Vec n) : (knormal (-f)).ker=(knormal f).ker := by
  ext x
  simp [LinearMap.mem_ker, knormal_neg]
theorem pair_mem_normalClass {n:ℕ} {S:Set (DSub n)} (hS:IsSubclass S) {f g:Vec n}
    (hf:f∈normalClass S) (hg:g∈normalClass S) {p q:Fin n}
    (hdet:f p*g q-f q*g p≠0)
    (hdir:∀i:Fin n,∃r:Fin n,(r=p∨r=q)∧∃c:ZMod 3,f i=c*f r∧g i=c*g r) :
    f+g∈normalClass S := by
  have hne : f+g≠0 := by
    intro h
    have hp := congrFun h p
    have hq := congrFun h q
    change f p+g p=0 at hp
    change f q+g q=0 at hq
    rw [show f p = -g p from eq_neg_of_add_eq_zero_left hp,
      show f q = -g q from eq_neg_of_add_eq_zero_left hq] at hdet
    apply hdet
    ring
  refine ⟨hne,?_⟩
  have hkerne : (knormal f).ker≠(knormal g).ker := by
    intro h
    obtain ⟨x,hx⟩:=pair_map_surj hdet ((0:ZMod 3),(1:ZMod 3))
    have hx0 : knormal f x=0 := congrArg Prod.fst hx
    have hx1 : knormal g x=1 := congrArg Prod.snd hx
    have hm : x∈(knormal f).ker := hx0
    rw [h] at hm
    have hz : knormal g x=0 := hm
    rw [hx1] at hz
    exact one_ne_zero hz
  have hmod : Modular (knormal f).ker (knormal g).ker := by
    unfold Modular
    rw [pair_ker_spanned hdet hdir]
    exact pair_ker_finrank hdet
  apply hS.2 _ hf.2 _ hg.2 hkerne hmod _ (ker_isHyper hne)
  apply (ksparse_le _).trans
  intro x hx
  change knormal f x=0 ∧ knormal g x=0 at hx
  change knormal (f+g) x=0
  rw [knormal_add, hx.1,hx.2,add_zero]
theorem normalClass_closed {n:ℕ} {S:Set (DSub n)} (hS:IsSubclass S) :
    Closed (normalClass S) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro h; exact h.1 rfl
  · intro x hx
    refine ⟨neg_ne_zero.mpr hx.1,?_⟩
    rw [neg_ker]
    exact hx.2
  · intro f hf g hg hd
    obtain ⟨p,q,hdet,hdir⟩:=support_disjoint_pair hf.1 hg.1 hd
    exact pair_mem_normalClass hS hf hg hdet hdir
  · intro f hf g hg hs hne hneg
    obtain ⟨p,q,hdet,hdir⟩:=support_same_pair hs hne hneg
    exact pair_mem_normalClass hS hf hg hdet hdir
noncomputable section
theorem subclass_count {n:ℕ} (p:Fin n) : Nat.card {S:Set (DSub n)//IsSubclass S} ≤ 2^(exponent p) := by
  classical
  let f : {S:Set (DSub n)//IsSubclass S} → {B:Set (Vec n)//Closed B} :=
    fun S=>⟨normalClass S.val,normalClass_closed S.property⟩
  have hi : Function.Injective f := by
    intro S T h
    apply normalClass_injective
    exact congrArg Subtype.val h
  exact (Nat.card_le_card_of_injective f hi).trans (closed_count p)
theorem subclass_eventual_exponent (ε:ℝ) (hε:0<ε) :
    ∃N:ℕ,∀n≥N,∃a:ℕ, Nat.card {S:Set (DSub n)//IsSubclass S}≤2^a ∧
      (a:ℝ)≤(1/2+ε)*n*2^(n-1) := by
  obtain ⟨N,hN⟩:=upper_eventual ε hε
  refine ⟨N+1,?_⟩
  intro n hn
  have hp : 0<n := by omega
  let p:Fin n:=⟨0,hp⟩
  exact ⟨exponent p,subclass_count p,hN n (by omega) p⟩
end
end DowlingExtensions
