module
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace GillBell.Packing
open scoped BigOperators
noncomputable section

abbrev Coef (A B : Type) := ℝ × (A → ℝ) × (B → A → ℝ)
def bit (b : Bool) : ℝ := if b then 1 else 0
@[simp] theorem bit_false : bit false = 0 := rfl
@[simp] theorem bit_true : bit true = 1 := rfl
def spike {A : Type} [DecidableEq A] (i : A) (k : A) : Bool := decide (k=i)
@[simp] theorem bit_spike {A : Type} [DecidableEq A] (i k : A) :
    bit (spike i k) = if k=i then 1 else 0 := by by_cases h:k=i <;> simp [bit,spike,h]

variable {A B : Type} [Fintype A] [Fintype B]
def ev (τ : B → A → ℝ) (z : Coef A B) (a : A → Bool) (b : B → Bool) : ℝ :=
  z.1 + (∑ i,z.2.1 i * bit (a i)) +
    ∑ j,((∑ i,z.2.2 j i * bit (a i))-(∑ i,z.2.2 j i * τ j i))*bit (b j)

theorem ev_zero_inj (τ : B → A → ℝ) (z : Coef A B)
    (h : ∀ a b, ev τ z a b=0) : z=0 := by
  classical
  have hc:=h (fun _=>false) (fun _=>false)
  simp [ev] at hc
  have hu (i:A) : z.2.1 i=0 := by
    have hh:=h (spike i) (fun _=>false)
    simpa [ev,hc,mul_ite] using hh
  have hbase (j:B) : (∑ i,z.2.2 j i*τ j i)=0 := by
    have hh:=h (fun _=>false) (spike j)
    simpa [ev,hc,mul_ite] using hh
  have hv (j:B) (i:A) : z.2.2 j i=0 := by
    have hh:=h (spike i) (spike j)
    simpa [ev,hc,hu,hbase,mul_ite] using hh
  exact Prod.ext hc (Prod.ext (funext hu) (funext (fun j=>funext (hv j))))

def evMap {T : Type} (τ : B → A → ℝ) (a : T → A → Bool) (b : T → B → Bool) :
    Coef A B →ₗ[ℝ] (T → ℝ) where
  toFun z := fun t=>ev τ z (a t) (b t)
  map_add' z z' := by
    funext t
    simp [ev,add_mul,Finset.sum_add_distrib,add_sub_add_comm]
    ring
  map_smul' r z := by
    funext t
    simp [ev,mul_assoc,←Finset.mul_sum,←mul_sub,←mul_add]

theorem evMap_full_inj (τ : B→A→ℝ) :
    Function.Injective (evMap τ (fun p:(A→Bool)×(B→Bool)=>p.1) (fun p=>p.2)) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro z hz
  apply ev_zero_inj τ
  intro a b
  exact congrFun (show evMap τ (fun p:(A→Bool)×(B→Bool)=>p.1) (fun p=>p.2) z=0 from hz) (a,b)

/-- A codimension-one tight-set restriction cannot contain more than one
independent kernel vector even on the smaller shifted feature subspace. -/
theorem factor_rank {T R : Type} [Fintype T]
    (τ:B→A→ℝ) (a:R→A→Bool) (b:R→B→Bool)
    (u:T→A→Bool) (v:T→B→Bool) (pattern:R→T)
    (hfaith:∀ z r, ev τ z (a r) (b r)=ev τ z (u (pattern r)) (v (pattern r)))
    (F:((A→Bool)×(B→Bool))→ℝ)
    (hfacet:∀ z, (∀ r,ev τ z (a r) (b r)=0) →
      ∃ k:ℝ,∀ w:((A→Bool)×(B→Bool)), ev τ z w.1 w.2=k*F w) :
    1+Fintype.card A+Fintype.card B*Fintype.card A ≤ Fintype.card T+1 := by
  classical
  let M := evMap τ u v
  let S := evMap τ (fun p:(A→Bool)×(B→Bool)=>p.1) (fun p=>p.2)
  have hs : Function.Injective S := evMap_full_inj τ
  have hk : (LinearMap.ker M).map S ≤ Submodule.span ℝ {F} := by
    rintro _ ⟨z,hz,rfl⟩
    have hz' : ∀ r,ev τ z (a r) (b r)=0 := fun r=> by
      rw [hfaith]
      exact congrFun (show M z=0 from hz) (pattern r)
    obtain ⟨k,hk⟩:=hfacet z hz'
    apply Submodule.mem_span_singleton.mpr
    exact ⟨k,funext (fun w=>(hk w).symm)⟩
  have hk' : Module.finrank ℝ (LinearMap.ker M) ≤ 1 := by
    calc
      _ = Module.finrank ℝ ((LinearMap.ker M).map S) :=
        (Submodule.equivMapOfInjective S hs (LinearMap.ker M)).finrank_eq
      _ ≤ Module.finrank ℝ (Submodule.span ℝ {F}) := Submodule.finrank_mono hk
      _ ≤ 1 := by
        by_cases hF:F=0
        · rw [hF,Submodule.span_zero_singleton,finrank_bot]
          decide
        · exact (finrank_span_singleton hF).le
  have hi := (LinearMap.range M).finrank_le
  have hr := M.finrank_range_add_finrank_ker
  have hdim : Module.finrank ℝ (Coef A B) = 1+Fintype.card A+Fintype.card B*Fintype.card A := by
    simp [Coef,Module.finrank_prod,Module.finrank_pi_fintype,Nat.add_assoc]
  rw [hdim] at hr
  rw [Module.finrank_pi] at hi
  omega

/-- On a shared column support, active responses are determined unless
the field ties. At a tie all coordinates equal the single tie pattern,
so every shifted cross feature still factors through the Alice pattern. -/
theorem stable_ev (τ : B→A→ℝ) (z:Coef A B) (a:A→Bool) (b v:B→Bool)
    (h : ∀ j,b j=v j ∨ ∀ i,bit (a i)=τ j i) :
    ev τ z a b=ev τ z a v := by
  unfold ev
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rcases h j with e|e
  · rw [e]
  · simp_rw [e]
    simp

theorem support_packing (τ : B→A→ℝ) {R : Type} (a:R→A→Bool) (b:R→B→Bool)
    (response:(A→Bool)→B→Bool)
    (htie:∀ r j,b r j=response (a r) j ∨ ∀ i,bit (a r i)=τ j i)
    (F:((A→Bool)×(B→Bool))→ℝ)
    (hfacet:∀ z, (∀ r,ev τ z (a r) (b r)=0) →
      ∃ k:ℝ, ∀ w:((A→Bool)×(B→Bool)), ev τ z w.1 w.2=k*F w) :
    Fintype.card A*(Fintype.card B+1)≤2^Fintype.card A := by
  classical
  have h := factor_rank τ a b id response a
    (fun z r=>stable_ev τ z (a r) (b r) (response (a r)) (htie r)) F hfacet
  simp at h
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm (Fintype.card A) (Fintype.card B)]
  omega

#print axioms ev_zero_inj
#print axioms support_packing
end
end GillBell.Packing
