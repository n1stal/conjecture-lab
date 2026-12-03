module
public import TwoSupport
public import SupportPackingBridge
public import Mathlib.Data.Fin.Tuple.Reflection
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace GillBell.Three
open scoped BigOperators
noncomputable section
variable {Y Z : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Z]
abbrev Word := Fin 3 → Bool
abbrev Co := ℝ × (Fin 3 → ℝ)
def aff (z:Co) (a:Word) : ℝ := z.1+∑i,z.2 i*Packing.bit (a i)
def fibre (W:Y→Fin 3→Z→Bool→ℝ) (L:ℝ) (y:Y) (p:Z) : Set Word :=
  {a|∃b,payoff W b a=L ∧ b y=p}
def roster (W:Y→Fin 3→Z→Bool→ℝ) (L:ℝ) (y:Y) (p:Z) : Finset Word := by
  classical exact Finset.univ.filter (· ∈ fibre W L y p)
omit [DecidableEq Y] [DecidableEq Z] in
@[simp] theorem mem_roster (W:Y→Fin 3→Z→Bool→ℝ) (L:ℝ) (y:Y) (p:Z) (a:Word) :
    a∈roster W L y p ↔ a∈fibre W L y p := by classical simp [roster]
def field (W:Y→Fin 3→Z→Bool→ℝ) (y:Y) (p:Z) (a:Word) : ℝ :=
  ∑i,W y i p (a i)
abbrev NoQ (W:Y→Fin 3→Z→Bool→ℝ) (L:ℝ) :=
  ∀ a₂ a₃ b₂ b₃ ε u v,0<ε → restrictedBornScore W a₂ a₃ b₂ b₃ ε u v≤L

theorem aff_on_fibre (W:Y→Fin 3→Z→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (hm:∀b a,payoff W b a≤L) (y:Y) (p:Z) (z:Co)
    (hz:∀a∈fibre W L y p,aff z a=0) : z=0 := by
  classical
  let H : Y→Fin 3→Z→Bool→ℝ := fun j i q s=>
      if j=y ∧ q=p then (if i=0 then z.1 else 0)+z.2 i*Packing.bit s else 0
  have he (b:Y→Z) (a:Word) :
      payoff H b a=if b y=p then aff z a else 0 := by
    unfold payoff
    rw [Finset.sum_eq_single y]
    · by_cases hh:b y=p <;> simp [H,hh,aff,Finset.sum_add_distrib,Finset.sum_ite_eq']
    · intro j _ hj
      simp [H,hj]
    · simp
  obtain ⟨k,hk⟩:=hf.1 H 0 (fun b a h=>by
    rw [he]
    by_cases hh:b y=p
    · simp [hh,hz a ⟨b,h,hh⟩]
    · simp [hh])
  have hk' (a:Word) : -aff z a=k*(L-payoff W (fun _=>p) a) := by
    simpa [he] using hk (fun _=>p) a
  have delta (u:Word) (i:Fin 3) (s:Bool) :
      aff z (Function.update u i s)-aff z u = z.2 i*(Packing.bit s-Packing.bit (u i)) := by
    simp only [aff,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · simp [mul_sub]
    · intro j _ hj
      simp [Function.update_of_ne hj]
    · simp
  have hco (i:Fin 3) : z.2 i=0 := by
    obtain ⟨b₀,a₀,h₀,hb₀,ha₀⟩:=facet_event_coverage W L hf y i p false
    obtain ⟨b₁,a₁,h₁,hb₁,ha₁⟩:=facet_event_coverage W L hf y i p true
    have f₀:=hz a₀ ⟨b₀,h₀,hb₀⟩; have f₁:=hz a₁ ⟨b₁,h₁,hb₁⟩
    have d₀:=delta a₀ i true;have d₁:=delta a₁ i false
    simp [ha₀,f₀] at d₀
    simp [ha₁,f₁] at d₁
    have k₀:=hk' (Function.update a₀ i true); have k₁:=hk' (Function.update a₁ i false)
    have m₀:=sub_nonneg.mpr (hm (fun _=>p) (Function.update a₀ i true))
    have m₁:=sub_nonneg.mpr (hm (fun _=>p) (Function.update a₁ i false))
    rcases le_total 0 k with h|h
    · have v₀:=mul_nonneg h m₀;have v₁:=mul_nonneg h m₁;linarith
    · have v₀:=mul_nonpos_of_nonpos_of_nonneg h m₀
      have v₁:=mul_nonpos_of_nonpos_of_nonneg h m₁;linarith
  obtain ⟨b,a,h,hb,_⟩:=facet_event_coverage W L hf y 0 p false
  have hcte:=hz a ⟨b,h,hb⟩
  exact Prod.ext (by simpa [aff,hco] using hcte) (funext hco)

def affLM {R:Type} (a:R→Word) : Co →ₗ[ℝ] (R→ℝ) where
  toFun z:=fun r=>aff z (a r)
  map_add' z w:=by funext r;simp [aff,add_mul,Finset.sum_add_distrib];ring
  map_smul' r z:=by funext t;simp [aff,mul_assoc,←Finset.mul_sum,←mul_add]

theorem card_fibre (W:Y→Fin 3→Z→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (hm:∀b a,payoff W b a≤L) (y:Y) (p:Z) :
    4≤(roster W L y p).card := by
  classical
  let f:=affLM (fun a:fibre W L y p=>a.1)
  have hi:Function.Injective f:=by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro z hz
    apply aff_on_fibre W L hf hm y p z
    intro a ha
    exact congrFun (show f z=0 from hz) ⟨a,ha⟩
  have hh:=LinearMap.finrank_le_finrank_of_injective hi
  simpa [Co,Module.finrank_prod,Module.finrank_pi,roster] using hh

def contrast (W:Y→Fin 3→Z→Bool→ℝ) (y:Y) (p q:Z) (i:Fin 3) (v:Bool) :=
  W y i p v-W y i q v

private theorem bool_extremes (g:Bool→ℝ) :
    ∃lo hi:Bool,(∀v,g lo≤g v)∧(∀v,g v≤g hi) := by
  by_cases e:g false≤g true
  · exact ⟨false,true,(fun v=>by cases v <;>simp_all),(fun v=>by cases v <;>simp_all)⟩
  · have h:= le_of_lt (lt_of_not_ge e)
    exact ⟨true,false,(fun v=>by cases v <;>simp_all),(fun v=>by cases v <;>simp_all)⟩

/-- If one of three bit coordinates has zero slope contrast, so do the other two. -/
theorem flat_of_one (W:Y→Fin 3→Z→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (hm:∀b a,payoff W b a≤L) (hn:NoQ W L) (y:Y) (p q:Z)
    (i:Fin 3) (hi:contrast W y p q i false=contrast W y p q i true) (j:Fin 3) :
    contrast W y p q j false=contrast W y p q j true := by
  by_cases hji:j=i
  · simpa [hji] using hi
  let g:=contrast W y p q
  obtain ⟨jl,jh,jmin,jmax⟩:=bool_extremes (g j)
  have hrest : ∃k:Fin 3, k≠i ∧ k≠j := by
    fin_cases i <;>fin_cases j <;> first | exact False.elim (hji rfl) | decide
  obtain ⟨k,hki,hkj⟩:=hrest
  obtain ⟨kl,kh,kmin,kmax⟩:=bool_extremes (g k)
  have decomp (a:Word) : rowContrast W y p q a=g i false+g j (a j)+g k (a k) := by
    have c:g i (a i)=g i false := by cases a i <;>simp_all [g]
    change (∑t,g t (a t))=_
    have hsum (f:Fin 3→ℝ) : ∑t,f t=f i+f j+f k := by
      simp only [Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
    rw [hsum,c]
  have eq:=no_advantage_two_support W L hm hf hn y j k p q (g i false) (g j) (g k)
    jl jh kl kh decomp (by intro _;rfl) jmin jmax kmin kmax
  have := jmin false;have:=jmin true;have:=jmax false;have:=jmax true
  change g j false=g j true
  linarith

theorem full_contrast (W:Y→Fin 3→Z→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (hm:∀b a,payoff W b a≤L) (hn:NoQ W L) (y:Y) (p q:Z)
    (hd:field W y p≠field W y q) (i:Fin 3) :
    contrast W y p q i false≠contrast W y p q i true := by
  intro hi
  have ht (j:Fin 3) (v:Bool) : contrast W y p q j v=contrast W y p q j false := by
    cases v with
    | false=>rfl
    | true=>exact (flat_of_one W L hf hm hn y p q i hi j).symm
  have hc (a:Word) : rowContrast W y p q a=∑ j,contrast W y p q j false := by
    change ∑j,contrast W y p q j (a j)=_
    simp_rw [ht]
  obtain ⟨b₀,a₀,h₀,hb₀,_⟩:=facet_event_coverage W L hf y 0 p false
  obtain ⟨b₁,a₁,h₁,hb₁,_⟩:=facet_event_coverage W L hf y 0 q false
  have h0:=row_contrast_nonneg W L hm b₀ a₀ h₀ y p q hb₀
  have h1:=row_contrast_nonpos W L hm b₁ a₁ h₁ y p q hb₁
  rw [hc] at h0 h1
  have hs:=le_antisymm h1 h0
  apply hd;funext a
  have hh:=hc a
  rw [hs,rowContrast,Finset.sum_sub_distrib] at hh
  exact sub_eq_zero.mp hh

theorem one_inter (W:Y→Fin 3→Z→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (hm:∀b a,payoff W b a≤L) (hn:NoQ W L) (y:Y) (p q:Z)
    (hd:field W y p≠field W y q) :
    ((roster W L y p)∩(roster W L y q)).card ≤ 1 := by
  classical
  apply Finset.card_le_one.mpr
  intro a ha a' ha'
  obtain ⟨hp,hq⟩:=Finset.mem_inter.mp ha
  obtain ⟨hp',hq'⟩:=Finset.mem_inter.mp ha'
  obtain ⟨b₀,h₀,hp₀⟩:= (mem_roster W L y p a).mp hp
  obtain ⟨b₁,h₁,hq₁⟩:= (mem_roster W L y q a').mp hq'
  obtain ⟨b₂,h₂,hq₂⟩:= (mem_roster W L y q a).mp hq
  obtain ⟨b₃,h₃,hp₃⟩:= (mem_roster W L y p a').mp hp'
  have hsa:=row_tight W L hm b₀ b₂ a h₀ h₂ y
  have hsb:=row_tight W L hm b₃ b₁ a' h₃ h₁ y
  rw [hp₀,hq₂] at hsa
  rw [hp₃,hq₁] at hsb
  have hcross:=no_advantage_tied_contrast W L b₀ b₁ a a' h₀ h₁ hn y
    (by simpa only [hp₀,hq₁] using hsa.symm) (by simpa only [hp₀,hq₁] using hsb.symm)
  funext i
  have he:=hcross i
  rw [hp₀,hq₁] at he
  have ne:=full_contrast W L hf hm hn y p q hd i
  unfold contrast at ne
  cases e:a i <;>cases e':a' i <;>simp_all <;>exfalso <;>apply ne <;>linarith

theorem two_profiles (W:Y→Fin 3→Z→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (hm:∀b a,payoff W b a≤L) (hn:NoQ W L) (y:Y) (p q:Z)
    (hd:field W y p≠field W y q) (r:Z) :
    field W y r=field W y p ∨ field W y r=field W y q := by
  classical
  by_contra! h
  let P:=roster W L y p;let Q:=roster W L y q;let R:=roster W L y r
  have hp:4≤P.card:=card_fibre W L hf hm y p
  have hq:4≤Q.card:=card_fibre W L hf hm y q
  have hr:4≤R.card:=card_fibre W L hf hm y r
  have hpq:(P∩Q).card≤1:=one_inter W L hf hm hn y p q hd
  have hpr:(P∩R).card≤1:=one_inter W L hf hm hn y p r (Ne.symm h.1)
  have hqr:(Q∩R).card≤1:=one_inter W L hf hm hn y q r (Ne.symm h.2)
  have hu:=Finset.card_union_add_card_inter P Q
  have hv:=Finset.card_union_add_card_inter (P∪Q) R
  have hw:( (P∪Q)∩R).card≤2:=by
    rw [Finset.union_inter_distrib_right]
    have ht:=Finset.card_union_le (P∩R) (Q∩R)
    omega
  have hh:((P∪Q)∪R).card≤8:=by simpa [Word] using Finset.card_le_univ ((P∪Q)∪R)
  omega

#print axioms two_profiles
end
end GillBell.Three
