module


public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Data.Nat.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace KurzLengths
open Module
noncomputable section
open Classical
universe u

/-- The exact hyperplane definition of divisibility in Kurz Section 2. -/
def RealizesHyperplanes (F : Type u) [hF : Field F] [hFin : Finite F] (v h Δ n : ℕ) : Prop :=
  ∃ blocks : Multiset (Submodule F (Fin v → F)), blocks.card=n ∧
    (∀ U∈blocks, 1≤finrank F U ∧ finrank F U≤h) ∧
    ∀ H : Submodule F (Fin v → F), finrank F H+1=v →
      Δ ∣ n-(blocks.filter fun U => U≤H).card

end
end KurzLengths


set_option linter.unusedSectionVars false
open scoped BigOperators
namespace KurzLengths
open Module
noncomputable section
open Classical

variable (F V : Type*) [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- Weight of the projective system on the linear functional f. -/
def weight (blocks : Multiset (Submodule F V)) (f : V →ₗ[F] F) : ℕ :=
  (blocks.filter fun U => ¬ U ≤ f.ker).card

/-- A mixed-dimensional projective system in V (repetitions allowed). -/
def Realizes (h Δ n : ℕ) : Prop :=
  ∃ blocks : Multiset (Submodule F V), blocks.card = n ∧
    (∀ U ∈ blocks, 1 ≤ finrank F U ∧ finrank F U ≤ h) ∧
    ∀ f : V →ₗ[F] F, Δ ∣ weight F V blocks f

variable {V F}
theorem weight_add (A B : Multiset (Submodule F V)) (f : V →ₗ[F] F) :
    weight F V (A+B) f=weight F V A f+weight F V B f := by
  simp [weight]

theorem weight_nsmul (A : Multiset (Submodule F V)) (k : ℕ) (f : V →ₗ[F] F) :
    weight F V (k • A) f=k*weight F V A f := by
  induction k with
  | zero => simp [weight]
  | succ k ih =>
    rw [succ_nsmul, weight_add, ih, Nat.succ_mul]

theorem realizes_zero (h Δ : ℕ) : Realizes F V h Δ 0 := by
  refine ⟨0, rfl, ?_, ?_⟩
  · simp
  · intro f; simp [weight]

theorem realizes_add {h Δ a b : ℕ}
    (A : Realizes F V h Δ a) (B : Realizes F V h Δ b) :
    Realizes F V h Δ (a+b) := by
  obtain ⟨A,hA,hAd,hAw⟩ := A
  obtain ⟨B,hB,hBd,hBw⟩ := B
  refine ⟨A+B, by simp [hA,hB], ?_, ?_⟩
  · intro U hU
    rcases Multiset.mem_add.mp hU with hU | hU
    · exact hAd _ hU
    · exact hBd _ hU
  · intro f; rw [weight_add]; exact dvd_add (hAw f) (hBw f)

/-- Projective h-systems over a finite field, in arbitrary finite ambient dimension. -/
def Realizable (F : Type*) [Field F] [Finite F] (h Δ n : ℕ) : Prop :=
  ∃ v : ℕ, Realizes F (Fin v → F) h Δ n

end
end KurzLengths

namespace KurzLengths

theorem extra_bound_int (q c d D M m ρ : ℤ)
    (hc : 0 < c) (hcq : c < q) (hd : 0 < d)
    (hM : 0 ≤ M) (hm : 0 ≤ m)
    (hq : c * d = q) (hD : (q - 1) * M + c = D)
    (hρ : ρ < D) (ha : (q - 1) * ρ < m * D) :
    d * (ρ - m * M) ≤ m := by
  by_contra hn
  let x : ℤ := ρ - m * M
  have hx : 0 < x := by
    by_contra hnx
    have h₁ : d * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hd) (le_of_not_gt hnx)
    exact hn (le_trans h₁ hm)
  have hρeq : ρ = m * M + x := by dsimp [x]; ring
  have hax : (q - 1) * x < m * c := by
    rw [hρeq, ← hD] at ha
    linarith only [show (q - 1) * (m * M + x) = m * ((q - 1) * M) + (q - 1) * x by ring,
      show m * ((q - 1) * M + c) = m * ((q - 1) * M) + m * c by ring, ha]
  have hdx : m + 1 ≤ d * x := by
    change ¬ d * x ≤ m at hn
    omega
  have hmc : m*c ≤ q*x - c := by
    have hh := mul_le_mul_of_nonneg_right hdx (le_of_lt hc)
    linarith only [hh, show (m+1)*c=m*c+c by ring,
      show d*x*c=(c*d)*x by ring, congrArg (fun z => z*x) hq]
  have hxc' : c < x := by
    linarith only [hmc, hax, show (q-1)*x=q*x-x by ring]
  have hxc : c+1 ≤ x := by omega
  have hmc' : q*c < m*c := by
    have hh := mul_le_mul_of_nonneg_left hxc (by omega : 0 ≤ q-1)
    have hqc : q*c ≤ (q-1)*(c+1) := by nlinarith only [hcq]
    exact lt_of_le_of_lt (le_trans hqc hh) hax
  have hmq : q < m := by
    by_contra hnm
    have hh := mul_le_mul_of_nonneg_right (le_of_not_gt hnm) (le_of_lt hc)
    omega
  have hqM : q*M ≤ m*M := mul_le_mul_of_nonneg_right (le_of_lt hmq) hM
  linarith only [hρeq, hρ, hD, hqM, hxc, hM,
    show (q-1)*M = q*M-M by ring]


theorem decompose (q c d D M n : ℕ)
    (hc : 0 < c) (hcq : c < q) (hd : 0 < d) (hDpos : 0 < D)
    (hq : c * d = q) (hD : (q - 1) * M + c = D)
    (hadm : n % D = 0 ∨ q * (n % D) < n) :
    ∃ j l r : ℕ, n = j * (d * (D + M) + 1) + l * D + r ∧ r ≤ l * M := by
  let m := n / D
  let ρ := n % D
  have hn : n = m * D + ρ := by
    dsimp [m, ρ]
    rw [Nat.mul_comm]
    exact (Nat.div_add_mod n D).symm
  have hρ : ρ < D := Nat.mod_lt n hDpos
  by_cases hl : ρ ≤ m * M
  · exact ⟨0, m, ρ, by simpa using hn, hl⟩
  have ha : q * ρ < n := by
    rcases hadm with hzero | hlt
    · have : ρ = 0 := hzero
      omega
    · exact hlt
  let j := ρ - m * M
  have hj : (j : ℤ) = (ρ : ℤ) - (m : ℤ) * (M : ℤ) := by
    dsimp [j]
    rw [Nat.cast_sub (le_of_not_ge hl), Nat.cast_mul]
  have qpos : 1 ≤ q := by omega
  have hDi : ((q:ℤ)-1)*(M:ℤ)+(c:ℤ) = (D:ℤ) := by
    exact_mod_cast hD
  have hni : (n:ℤ) = (m:ℤ)*(D:ℤ)+(ρ:ℤ) := by exact_mod_cast hn
  have hai : (q:ℤ)*(ρ:ℤ)<(n:ℤ) := by exact_mod_cast ha
  have hai' : ((q:ℤ)-1)*(ρ:ℤ)<(m:ℤ)*(D:ℤ) := by
    linarith only [hai,hni,show ((q:ℤ)-1)*(ρ:ℤ)=(q:ℤ)*(ρ:ℤ)-(ρ:ℤ) by ring]
  have hdi : (d:ℤ)*(j:ℤ) ≤ (m:ℤ) := by
    rw [hj]
    apply extra_bound_int (q:ℤ) (c:ℤ) (d:ℤ) (D:ℤ) (M:ℤ) (m:ℤ) (ρ:ℤ)
    · exact_mod_cast hc
    · exact_mod_cast hcq
    · exact_mod_cast hd
    · positivity
    · positivity
    · exact_mod_cast hq
    · exact hDi
    · exact_mod_cast hρ
    · exact hai'
  have hdj : j * d ≤ m := by
    rw [Nat.mul_comm]
    exact_mod_cast hdi
  let l := m - j * d
  have hml : j*d+l=m := Nat.add_sub_of_le hdj
  have hρeq : m*M+j=ρ := Nat.add_sub_of_le (le_of_not_ge hl)
  refine ⟨j,l,l*M,?_,le_rfl⟩
  calc
    n = m*D+ρ := hn
    _ = m*D+(m*M+j) := by rw [hρeq]
    _ = (j*d+l)*D+((j*d+l)*M+j) := by rw [hml]
    _ = j*(d*(D+M)+1)+l*D+l*M := by ring

theorem length_of_generators (L : ℕ → Prop) (q c d D M n : ℕ)
    (hc : 0 < c) (hcq : c < q) (hd : 0 < d) (hDpos : 0 < D)
    (hq : c*d=q) (hD : (q-1)*M+c=D)
    (h0 : L 0) (hadd : ∀ a b, L a → L b → L (a+b))
    (hsmall : ∀ r, r≤M → L (D+r))
    (hlarge : L (d*(D+M)+1))
    (hadm : n%D=0 ∨ q*(n%D)<n) : L n := by
  have hmul : ∀ a k, L a → L (k*a) := by
    intro a k ha
    induction k with
    | zero => simpa using h0
    | succ k ih =>
      rw [Nat.succ_mul]
      exact hadd _ _ ih ha
  have hbounded : ∀ l r, r≤l*M → L (l*D+r) := by
    intro l
    induction l with
    | zero =>
      intro r hr
      have : r=0 := by simpa using hr
      simp [this, h0]
    | succ l ih =>
      intro r hr
      let s := min r M
      have hs : s≤M := min_le_right _ _
      have hrs : s≤r := min_le_left _ _
      have hrest : r-s≤l*M := by
        rw [Nat.succ_mul] at hr
        dsimp [s]
        by_cases h : r≤M
        · rw [min_eq_left h, Nat.sub_self]; omega
        · rw [min_eq_right (le_of_not_ge h)]
          omega
      have hsum : L (l*D+(r-s)+(D+s)) := hadd _ _ (ih _ hrest) (hsmall _ hs)
      convert hsum using 1
      rw [Nat.succ_mul]
      omega
  obtain ⟨j,l,r,heq,hr⟩ := decompose q c d D M n hc hcq hd hDpos hq hD hadm
  rw [heq, add_assoc]
  exact hadd _ _ (hmul _ _ hlarge) (hbounded _ _ hr)

end KurzLengths

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open scoped BigOperators
namespace KurzLengths
open Module
noncomputable section
open Classical
variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]

def geo (q a : ℕ) : ℕ := ∑ i ∈ Finset.range a, q^i

theorem geo_zero (q : ℕ) : geo q 0 = 0 := by simp [geo]
theorem geo_succ (q a : ℕ) : geo q (a+1) = geo q a+q^a := by simp [geo,Finset.sum_range_succ]

def pointEmbedding (U : Submodule F V) : Projectivization F U ↪ Submodule F V :=
  ⟨fun p => p.submodule.map U.subtype,
   (Submodule.map_injective_of_injective U.subtype_injective).comp Projectivization.submodule_injective⟩

def points (U : Submodule F V) : Finset (Submodule F V) :=
  letI : Fintype (Projectivization F U) := Fintype.ofFinite _
  Finset.univ.map (pointEmbedding U)

theorem mem_points {P U : Submodule F V} :
    P∈points U ↔ finrank F P=1 ∧ P≤U := by
  constructor
  · intro hp
    obtain ⟨p,_,rfl⟩ := Finset.mem_map.mp hp
    exact ⟨by rw [pointEmbedding,Function.Embedding.coeFn_mk,Submodule.finrank_map_subtype_eq]; exact p.finrank_submodule,
      Submodule.map_subtype_le _ _⟩
  · rintro ⟨hP,hle⟩
    let Q := P.comap U.subtype
    have hmap : Q.map U.subtype=P := by
      rw [show Q=P.comap U.subtype by rfl,Submodule.map_comap_eq,Submodule.range_subtype,inf_eq_right.mpr hle]
    have hQ : finrank F Q=1 := by
      rw [← Submodule.finrank_map_subtype_eq U Q,hmap,hP]
    letI : Fintype (Projectivization F U) := Fintype.ofFinite _
    change P∈Finset.univ.map (pointEmbedding U)
    refine Finset.mem_map.mpr ⟨Projectivization.mk'' Q hQ,Finset.mem_univ _,?_⟩
    change (Projectivization.mk'' Q hQ).submodule.map U.subtype=P
    rw [Projectivization.submodule_mk'',hmap]

theorem card_points (U : Submodule F V) :
    (points U).card=geo (Nat.card F) (finrank F U) := by
  letI : Fintype (Projectivization F U) := Fintype.ofFinite _
  change (Finset.univ.map (pointEmbedding U)).card=_
  rw [Finset.card_map,Finset.card_univ,Fintype.card_eq_nat_card]
  exact Projectivization.card_of_finrank F U rfl

theorem points_weight (U : Submodule F V) (f : V →ₗ[F] F) (hk : finrank F U = k+1) :
    weight F V (points U).val f = if U≤f.ker then 0 else (Nat.card F)^k := by
  classical
  change ((points U).filter fun P => ¬ P≤f.ker).card=_
  by_cases hU : U≤f.ker
  · rw [ite_eq_left hU,Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro P hP
    have h := Finset.mem_filter.mp hP
    exact h.2 (le_trans (mem_points.mp h.1).2 hU)
  rw [ite_eq_right hU]
  have hinside : (points U).filter (fun P => P≤f.ker)=points (U⊓f.ker) := by
    ext P
    simp [Finset.mem_filter,mem_points,le_inf_iff,and_assoc]
  let g : U →ₗ[F] F := f.comp U.subtype
  have hne : g≠0 := by
    intro hh
    apply hU
    intro v hv
    change f v=0
    have he := LinearMap.congr_fun hh ⟨v,hv⟩
    simpa [g] using he
  have hker : g.ker.map U.subtype=U⊓f.ker := by
    simp [g,LinearMap.ker_comp,Submodule.map_comap_eq]
  have hdim : finrank F ↥(U⊓f.ker)=k := by
    have hh := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hne)] at hh
    have hr : finrank F (⊤ : Submodule F F)=1 := by
      simp
    rw [hr,hk] at hh
    rw [← hker,Submodule.finrank_map_subtype_eq]
    omega
  have hcard := Finset.card_filter_add_card_filter_not (s:=points U) (fun P => P≤f.ker)
  rw [hinside,card_points,card_points,hk,hdim,geo_succ] at hcard
  omega

end
end KurzLengths

set_option linter.unusedSectionVars false
open scoped BigOperators
namespace KurzLengths
open Module
noncomputable section
open Classical
variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]

def Uniform (U : Submodule F V) (h w n : ℕ) : Prop :=
  ∃ blocks : Multiset (Submodule F V), blocks.card=n ∧
    (∀ P ∈ blocks, 1≤finrank F P ∧ finrank F P≤h) ∧
    ∀ f : V →ₗ[F] F, weight F V blocks f=if U≤f.ker then 0 else w

theorem uniform_realizes {U : Submodule F V} {h w n : ℕ} (H : Uniform U h w n) :
    Realizes F V h w n := by
  obtain ⟨B,hB,hBd,hBw⟩ := H
  refine ⟨B,hB,hBd,?_⟩
  intro f
  rw [hBw]
  split <;> simp

theorem uniform_zero (U : Submodule F V) (h : ℕ) : Uniform U h 0 0 := by
  refine ⟨0,rfl,?_,?_⟩
  · simp
  · intro f; simp [weight]

theorem uniform_add {U : Submodule F V} {h w₁ w₂ n₁ n₂ : ℕ}
    (A : Uniform U h w₁ n₁) (B : Uniform U h w₂ n₂) : Uniform U h (w₁+w₂) (n₁+n₂) := by
  obtain ⟨A,hA,hAd,hAw⟩ := A
  obtain ⟨B,hB,hBd,hBw⟩ := B
  refine ⟨A+B,by simp [hA,hB],?_,?_⟩
  · intro P hP
    rcases Multiset.mem_add.mp hP with hP|hP
    · exact hAd P hP
    · exact hBd P hP
  · intro f
    rw [weight_add,hAw,hBw]
    split <;> simp

theorem uniform_points (U : Submodule F V) {a h : ℕ} (hU : finrank F U=a+1) (hh : 1≤h) :
    Uniform U h ((Nat.card F)^a) (geo (Nat.card F) (a+1)) := by
  refine ⟨(points U).val,by rw [← Finset.card,card_points,hU],?_,?_⟩
  · intro P hP
    have hdim := (mem_points.mp hP).1
    simp [hdim,hh]
  · intro f
    exact points_weight U f hU

theorem uniform_repeat {U : Submodule F V} {h w n c : ℕ}
    (H : Uniform U h w n) : Uniform U h (c*w) (c*n) := by
  induction c with
  | zero => simpa using uniform_zero U h
  | succ c ih =>
    rw [Nat.succ_mul,Nat.succ_mul]
    exact uniform_add ih H

theorem weight_singleton (U : Submodule F V) (f : V →ₗ[F] F) :
    weight F V {U} f=if U≤f.ker then 0 else 1 := by
  unfold weight
  rw [Multiset.filter_singleton]
  by_cases hU : U≤f.ker
  · simp [hU]
  · rw [ite_eq_left hU, ite_eq_right hU]
    rfl

theorem uniform_singleton (U : Submodule F V) (h : ℕ) (hU : 1≤finrank F U ∧ finrank F U≤h) :
    Uniform U h 1 1 := by
  refine ⟨{U},rfl,?_,weight_singleton U⟩
  intro P hP
  have : P=U := Multiset.mem_singleton.mp hP
  subst P
  exact hU

theorem uniform_low (U : Submodule F V) (h D r : ℕ)
    (hU : finrank F U=2) (hh : 2≤h) (hr : Nat.card F*r≤D) :
    Uniform U h D (D+r) := by
  let q := Nat.card F
  have H₁ : Uniform U h 1 1 := uniform_singleton U h (by simp [hU,hh])
  have H₂ : Uniform U h q (q+1) := by
    have H := uniform_points U (a:=1) (h:=h) hU (by omega)
    simpa [q,geo,Finset.sum_range_succ,Nat.add_comm] using H
  have A := uniform_repeat (c:=D-q*r) H₁
  have B := uniform_repeat (c:=r) H₂
  have H := uniform_add A B
  have hw : (D-q*r)*1+r*q=D := by rw [Nat.mul_one,Nat.mul_comm r q,Nat.sub_add_cancel hr]
  have hn : (D-q*r)*1+r*(q+1)=D+r := by rw [Nat.mul_one,Nat.mul_add,Nat.mul_one,Nat.mul_comm r q,← Nat.add_assoc,Nat.sub_add_cancel hr]
  simpa only [hw,hn] using H


theorem packed_disjoint {S : Finset (Submodule F V)}
    (hpair : (↑S : Set (Submodule F V)).PairwiseDisjoint id) :
    (↑S : Set (Submodule F V)).PairwiseDisjoint points := by
  intro U hU W hW hne
  have hh : Disjoint U W := hpair hU hW hne
  apply Finset.disjoint_left.mpr
  intro P hPU hPW
  have hmU := mem_points.mp hPU
  have hmW := mem_points.mp hPW
  have hbot : P = ⊥ := le_bot_iff.mp (le_trans (le_inf hmU.2 hmW.2) hh.le_bot)
  rw [hbot,finrank_bot] at hmU
  omega

theorem packed_weight (S : Finset (Submodule F V))
    (hdim : ∀ L ∈ S, finrank F L=2)
    (hpair : (↑S : Set (Submodule F V)).PairwiseDisjoint id)
    (f : V →ₗ[F] F) :
    weight F V (S.biUnion points).val f = Nat.card F * weight F V S.val f := by
  change ((S.biUnion points).filter fun P => ¬ P≤f.ker).card=Nat.card F*(S.filter fun P => ¬P≤f.ker).card
  have heq : (S.biUnion points).filter (fun P => ¬P≤f.ker) =
      S.biUnion (fun L => (points L).filter fun P => ¬P≤f.ker) := by
    ext P
    simp [Finset.mem_biUnion,Finset.mem_filter]
    tauto
  rw [heq,Finset.card_biUnion]
  · have hs : (∑ L ∈ S, ((points L).filter fun P => ¬P≤f.ker).card) =
        ∑ L ∈ S, (if L≤f.ker then 0 else Nat.card F) := by
      apply Finset.sum_congr rfl
      intro L hL
      exact (points_weight L f (k:=1) (hdim L hL)).trans (by simp)
    rw [hs]
    calc
      _ = ∑ L ∈ S, (if ¬L≤f.ker then Nat.card F else 0) := by
        apply Finset.sum_congr rfl
        intro L _
        by_cases hL : L≤f.ker <;> simp [hL]
      _ = _ := by rw [← Finset.sum_filter]; simp [Nat.mul_comm]
  · intro L hL K hK hne
    exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (packed_disjoint hpair hL hK hne)

theorem uniform_exchange (U : Submodule F V) (S : Finset (Submodule F V)) (h l : ℕ)
    (hU : finrank F U=l+1) (hh : 2≤h)
    (hdim : ∀ L ∈ S, finrank F L=2)
    (hsub : ∀ L ∈ S, L≤U)
    (hpair : (↑S : Set (Submodule F V)).PairwiseDisjoint id) :
    Uniform U h ((Nat.card F)^l) (geo (Nat.card F) (l+1)-S.card) := by
  let q := Nat.card F
  let R := S.biUnion points
  have hR : R.val≤(points U).val := by
    apply Finset.val_le_iff.mpr
    intro P hP
    obtain ⟨L,hL,hLP⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨hPdim,hPle⟩ := mem_points.mp hLP
    exact mem_points.mpr ⟨hPdim,le_trans hPle (hsub L hL)⟩
  have hRc : R.card=(q+1)*S.card := by
    change (S.biUnion points).card=_
    rw [Finset.card_biUnion (packed_disjoint hpair)]
    have heq : (∑ L ∈ S, (points L).card) = ∑ L ∈ S, (q+1) := by
      apply Finset.sum_congr rfl
      intro L hL
      rw [card_points,hdim L hL]
      simp [q,geo,Finset.sum_range_succ,Nat.add_comm]
    rw [heq]
    simp [Nat.mul_comm]
  let B := (points U).val-R.val+q • S.val
  have hcard : B.card=geo q (l+1)-S.card := by
    change (((points U).val-R.val)+q • S.val).card=_
    rw [Multiset.card_add,Multiset.card_sub hR,Multiset.card_nsmul]
    change (points U).card-R.card+q*S.card=_
    rw [card_points,hU,hRc]
    have hle := Multiset.card_le_card hR
    change R.card≤(points U).card at hle
    rw [card_points,hU,hRc,Nat.add_mul,Nat.one_mul] at hle
    rw [Nat.add_mul,Nat.one_mul]
    change geo q (l+1) - (q*S.card+S.card) + q*S.card=_
    change q*S.card+S.card≤geo q (l+1) at hle
    omega
  refine ⟨B,hcard,?_,?_⟩
  · intro P hP
    rcases Multiset.mem_add.mp hP with hP | hP
    · have hp := Multiset.mem_of_le (Multiset.sub_le_self _ _) hP
      have hd := (mem_points.mp hp).1
      rw [hd]; omega
    · have hp := (Multiset.mem_nsmul.mp hP).2
      have hd := hdim P hp
      rw [hd]; omega
  · intro f
    have hsum : (points U).val-R.val+R.val=(points U).val := Multiset.sub_add_cancel hR
    have hwt : weight F V (q • S.val) f=weight F V R.val f := by
      rw [weight_nsmul]
      exact (packed_weight S hdim hpair f).symm
    change weight F V ((points U).val-R.val+q • S.val) f=_
    rw [weight_add,hwt,← weight_add,hsum,points_weight U f hU]


theorem uniform_repeat_exchange (U : Submodule F V) (S : Finset (Submodule F V)) (h l c j : ℕ)
    (hU : finrank F U=l+1) (hh : 2≤h)
    (hdim : ∀ L ∈ S, finrank F L=2)
    (hsub : ∀ L ∈ S, L≤U)
    (hpair : (↑S : Set (Submodule F V)).PairwiseDisjoint id)
    (hsize : S.card≤geo (Nat.card F) (l+1))
    (hj : j≤c*S.card) :
    Uniform U h (c*(Nat.card F)^l) (c*geo (Nat.card F) (l+1)-j) := by
  induction c generalizing j with
  | zero =>
    have hj0 : j=0 := by simpa using hj
    simpa [hj0] using uniform_zero U h
  | succ c ih =>
    let t := min j S.card
    have htS : t≤S.card := min_le_right _ _
    have htj : t≤j := min_le_left _ _
    have hrest : j-t≤c*S.card := by
      rw [Nat.succ_mul] at hj
      dsimp [t]
      by_cases hle : j≤S.card
      · rw [min_eq_left hle,Nat.sub_self]
        omega
      · rw [min_eq_right (le_of_not_ge hle)]
        omega
    obtain ⟨T,hTS,hTc⟩ := Finset.exists_subset_card_eq htS
    have H₁ := ih (j-t) hrest
    have H₂ := uniform_exchange U T h l hU hh
      (fun L hL => hdim L (hTS hL)) (fun L hL => hsub L (hTS hL))
      (Set.Pairwise.mono (Finset.coe_subset.mpr hTS) hpair)
    rw [hTc] at H₂
    have H := uniform_add H₁ H₂
    have ht : t≤geo (Nat.card F) (l+1) := le_trans htS hsize
    have hr : j-t≤c*geo (Nat.card F) (l+1) := le_trans hrest (Nat.mul_le_mul_left _ hsize)
    convert H using 1
    · rw [Nat.succ_mul]
    · rw [Nat.succ_mul]
      omega

end
end KurzLengths

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
open scoped BigOperators
namespace KurzLengths
open Module
noncomputable section
open Classical
variable {F K V : Type*} [Field F] [Finite F] [Field K] [Finite K] [Algebra F K]
    [AddCommGroup V] [Module F V] [Finite V]

def graphLine (α t : K) : (F×F) →ₗ[F] ((F×F)×K) where
  toFun x := (x, (algebraMap F K x.1 + algebraMap F K x.2 * α)*t)
  map_add' x y := by simp [Prod.add_def,map_add]; ring
  map_smul' c x := by
    simp [Algebra.smul_def,map_mul]
    ring

theorem graphLine_injective (α t : K) : Function.Injective (graphLine (F:=F) α t) := by
  intro x y h
  exact congrArg Prod.fst h

theorem graphLine_disjoint (α : K) (hα : ∀ x:F, algebraMap F K x ≠ α)
    {s t : K} (hne : s≠t) :
    Disjoint (graphLine (F:=F) α s).range (graphLine (F:=F) α t).range := by
  apply Submodule.disjoint_def.mpr
  intro z hz₁ hz₂
  obtain ⟨x,hx⟩ := LinearMap.mem_range.mp hz₁
  obtain ⟨y,hy⟩ := LinearMap.mem_range.mp hz₂
  have hxy : x=y := congrArg Prod.fst (hx.trans hy.symm)
  subst y
  have heq : (algebraMap F K x.1 + algebraMap F K x.2*α)*s =
      (algebraMap F K x.1 + algebraMap F K x.2*α)*t := congrArg Prod.snd (hx.trans hy.symm)
  have hprod : (algebraMap F K x.1 + algebraMap F K x.2*α)*(s-t)=0 := by
    rw [mul_sub,heq,sub_self]
  have hc : algebraMap F K x.1 + algebraMap F K x.2*α=0 :=
    (mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hne)
  have hx₂ : x.2=0 := by
    by_contra hnx
    apply hα (-x.1/x.2)
    have hK : algebraMap F K x.2 ≠ 0 := (map_ne_zero (algebraMap F K)).mpr hnx
    rw [map_div₀,map_neg]
    apply (div_eq_iff hK).mpr
    linear_combination -hc
  have hx₁ : x.1=0 := by
    rw [hx₂,map_zero,zero_mul,add_zero] at hc
    exact (algebraMap F K).injective (by simpa using hc)
  have hzero : x=0 := Prod.ext hx₁ hx₂
  rw [hzero,map_zero] at hx
  exact hx.symm

theorem packing_of_extension (U : Submodule F V) (l : ℕ) (hl : 1≤l)
    (hU : finrank F U=l+1) (hK : finrank F K=l-1)
    (α : K) (hα : ∀ x:F, algebraMap F K x ≠ α) :
    ∃ S : Finset (Submodule F V), S.card=(Nat.card F)^(l-1) ∧
      (∀ L∈S, finrank F L=2 ∧ L≤U) ∧ (↑S : Set (Submodule F V)).PairwiseDisjoint id := by
  haveI : Module.Finite F K := Module.Finite.of_finite
  have hdim : finrank F ((F×F)×K)=finrank F U := by
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,hK,hU]
    omega
  let e : ((F×F)×K) ≃ₗ[F] U := LinearEquiv.ofFinrankEq _ _ hdim
  let i : ((F×F)×K) →ₗ[F] V := U.subtype.comp e.toLinearMap
  have hi : Function.Injective i := U.subtype_injective.comp e.injective
  let L : K → Submodule F V := fun t => ((graphLine (F:=F) α t).range).map i
  have hLdim (t:K) : finrank F (L t)=2 := by
    have H := LinearEquiv.finrank_eq (LinearEquiv.ofInjective (i.comp (graphLine (F:=F) α t))
      (hi.comp (graphLine_injective (F:=F) α t)))
    rw [Module.finrank_prod,Module.finrank_self,LinearMap.range_comp] at H
    exact H.symm
  have hLsub (t:K) : L t≤U := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := Submodule.mem_map.mp hx
    rw [← hxy]
    exact (e y).property
  have hLdis (s t:K) (hst:s≠t) : Disjoint (L s) (L t) :=
    Submodule.disjoint_map hi (graphLine_disjoint α hα hst)
  have hLinj : Function.Injective L := by
    intro s t he
    by_contra hst
    have hd := hLdis s t hst
    rw [he,disjoint_self] at hd
    have h := hLdim t
    rw [hd,finrank_bot] at h
    omega
  letI : Fintype K := Fintype.ofFinite K
  let S := Finset.univ.map ⟨L,hLinj⟩
  refine ⟨S,?_,?_,?_⟩
  · change (Finset.univ.map ⟨L,hLinj⟩).card=_
    rw [Finset.card_map,Finset.card_univ,Fintype.card_eq_nat_card,Module.natCard_eq_pow_finrank (K:=F),hK]
  · intro L' hL'
    obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp hL'
    exact ⟨hLdim t,hLsub t⟩
  · intro L₁ h₁ L₂ h₂ hne
    obtain ⟨s,_,rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp h₂
    apply hLdis
    intro he
    apply hne
    rw [he]


section Prime
variable (p e : ℕ) [Fact p.Prime] [CharP F p]

theorem packing_finitefield (U : Submodule F V) (l : ℕ) (hl : 3≤l) (he : 0<e)
    (hq : Nat.card F=p^e) (hU : finrank F U=l+1) :
    ∃ S : Finset (Submodule F V), S.card=(Nat.card F)^(l-1) ∧
      (∀ L∈S, finrank F L=2 ∧ L≤U) ∧ (↑S : Set (Submodule F V)).PairwiseDisjoint id := by
  let K := GaloisField p (e*(l-1))
  letI : Field K := inferInstanceAs (Field (GaloisField p (e*(l-1))))
  letI : Finite K := inferInstanceAs (Finite (GaloisField p (e*(l-1))))
  letI : Algebra (ZMod p) K := inferInstanceAs (Algebra (ZMod p) (GaloisField p (e*(l-1))))
  letI : Algebra (ZMod p) F := ZMod.algebra F p
  have hp : 2≤p := (Fact.out : Nat.Prime p).two_le
  have hFdim : finrank (ZMod p) F=e := by
    apply Nat.pow_right_injective hp
    change p ^ finrank (ZMod p) F = p ^ e
    rw [FiniteField.pow_finrank_eq_natCard,hq]
  have hne : e*(l-1)≠0 := Nat.mul_ne_zero (by omega) (by omega)
  have hKdim : finrank (ZMod p) K=e*(l-1) := GaloisField.finrank p hne
  have hdvd : finrank (ZMod p) F ∣ finrank (ZMod p) K := by
    rw [hFdim,hKdim]
    exact dvd_mul_right _ _
  obtain ⟨emb⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdvd (K:=F) (L:=K)
  letI : Algebra F K := emb.toRingHom.toAlgebra
  have hKcard : Nat.card K=(Nat.card F)^(l-1) := by
    rw [hq,← pow_mul]
    exact GaloisField.card p (e*(l-1)) hne
  have hq2 : 2≤Nat.card F := Finite.one_lt_card
  haveI : Module.Finite F K := Module.Finite.of_finite
  have hkdim : finrank F K=l-1 := by
    apply Nat.pow_right_injective hq2
    change Nat.card F ^ finrank F K = Nat.card F ^ (l-1)
    rw [← Module.natCard_eq_pow_finrank (K:=F) (V:=K),hKcard]
  have hcardlt : Nat.card F<Nat.card K := by
    rw [hKcard]
    have H := Nat.pow_lt_pow_right (show 1<Nat.card F by omega) (show 1<l-1 by omega)
    simpa only [pow_one] using H
  obtain ⟨α,hα⟩ : ∃ α : K, ∀ x:F, algebraMap F K x≠α := by
    by_contra! H
    letI : Fintype F := Fintype.ofFinite F
    letI : Fintype K := Fintype.ofFinite K
    have hsurj : Function.Surjective (algebraMap F K) := H
    have hb := Fintype.card_le_of_surjective _ hsurj
    rw [Fintype.card_eq_nat_card,Fintype.card_eq_nat_card] at hb
    omega
  exact packing_of_extension U l (by omega) hU hkdim α hα

end Prime
end
end KurzLengths

set_option linter.unusedSectionVars false
namespace KurzLengths
open Finset Module
open scoped BigOperators
noncomputable section
open Classical

variable {F : Type*} [Field F] [Finite F]

/-- Count annihilating linear forms using a nonzero coordinate of a block.
    Translating the annihilator by multiples of a functional taking value one
    on a nonzero vector gives q disjoint copies in the whole dual. -/
theorem annihilator_count {v : ℕ} [Fintype F]
    [Fintype ((Fin v → F) →ₗ[F] F)]
    (U : Submodule F (Fin v → F)) (hU : 0 < finrank F U) :
    Fintype.card F * (univ.filter fun f : (Fin v → F) →ₗ[F] F => U ≤ f.ker).card
      ≤ Fintype.card ((Fin v → F) →ₗ[F] F) := by
  classical
  have hne : U ≠ ⊥ := by
    intro he
    have hz := Submodule.finrank_eq_zero.mpr he
    omega
  obtain ⟨u,hu,hu0⟩ : ∃ u ∈ U, u≠0 := by
    by_contra! h
    exact hne ((Submodule.eq_bot_iff U).mpr h)
  obtain ⟨i,hi⟩ : ∃ i : Fin v, u i ≠ 0 := by
    by_contra! h
    exact hu0 (funext h)
  let g : (Fin v → F) →ₗ[F] F := (u i)⁻¹ • LinearMap.proj i
  have hg : g u = 1 := by simp [g,hi]
  let S := univ.filter fun f : (Fin v → F) →ₗ[F] F => U ≤ f.ker
  let T := (univ : Finset F).product S
  let φ : F × ((Fin v → F) →ₗ[F] F) → ((Fin v → F) →ₗ[F] F) :=
    fun x => x.2 + x.1 • g
  have hφ : Set.InjOn φ ↑T := by
    intro a ha b hb he
    have h1 : U ≤ a.2.ker := (mem_filter.mp (mem_product.mp ha).2).2
    have h2 : U ≤ b.2.ker := (mem_filter.mp (mem_product.mp hb).2).2
    have hz1 : a.2 u = 0 := LinearMap.mem_ker.mp (h1 hu)
    have hz2 : b.2 u = 0 := LinearMap.mem_ker.mp (h2 hu)
    have hfst := congrArg (fun f : (Fin v → F) →ₗ[F] F => f u) he
    have hfst' : a.1=b.1 := by simpa [φ,hz1,hz2,hg] using hfst
    have hsnd : a.2=b.2 := by
      change a.2+a.1 • g=b.2+b.1 • g at he
      rw [hfst'] at he
      exact add_right_cancel he
    exact Prod.ext hfst' hsnd
  have hcard := (T.image φ).card_le_univ
  rw [card_image_of_injOn hφ] at hcard
  change ((univ : Finset F).product S).card ≤ _ at hcard
  simpa only [Finset.product_eq_sprod, Finset.card_product, Finset.card_univ] using hcard

/-- Average number of blocks contained in the kernel over *all* linear forms. -/
def contained {v : ℕ} (blocks : Multiset (Submodule F (Fin v → F)))
    (f : (Fin v → F) →ₗ[F] F) : ℕ :=
  (blocks.filter fun U => U ≤ f.ker).card

theorem contained_cons {v : ℕ} (U : Submodule F (Fin v → F))
    (blocks : Multiset (Submodule F (Fin v → F))) (f : (Fin v → F) →ₗ[F] F) :
    contained (U ::ₘ blocks) f = (if U ≤ f.ker then 1 else 0) + contained blocks f := by
  classical
  simp only [contained, Multiset.filter_cons, Multiset.card_add]
  split <;> simp

theorem contained_sum_le {v : ℕ} [Fintype F] [Fintype ((Fin v → F) →ₗ[F] F)]
    (blocks : Multiset (Submodule F (Fin v → F)))
    (hblocks : ∀ U∈blocks, 0 < finrank F U) :
    Fintype.card F * (∑ f : (Fin v → F) →ₗ[F] F, contained blocks f) ≤
      Fintype.card ((Fin v → F) →ₗ[F] F) * blocks.card := by
  classical
  induction blocks using Multiset.induction_on with
  | empty => simp [contained]
  | @cons U B ih =>
    simp only [contained_cons, sum_add_distrib, Multiset.card_cons, Nat.mul_add]
    have hU : 0<finrank F U := hblocks U (Multiset.mem_cons_self _ _)
    have hB : ∀ W∈B, 0<finrank F W := fun W hW => hblocks W (Multiset.mem_cons_of_mem hW)
    have ha := annihilator_count U hU
    have hsum : (∑ f : (Fin v → F) →ₗ[F] F, if U ≤ f.ker then (1:ℕ) else 0) =
        (univ.filter fun f : (Fin v → F) →ₗ[F] F => U ≤ f.ker).card := by
      rw [← sum_filter]
      simp
    rw [hsum]
    have hb := ih hB
    omega

theorem contained_weight {v : ℕ} (blocks : Multiset (Submodule F (Fin v → F)))
    (f : (Fin v → F) →ₗ[F] F) :
    contained blocks f + weight F (Fin v → F) blocks f = blocks.card := by
  classical
  have h := congrArg Multiset.card (Multiset.filter_add_not (fun U : Submodule F (Fin v → F) => U ≤ f.ker) blocks)
  simpa [contained, weight] using h

theorem contained_zero {v : ℕ} (blocks : Multiset (Submodule F (Fin v → F))) :
    contained blocks (0 : (Fin v → F) →ₗ[F] F) = blocks.card := by
  classical
  simp [contained, LinearMap.ker_zero]

theorem necessary {h Δ n : ℕ} (_hD:0<Δ) (hn:0<n) (R : Realizable F h Δ n) :
    n%Δ=0 ∨ Nat.card F*(n%Δ)<n := by
  classical
  obtain ⟨v,B,hcard,hBd,hBw⟩ := R
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype ((Fin v → F) →ₗ[F] F) := Fintype.ofInjective (fun f : (Fin v → F) →ₗ[F] F => (f : (Fin v → F) → F)) DFunLike.coe_injective
  let q := Fintype.card F
  let m := Fintype.card ((Fin v → F) →ₗ[F] F)
  let ρ := n%Δ
  have hq : 1<q := Fintype.one_lt_card
  have hm : 0<m := Fintype.card_pos
  have hρ (f : (Fin v → F) →ₗ[F] F) : ρ ≤ contained B f := by
    have he := contained_weight B f
    rw [hcard] at he
    have hmod : contained B f % Δ = ρ := by
      change contained B f % Δ = n % Δ
      rw [← he,Nat.add_mod,Nat.mod_eq_zero_of_dvd (hBw f),Nat.add_zero,Nat.mod_mod]
    exact hmod ▸ Nat.mod_le _ _
  have hsum := contained_sum_le B (fun U hU => by have := (hBd U hU).1; omega)
  change q * (∑ f : (Fin v → F) →ₗ[F] F, contained B f) ≤ m*B.card at hsum
  rw [hcard] at hsum
  have hlow : m*ρ ≤ ∑ f : (Fin v → F) →ₗ[F] F, contained B f := by
    simpa [m] using (sum_le_sum (s:=univ) (f:=fun _ : (Fin v → F) →ₗ[F] F => ρ) (fun f _ => hρ f))
  by_cases hz : ρ=0
  · exact Or.inl hz
  · right
    rw [Nat.card_eq_fintype_card]
    change q*ρ<n
    by_contra! hcontra
    have hmul := Nat.mul_le_mul_left q hlow
    have hqq : m*(q*ρ) ≤ m*n := by
      calc
        m*(q*ρ) = q*(m*ρ) := by ring
        _ ≤ _ := hmul.trans hsum
    have heq : q*ρ=n := le_antisymm (Nat.le_of_mul_le_mul_left hqq hm) hcontra
    have hlt : ρ<n := by nlinarith
    have hstrict : m*ρ < ∑ f : (Fin v → F) →ₗ[F] F, contained B f := by
      have hs := sum_lt_sum (s:=univ) (f:=fun _ : (Fin v → F) →ₗ[F] F => ρ)
        (fun f _ => hρ f) (⟨0,mem_univ _,by rw [contained_zero,hcard]; exact hlt⟩)
      simpa [m] using hs
    have hh := Nat.mul_lt_mul_of_pos_left hstrict (by omega : 0<q)
    have he : q*(m*ρ)=m*n := by rw [← heq]; ring
    rw [he] at hh
    omega

end
end KurzLengths

namespace KurzLengths
open scoped BigOperators

theorem geo_mul_add_one (q l : ℕ) : q * geo q l + 1 = geo q l + q^l := by
  induction l with
  | zero => simp [geo_zero]
  | succ l ih =>
    rw [geo_succ, pow_succ]
    nlinarith

theorem geo_shift (q l : ℕ) : geo q (l+1) = q * geo q l + 1 := by
  rw [geo_succ, geo_mul_add_one]

/-- The source's line exchanges, point system, and mixed-dimensional exchanges
    suffice for all lengths meeting the required arithmetic condition. -/
theorem parameter_generators (L : ℕ → Prop) (q c d l n : ℕ)
    (hc : 0<c) (hcq : c<q) (hd : 0<d) (hq : c*d=q)
    (h0 : L 0) (hadd : ∀ a b, L a → L b → L (a+b))
    (hline : ∀ r, q*r≤c*q^l → L (c*q^l+r))
    (hpoints : L (geo q (l+2)))
    (hexchange : ∀ j, j≤c*geo q (l-1) → L (c*geo q (l+1)-j))
    (hadm : n%(c*q^l)=0 ∨ q*(n%(c*q^l))<n) : L n := by
  let D := c*q^l
  let M := c*geo q l
  have hqpos : 0<q := by omega
  have hDpos : 0<D := Nat.mul_pos hc (pow_pos hqpos _)
  have hD : (q-1)*M+c=D := by
    have he := geo_mul_add_one q l
    have hqeq : q-1+1=q := by omega
    have he' : (q-1)*geo q l + geo q l+1 = geo q l + q^l := by
      calc
        _ = (q-1+1)*geo q l+1 := by ring
        _ = q*geo q l+1 := by rw [hqeq]
        _ = _ := he
    have he'' : (q-1)*geo q l+1=q^l := by omega
    dsimp [M,D]
    calc
      _ = c*((q-1)*geo q l+1) := by ring
      _ = _ := by rw [he'']
  have hDM : D+M=c*geo q (l+1) := by rw [geo_succ]; dsimp [D,M]; ring
  have hlarge : L (d*(D+M)+1) := by
    rw [hDM, ← mul_assoc, mul_comm d c, hq, ← geo_shift]
    exact hpoints
  have hsmall : ∀ r, r≤M → L (D+r) := by
    intro r hr
    by_cases hqr : q*r≤D
    · exact hline r hqr
    · cases l with
      | zero =>
        have : M=0 := by simp [M,geo_zero]
        have he : r=0 := by omega
        simp [he] at hqr
      | succ l =>
        have hD' : D=q*(c*q^l) := by dsimp [D]; rw [pow_succ]; ring
        have hrl : c*q^l<r := by
          by_contra! hrl
          exact hqr (hD' ▸ Nat.mul_le_mul_left q hrl)
        have hM' : M=c*geo q l+c*q^l := by dsimp [M]; rw [geo_succ]; ring
        have hj : M-r≤c*geo q l := by omega
        have he := hexchange (M-r) hj
        rw [← hDM] at he
        have heq : D+M-(M-r)=D+r := by omega
        rwa [heq] at he
  exact length_of_generators L q c d D M n hc hcq hd hDpos hq hD h0 hadd hsmall hlarge hadm

theorem prime_power_parameters (p e k : ℕ) (hp : 1<p) (he : 0<e) :
    ∃ c d l : ℕ, 0<c ∧ c<p^e ∧ 0<d ∧ c*d=p^e ∧ p^k=c*(p^e)^l := by
  let l := k/e
  let r := k%e
  let c := p^r
  let d := p^(e-r)
  have hr : r<e := Nat.mod_lt _ he
  have hp0 : 0<p := by omega
  refine ⟨c,d,l,pow_pos hp0 _,?_,pow_pos hp0 _,?_,?_⟩
  · exact Nat.pow_lt_pow_right hp hr
  · dsimp [c,d]
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hr)]
  · have hk : k=r+e*l := (Nat.mod_add_div k e).symm
    dsimp [c]
    rw [← pow_mul, ← pow_add, ← hk]

end KurzLengths

set_option linter.unusedSectionVars false
namespace KurzLengths
open Module
noncomputable section
open Classical

variable {F : Type*} [Field F] [Finite F]

/-- Every codimension-one subspace is a kernel of a nonzero linear form. -/
theorem hyperplane_kernel {v : ℕ} (H : Submodule F (Fin v → F))
    (hH : finrank F H + 1 = v) :
    ∃ f : (Fin v → F) →ₗ[F] F, f ≠ 0 ∧ f.ker = H := by
  have hdim := H.finrank_quotient_add_finrank
  rw [Module.finrank_fin_fun] at hdim
  have hrank : finrank F ((Fin v → F) ⧸ H) = finrank F F := by
    rw [Module.finrank_self]
    omega
  let e := LinearEquiv.ofFinrankEq ((Fin v → F) ⧸ H) F hrank
  let f := e.toLinearMap.comp H.mkQ
  have hker : f.ker=H := by
    dsimp [f]
    rw [LinearMap.ker_comp,e.ker]
    exact H.ker_mkQ
  have hsurj : Function.Surjective f := e.surjective.comp H.mkQ_surjective
  refine ⟨f,?_,hker⟩
  intro hf
  obtain ⟨x,hx⟩ := hsurj 1
  rw [hf] at hx
  exact zero_ne_one hx

/-- Conversely, every nonzero linear form has a codimension-one kernel. -/
theorem kernel_hyperplane {v : ℕ} (f : (Fin v → F) →ₗ[F] F) (hf : f ≠ 0) :
    finrank F f.ker+1=v := by
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr (LinearMap.surjective_of_ne_zero hf),Module.finrank_fin_fun] at h
  have he : finrank F (⊤ : Submodule F F)=1 := by simp
  rw [he] at h
  omega

theorem realizes_hyperplanes_iff (v h Δ n : ℕ) :
    Realizes F (Fin v → F) h Δ n ↔ RealizesHyperplanes F v h Δ n := by
  constructor
  · rintro ⟨B,hcard,hBd,hBw⟩
    refine ⟨B,hcard,hBd,?_⟩
    intro H hH
    obtain ⟨f,_,hker⟩ := hyperplane_kernel H hH
    have he := contained_weight B f
    rw [hcard] at he
    have hs : n-(B.filter fun U => U≤H).card = weight F (Fin v → F) B f := by
      rw [← hker]
      change n-contained B f = weight F (Fin v → F) B f
      omega
    rw [hs]
    exact hBw f
  · rintro ⟨B,hcard,hBd,hBH⟩
    refine ⟨B,hcard,hBd,?_⟩
    intro f
    by_cases hf : f=0
    · simp [hf,weight,LinearMap.ker_zero]
    have hh := hBH f.ker (kernel_hyperplane f hf)
    have he := contained_weight B f
    rw [hcard] at he
    change Δ ∣ n-contained B f at hh
    have hs : n-contained B f = weight F (Fin v → F) B f := by omega
    rwa [hs] at hh

end
end KurzLengths

set_option linter.unusedSectionVars false
open scoped BigOperators
namespace KurzLengths
open Module
noncomputable section
open Classical
variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]

theorem exists_submodule_rank (a : ℕ) (ha : a≤finrank F V) :
    ∃ U : Submodule F V, finrank F U=a := by
  have hdim : finrank F (Fin a→F)≤finrank F V := by rwa [Module.finrank_fin_fun]
  obtain ⟨g,hg⟩ := (finrank_le_iff_exists_linearMap.mp hdim)
  refine ⟨g.range,?_⟩
  rw [← (LinearEquiv.ofInjective g hg).finrank_eq,Module.finrank_fin_fun]

theorem geo_mono (q : ℕ) : Monotone (geo q) := by
  apply monotone_nat_of_le_succ
  intro a
  rw [geo_succ]
  omega

theorem geo_le_pow (q a : ℕ) (hq : 2≤q) : geo q a≤q^a := by
  induction a with
  | zero => simp [geo_zero]
  | succ a ih =>
    rw [geo_succ,pow_succ]
    have hh : 2*q^a ≤ q*q^a := Nat.mul_le_mul_right _ hq
    rw [Nat.mul_comm q (q^a)] at hh
    omega

theorem realizes_of_dvd {h D w n : ℕ} (H : Realizes F V h w n) (hd : D∣w) :
    Realizes F V h D n := by
  obtain ⟨B,hB,hBd,hBw⟩ := H
  exact ⟨B,hB,hBd,fun f => dvd_trans hd (hBw f)⟩

variable (p e : ℕ) [Fact p.Prime] [CharP F p]

theorem packing_for_exchanges (U : Submodule F V) (l : ℕ) (he : 0<e)
    (hq : Nat.card F=p^e) (hU : finrank F U=l+1) :
    ∃ S : Finset (Submodule F V), S.card=geo (Nat.card F) (l-1) ∧
      (∀ L∈S, finrank F L=2 ∧ L≤U) ∧ (↑S : Set (Submodule F V)).PairwiseDisjoint id := by
  by_cases hl₁ : l≤1
  · have hz : l-1=0 := by omega
    refine ⟨∅,by simp [hz,geo_zero],?_,?_⟩
    · simp
    · simp
  by_cases hl₂ : l=2
  · have hdim : 2≤finrank F U := by omega
    obtain ⟨T,hT⟩ := exists_submodule_rank (F:=F) (V:=U) 2 hdim
    refine ⟨{T.map U.subtype},?_,?_,?_⟩
    · simp [hl₂,geo]
    · intro L hL
      have hEq : L=T.map U.subtype := Finset.mem_singleton.mp hL
      rw [hEq,Submodule.finrank_map_subtype_eq,hT]
      exact ⟨rfl,Submodule.map_subtype_le _ _⟩
    · simp
  obtain ⟨S,hS,hSdim,hSpair⟩ := packing_finitefield p e U l (by omega) he hq hU
  have hq2 : 2≤Nat.card F := Finite.one_lt_card
  have hsize : geo (Nat.card F) (l-1)≤S.card := by rw [hS]; exact geo_le_pow _ _ hq2
  obtain ⟨T,hTS,hTc⟩ := Finset.exists_subset_card_eq hsize
  exact ⟨T,hTc,fun L hL => hSdim L (hTS hL),Set.Pairwise.mono (Finset.coe_subset.mpr hTS) hSpair⟩

theorem sufficient_with_ambient (F : Type*) [Field F] [Finite F] [CharP F p] (k h n : ℕ)
    (he : 0<e) (hq : Nat.card F=p^e) (hh : 2≤h)
    (hadm : n%(p^k)=0 ∨ (Nat.card F)*(n%(p^k))<n) :
    ∃ v, 2≤v ∧ Realizes F (Fin v→F) h (p^k) n := by
  obtain ⟨c,d,l,hc,hcq,hd,hcd,hD⟩ := prime_power_parameters p e k (Fact.out : Nat.Prime p).one_lt he
  let q := Nat.card F
  have hcq' : c<q := by dsimp [q]; rwa [hq]
  have hcd' : c*d=q := by dsimp [q]; rwa [hq]
  have hD' : p^k=c*q^l := by dsimp [q]; rwa [hq]
  let V := Fin (l+2) → F
  have hV : finrank F V=l+2 := Module.finrank_fin_fun F
  refine ⟨l+2,by omega,?_⟩
  change Realizes F V h (p^k) n
  rw [hD'] at hadm ⊢
  apply parameter_generators (Realizes F V h (c*q^l)) q c d l n hc hcq' hd hcd'
  · exact realizes_zero h _
  · intro a b ha hb; exact realizes_add ha hb
  · intro r hr
    obtain ⟨L,hL⟩ := exists_submodule_rank (F:=F) (V:=V) 2 (by omega)
    exact uniform_realizes (uniform_low L h (c*q^l) r hL hh hr)
  · have htop : finrank F (⊤ : Submodule F V)=l+1+1 := by rw [finrank_top,hV]
    have H := uniform_realizes (uniform_points (⊤ : Submodule F V) (a:=l+1) (h:=h) htop (by omega))
    apply realizes_of_dvd H
    refine ⟨d,?_⟩
    change q^(l+1)=c*q^l*d
    rw [pow_succ,←hcd']
    ring
  · intro j hj
    obtain ⟨U,hU⟩ := exists_submodule_rank (F:=F) (V:=V) (l+1) (by omega)
    obtain ⟨S,hS,hSdim,hSpair⟩ := packing_for_exchanges p e U l he hq hU
    have hsize : S.card≤geo q (l+1) := by
      rw [hS]
      exact geo_mono q (by omega)
    exact uniform_realizes (uniform_repeat_exchange U S h l c j hU hh
      (fun L hL => (hSdim L hL).1) (fun L hL => (hSdim L hL).2)
      hSpair hsize (by rwa [hS]))
  · exact hadm

theorem sufficient (F : Type*) [Field F] [Finite F] [CharP F p] (k h n : ℕ)
    (he : 0<e) (hq : Nat.card F=p^e) (hh : 2≤h)
    (hadm : n%(p^k)=0 ∨ (Nat.card F)*(n%(p^k))<n) :
    Realizable F h (p^k) n := by
  obtain ⟨v,_,H⟩ := sufficient_with_ambient p e F k h n he hq hh hadm
  exact ⟨v,H⟩

/-- Full answer to Kurz, arXiv:2611.41770v1, Remark B.1. Every characteristic-power
divisibility constant has precisely the length set of Theorem 4.25. -/
theorem characteristic_power_characterization (F : Type*) [Field F] [Finite F] [CharP F p]
    (k h n : ℕ) (he : 0<e) (hq : Nat.card F=p^e) (hh : 2≤h) (hn : 0<n) :
    Realizable F h (p^k) n ↔ n%(p^k)=0 ∨ Nat.card F*(n%(p^k))<n := by
  have hp : 0<p := (Fact.out : Nat.Prime p).pos
  constructor
  · exact necessary (pow_pos hp _) hn
  · exact sufficient p e F k h n he hq hh


/-- Exact hyperplane formulation, including the source's ambient dimension ≥ 2. -/
theorem characteristic_power_hyperplane_characterization_internal (F : Type*) [Field F] [Finite F] [CharP F p]
    (k h n : ℕ) (he : 0<e) (hq : Nat.card F=p^e) (hh : 2≤h) (hn : 0<n) :
    (∃ v, 2≤v ∧ RealizesHyperplanes F v h (p^k) n) ↔
      n%(p^k)=0 ∨ Nat.card F*(n%(p^k))<n := by
  constructor
  · rintro ⟨v,_,H⟩
    apply (characteristic_power_characterization p e F k h n he hq hh hn).mp
    exact ⟨v,(realizes_hyperplanes_iff (F:=F) v h (p^k) n).mpr H⟩
  · intro ha
    obtain ⟨v,hv,H⟩ := sufficient_with_ambient p e F k h n he hq hh ha
    exact ⟨v,hv,(realizes_hyperplanes_iff (F:=F) v h (p^k) n).mp H⟩

end
end KurzLengths



namespace KurzLengths

theorem characteristic_power_hyperplane_characterization
    (p e : ℕ) [hPrime : Fact p.Prime] (F : Type u)
    [hF : Field F] [hFin : Finite F] [hChar : CharP F p]
    (k h n : ℕ) (he : 0<e) (hq : Nat.card F=p^e) (hh : 2≤h) (hn : 0<n) :
    (∃ v, 2≤v ∧ RealizesHyperplanes F v h (p^k) n) ↔
      n%(p^k)=0 ∨ Nat.card F*(n%(p^k))<n := by
  exact characteristic_power_hyperplane_characterization_internal p e F k h n he hq hh hn

end KurzLengths
#print axioms KurzLengths.characteristic_power_hyperplane_characterization
