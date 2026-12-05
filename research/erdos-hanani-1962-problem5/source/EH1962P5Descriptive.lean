module
public import EH1962P5Schedule
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Logic.Equiv.List

@[expose] public section
noncomputable section
namespace ErdosHanani1962
open Set Filter MeasureTheory Finset
open scoped Topology BigOperators Classical

abbrev BaireCode := ℕ → ℕ
abbrev TreeCode := List ℕ → Bool

/-- The length-n finite initial segment of an actual infinite path. -/
def treePrefix (x : BaireCode) (n : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin n => x i.val)

@[simp] theorem treePrefix_length (x : BaireCode) (n : ℕ) :
    (treePrefix x n).length = n := by simp [treePrefix]

theorem treePrefix_eq_coords {x y : BaireCode} {n i : ℕ}
    (h : treePrefix x n = treePrefix y n) (hi : i < n) : x i = y i := by
  have hfun : (fun j : Fin n => x j.val) = (fun j : Fin n => y j.val) :=
    List.ofFn_injective (by simpa only [treePrefix] using h)
  exact congrFun hfun ⟨i, hi⟩

/-- All codes having an infinite branch. We do not need to restrict
the ambient code space to prefix-closed trees. -/
def illFounded : Set TreeCode :=
  {T | ∃ x : BaireCode, ∀ n : ℕ, T (treePrefix x n) = true}

private theorem continuous_eval_nat :
    Continuous (fun z : BaireCode × ℕ => z.1 z.2) := by
  apply continuous_iff_continuousAt.2
  intro z
  have hidx : Tendsto (fun q : BaireCode × ℕ => q.2) (𝓝 z) (𝓝 z.2) :=
    continuous_snd.continuousAt
  rw [nhds_discrete ℕ, tendsto_pure] at hidx
  have hsame : (fun q : BaireCode × ℕ => q.1 z.2) =ᶠ[𝓝 z]
      (fun q : BaireCode × ℕ => q.1 q.2) :=
    hidx.mono (fun q hq => by
      change q.1 z.2 = q.1 q.2
      rw [hq])
  exact ((continuous_apply z.2).comp continuous_fst).continuousAt.congr hsame

/-- The universal closed-prefix test, coded by a Baire-space parameter. -/
def universalTree (z : BaireCode × BaireCode) : TreeCode :=
  fun v => decide (0 < z.1 (Encodable.encode (treePrefix z.2 v.length, v)))

theorem continuous_universalTree : Continuous universalTree := by
  apply continuous_pi
  intro v
  let A : BaireCode → (Fin v.length → ℕ) := fun x i => x i.val
  have hA : Continuous A := continuous_pi fun i => continuous_apply i.val
  let B : (Fin v.length → ℕ) → ℕ := fun u => Encodable.encode (List.ofFn u, v)
  have hB : Continuous B := continuous_of_discreteTopology
  have hidx : Continuous (fun z : BaireCode × BaireCode =>
      Encodable.encode (treePrefix z.2 v.length, v)) := by
    exact hB.comp (hA.comp continuous_snd)
  have hp : Continuous (fun z : BaireCode × BaireCode =>
      (z.1, Encodable.encode (treePrefix z.2 v.length, v))) :=
    continuous_fst.prodMk hidx
  have hdec : Continuous (fun n : ℕ => decide (0 < n)) := continuous_of_discreteTopology
  exact hdec.comp (continuous_eval_nat.comp hp)

/-- Every analytic subset of Baire space is a section of the prefix
test. The backwards implication uses genuine continuity of an arbitrary
Baire-space map, not an assumption of closed range. -/
theorem analytic_universal_section {A : Set BaireCode} (hA : AnalyticSet A) :
    ∃ p : BaireCode, ∀ x : BaireCode, x ∈ A ↔ universalTree (p,x) ∈ illFounded := by
  have hRep : A=∅ ∨ ∃ f : BaireCode → BaireCode, Continuous f ∧ Set.range f=A := by
    obtain ⟨β,tβ,pβ,g,hg,hgA⟩ := analyticSet_iff_exists_polishSpace_range.1 hA
    let : TopologicalSpace β := tβ
    let : PolishSpace β := pβ
    rcases isEmpty_or_nonempty β with hEmpty | hNonempty
    · let : IsEmpty β := hEmpty
      left
      rw [← hgA, Set.range_eq_empty]
    · let : Nonempty β := hNonempty
      obtain ⟨h,hh,hSurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective β
      right
      refine ⟨g ∘ h,hg.comp hh,?_⟩
      rw [hSurj.range_comp,hgA]
  rcases hRep with hE | ⟨f,hf,hfA⟩
  · refine ⟨fun _ => 0, ?_⟩
    intro x
    rw [hE]
    constructor
    · intro h
      exact False.elim h
    · rintro ⟨y,hy⟩
      have h := hy 0
      simp [universalTree] at h
  · let p : BaireCode := fun i =>
      if ∃ z : BaireCode, ∃ k : ℕ,
        Encodable.encode (treePrefix (f z) k,treePrefix z k)=i then 1 else 0
    refine ⟨p, ?_⟩
    intro x
    constructor
    · intro hx
      rw [← hfA] at hx
      obtain ⟨y,rfl⟩ := hx
      refine ⟨y, ?_⟩
      intro k
      have hw : ∃ z : BaireCode, ∃ l : ℕ,
          Encodable.encode (treePrefix (f z) l,treePrefix z l)=
            Encodable.encode (treePrefix (f y) k,treePrefix y k) :=
        ⟨y,k,rfl⟩
      have hpos : 0 < p (Encodable.encode (treePrefix (f y) k,treePrefix y k)) := by
        dsimp only [p]
        rw [ite_eq_left hw]
        decide
      simpa [universalTree] using hpos
    · rintro ⟨y,hy⟩
      have hcons : ∀ k : ℕ, ∃ z : BaireCode,
          treePrefix (f z) k = treePrefix x k ∧
          treePrefix z k = treePrefix y k := by
        intro k
        have hpos : 0 < p (Encodable.encode (treePrefix x k, treePrefix y k)) := by
          simpa [universalTree] using hy k
        have he : ∃ z : BaireCode, ∃ l : ℕ,
            Encodable.encode (treePrefix (f z) l, treePrefix z l) =
              Encodable.encode (treePrefix x k, treePrefix y k) := by
          by_contra hno
          change 0 < (if ∃ z : BaireCode, ∃ l : ℕ,
            Encodable.encode (treePrefix (f z) l,treePrefix z l) =
              Encodable.encode (treePrefix x k,treePrefix y k) then 1 else 0) at hpos
          rw [ite_eq_right hno] at hpos
          omega
        obtain ⟨z,l,hl⟩ := he
        have hpairs : (treePrefix (f z) l, treePrefix z l) =
            (treePrefix x k, treePrefix y k) := Encodable.encode_injective hl
        have hfirst := congrArg Prod.fst hpairs
        have hsecond := congrArg Prod.snd hpairs
        have hlk : l = k := by
          have hh := congrArg List.length hsecond
          simpa using hh
        subst l
        exact ⟨z,hfirst,hsecond⟩
      choose z hz using hcons
      have hzlim : Tendsto z atTop (𝓝 y) := by
        apply tendsto_pi_nhds.2
        intro i
        rw [nhds_discrete, tendsto_pure]
        filter_upwards [eventually_gt_atTop i] with k hk
        exact treePrefix_eq_coords (hz k).2 hk
      have hflim : Tendsto (fun k : ℕ => f (z k)) atTop (𝓝 (f y)) :=
        hf.continuousAt.tendsto.comp hzlim
      have hxlim : Tendsto (fun k : ℕ => f (z k)) atTop (𝓝 x) := by
        apply tendsto_pi_nhds.2
        intro i
        rw [nhds_discrete,tendsto_pure]
        filter_upwards [eventually_gt_atTop i] with k hk
        exact treePrefix_eq_coords (hz k).1 hk
      have heq : f y = x := tendsto_nhds_unique hflim hxlim
      rw [← hfA]
      exact ⟨y,heq⟩

/-- The standard analytic-hardness reduction with no external set-theory
hypothesis. In particular every analytic Baire-space set continuously
reduces to branch existence. -/
theorem analytic_reduces_illFounded {A : Set BaireCode} (hA : AnalyticSet A) :
    ∃ f : BaireCode → TreeCode, Continuous f ∧ A = f ⁻¹' illFounded := by
  obtain ⟨p,hp⟩ := analytic_universal_section hA
  refine ⟨fun x => universalTree (p,x), ?_, ?_⟩
  · exact continuous_universalTree.comp (continuous_const.prodMk continuous_id)
  · ext x
    exact hp x

/-- Non-Borelness of the ill-founded-code set, by the universal-section
diagonal argument. Borel measurability is the actual Mathlib measurable
set predicate on the product Borel space of Boolean codes. -/
theorem illFounded_not_measurable : ¬ MeasurableSet illFounded := by
  intro hIF
  let d : BaireCode → TreeCode := fun x => universalTree (x,x)
  have hd : Continuous d :=
    continuous_universalTree.comp (continuous_id.prodMk continuous_id)
  let D : Set BaireCode := (d ⁻¹' illFounded)ᶜ
  have hD : MeasurableSet D := (hd.measurable hIF).compl
  obtain ⟨p,hp⟩ := analytic_universal_section hD.analyticSet
  have hh := hp p
  change (universalTree (p,p) ∉ illFounded ↔ universalTree (p,p) ∈ illFounded) at hh
  tauto

theorem signed_bitSign (η : ℕ → Bool) : Signed (fun n => bitSign (η n)) := by
  intro n _
  cases h : η n <;> simp [bitSign,h]

theorem attainable_iff_bool (a : ℕ → ℝ) (L : ℝ) :
    L ∈ attainable a ↔ ∃ η : ℕ → Bool,
      Tendsto (cesaro a (fun n => bitSign (η n))) atTop (𝓝 L) := by
  constructor
  · rintro ⟨ε,hε,hlim⟩
    let η : ℕ → Bool := fun n => decide (ε n=1)
    have hsign : ∀ n, 1 ≤ n → bitSign (η n) = ε n := by
      intro n hn
      rcases hε n hn with h | h <;> norm_num [η,bitSign,h]
    have hmean : ∀ n, cesaro a ε n = cesaro a (fun i => bitSign (η i)) n := by
      intro n
      unfold cesaro
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      unfold partialSum
      apply Finset.sum_congr rfl
      intro i hi
      change ε i * a i = bitSign (η i) * a i
      rw [hsign i (Finset.mem_Icc.mp hi).1]
    refine ⟨η, ?_⟩
    exact hlim.congr' (Eventually.of_forall hmean)
  · rintro ⟨η,hη⟩
    exact ⟨_,signed_bitSign η,hη⟩

private theorem cesaro_bool_measurable (a : ℕ → ℝ) (n : ℕ) :
    Measurable (fun η : ℕ → Bool => cesaro a (fun k => bitSign (η k)) n) := by
  unfold cesaro partialSum
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro k _
  apply Finset.measurable_sum
  intro i _
  have hs : Measurable bitSign :=
    (continuous_of_discreteTopology : Continuous bitSign).measurable
  exact (hs.comp (measurable_pi_apply i)).mul_const (a i)

/-- A continuous sign code from Baire space, surjective onto all Boolean signings. -/
def baireSigns (x : BaireCode) : ℕ → Bool := fun n => decide (x n=1)

theorem continuous_baireSigns : Continuous baireSigns := by
  apply continuous_pi
  intro n
  exact (continuous_of_discreteTopology : Continuous (fun i : ℕ => decide (i=1))).comp
    (continuous_apply n)

theorem baireSigns_surjective : Function.Surjective baireSigns := by
  intro η
  refine ⟨fun n => if η n then 1 else 0,?_⟩
  funext n
  cases h : η n <;> simp [baireSigns,h]

/-- Every actual real C₁-attainable set is analytic, with no restriction
on the term sequence (in particular the historical nonnegative case). -/
theorem attainable_analytic (a : ℕ → ℝ) : AnalyticSet (attainable a) := by
  let R : Set (BaireCode × ℝ) :=
    {z | Tendsto (cesaro a (fun k => bitSign (baireSigns z.1 k))) atTop (𝓝 z.2)}
  have hR : MeasurableSet R := by
    exact MeasureTheory.measurableSet_tendsto_fun
      (f := fun (n : ℕ) (z : BaireCode × ℝ) =>
        cesaro a (fun k => bitSign (baireSigns z.1 k)) n)
      (fun n => ((cesaro_bool_measurable a n).comp continuous_baireSigns.measurable).comp
        measurable_fst) measurable_snd
  have himg : Prod.snd '' R = attainable a := by
    ext L
    rw [attainable_iff_bool]
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨baireSigns z.1,hz⟩
    · rintro ⟨η,hη⟩
      obtain ⟨x,hx⟩ := baireSigns_surjective η
      refine ⟨(x,L),?_,rfl⟩
      change Tendsto (cesaro a (fun k => bitSign (baireSigns x k))) atTop (𝓝 L)
      rw [hx]
      exact hη
  rw [← himg]
  exact hR.analyticSet.image_of_continuous continuous_snd

end ErdosHanani1962
