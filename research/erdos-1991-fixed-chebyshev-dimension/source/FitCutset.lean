module
public import FitMarking
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Choose
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.FixedCheb
open Finset Set
open scoped BigOperators ENNReal Classical

def wt (q : ℝ) (v : CellIndex) : ℝ := q^v.1
private def mass (q : ℝ) (F : Finset CellIndex) := ∑ v∈F,wt q v
private theorem mass_nn {q : ℝ} (hq : 0≤q) (F : Finset CellIndex) : 0≤mass q F :=
  sum_nonneg fun v _ => pow_nonneg hq v.1
private theorem mass_mono {q : ℝ} (hq : 0≤q) {F G : Finset CellIndex} (h : F⊆G) :
    mass q F≤mass q G :=
  sum_le_sum_of_subset_of_nonneg h fun v _ _ => pow_nonneg hq v.1
private theorem mass_union {q : ℝ} (hq : 0≤q) (F G : Finset CellIndex) :
    mass q (F∪G)≤mass q F+mass q G := by
  have he : mass q (F∪G)+mass q (F∩G)=mass q F+mass q G := Finset.sum_union_inter
  linarith [mass_nn hq (F∩G)]
private theorem mass_biUnion {ι : Type*} {q : ℝ} (hq : 0≤q) (s : Finset ι)
    (F : ι→Finset CellIndex) :
    mass q (s.biUnion F)≤∑i∈s,mass q (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    linarith [mass_union hq (F i) (s.biUnion F)]
private theorem children_mass (q : ℝ) (T : Finset CellIndex) :
    mass q ((T.image (kid false))∪(T.image (kid true)))=2*q*mass q T := by
  have hd : Disjoint (T.image (kid false)) (T.image (kid true)) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,_,he⟩ := Finset.mem_image.mp hz'
    have h := congrArg Prod.snd he
    simp [kid] at h; omega
  unfold mass
  rw [Finset.sum_union hd,Finset.sum_image (kid_inj false).injOn,
      Finset.sum_image (kid_inj true).injOn]
  simp only [kid,wt,pow_succ,←Finset.sum_mul]; ring

/-- Finite descendants charge: a bound on each shell/ancestor separately,
not a global density or independence assumption. -/
def pocket (D : ℕ) (B : MarkRule) (v : CellIndex) (j : ℕ) : Finset CellIndex :=
  (localBad D B j v.1 v.2).image fun i => (v.1+lag D j,i)
def pockets (D J H : ℕ) (B : MarkRule) (v : CellIndex) : Finset CellIndex :=
  ((range (H+1)).filter (fun j => J≤j)).biUnion fun j => pocket D B v j

private theorem pockets_bound {D J H : ℕ} {B : MarkRule} {C q : ℝ} (hq : 0≤q)
    (hf : ∀j, J≤j → ∀a v,v<2^a →
      ((localBad D B j a v).card:ℝ)≤epsMark C j*(2:ℝ)^(lag D j))
    (ht : (∑j∈(range (H+1)).filter (fun j => J≤j),markCoeff C q D j)≤2*q-1)
    {v : CellIndex} (hv : v.2<2^v.1) :
    mass q (pockets D J H B v)≤(2*q-1)*wt q v := by
  let S := (range (H+1)).filter (fun j => J≤j)
  have he (j : ℕ) (hj : j∈S) :
      mass q (pocket D B v j)≤markCoeff C q D j*wt q v := by
    have hj' : J≤j := (Finset.mem_filter.mp hj).2
    have hh := hf j hj' v.1 v.2 hv
    have inj : Function.Injective (fun i : ℕ => (v.1+lag D j,i)) :=
      fun x y h => congrArg Prod.snd h
    unfold mass pocket
    rw [Finset.sum_image inj.injOn]; simp only [wt,Finset.sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hh (pow_nonneg hq _)).trans_eq ?_
    simp only [markCoeff,wt,pow_add,mul_pow]; ring
  calc
    _ ≤ ∑j∈S,mass q (pocket D B v j) := mass_biUnion hq _ _
    _ ≤ ∑j∈S,markCoeff C q D j*wt q v := sum_le_sum he
    _ = (∑j∈S,markCoeff C q D j)*wt q v := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (pow_nonneg hq _)

/-- Finite covering cost from the balance of weights on the surviving prefix tree.
All quantities are finite; no interchange of a divergent series occurs. -/
theorem finite_cover_cost {D J : ℕ} {B : MarkRule} {C q : ℝ} (hq : 0≤q) (hJ : 1≤J)
    (hf : ∀j, J≤j → ∀a v,v<2^a →
      ((localBad D B j a v).card:ℝ)≤epsMark C j*(2:ℝ)^(lag D j))
    (ht : ∀H, (∑j∈(range (H+1)).filter (fun j => J≤j),markCoeff C q D j)≤2*q-1)
    (F : Finset CellIndex) (hc : ∀x∈survivors D J B,∃v∈F,x∈cyl v) :
    1 ≤ ∑v∈F,wt q v := by
  classical
  let o : CellIndex := (0,0)
  by_cases ho : o∈F
  · have hh := mass_mono hq (Finset.singleton_subset_iff.mpr ho)
    simpa [mass,wt,o] using hh
  let M : CellIndex→Prop := fun v => marked D J B v ∨ v∈F
  have hh : ∀x : Code,∃d, M (d,bitIndex x d) := by
    intro x; by_cases h : x∈survivors D J B
    · obtain ⟨v,hv,hx⟩ := hc x h
      exact ⟨v.1,Or.inr (by simpa [show bitIndex x v.1=v.2 from hx] using hv)⟩
    · change ¬∀d,¬marked D J B (d,bitIndex x d) at h
      push_neg at h; obtain ⟨d,hd⟩ := h; exact ⟨d,Or.inl hd⟩
  obtain ⟨H,hH⟩ := hit_uniform hh
  let T := liveNodes M H
  have hor : o∈T := by
    apply mem_liveNodes.mpr; refine ⟨by simp [o],?_⟩
    intro d hd; have h0 : d=0 := by change d≤0 at hd; omega
    subst d; simpa [o,M,anc] using
      (show ¬ marked D J B o ∧ o∉F from ⟨by
        rintro ⟨a,j,hj,he,_⟩; change 0=a+(j+delay D j) at he; omega,ho⟩)
  let All := T.biUnion (pockets D J H B)
  have hchild (b : Bool) (v : CellIndex) (hv : v∈T) :
      kid b v ∈ ((T.erase o ∪ F) ∪ All) := by
    let w := kid b v
    obtain ⟨⟨hd,hidx⟩,halive⟩ := mem_liveNodes.mp hv
    have hl := live_depth_lt hH hv
    have hwd : w.1≤H := by change v.1+1≤H; omega
    have hwi : w.2<2^w.1 := kid_valid hidx b
    change w∈_
    by_cases hw : ¬ M w
    · apply Finset.mem_union.mpr; left; apply Finset.mem_union.mpr; left
      apply Finset.mem_erase.mpr
      refine ⟨?_,mem_liveNodes.mpr ⟨⟨hwd,hwi⟩,alive_kid halive hw⟩⟩
      intro h; have h' := congrArg Prod.fst h
      dsimp [w,kid,o] at h'; omega
    · push_neg at hw
      rcases hw with hm|hf'
      · obtain ⟨a,j,hj,he,hm⟩ := hm
        have hpositive : 0<lag D j := by unfold lag; omega
        have ha : a≤v.1 := by change v.1+1=a+lag D j at he; omega
        let u := anc v a
        have hu : u∈T := mem_liveNodes.mpr ⟨⟨ha.trans hd,anc_valid hidx ha⟩,alive_anc halive ha⟩
        have he' : w.2/2^(lag D j)=u.2 := by
          have hp := congrArg Prod.snd (anc_kid ha b)
          change w.2/2^(w.1-a)=u.2 at hp
          simpa [he] using hp
        apply Finset.mem_union.mpr; right
        apply Finset.mem_biUnion.mpr; refine ⟨u,hu,?_⟩
        apply Finset.mem_biUnion.mpr
        refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold lag at he; omega),hj⟩,?_⟩
        apply Finset.mem_image.mpr
        refine ⟨w.2,?_,Prod.ext he.symm rfl⟩
        apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_range.mpr (by simpa [he,u,anc] using hwi),he',hm⟩
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hf')))
  let Ch := (T.image (kid false)) ∪ (T.image (kid true))
  have hs : Ch ⊆ ((T.erase o∪F)∪All) := by
    intro w hw
    rcases Finset.mem_union.mp hw with hh|hh
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hh; exact hchild false v hv
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hh; exact hchild true v hv
  have hall : mass q All ≤ (2*q-1)*mass q T := calc
    _ ≤ ∑v∈T,mass q (pockets D J H B v) := mass_biUnion hq _ _
    _ ≤ ∑v∈T,(2*q-1)*wt q v := sum_le_sum fun v hv =>
      pockets_bound hq hf (ht H) (mem_liveNodes.mp hv).1.2
    _ = (2*q-1)*mass q T := by rw [mass,Finset.mul_sum]
  have hhchild : mass q Ch=2*q*mass q T := children_mass q T
  have her : mass q (T.erase o) + 1 = mass q T := by
    simpa [mass,wt,o] using (Finset.sum_erase_add T (wt q) hor)
  have hinc := mass_mono hq hs
  have hu₁ := mass_union hq (T.erase o∪F) All
  have hu₂ := mass_union hq (T.erase o) F
  change 1≤mass q F
  nlinarith

theorem marked_cylinder_floor {D : ℕ} {B : MarkRule} {C q : ℝ}
    (hC : 0≤C) (hlo : (1:ℝ)/2<q) (hhi : q≤3/5)
    (hf : ∀j, 1≤j → ∀a v,v<2^a →
      ((localBad D B j a v).card:ℝ)≤epsMark C j*(2:ℝ)^(lag D j)) :
    ∃J : ℕ, 1≤J ∧ CylinderFloor (survivors D J B) q := by
  classical
  obtain ⟨J,hJ,hTail⟩ := choose_mark_tail hC hlo hhi D
  refine ⟨J,hJ,?_⟩
  intro ι _ v hc
  have hq : 0≤q := by linarith
  obtain ⟨F,hF⟩ := (noHit_compact (marked D J B)).elim_finite_subcover
    (fun i => cyl (v i)) (fun i => cyl_open _) (by
      intro x hx; obtain ⟨i,hi⟩ := hc x hx; exact Set.mem_iUnion.mpr ⟨i,hi⟩)
  have hcov : ∀x∈survivors D J B, ∃z∈F.image v,x∈cyl z := by
    intro x hx
    obtain ⟨i,hi,hx'⟩ : ∃i∈F,x∈cyl (v i) := by simpa using hF hx
    exact ⟨v i,Finset.mem_image_of_mem v hi,hx'⟩
  have hmass := finite_cover_cost hq hJ (fun j hj => hf j (hJ.trans hj)) hTail (F.image v) hcov
  have himg : (∑z∈F.image v,wt q z)≤∑i∈F,wt q (v i) :=
    Finset.sum_image_le_of_nonneg (by intro z _; exact pow_nonneg hq _)
  have hreal := hmass.trans himg
  have hnn := ENNReal.ofReal_le_ofReal hreal
  change ENNReal.ofReal 1 ≤ ENNReal.ofReal (∑i∈F,q^(v i).1) at hnn
  rw [ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun i _ => pow_nonneg hq _)] at hnn
  exact hnn.trans (ENNReal.sum_le_tsum F)

/-- Interface used by the real Hausdorff outer-measure transfer. -/
theorem obtain_cylinder_survivor (D : ℕ) (B : MarkRule) (P : ℝ) (hP : 0<P)
    (hcount : ∀d j v : ℕ, 1≤j → v<2^d →
      ((localBad D B j d v).card : ℝ) ≤ epsMark P j * (2:ℝ)^(lag D j))
    (s : ℝ) (_hs : 0<s) (hs' : s<1) :
    ∃ (J:ℕ) (S:Set Code) (q:ℝ), 0≤q ∧ q≤((1:ℝ)/2)^s ∧ CylinderFloor S q ∧
      ∀p∈S,∀j k,J≤j → j≤k → ¬ B j k (bitIndex p (k+delay D j)) := by
  let q := min ((3:ℝ)/5) (((1:ℝ)/2)^s)
  have hl : (1:ℝ)/2<q := by
    refine lt_min (by norm_num) ?_
    simpa using Real.rpow_lt_rpow_of_exponent_gt (x:=(1:ℝ)/2) (by norm_num) (by norm_num) hs'
  obtain ⟨J,hJ,hfloor⟩ := marked_cylinder_floor hP.le hl
    (show q≤(3:ℝ)/5 from min_le_left _ _)
    (fun j hj d v hv => hcount d j v hj hv)
  exact ⟨J,survivors D J B,q,by linarith,min_le_right _ _,hfloor,
    fun _ hp _ _ hj hk => survivor_clear hp hj hk⟩
end Erdos1991Cesaro.FixedCheb

