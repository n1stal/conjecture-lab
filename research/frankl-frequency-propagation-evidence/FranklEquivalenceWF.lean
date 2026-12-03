import WeightedProductWF
open scoped BigOperators
noncomputable section
namespace FranklWeighted

def UnionClosed {V : Type} [DecidableEq V] (F : Finset (Finset V)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
def NontrivialSupport {V : Type} (F : Finset (Finset V)) : Prop :=
  ∃ A ∈ F, ∃ i : V, i ∈ A

def UniformBound (noEmpty : Bool) (c : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    UnionClosed F → NontrivialSupport F → (noEmpty = true → ∅ ∉ F) →
      ∃ i : V, c * F.card ≤ ((F.filter (fun A => i ∈ A)).card : ℝ)

def MonotoneBound (noEmpty : Bool) (c : ℝ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    UnionClosed F → NontrivialSupport F → (noEmpty = true → ∅ ∉ F) →
    ∀ w : F → ℝ, (∀ a, 0 ≤ w a) → Monotone w → ∑ a, w a = 1 →
      ∃ i : V, c ≤ ∑ a : F, w a * (if i ∈ a.val then 1 else 0)

def flat {V : Type} [Fintype V] [DecidableEq V] (F : Finset (Finset V)) (m : ℕ)
    (a : Fin m → F) : Finset (Fin m × V) :=
  Finset.univ.filter (fun ji => ji.2 ∈ (a ji.1).val)

@[simp] theorem mem_flat {V : Type} [Fintype V] [DecidableEq V] {F : Finset (Finset V)}
    {m : ℕ} (a : Fin m → F) (z : Fin m × V) :
    z ∈ flat F m a ↔ z.2 ∈ (a z.1).val := by simp [flat]

def flatEmb {V : Type} [Fintype V] [DecidableEq V] (F : Finset (Finset V)) (m : ℕ) :
    (Fin m → F) ↪ Finset (Fin m × V) where
  toFun := flat F m
  inj' := by
    intro a b hab
    funext j
    apply Subtype.ext
    ext x
    have hh := congrArg (fun S : Finset (Fin m × V) => (j,x) ∈ S) hab
    simpa using Iff.of_eq hh

theorem uniform_implies_monotone (noEmpty : Bool) (c : ℝ) :
    UniformBound noEmpty c → MonotoneBound noEmpty c := by
  classical
  intro hc V _ _ F huc hnt hne w hw hmono hn
  let f (i : V) (a : F) : ℝ := if i ∈ a.val then 1 else 0
  let p (i : V) := ∑ a : F, w a*f i a
  change ∃ i, c ≤ p i
  by_contra fail
  push Not at fail
  obtain ⟨A,hA,x,hx⟩ := hnt
  have : Nonempty V := ⟨x⟩
  obtain ⟨i0,_,hmax⟩ := Finset.univ.exists_max_image p Finset.univ_nonempty
  let ε := (c-p i0)/2
  have hε : 0 < ε := by dsimp [ε]; linarith [fail i0]
  have hεsq : 0 < 4*ε^2 := by positivity
  obtain ⟨m,hm⟩ := exists_nat_gt ((Fintype.card V:ℝ)/(4*ε^2))
  have hm' : (0:ℝ) < m := lt_of_le_of_lt (by positivity) hm
  have hmN := Nat.cast_pos.mp hm'
  have hsize : (Fintype.card V:ℝ) ≤ 4*m*ε^2 := by
    have := (div_lt_iff₀ hεsq).mp hm
    linarith only [this]
  obtain ⟨t,_,hU,hub⟩ := finite_reduction w hw hn f p (fun _=>rfl)
    (by intro i a; by_cases h : i ∈ a.val <;> simp [f,h]) m hmN ε hε hsize
  let U := level w m t
  let G := U.map (flatEmb F m)
  have ug : UnionClosed G := by
    intro P hP Q hQ
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.1 hP
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.1 hQ
    let d (j : Fin m) : F := ⟨(a j).val ∪ (b j).val, huc _ (a j).property _ (b j).property⟩
    have hd : d ∈ U := level_upward F w hw hmono a d (by intro j; exact Finset.subset_union_left) t ha
    apply Finset.mem_map.2 ⟨d,hd,?_⟩
    ext v
    change v ∈ flat F m d ↔ v ∈ flat F m a ∪ flat F m b
    simp [d]
  have j0 : Fin m := ⟨0,hmN⟩
  have ntg : NontrivialSupport G := by
    obtain ⟨a,ha⟩ := hU
    let d (j : Fin m) : F := ⟨(a j).val ∪ A,huc _ (a j).property _ hA⟩
    have hd : d ∈ U := level_upward F w hw hmono a d (by intro j; exact Finset.subset_union_left) t ha
    refine ⟨_,Finset.mem_map.2 ⟨d,hd,rfl⟩,(j0,x),?_⟩
    change (j0,x) ∈ flat F m d
    simp [d,hx]
  have neg : noEmpty = true → ∅ ∉ G := by
    intro hno he
    obtain ⟨a,_,he⟩ := Finset.mem_map.1 he
    have aa := (a j0).property
    apply hne hno
    have hh : (a j0).val = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.2
      intro i hi
      have hh : (j0,i) ∈ (flatEmb F m) a := (mem_flat a (j0,i)).2 hi
      simp [he] at hh
    rwa [hh] at aa
  obtain ⟨⟨j,i⟩,hg⟩ := hc (Fin m × V) G ug ntg neg
  have hen : (U.card:ℝ) > 0 := Nat.cast_pos.mpr (Finset.card_pos.mpr hU)
  have hcard : G.card = U.card := Finset.card_map _
  have freq : ((G.filter (fun S => (j,i) ∈ S)).card:ℝ) = ∑ a ∈ U, f i (a j) := by
    rw [Finset.natCast_card_filter,Finset.sum_map]
    apply Finset.sum_congr rfl
    intro a _
    change (if (j,i) ∈ flat F m a then (1:ℝ) else 0) = _
    simp [f]
  rw [hcard,freq] at hg
  have hi := hub i j
  change ∑ a ∈ U, f i (a j) ≤ (U.card:ℝ)*(p i+ε) at hi
  have hot : p i+ε < c := by dsimp [ε]; linarith [hmax i (Finset.mem_univ _),fail i0]
  nlinarith [mul_pos hen (sub_pos.mpr hot)]

theorem monotone_implies_uniform (noEmpty : Bool) (c : ℝ) :
    MonotoneBound noEmpty c → UniformBound noEmpty c := by
  classical
  intro h V _ _ F huc hnt hne
  have hntCopy := hnt
  obtain ⟨A,hA,_,_⟩ := hntCopy
  have hpos : (0:ℝ) < F.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨A,hA⟩)
  let w (_ : F) := (F.card:ℝ)⁻¹
  obtain ⟨i,hi⟩ := h V F huc hnt hne w (by intro a; dsimp [w]; positivity)
    (by intro a b _; rfl) (by simp [w,hpos.ne'])
  refine ⟨i,?_⟩
  have heq : ∑ a : F, (if i ∈ a.val then (1:ℝ) else 0) = (F.filter (fun a => i ∈ a)).card := by
    rw [Finset.univ_eq_attach, Finset.sum_attach F (fun a => if i ∈ a then (1:ℝ) else 0),Finset.sum_boole]
  change c ≤ ∑ a : F, (F.card:ℝ)⁻¹ * (if i ∈ a.val then 1 else 0) at hi
  rw [← Finset.mul_sum,heq,inv_mul_eq_div] at hi
  exact (le_div_iff₀ hpos).mp hi

theorem monotone_iff_uniform (noEmpty : Bool) (c : ℝ) :
    MonotoneBound noEmpty c ↔ UniformBound noEmpty c :=
  ⟨monotone_implies_uniform noEmpty c,uniform_implies_monotone noEmpty c⟩

#print axioms monotone_iff_uniform
end FranklWeighted
