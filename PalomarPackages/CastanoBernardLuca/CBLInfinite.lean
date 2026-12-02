module
public import CBLBlock
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Set.Finite.Lattice
@[expose] public section
open Finset
namespace CBL

/-- An explicit finite extension suffices to produce an infinite counterexample. -/
def ExtensionExists : Prop :=
  ∀ W:List ℕ, (∀ a∈W,2≤a) → 2≤W.length → ∀ N:ℕ,
  ∃ M n L:ℕ, W.sum<M ∧ N≤n-L ∧ 0<L ∧ 2≤M ∧ M≤n-L ∧ n+L<2*M ∧
    part (block M++W) ((n-L:ℕ):ℤ)*part (block M++W) ((n+L:ℕ):ℤ) >
      (part (block M++W) n)^2

lemma block_desc (M:ℕ) : (block M).SortedGT := by
  rw [List.sortedGT_iff_pairwise]
  unfold block
  rw [List.pairwise_map]
  apply (List.sortedLT_range M).reverse.pairwise.imp
  intro a b h
  omega

lemma stage_filter (W:List ℕ) (K:ℕ) (n:ℤ) (hn:n≤K) (hW:positiveWeights W) :
    part (W.filter (fun a=>a≤K)) n=part W n := by
  induction W generalizing n with
  | nil => rfl
  | cons a W ih =>
    have ha:0<a:=hW a (by simp)
    have ht:=positive_tail hW
    by_cases h:a≤K
    · simp only [List.filter_cons,decide_eq_true_eq,ite_eq_left h]
      by_cases hn':n<0
      · rw [part_neg _ hn',part_neg _ hn']
      · rw [part_cons _ _ _ (by omega),part_cons _ _ _ (by omega)]
        apply sum_congr rfl
        intro j hj
        apply ih _ _ ht
        have hh:0≤(a:ℤ)*(j:ℤ):=by positivity
        omega
    · simp only [List.filter_cons,decide_eq_true_eq,ite_eq_right h]
      rw [part_small _ _ _ ha (by omega),ih _ hn ht]

noncomputable def boundedWeights (A:Set ℕ) (n:ℕ) : List ℕ :=
  by
    classical
    exact (List.range (n+1)).reverse.filter (fun a=>decide (2≤a ∧ a∈A))

lemma boundedWeights_desc (A:Set ℕ) (n:ℕ) : (boundedWeights A n).SortedGT := by
  classical
  rw [List.sortedGT_iff_pairwise]
  unfold boundedWeights
  exact (List.sortedLT_range (n+1)).reverse.pairwise.sublist List.filter_sublist

lemma mem_boundedWeights (A:Set ℕ) (n a:ℕ) :
    a∈boundedWeights A n ↔ 2≤a ∧ a≤n ∧ a∈A := by
  classical
  unfold boundedWeights
  simp only [List.mem_filter,List.mem_reverse,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact ⟨h2,by omega,h3⟩
  · rintro ⟨h1,h2,h3⟩
    exact ⟨by omega,h1,h3⟩

/-- Restricted partitions into positive parts in A, for 1∈A. The nontrivial
parts are enumerated in decreasing order, and copies of 1 are implicit. -/
noncomputable def restrictedCount (A:Set ℕ) (n:ℕ) : ℤ := part (boundedWeights A n) n

lemma restricted_pos (A:Set ℕ) (n:ℕ) : 0<restrictedCount A n := by
  unfold restrictedCount
  have hh:positiveWeights (boundedWeights A n) := fun a ha=>by have := (mem_boundedWeights A n a).mp ha; omega
  have h:=part_lower (boundedWeights A n) hh n 0 (by simp)
  norm_num at h
  omega

structure State where
  W : List ℕ
  lower : ∀ a∈W,2≤a
  long : 2≤W.length
  desc : W.SortedGT
  bound : ℕ
  bounded : ∀ a∈W,a≤bound

structure Extension (S:State) (N:ℕ) where
  M : ℕ
  n : ℕ
  L : ℕ
  big : S.W.sum<M
  late : N≤n-L
  positive : 0<L
  Mpos : 2≤M
  early : M≤n-L
  upper : n+L<2*M
  convex : part (block M++S.W) ((n-L:ℕ):ℤ)*part (block M++S.W) ((n+L:ℕ):ℤ) >
      (part (block M++S.W) n)^2

noncomputable def chooseExtension (h:ExtensionExists) (S:State) (N:ℕ) : Extension S N :=
  Classical.choice (by
    obtain ⟨M,n,L,hbig,hlate,hpos,hM,hearly,hup,hconv⟩:=h S.W S.lower S.long N
    exact ⟨⟨M,n,L,hbig,hlate,hpos,hM,hearly,hup,hconv⟩⟩)

def initial : State where
  W := [3,2]
  lower := by simp
  long := by decide
  desc := by simp [List.sortedGT_cons,List.sortedGT_nil]
  bound := 3
  bounded := by simp

noncomputable def nextExtension (h:ExtensionExists) (S:State) (i:ℕ) :=
  chooseExtension h S (2*S.bound+i+1)

lemma nextExtension_bound (h:ExtensionExists) (S:State) (i:ℕ) :
    S.bound < (nextExtension h S i).M := by
  have ha:=(nextExtension h S i).late
  have hb:=(nextExtension h S i).upper
  omega

noncomputable def nextState (h:ExtensionExists) (S:State) (i:ℕ) : State where
  W := block (nextExtension h S i).M++S.W
  lower := by
    intro a ha
    rw [List.mem_append] at ha
    rcases ha with ha|ha
    · have h1:=(mem_block _ _).mp ha
      have h2:=(nextExtension h S i).Mpos
      omega
    · exact S.lower a ha
  long := by have hh:=S.long; simp; omega
  desc := by
    rw [List.sortedGT_iff_pairwise,List.pairwise_append]
    refine ⟨(block_desc _).pairwise,S.desc.pairwise,?_⟩
    intro a ha b hb
    have h1:=(mem_block _ _).mp ha
    have h2:=S.bounded b hb
    have h3:=nextExtension_bound h S i
    omega
  bound := 2*(nextExtension h S i).M
  bounded := by
    intro a ha
    rw [List.mem_append] at ha
    rcases ha with ha|ha
    · have h1:=(mem_block _ _).mp ha
      omega
    · have h1:=S.bounded a ha
      have h2:=nextExtension_bound h S i
      omega

noncomputable def stages (h:ExtensionExists) : ℕ→State
  | 0 => initial
  | i+1 => nextState h (stages h i) i

lemma stage_bound_mono (h:ExtensionExists) (i:ℕ) :
    (stages h i).bound ≤ (stages h (i+1)).bound := by
  have he:=nextExtension_bound h (stages h i) i
  change (stages h i).bound ≤ 2*(nextExtension h (stages h i) i).M
  omega

lemma stage_mem_mono (h:ExtensionExists) (i a:ℕ) :
    a∈(stages h i).W → a∈(stages h (i+1)).W := by
  intro ha
  change a∈block (nextExtension h (stages h i) i).M++(stages h i).W
  exact List.mem_append_right _ ha

lemma stage_mem_old (h:ExtensionExists) (i a:ℕ) (ha:a≤(stages h i).bound) :
    a∈(stages h (i+1)).W → a∈(stages h i).W := by
  change a∈block (nextExtension h (stages h i) i).M++(stages h i).W → _
  intro hh
  rw [List.mem_append] at hh
  rcases hh with hh|hh
  · have h1:=(mem_block _ _).mp hh
    have h2:=nextExtension_bound h (stages h i) i
    omega
  · exact hh

noncomputable def counterSet (h:ExtensionExists) : Set ℕ :=
  {a|a=1 ∨ ∃ i:ℕ,a∈(stages h i).W}

lemma counter_mem_stage (h:ExtensionExists) (i a:ℕ) (ha:a≤(stages h i).bound) (ha2:2≤a) :
    a∈counterSet h ↔ a∈(stages h i).W := by
  constructor
  · intro hh
    change a=1 ∨ ∃ j:ℕ,a∈(stages h j).W at hh
    rcases hh with h1|⟨j,hj⟩
    · omega
    · by_cases hij:j≤i
      · have hm : ∀ d:ℕ,a∈(stages h (j+d)).W := by
          intro d
          induction d with
          | zero => simpa using hj
          | succ d ih => exact stage_mem_mono h (j+d) a ih
        rw [←show j+(i-j)=i by omega]
        exact hm (i-j)
      · have hb : ∀ j, i≤j → a≤(stages h j).bound := fun j hj=>ha.trans ((monotone_nat_of_le_succ (stage_bound_mono h)) hj)
        have hc:∀ d:ℕ,a∈(stages h (i+d)).W → a∈(stages h i).W := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            intro hv
            exact ih (stage_mem_old h (i+d) a (hb _ (by omega)) hv)
        exact hc (j-i) (by rwa [show i+(j-i)=j by omega])
  · intro hh
    exact Or.inr ⟨i,hh⟩

lemma counter_stage_count (h:ExtensionExists) (i n:ℕ) (hn:n≤(stages h i).bound) :
    restrictedCount (counterSet h) n=part (stages h i).W n := by
  classical
  unfold restrictedCount
  have he : boundedWeights (counterSet h) n = (stages h i).W.filter (fun a=>a≤n) := by
    apply List.SortedGT.eq_of_mem_iff (boundedWeights_desc _ _)
    · rw [List.sortedGT_iff_pairwise]
      exact (stages h i).desc.pairwise.sublist List.filter_sublist
    · intro a
      rw [mem_boundedWeights,List.mem_filter,decide_eq_true_eq]
      constructor
      · rintro ⟨ha2,han,hA⟩
        exact ⟨(counter_mem_stage h i a (han.trans hn) ha2).mp hA,han⟩
      · rintro ⟨hW,han⟩
        have ha2:=(stages h i).lower a hW
        exact ⟨ha2,han,(counter_mem_stage h i a (han.trans hn) ha2).mpr hW⟩
  rw [he,stage_filter _ _ _ (by omega) (fun a ha=>by have:=(stages h i).lower a ha; omega)]

lemma counter_adjacent (h:ExtensionExists) (B:ℕ) :
    ∃ M:ℕ, B<M ∧ M∈counterSet h ∧ M+1∈counterSet h := by
  let i:=2*B+1
  let e:=nextExtension h (stages h i) i
  have hlate:=e.late
  have hup:=e.upper
  have hp:=e.Mpos
  have hm:B<e.M:=by dsimp [i] at hlate; omega
  refine ⟨e.M,hm,Or.inr ⟨i+1,?_⟩,Or.inr ⟨i+1,?_⟩⟩
  · change e.M∈block e.M++(stages h i).W
    rw [List.mem_append]
    exact Or.inl ((mem_block _ _).mpr (by omega))
  · change e.M+1∈block e.M++(stages h i).W
    rw [List.mem_append]
    exact Or.inl ((mem_block _ _).mpr (by omega))

/-- After arbitrary finite deletions the common divisors are exactly 1.
Together with infinitude this is stronger than each Bateman–Erdős P_j. -/
def AllProperties (A:Set ℕ) : Prop :=
  A.Infinite ∧ ∀ S:Finset ℕ, ∀ d:ℕ, (∀ a∈A,a∉S → d∣a) → d=1

lemma counter_allProperties (h:ExtensionExists) : AllProperties (counterSet h) := by
  constructor
  · intro hfinite
    obtain ⟨B,hB⟩:=hfinite.bddAbove
    obtain ⟨M,hm,hM,_⟩:=counter_adjacent h B
    exact (not_le_of_gt hm) (hB hM)
  · intro S d hd
    obtain ⟨M,hm,hM,hM1⟩:=counter_adjacent h (∑ s∈S,s)
    have hb {a:ℕ} (ha:a∈S) : a≤∑ s∈S,s := single_le_sum (fun i _=>Nat.zero_le i) ha
    have hd1:=hd M hM (fun hh=>not_le_of_gt hm (hb hh))
    have hd2:=hd (M+1) hM1 (fun hh=>by have:=hb hh; omega)
    have he:=Nat.dvd_sub hd2 hd1
    simpa using he

lemma counterSet_pos (h:ExtensionExists) : ∀ a∈counterSet h,0<a := by
  intro a ha
  rcases ha with rfl|⟨i,hi⟩
  · decide
  · have:=(stages h i).lower a hi
    omega

lemma counter_witness (h:ExtensionExists) (N:ℕ) :
    ∃ n L:ℕ, N≤n-L ∧ 0<L ∧ L≤n ∧
      restrictedCount (counterSet h) (n-L)*restrictedCount (counterSet h) (n+L) >
        (restrictedCount (counterSet h) n)^2 := by
  let i:=N
  let e:=nextExtension h (stages h i) i
  have hlate:=e.late
  have hup:=e.upper
  have hpos:=e.positive
  have hM:=e.Mpos
  have hMle:=e.early
  refine ⟨e.n,e.L,by dsimp [i] at hlate; omega,hpos,by omega,?_⟩
  rw [counter_stage_count h (i+1) (e.n-e.L) (by change _≤2*e.M; omega),
      counter_stage_count h (i+1) (e.n+e.L) (by change _≤2*e.M; omega),
      counter_stage_count h (i+1) e.n (by change _≤2*e.M; omega)]
  exact e.convex

lemma cross_le (u:ℕ→ℤ) (hu:∀ n,0<u n) (N:ℕ)
    (hc:∀ n≥N+1,u (n-1)*u (n+1)≤(u n)^2) :
    ∀ a b:ℕ,N≤a → a≤b → u a*u (b+1)≤u (a+1)*u b := by
  intro a b ha hab
  have hh:∀ d:ℕ,u a*u (a+d+1)≤u (a+1)*u (a+d) := by
    intro d
    induction d with
    | zero => simp [mul_comm]
    | succ d ih =>
      have h:=hc (a+d+1) (by omega)
      rw [show a+d+1-1=a+d by omega] at h
      have hpos:=hu (a+d+1)
      have hpos' := hu (a+d)
      have hA:=mul_le_mul_of_nonneg_left h (le_of_lt (hu a))
      have hB:=mul_le_mul_of_nonneg_right ih (le_of_lt (hu (a+d+1)))
      have he : u a*u (a+d+1+1)*u (a+d)≤u (a+1)*u (a+d+1)*u (a+d) := by
        calc
          _ = u a*(u (a+d)*u (a+d+1+1)) := by ring
          _ ≤ u a*(u (a+d+1))^2 := hA
          _ ≤ _ := by nlinarith [hB]
      exact le_of_mul_le_mul_right he hpos'
  simpa [show a+(b-a)=b by omega] using hh (b-a)

lemma step_logconcavity (u:ℕ→ℤ) (hu:∀ n,0<u n) (N:ℕ)
    (hc:∀ n≥N+1,u (n-1)*u (n+1)≤(u n)^2) (n L:ℕ)
    (hL:L≤n) (hn:N≤n-L) : u (n-L)*u (n+L)≤(u n)^2 := by
  induction L with
  | zero => simp [pow_two]
  | succ L ih =>
    have he:=cross_le u hu N hc (n-(L+1)) (n+L) hn (by omega)
    rw [show n-(L+1)+1=n-L by omega] at he
    exact he.trans (ih (by omega) (by omega))

/-- A specific infinite set satisfying all finite-deletion gcd conditions but
violating eventual log-concavity, not merely a numerical violation. -/
theorem infinite_counterexample (h:ExtensionExists) :
    ∃ A:Set ℕ, 1∈A ∧ (∀ a∈A,0<a) ∧ AllProperties A ∧
      ¬∃ N:ℕ, ∀ n≥N+1, restrictedCount A (n-1)*restrictedCount A (n+1)≤(restrictedCount A n)^2 := by
  refine ⟨counterSet h,Or.inl rfl,counterSet_pos h,counter_allProperties h,?_⟩
  rintro ⟨N,hN⟩
  obtain ⟨n,L,hn,_,hL,hconv⟩:=counter_witness h N
  exact (not_le_of_gt hconv) (step_logconcavity _ (restricted_pos _) N hN n L hL hn)

#print axioms infinite_counterexample
end CBL
