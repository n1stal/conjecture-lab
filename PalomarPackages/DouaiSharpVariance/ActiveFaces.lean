module
public import SmoothBridge

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*}

abbrev LV (D:Type*) := D→ℤ
abbrev RV (D:Type*) := D→ℝ

def rep (s:Finset (LV D)) (c:LV D→ℝ) : RV D :=
  fun i=>∑ v∈s,c v*(v i:ℝ)

def Feasible (s:Finset (LV D)) (x:RV D) (c:LV D→ℝ) : Prop :=
  (∀ v∈s,0≤c v) ∧ rep s c=x

def InCone (s:Finset (LV D)) (x:RV D) : Prop := ∃ c,Feasible s x c

def scalar [Fintype D] (l x:RV D) : ℝ := ∑ i,l i*x i

/-- Complete finite fan of pointed rational cones, encoded by finite
lattice generating ray sets. We do not assume cones simplicial. The
actual common-face property is expressed as positive support exclusion. -/
structure GeneralFan (D:Type*) [Fintype D] [DecidableEq D] where
  cones : Finset (Finset (LV D))
  pointed : ∀ s∈cones,∃ l:RV D,∀ v∈s,0<scalar l (castVec v)
  complete : ∀ x:RV D,∃ s∈cones,InCone s x
  intersection : ∀ s∈cones,∀ t∈cones,∀ x:RV D,∀ c d:LV D→ℝ,
    Feasible s x c→Feasible t x d→∀ v∈s,0<c v→v∈t

theorem rep_linear (s:Finset (LV D)) (c d:LV D→ℝ) (a b:ℝ) :
    rep s (fun v=>a*c v+b*d v) = a • rep s c+b • rep s d := by
  ext i
  unfold rep
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro v _
  ring

theorem rep_restrict (s t:Finset (LV D)) (h:t⊆s) (c:LV D→ℝ)
    (hz:∀ v∈s,v∉t→c v=0) :
    rep t c=rep s c := by
  ext i
  unfold rep
  apply sum_subset h
  intro v hv hnot
  rw [hz v hv hnot,zero_mul]

theorem rep_extend [DecidableEq (LV D)] (s t:Finset (LV D)) (h:t⊆s) (c:LV D→ℝ) :
    rep s (fun v=>if v∈t then c v else 0)=rep t c := by
  classical
  have hzero : ∀ v∈s,v∉t→(if v∈t then c v else 0)=0 := by intro v _ hv;simp [hv]
  rw [← rep_restrict s t h _ hzero]
  ext i
  unfold rep
  exact sum_congr rfl (fun v hv=>by simp [hv])

theorem rep_congr (s:Finset (LV D)) (c d:LV D→ℝ)
    (h:∀ v∈s,c v=d v) : rep s c=rep s d := by
  ext i
  unfold rep
  exact sum_congr rfl (fun v hv=>by rw [h v hv])

theorem scalar_rep [Fintype D] (s:Finset (LV D)) (c:LV D→ℝ) (l:RV D) :
    scalar l (rep s c)=∑ v∈s,c v*scalar l (castVec v) := by
  unfold scalar rep castVec
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro i _
  ring

noncomputable def active (s:Finset (LV D)) (x:RV D) : Finset (LV D) := by
  classical
  exact s.filter fun v=>∃ c,Feasible s x c ∧ 0<c v

theorem active_mem {s:Finset (LV D)} {x:RV D} {v:LV D} :
    v∈active s x ↔ v∈s ∧ ∃ c,Feasible s x c ∧ 0<c v := by
  classical
  exact mem_filter

theorem active_subset (s:Finset (LV D)) (x:RV D) : active s x⊆s := by
  classical exact filter_subset _ _

theorem inactive_zero {s:Finset (LV D)} {x:RV D} {c:LV D→ℝ} {v:LV D}
    (h:Feasible s x c) (hv:v∈s) (hn:v∉active s x) : c v=0 := by
  by_contra hne
  have hp := lt_of_le_of_ne (h.1 v hv) (Ne.symm hne)
  exact hn (active_mem.mpr ⟨hv,c,h,hp⟩)

/-- A point has one feasible coefficient vector strictly positive at
all its active rays simultaneously, by averaging finitely many
witnesses. -/
theorem active_positive_rep (s:Finset (LV D)) (x:RV D) (hx:InCone s x) :
    ∃ c,Feasible s x c ∧ ∀ v∈active s x,0<c v := by
  classical
  have gen : ∀ t:Finset (LV D),t⊆active s x→∃ c,Feasible s x c ∧ ∀ v∈t,0<c v := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      obtain ⟨c,hc⟩ := hx
      exact ⟨c,hc,by simp⟩
    | insert v t hv ih =>
      intro hsub
      obtain ⟨c,hc,hcp⟩ := ih (fun w hw=>hsub (mem_insert_of_mem hw))
      obtain ⟨hvs,d,hd,hdp⟩ := active_mem.mp (hsub (mem_insert_self _ _))
      let e : LV D→ℝ := fun w=>(1/2)*c w+(1/2)*d w
      have hen : ∀ w∈s,0≤e w := by
        intro w hw
        unfold e
        nlinarith [hc.1 w hw,hd.1 w hw]
      have herep : rep s e=x := by
        unfold e
        rw [rep_linear,hc.2,hd.2]
        ext i
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      refine ⟨e,⟨hen,herep⟩,?_⟩
      intro w hw
      rcases mem_insert.mp hw with h|h
      · subst w
        unfold e
        nlinarith [hc.1 v hvs,hdp]
      · have hws := (active_mem.mp (hsub (mem_insert_of_mem h))).1
        unfold e
        nlinarith [hcp w h,hd.1 w hws]
  exact gen (active s x) (fun _ h=>h)

theorem active_restriction (s:Finset (LV D)) (x:RV D) (hx:InCone s x) :
    ∃ c,Feasible (active s x) x c ∧ ∀ v∈active s x,0<c v := by
  obtain ⟨c,hc,hcp⟩ := active_positive_rep s x hx
  refine ⟨c,⟨fun v hv=>hc.1 v (active_subset s x hv),?_⟩,hcp⟩
  rw [rep_restrict s (active s x) (active_subset s x) c (fun v hv hn=>inactive_zero hc hv hn),hc.2]

/-- Active-support sets are independent of which original fan cone
contains the point. -/
theorem GeneralFan.active_eq [Fintype D] [DecidableEq D] (F:GeneralFan D)
    {s t:Finset (LV D)} (hs:s∈F.cones) (ht:t∈F.cones)
    {x:RV D} (hx:InCone s x) (hy:InCone t x) :
    active s x=active t x := by
  classical
  have one : ∀ (a b:Finset (LV D)),a∈F.cones→b∈F.cones→
        InCone a x→InCone b x→active a x⊆active b x := by
    intro a b ha hb hxa hxb
    obtain ⟨c,hc,hcp⟩ := active_positive_rep a x hxa
    obtain ⟨d,hd⟩ := hxb
    have hs' : active a x⊆b := by
      intro v hv
      exact F.intersection a ha b hb x c d hc hd v (active_subset a x hv) (hcp v hv)
    let e : LV D→ℝ := fun w=>if w∈active a x then c w else 0
    have he : Feasible b x e := by
      constructor
      · intro w hw
        unfold e
        split
        · exact hc.1 w (active_subset a x ‹_›)
        · norm_num
      · unfold e
        rw [rep_extend b (active a x) hs',
          rep_restrict a (active a x) (active_subset a x) c (fun v hv hn=>inactive_zero hc hv hn),hc.2]
    intro v hv
    exact active_mem.mpr ⟨hs' hv,e,he,by simp [e,hv,hcp v hv]⟩
  exact Subset.antisymm (one s t hs ht hx hy) (one t s ht hs hy hx)

/-- A face is characterized by support closure under nonnegative
representations in its ambient cone. -/
def IsFaceOf (t s:Finset (LV D)) : Prop :=
  t⊆s ∧ ∀ y:RV D,InCone t y→∀ c,Feasible s y c→∀ v∈s,0<c v→v∈t

/-- Every active-support set is an actual face: positive support
outside it would let us subtract a small amount from the all-positive
representation of x and manufacture an outside active ray. -/
theorem active_is_face (s:Finset (LV D)) (x:RV D) (hx:InCone s x) :
    IsFaceOf (active s x) s := by
  classical
  let t := active s x
  have hts : t⊆s := active_subset s x
  refine ⟨hts,?_⟩
  intro y hy d hd v hv hvp
  obtain ⟨c,hc,hcp⟩ := active_restriction s x hx
  obtain ⟨e,he⟩ := hy
  have hlocal : ∀ w∈t,∃ δ:ℝ,0<δ ∧ ∀ q:ℝ,0<q→q<δ→0<c w+q*(-e w) := by
    intro w hw
    exact DouaiStar.small_pos _ _ (hcp w hw)
  obtain ⟨δ,hδ,hsmall⟩ := DouaiStar.finite_small t _ hlocal
  let q : ℝ := δ/2
  have hq : 0<q := by dsimp [q];linarith
  have hqδ : q<δ := by dsimp [q];linarith
  let f0 : LV D→ℝ := fun w=>if w∈t then c w-q*e w else 0
  let f : LV D→ℝ := fun w=>f0 w+q*d w
  have hf : Feasible s x f := by
    constructor
    · intro w hw
      unfold f f0
      have hdw := mul_nonneg hq.le (hd.1 w hw)
      split
      · have hh := hsmall q hq hqδ w ‹_›
        linarith
      · linarith
    · have hr0 : rep s f0=x-q • y := by
        unfold f0
        rw [rep_extend s t hts]
        have hh : (fun w=>c w-q*e w)=(fun w=>1*c w+(-q)*e w) := by ext w;ring
        rw [hh,rep_linear,hc.2,he.2]
        ext i
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
        ring
      have hff : f=(fun w=>1*f0 w+q*d w) := by ext w;unfold f;ring
      rw [hff,rep_linear,hr0,hd.2]
      ext i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
      ring
  by_contra hn
  have hp : 0<f v := by unfold f f0;rw [ite_eq_right hn,zero_add];exact mul_pos hq hvp
  exact hn (active_mem.mpr ⟨hv,f,hf,hp⟩)

#print axioms active_positive_rep
#print axioms GeneralFan.active_eq
#print axioms active_is_face
end DouaiBarycentric


