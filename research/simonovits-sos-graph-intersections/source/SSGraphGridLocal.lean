module
public import SSGraphRelabel
public import SSGraphWalk

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

def RayInterior {k:ℕ} (p:Fin k×Fin k) : Prop :=
  (0<p.1.val ∧ p.1.val+1<k) ∧ (0<p.2.val ∧ p.2.val+1<k)

def predIndex {k:ℕ} (j:Fin k) : Fin k := ⟨j.val-1,by have:=j.isLt;omega⟩

def succIndex {k:ℕ} (j:Fin k) (h:j.val+1<k) : Fin k := ⟨j.val+1,h⟩

def gprev {k:ℕ} (i j:Fin k) : Fin k×Fin k := (i,predIndex j)
def gnext {k:ℕ} (i j:Fin k) (h:j.val+1<k) : Fin k×Fin k := (i,succIndex j h)

lemma grid_prev_rel {k:ℕ} (i j:Fin k) (hj:0<j.val) :
    GridRel k (i,j) (gprev i j) := by
  exact Or.inl ⟨rfl,Or.inr (by simp [gprev,predIndex] <;> omega)⟩

lemma grid_next_rel {k:ℕ} (i j:Fin k) (hj:j.val+1<k) :
    GridRel k (i,j) (gnext i j hj) :=
  Or.inl ⟨rfl,Or.inl rfl⟩

/-- The degree cap means every actual neighbor of an interior shared-grid
vertex is already present in the shared grid. -/
lemma grid_saturated_neighbors {n k:ℕ} {Q G:Graph n} {f:Fin k×Fin k↪Vtx n}
    (h:Embedded Q f (GridRel k)) (hsub:Q⊆G) (hdeg:∀v,deg G v≤4)
    {p:Fin k×Fin k} (hp:RayInterior p) :
    neighbors Q (f p)=neighbors G (f p) := by
  apply Finset.eq_of_subset_of_card_le (neighbors_mono hsub _)
  have hc : deg Q (f p)=4 := (embedded_degree h p).trans ((grid_degree_eq_four p).mpr hp)
  change deg G (f p)≤deg Q (f p)
  rw [hc]
  exact hdeg _

lemma grid_saturated_adj {n k:ℕ} {Q G:Graph n} {f:Fin k×Fin k↪Vtx n}
    (h:Embedded Q f (GridRel k)) (hsub:Q⊆G) (hdeg:∀v,deg G v≤4)
    {p:Fin k×Fin k} (hp:RayInterior p) {z:Vtx n}
    (ha:adj G (f p) z) : adj Q (f p) z := by
  apply mem_neighbors.mp
  rw [grid_saturated_neighbors h hsub hdeg hp]
  exact mem_neighbors.mpr ha

/-- At a straight ray's interior current point, all incoming-neighbor
neighbors except the current point are interior, and none is adjacent in
the grid to the forward point. This is the precise no-extra-square fact. -/
lemma prev_neighbors_no_forward {k:ℕ} (i j:Fin k)
    (hi:2≤i.val) (hi':i.val+2<k) (hj:3≤j.val) (hj':j.val+1<k)
    (q:Fin k×Fin k) (hq:GridRel k (gprev i j) q) (hne:q≠(i,j)) :
    RayInterior q ∧ ¬GridRel k q (gnext i j hj') := by
  have hi0:=i.isLt
  have hj0:=j.isLt
  have hq1:=q.1.isLt
  have hq2:=q.2.isLt
  have hne' : ¬(q.1.val=i.val ∧ q.2.val=j.val) :=
    fun he=>hne (Prod.ext (Fin.ext he.1) (Fin.ext he.2))
  simp only [GridRel,PathRel,VertRel,LineRel,gprev,gnext,predIndex,succIndex,
    RayInterior,Fin.ext_iff] at hq ⊢
  omega

/-- Any neighbor other than the previous and possible next straight point
has a genuine unit square with the incoming edge. At the boundary the
next point does not exist, so this covers all other common neighbors. -/
lemma grid_other_neighbor_square {k:ℕ} (i j:Fin k) (hj:0<j.val)
    (q:Fin k×Fin k) (hq:GridRel k (i,j) q)
    (hne:q≠gprev i j) (hfor:∀ h:j.val+1<k,q≠gnext i j h) :
    ∃ z:Fin k×Fin k,z≠(i,j) ∧ GridRel k (gprev i j) z ∧ GridRel k q z := by
  rcases hq with hp|hv
  · rcases hp with ⟨hfirst,hup|hdown⟩
    · change j.val+1=q.2.val at hup
      have hlt:j.val+1<k := by have:=q.2.isLt;omega
      exact (hfor hlt (Prod.ext hfirst.symm (Fin.ext hup.symm))).elim
    · change q.2.val+1=j.val at hdown
      have hqv : q.2.val=j.val-1 := by omega
      exact (hne (Prod.ext hfirst.symm (Fin.ext hqv))).elim
  · let z:Fin k×Fin k:=(q.1,predIndex j)
    refine ⟨z,?_,Or.inr ⟨rfl,hv.2⟩,Or.inl ⟨rfl,?_⟩⟩
    · intro he
      have hv' := congrArg (fun a:Fin k×Fin k=>a.2.val) he
      dsimp [z,predIndex] at hv'
      omega
    · apply Or.inr
      change j.val-1+1=q.2.val
      have he:=congrArg Fin.val hv.1
      change j.val=q.2.val at he
      omega

/-- Exact deterministic straight continuation in an arbitrary actual
degree-four row containing the specified grid. All potential extra
quadrilaterals are excluded by saturated incoming-neighbor geometry. -/
theorem grid_next_up {n k:ℕ} {Q G:Graph n} {f:Fin k×Fin k↪Vtx n}
    (h:Embedded Q f (GridRel k)) (hsub:Q⊆G) (hdeg:∀v,deg G v≤4)
    (i j:Fin k) (hi:2≤i.val) (hi':i.val+2<k) (hj:3≤j.val) (hj':j.val+1<k) :
    nextGrid G (f (gprev i j)) (f (i,j))=some (f (gnext i j hj')) := by
  let p:=gprev i j
  let v:Fin k×Fin k:=(i,j)
  let w:=gnext i j hj'
  have hprevInt : RayInterior p := by
    simp only [RayInterior,p,gprev,predIndex]
    have hh:=j.isLt
    omega
  have hvInt : RayInterior v := by dsimp [RayInterior,v];omega
  have hfw : adj G (f v) (f w) :=
    adj_mono hsub ((embedded_adj h _ _).mpr (grid_next_rel i j hj'))
  have hwne : f w≠f p := by
    intro he
    have hh:=congrArg (fun a:Fin k×Fin k=>a.2.val) (f.injective he)
    dsimp [w,p,gnext,gprev,succIndex,predIndex] at hh
    omega
  have hnosq : ¬coSquare G (f p) (f v) (f w) := by
    rintro ⟨z,hz,hpz,hwz⟩
    have hpz' := grid_saturated_adj h hsub hdeg hprevInt hpz
    obtain ⟨a,q,ha,hq,hr⟩:=(h _ _).mp hpz'
    have hap : a=p := f.injective ha
    subst a
    have hqne : q≠v := by
      intro he
      apply hz
      exact hq.symm.trans (congrArg f he)
    obtain ⟨hqInt,hnot⟩:=prev_neighbors_no_forward i j hi hi' hj hj' q hr hqne
    have hqw : adj G (f q) (f w) := by rw [hq];exact adj_symm hwz
    have hqw' := grid_saturated_adj h hsub hdeg hqInt hqw
    exact hnot ((embedded_adj h _ _).mp hqw')
  apply nextGrid_some.mpr
  refine ⟨⟨hfw,hwne,hnosq⟩,?_⟩
  intro z hz
  have hzQ:=grid_saturated_adj h hsub hdeg hvInt hz.1
  obtain ⟨a,q,ha,hq,hr⟩:=(h _ _).mp hzQ
  have ha' : a=v := f.injective ha
  subst a
  by_cases he:q=w
  · exact hq.symm.trans (congrArg f he)
  have hqprev : q≠p := by
    intro hqp
    exact hz.2.1 (hq.symm.trans (congrArg f hqp))
  have hqnext : ∀hh:j.val+1<k,q≠gnext i j hh := by
    intro hh
    simpa [w] using he
  obtain ⟨r,hrne,hrp,hrq⟩:=grid_other_neighbor_square i j (by omega) q hr hqprev hqnext
  exfalso
  apply hz.2.2
  refine ⟨f r,fun hh=>hrne (f.injective hh),?_,?_⟩
  · exact adj_mono hsub ((embedded_adj h _ _).mpr hrp)
  · rw [←hq]
    exact adj_mono hsub ((embedded_adj h _ _).mpr hrq)

/-- At the actual forward boundary, two rows cannot have the same next
straight choice: any common choice would be perpendicular and belongs to
a genuine square. -/
theorem grid_boundary_no_common_next {n k:ℕ} {G H:Graph n} {f:Fin k×Fin k↪Vtx n}
    (h:Embedded (G∩H) f (GridRel k)) (i j:Fin k)
    (hj:0<j.val) (hwall:j.val+1=k) (z:Vtx n) :
    ¬(nextGrid G (f (gprev i j)) (f (i,j))=some z ∧
      nextGrid H (f (gprev i j)) (f (i,j))=some z) := by
  intro hz
  have hG:=(nextGrid_some.mp hz.1).1
  have hH:=(nextGrid_some.mp hz.2).1
  obtain ⟨a,q,ha,hq,hr⟩:=(h _ _).mp (adj_inter.mpr ⟨hG.1,hH.1⟩)
  have ha' : a=(i,j) := f.injective ha
  subst a
  have hqprev : q≠gprev i j := by
    intro he
    exact hG.2.1 (hq.symm.trans (congrArg f he))
  have hqnext : ∀hh:j.val+1<k,q≠gnext i j hh := by
    intro hh
    omega
  obtain ⟨r,hrne,hrp,hrq⟩:=grid_other_neighbor_square i j hj q hr hqprev hqnext
  apply hG.2.2
  refine ⟨f r,fun he=>hrne (f.injective he),?_,?_⟩
  · exact (adj_inter.mp ((embedded_adj h _ _).mpr hrp)).1
  · rw [←hq]
    exact (adj_inter.mp ((embedded_adj h _ _).mpr hrq)).1

end SSGraphIntersections
