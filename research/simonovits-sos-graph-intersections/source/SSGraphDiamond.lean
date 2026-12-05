module
public import SSGraphPatterns

@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

/-- The thirteen actual vertices of the Manhattan-radius-two grid diamond.
The center is 0; the two opposite first neighbors are 1 and 2. -/
def diamondCoord (i : Fin 13) : Fin 5 × Fin 5 :=
  if i.val=0 then (2,2) else
  if i.val=1 then (1,2) else
  if i.val=2 then (3,2) else
  if i.val=3 then (2,1) else
  if i.val=4 then (2,3) else
  if i.val=5 then (0,2) else
  if i.val=6 then (4,2) else
  if i.val=7 then (2,0) else
  if i.val=8 then (2,4) else
  if i.val=9 then (1,1) else
  if i.val=10 then (1,3) else
  if i.val=11 then (3,1) else (3,3)

theorem diamondCoord_inj : Function.Injective diamondCoord := by decide

/-- All edges of the same specified diamond are present as actual edges. -/
def IsDiamond {n : ℕ} (G : Graph n) (f : Fin 13 ↪ Vtx n) : Prop :=
  ∀ i j : Fin 13,GridRel 5 (diamondCoord i) (diamondCoord j)→adj G (f i) (f j)

def HasDiamond {n : ℕ} (G : Graph n) : Prop :=
  ∃ f : Fin 13 ↪ Vtx n,IsDiamond G f

theorem diamond_mono {n : ℕ} {G H : Graph n} {f : Fin 13 ↪ Vtx n}
    (hGH : G⊆H) (hf : IsDiamond G f) : IsDiamond H f :=
  fun i j hij=>adj_mono hGH (hf i j hij)

theorem diamond_inter {n : ℕ} {G H : Graph n} {f : Fin 13 ↪ Vtx n}
    (hG : IsDiamond G f) (hH : IsDiamond H f) : IsDiamond (G∩H) f :=
  fun i j hij=>adj_inter.mpr ⟨hG i j hij,hH i j hij⟩

theorem diamond_each_has_neighbor : ∀ i : Fin 13,∃ j : Fin 13,
    GridRel 5 (diamondCoord i) (diamondCoord j) := by decide

theorem diamond_full_star : ∀ i : Fin 13,i.val<5 →
    (univ.filter fun j : Fin 13=>GridRel 5 (diamondCoord i) (diamondCoord j)).card=4 := by
  decide

theorem diamond_contains_grid {n k : ℕ} {H : Graph n}
    {e : (Fin k×Fin k)↪Vtx n} (h : Embedded H e (GridRel k)) (hk : 5≤k) :
    HasDiamond H := by
  let q : Fin 13→Fin k×Fin k := fun i=>(Fin.castLE hk (diamondCoord i).1,
    Fin.castLE hk (diamondCoord i).2)
  have hq : Function.Injective q := by
    intro i j hh
    apply diamondCoord_inj
    apply Prod.ext
    · apply Fin.ext
      exact congrArg (fun p : Fin k×Fin k=>p.1.val) hh
    · apply Fin.ext
      exact congrArg (fun p : Fin k×Fin k=>p.2.val) hh
  let f : Fin 13↪Vtx n := ⟨fun i=>e (q i),e.injective.comp hq⟩
  refine ⟨f,?_⟩
  intro i j hij
  apply (embedded_adj h _ _).mpr
  rcases hij with hp|hp
  · apply Or.inl
    exact ⟨congrArg (Fin.castLE hk) hp.1,hp.2⟩
  · apply Or.inr
    exact ⟨congrArg (Fin.castLE hk) hp.1,hp.2⟩

/-- Recover the native coordinates of every diamond vertex in an actual
complete square-grid intersection. The map is injective and preserves
all diamond edges. -/
theorem diamond_native_coordinates {n k : ℕ} {H : Graph n}
    {e : (Fin k×Fin k)↪Vtx n} {f : Fin 13↪Vtx n}
    (h : Embedded H e (GridRel k)) (hf : IsDiamond H f) :
    ∃ p : Fin 13→Fin k×Fin k,Function.Injective p ∧
      (∀ i,e (p i)=f i) ∧
      ∀ i j,GridRel 5 (diamondCoord i) (diamondCoord j)→GridRel k (p i) (p j) := by
  classical
  have hp : ∀ i : Fin 13,∃ a : Fin k×Fin k,e a=f i := by
    intro i
    obtain ⟨j,hij⟩:=diamond_each_has_neighbor i
    obtain ⟨a,b,ha,hb,hab⟩:=(h _ _).mp (hf i j hij)
    exact ⟨a,ha⟩
  choose p hp using hp
  refine ⟨p,?_,hp,?_⟩
  · intro i j he
    apply f.injective
    rw [←hp i,←hp j,he]
  · intro i j hij
    apply (embedded_adj h (p i) (p j)).mp
    rw [hp i,hp j]
    exact hf i j hij

def GridInterior {k : ℕ} (p : Fin k×Fin k) : Prop :=
  (0<p.1.val ∧ p.1.val+1<k) ∧ (0<p.2.val ∧ p.2.val+1<k)

/-- Center and all four first neighbors are genuine interior vertices:
the diamond gives four distinct actual incident edges at each. -/
theorem diamond_native_interiors {n k : ℕ} {H : Graph n}
    {e : (Fin k×Fin k)↪Vtx n} {f : Fin 13↪Vtx n}
    (h : Embedded H e (GridRel k)) (hf : IsDiamond H f)
    {p : Fin 13→Fin k×Fin k} (hp : ∀i,e (p i)=f i)
    {i : Fin 13} (hi : i.val<5) : GridInterior (p i) := by
  classical
  let A := univ.filter fun j : Fin 13=>GridRel 5 (diamondCoord i) (diamondCoord j)
  have hc : A.card=4 := diamond_full_star i hi
  have hsub : A.image f⊆neighbors H (f i) := by
    intro v hv
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hv
    exact mem_neighbors.mpr (hf i j (mem_filter.mp hj).2)
  have hlo := card_le_card hsub
  rw [card_image_of_injective _ f.injective,hc] at hlo
  have hhi : deg H (f i)≤4 := grid_deg_bound h _
  have he : deg H (f i)=4 := by unfold deg at hhi ⊢;omega
  rw [←hp i,embedded_degree h] at he
  exact (grid_degree_eq_four (p i)).mp he

/-- At any grid vertex with four diamond neighbors, every actual
neighbor is one of the four prescribed first neighbors. -/
theorem diamond_every_native_neighbor_interior {k : ℕ}
    {p : Fin 13→Fin k×Fin k} (hinj : Function.Injective p)
    (hrel : ∀ i j,GridRel 5 (diamondCoord i) (diamondCoord j)→GridRel k (p i) (p j))
    (hinterior : ∀ i : Fin 13,i.val<5→GridInterior (p i))
    {q : Fin k×Fin k} (hq : GridRel k (p 0) q) :
    GridInterior q := by
  classical
  let A : Finset (Fin 13):={1,2,3,4}
  have hAcard : A.card=4 := by decide
  have hAadj : ∀i∈A,GridRel 5 (diamondCoord 0) (diamondCoord i) := by decide
  have hAi : ∀i∈A,i.val<5 := by decide
  have hsub : A.image p⊆univ.filter (GridRel k (p 0)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
    exact mem_filter.mpr ⟨mem_univ _,hrel 0 i (hAadj i hi)⟩
  have heq : A.image p=univ.filter (GridRel k (p 0)) := by
    apply eq_of_subset_of_card_le hsub
    rw [card_image_of_injective _ hinj,hAcard]
    rw [(grid_degree_eq_four (p 0)).mpr (hinterior 0 (by decide))]
  have hmem : q∈A.image p := heq.symm ▸ mem_filter.mpr ⟨mem_univ _,hq⟩
  obtain ⟨i,hi,rfl⟩:=mem_image.mp hmem
  exact hinterior i (hAi i hi)

/-- The four true grid wall distances are at least two, using just
the radius-two diamond. -/
theorem diamond_center_wall {k : ℕ} {p : Fin k×Fin k}
    (hp : GridInterior p) (h : ∀ q,GridRel k p q→GridInterior q) :
    2≤p.1.val ∧ p.1.val+2<k ∧ 2≤p.2.val ∧ p.2.val+2<k := by
  let a : Fin k := ⟨p.1.val-1,by have := p.1.isLt;omega⟩
  let b : Fin k := ⟨p.1.val+1,hp.1.2⟩
  let c : Fin k := ⟨p.2.val-1,by have := p.2.isLt;omega⟩
  let d : Fin k := ⟨p.2.val+1,hp.2.2⟩
  have ha : GridRel k p (a,p.2) := Or.inr ⟨rfl,Or.inr (by dsimp [a];have := hp.1.1;omega)⟩
  have hb : GridRel k p (b,p.2) := Or.inr ⟨rfl,Or.inl rfl⟩
  have hc : GridRel k p (p.1,c) := Or.inl ⟨rfl,Or.inr (by dsimp [c];have := hp.2.1;omega)⟩
  have hd : GridRel k p (p.1,d) := Or.inl ⟨rfl,Or.inl rfl⟩
  have h1 := (h _ ha).1.1
  have h2 := (h _ hb).1.2
  have h3 := (h _ hc).2.1
  have h4 := (h _ hd).2.2
  change 0<p.1.val-1 at h1
  change p.1.val+1+1<k at h2
  change 0<p.2.val-1 at h3
  change p.2.val+1+1<k at h4
  exact ⟨by omega,by omega,by omega,by omega⟩

/-- A grid square through two incident edges forces perpendicular axes.
This uses only actual four unit steps and distinct opposite corners. -/
theorem diamond_perpendicular {k : ℕ} {p a b z : Fin k×Fin k}
    (ha : GridRel k p a) (hb : GridRel k p b)
    (hab : a≠b) (hza : GridRel k a z) (hzb : GridRel k b z) (hz : z≠p) :
    (PathRel k p a ∧ VertRel k p b) ∨ (VertRel k p a ∧ PathRel k p b) := by
  have hab' : ¬(a.1.val=b.1.val ∧ a.2.val=b.2.val) :=
    fun hh=>hab (Prod.ext (Fin.ext hh.1) (Fin.ext hh.2))
  have hz' : ¬(z.1.val=p.1.val ∧ z.2.val=p.2.val) :=
    fun hh=>hz (Prod.ext (Fin.ext hh.1) (Fin.ext hh.2))
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exfalso
    simp only [PathRel,LineRel,Fin.ext_iff] at ha hb
    simp only [GridRel,PathRel,VertRel,LineRel,Fin.ext_iff] at hza hzb
    omega
  · exact Or.inl ⟨ha,hb⟩
  · exact Or.inr ⟨ha,hb⟩
  · exfalso
    simp only [VertRel,LineRel,Fin.ext_iff] at ha hb
    simp only [GridRel,PathRel,VertRel,LineRel,Fin.ext_iff] at hza hzb
    omega

/-- Two specified first neighbors lie on opposite sides of a single axis,
with the actual signed coordinate increments explicitly represented. -/
def GridOpposed {k : ℕ} (p a b : Fin k×Fin k) : Prop :=
  (a.1=p.1 ∧ b.1=p.1 ∧
    ((a.2.val+1=p.2.val ∧ p.2.val+1=b.2.val) ∨
     (b.2.val+1=p.2.val ∧ p.2.val+1=a.2.val))) ∨
  (a.2=p.2 ∧ b.2=p.2 ∧
    ((a.1.val+1=p.1.val ∧ p.1.val+1=b.1.val) ∨
     (b.1.val+1=p.1.val ∧ p.1.val+1=a.1.val)))

theorem diamond_same_axis_opposed {k : ℕ} {p a b : Fin k×Fin k}
    (hne : a≠b) (h :
      (PathRel k p a ∧ PathRel k p b) ∨ (VertRel k p a ∧ VertRel k p b)) :
    GridOpposed p a b := by
  have hne' : ¬(a.1.val=b.1.val ∧ a.2.val=b.2.val) :=
    fun hh=>hne (Prod.ext (Fin.ext hh.1) (Fin.ext hh.2))
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩
  · refine Or.inl ⟨ha.1.symm,hb.1.symm,?_⟩
    have h1 := congrArg Fin.val ha.1
    have h2 := congrArg Fin.val hb.1
    have h3 := ha.2
    have h4 := hb.2
    unfold LineRel at h3 h4
    omega
  · refine Or.inr ⟨ha.1.symm,hb.1.symm,?_⟩
    have h1 := congrArg Fin.val ha.1
    have h2 := congrArg Fin.val hb.1
    have h3 := ha.2
    have h4 := hb.2
    unfold LineRel at h3 h4
    omega

/-- The exact center and chosen opposite neighbors recovered from a shared
diamond. This is the full geometric premise for the deterministic rays. -/
theorem diamond_center_opposites {n k : ℕ} {H : Graph n}
    {e : (Fin k×Fin k)↪Vtx n} {f : Fin 13↪Vtx n}
    (h : Embedded H e (GridRel k)) (hf : IsDiamond H f) :
    ∃ p a b : Fin k×Fin k,e p=f 0 ∧ e a=f 1 ∧ e b=f 2 ∧
      2≤p.1.val ∧ p.1.val+2<k ∧ 2≤p.2.val ∧ p.2.val+2<k ∧
      GridOpposed p a b := by
  obtain ⟨p,hinj,hp,hrel⟩:=diamond_native_coordinates h hf
  have hinterior (i : Fin 13) (hi : i.val<5) : GridInterior (p i) :=
    diamond_native_interiors h hf hp hi
  have hwall := diamond_center_wall (hinterior 0 (by decide))
    (fun q hq=>diamond_every_native_neighbor_interior hinj hrel hinterior hq)
  have h01 := hrel 0 1 (by decide)
  have h02 := hrel 0 2 (by decide)
  have h03 := hrel 0 3 (by decide)
  have h19 := hrel 1 9 (by decide)
  have h39 := hrel 3 9 (by decide)
  have h2b := hrel 2 11 (by decide)
  have h3b := hrel 3 11 (by decide)
  have hne (i j : Fin 13) (hh : i≠j) : p i≠p j := fun he=>hh (hinj he)
  have hperp13 := diamond_perpendicular h01 h03 (hne 1 3 (by decide)) h19 h39 (hne 9 0 (by decide))
  have hperp23 := diamond_perpendicular h02 h03 (hne 2 3 (by decide)) h2b h3b (hne 11 0 (by decide))
  have haxis : (PathRel k (p 0) (p 1) ∧ PathRel k (p 0) (p 2)) ∨
      (VertRel k (p 0) (p 1) ∧ VertRel k (p 0) (p 2)) := by
    rcases hperp13 with ⟨ha,hc⟩|⟨ha,hc⟩ <;>
      rcases hperp23 with ⟨hb,hc'⟩|⟨hb,hc'⟩
    · exact Or.inl ⟨ha,hb⟩
    · exact False.elim (not_both_orientations hc' hc)
    · exact False.elim (not_both_orientations hc hc')
    · exact Or.inr ⟨ha,hb⟩
  exact ⟨p 0,p 1,p 2,hp 0,hp 1,hp 2,hwall.1,hwall.2.1,
    hwall.2.2.1,hwall.2.2.2,diamond_same_axis_opposed (hne 1 2 (by decide)) haxis⟩

end SSGraphIntersections

#print axioms SSGraphIntersections.diamond_contains_grid
#print axioms SSGraphIntersections.diamond_center_opposites
