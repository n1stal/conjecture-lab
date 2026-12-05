module
public import SSGraphBase
@[expose] public section
namespace SSGraphIntersections
open Finset
open scoped Classical

/-- Native adjacency of a (noncyclic) k-vertex path. -/
def LineRel {k : ℕ} (a b : Fin k) : Prop :=
  a.val + 1 = b.val ∨ b.val + 1 = a.val

def PathRel (k : ℕ) (p q : Fin k × Fin k) : Prop :=
  p.1 = q.1 ∧ LineRel p.2 q.2

def VertRel (k : ℕ) (p q : Fin k × Fin k) : Prop :=
  p.2 = q.2 ∧ LineRel p.1 q.1

def GridRel (k : ℕ) (p q : Fin k × Fin k) : Prop :=
  PathRel k p q ∨ VertRel k p q

instance {k : ℕ} : DecidableRel (@LineRel k) :=
  fun a b => inferInstanceAs (Decidable (a.val+1=b.val ∨ b.val+1=a.val))
instance (k : ℕ) : DecidableRel (PathRel k) :=
  fun p q => inferInstanceAs (Decidable (p.1=q.1 ∧ LineRel p.2 q.2))
instance (k : ℕ) : DecidableRel (VertRel k) :=
  fun p q => inferInstanceAs (Decidable (p.2=q.2 ∧ LineRel p.1 q.1))
instance (k : ℕ) : DecidableRel (GridRel k) :=
  fun p q => inferInstanceAs (Decidable (PathRel k p q ∨ VertRel k p q))

/-- k disjoint k-vertex paths, and no other edges. Isolates outside the
embedded vertices are permitted. This is not a paths-as-components cap. -/
def PathTarget {n : ℕ} (H : Graph n) : Prop :=
  ∃ k : ℕ, 3 ≤ k ∧ ∃ f : (Fin k × Fin k) ↪ Vtx n, Embedded H f (PathRel k)

/-- The exact k by k square grid, with all other vertices isolated. -/
def GridTarget {n : ℕ} (H : Graph n) : Prop :=
  ∃ k : ℕ, 2 ≤ k ∧ ∃ f : (Fin k × Fin k) ↪ Vtx n, Embedded H f (GridRel k)

lemma lineRel_symm {k} {a b : Fin k} (h : LineRel a b) : LineRel b a := h.elim Or.inr Or.inl
lemma lineRel_irrefl {k} (a : Fin k) : ¬LineRel a a := by simp [LineRel]
lemma pathRel_symm {k} {p q} (h : PathRel k p q) : PathRel k q p :=
  ⟨h.1.symm, lineRel_symm h.2⟩
lemma vertRel_symm {k} {p q} (h : VertRel k p q) : VertRel k q p :=
  ⟨h.1.symm, lineRel_symm h.2⟩
lemma gridRel_symm {k} {p q} (h : GridRel k p q) : GridRel k q p :=
  h.elim (fun h' => Or.inl (pathRel_symm h')) (fun h' => Or.inr (vertRel_symm h'))
lemma pathRel_irrefl {k} (p : Fin k × Fin k) : ¬PathRel k p p :=
  fun h => lineRel_irrefl _ h.2
lemma vertRel_irrefl {k} (p : Fin k × Fin k) : ¬VertRel k p p :=
  fun h => lineRel_irrefl _ h.2
lemma gridRel_irrefl {k} (p : Fin k × Fin k) : ¬GridRel k p p :=
  fun h => h.elim (pathRel_irrefl p) (vertRel_irrefl p)

lemma not_both_orientations {k} {p q : Fin k × Fin k}
    (h : PathRel k p q) : ¬VertRel k p q := by
  intro v
  have hv := h.2
  rw [← v.1] at hv
  exact lineRel_irrefl _ hv

lemma native_line_card {k} (a : Fin k) :
    (univ.filter (LineRel a)).card =
      (if 0 < a.val then 1 else 0) + (if a.val + 1 < k then 1 else 0) := by
  classical
  have halt := a.isLt
  let l : Finset (Fin k) := if h : 0 < a.val then
    {⟨a.val-1, by omega⟩} else ∅
  let r : Finset (Fin k) := if h : a.val+1 < k then
    {⟨a.val+1,h⟩} else ∅
  have he : univ.filter (LineRel a) = l ∪ r := by
    ext b
    have hblt := b.isLt
    by_cases hm : 0<a.val <;> by_cases hp : a.val+1<k <;>
      simp [l,r,hm,hp,LineRel,Fin.ext_iff] <;> omega
  have hd : Disjoint l r := by
    rw [Finset.disjoint_left]
    intro b hb hc
    by_cases hm : 0<a.val <;> by_cases hp : a.val+1<k <;>
      simp [l,r,hm,hp,Fin.ext_iff] at hb hc <;> omega
  rw [he,Finset.card_union_of_disjoint hd]
  by_cases hm : 0<a.val <;> by_cases hp : a.val+1<k <;> simp [l,r,hm,hp]

lemma native_path_card {k} (p : Fin k × Fin k) :
    (univ.filter (PathRel k p)).card = (univ.filter (LineRel p.2)).card := by
  classical
  let f : Fin k → Fin k × Fin k := fun i => (p.1,i)
  have hf : Function.Injective f := by
    intro i j h; exact congrArg Prod.snd h
  have he : univ.filter (PathRel k p) = (univ.filter (LineRel p.2)).image f := by
    ext q
    constructor
    · intro h
      have hh := (mem_filter.mp h).2
      exact mem_image.mpr ⟨q.2,mem_filter.mpr ⟨mem_univ _,hh.2⟩,Prod.ext hh.1 rfl⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,rfl,(mem_filter.mp hj).2⟩
  rw [he,Finset.card_image_of_injective _ hf]

lemma native_vert_card {k} (p : Fin k × Fin k) :
    (univ.filter (VertRel k p)).card = (univ.filter (LineRel p.1)).card := by
  classical
  let f : Fin k → Fin k × Fin k := fun i => (i,p.2)
  have hf : Function.Injective f := by
    intro i j h; exact congrArg Prod.fst h
  have he : univ.filter (VertRel k p) = (univ.filter (LineRel p.1)).image f := by
    ext q
    constructor
    · intro h
      have hh := (mem_filter.mp h).2
      exact mem_image.mpr ⟨q.1,mem_filter.mpr ⟨mem_univ _,hh.2⟩,Prod.ext rfl hh.1⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,rfl,(mem_filter.mp hj).2⟩
  rw [he,Finset.card_image_of_injective _ hf]

lemma native_grid_card {k} (p : Fin k × Fin k) :
    (univ.filter (GridRel k p)).card =
      (univ.filter (LineRel p.2)).card + (univ.filter (LineRel p.1)).card := by
  classical
  have he : univ.filter (GridRel k p) =
      univ.filter (PathRel k p) ∪ univ.filter (VertRel k p) := by
    ext q; simp [GridRel]
  have hd : Disjoint (univ.filter (PathRel k p)) (univ.filter (VertRel k p)) := by
    rw [Finset.disjoint_left]
    intro q h v
    exact not_both_orientations (mem_filter.mp h).2 (mem_filter.mp v).2
  rw [he,Finset.card_union_of_disjoint hd,native_path_card,native_vert_card]

lemma grid_degree_eq_four {k} (p : Fin k × Fin k) :
    (univ.filter (GridRel k p)).card = 4 ↔
      (0<p.1.val ∧ p.1.val+1<k) ∧ (0<p.2.val ∧ p.2.val+1<k) := by
  rw [native_grid_card,native_line_card,native_line_card]
  split_ifs <;> omega

lemma path_deg_bound {n k} {H : Graph n} {f : (Fin k × Fin k) ↪ Vtx n}
    (h : Embedded H f (PathRel k)) (v : Vtx n) : deg H v ≤ 2 := by
  apply embedded_deg_bound h _ v
  intro a
  rw [native_path_card,native_line_card]
  split_ifs <;> omega

lemma grid_deg_bound {n k} {H : Graph n} {f : (Fin k × Fin k) ↪ Vtx n}
    (h : Embedded H f (GridRel k)) (v : Vtx n) : deg H v ≤ 4 := by
  apply embedded_deg_bound h _ v
  intro a
  rw [native_grid_card,native_line_card,native_line_card]
  split_ifs <;> omega

/-- The enumerations use the smaller coordinate as the undirected edge
index before applying the host vertex placement. -/
private def horEdge {n t} (f : (Fin (t+1) × Fin (t+1)) ↪ Vtx n)
    (e : Fin (t+1) × Fin t) : Edge n :=
  edge (f (e.1,e.2.castSucc)) (f (e.1,e.2.succ))

private def swapEmb {α β} (f : (α × α) ↪ β) : (α × α) ↪ β where
  toFun := fun p => f (p.2,p.1)
  inj' := by
    intro p q h
    have h' := f.injective h
    exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h')

private lemma horEdge_injective {n t} (f : (Fin (t+1) × Fin (t+1)) ↪ Vtx n) :
    Function.Injective (horEdge f) := by
  intro a b he
  rcases edge_eq_iff.mp he with ⟨h,_⟩ | ⟨h,g⟩
  · have h' := f.injective h
    exact Prod.ext (congrArg (fun p : Fin (t+1) × Fin (t+1) => p.1) h') (Fin.ext (congrArg
      (fun p : Fin (t+1) × Fin (t+1) => p.2.val) h'))
  · have h₁ := congrArg (fun p : Fin (t+1) × Fin (t+1) => p.2.val) (f.injective h)
    have h₂ := congrArg (fun p : Fin (t+1) × Fin (t+1) => p.2.val) (f.injective g)
    change a.2.val = b.2.val+1 at h₁
    change a.2.val+1 = b.2.val at h₂
    omega

private lemma horEdge_path {n t} (f : (Fin (t+1) × Fin (t+1)) ↪ Vtx n)
    {p q : Fin (t+1) × Fin (t+1)} (h : PathRel (t+1) p q) :
    ∃ u, horEdge f u = edge (f p) (f q) := by
  rcases p with ⟨i,j⟩
  rcases q with ⟨i',j'⟩
  obtain ⟨hi,hj⟩ := h
  change i=i' at hi
  subst i'
  rcases hj with hj | hj
  · change j.val + 1 = j'.val at hj
    let s : Fin t := ⟨j.val,by have := j'.isLt; omega⟩
    have h0 : s.castSucc=j := Fin.ext rfl
    have h1 : s.succ=j' := Fin.ext hj
    exact ⟨(i,s),by simp [horEdge,h0,h1]⟩
  · change j'.val + 1 = j.val at hj
    let s : Fin t := ⟨j'.val,by have := j.isLt; omega⟩
    have h0 : s.castSucc=j' := Fin.ext rfl
    have h1 : s.succ=j := Fin.ext hj
    exact ⟨(i,s),by simpa [horEdge,h0,h1] using edge_comm (f (i,j')) (f (i,j))⟩

private lemma horEdge_rel {t} (a : Fin (t+1) × Fin t) :
    PathRel (t+1) (a.1,a.2.castSucc) (a.1,a.2.succ) := ⟨rfl,Or.inl rfl⟩

private lemma horVert_distinct {n t} (f : (Fin (t+1) × Fin (t+1)) ↪ Vtx n)
    (a b : Fin (t+1) × Fin t) : horEdge f a ≠ horEdge (swapEmb f) b := by
  intro h
  rcases edge_eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · have x := congrArg (fun p : Fin (t+1) × Fin (t+1) => p.1.val) (f.injective h₁)
    have y := congrArg (fun p : Fin (t+1) × Fin (t+1) => p.1.val) (f.injective h₂)
    change a.1.val = b.2.val at x
    change a.1.val = b.2.val + 1 at y
    omega
  · have x := congrArg (fun p : Fin (t+1) × Fin (t+1) => p.1.val) (f.injective h₁)
    have y := congrArg (fun p : Fin (t+1) × Fin (t+1) => p.1.val) (f.injective h₂)
    change a.1.val = b.2.val + 1 at x
    change a.1.val = b.2.val at y
    omega

theorem path_edge_card {n k} {H : Graph n} {f : (Fin k × Fin k) ↪ Vtx n}
    (hv : Valid H) (h : Embedded H f (PathRel k)) (hk : 3≤k) :
    H.card = k*(k-1) := by
  classical
  cases k with
  | zero => omega
  | succ t =>
    have he : H = univ.image (horEdge f) := by
      ext e
      constructor
      · intro hm
        obtain ⟨p,q,hp,hq,hr⟩ := (h _ _).mp (graph_mem_adj hv hm)
        obtain ⟨u,hu⟩ := horEdge_path f hr
        exact mem_image.mpr ⟨u,mem_univ _,by rw [hu,hp,hq,edge_of_le (hv e hm).le]⟩
      · intro hm
        obtain ⟨u,_,rfl⟩ := mem_image.mp hm
        exact ((embedded_adj h _ _).mpr (horEdge_rel u)).2
    rw [he,Finset.card_image_of_injective _ (horEdge_injective f)]
    simp

theorem grid_edge_card {n k} {H : Graph n} {f : (Fin k × Fin k) ↪ Vtx n}
    (hv : Valid H) (h : Embedded H f (GridRel k)) (hk : 2≤k) :
    H.card = 2*k*(k-1) := by
  classical
  cases k with
  | zero => omega
  | succ t =>
    let A := univ.image (horEdge f)
    let B := univ.image (horEdge (swapEmb f))
    have he : H = A ∪ B := by
      ext e
      constructor
      · intro hm
        obtain ⟨p,q,hp,hq,hr⟩ := (h _ _).mp (graph_mem_adj hv hm)
        have hn : edge (f p) (f q) = e := by rw [hp,hq,edge_of_le (hv e hm).le]
        rcases hr with hr | hr
        · obtain ⟨u,hu⟩ := horEdge_path f hr
          exact mem_union.mpr (Or.inl (mem_image.mpr ⟨u,mem_univ _,hu.trans hn⟩))
        · have hr' : PathRel (t+1) (p.2,p.1) (q.2,q.1) := hr
          obtain ⟨u,hu⟩ := horEdge_path (swapEmb f) hr'
          exact mem_union.mpr (Or.inr (mem_image.mpr ⟨u,mem_univ _,hu.trans hn⟩))
      · intro hm
        rcases mem_union.mp hm with hm | hm
        · obtain ⟨u,_,rfl⟩ := mem_image.mp hm
          exact ((embedded_adj h _ _).mpr (Or.inl (horEdge_rel u))).2
        · obtain ⟨u,_,rfl⟩ := mem_image.mp hm
          have hr : VertRel (t+1) (u.2.castSucc,u.1) (u.2.succ,u.1) :=
            ⟨rfl,Or.inl rfl⟩
          exact ((embedded_adj h _ _).mpr (Or.inr hr)).2
    have hd : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro e heA heB
      obtain ⟨u,_,hu⟩ := mem_image.mp heA
      obtain ⟨v,_,hv'⟩ := mem_image.mp heB
      exact horVert_distinct f u v (hu.trans hv'.symm)
    rw [he,Finset.card_union_of_disjoint hd]
    change (univ.image (horEdge f)).card + (univ.image (horEdge (swapEmb f))).card = _
    rw [Finset.card_image_of_injective _ (horEdge_injective f),
        Finset.card_image_of_injective _ (horEdge_injective (swapEmb f))]
    simp <;> ring

end SSGraphIntersections
