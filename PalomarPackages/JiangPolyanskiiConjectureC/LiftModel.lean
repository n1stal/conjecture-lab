module
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
@[expose] public section
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace JiangPolyanskii

abbrev Base := Bool × Fin 2002
abbrev Vertex (N:ℕ) := Base × Fin N
abbrev BlockV (N:ℕ) := Fin 2002 × Fin N

def baseAdj (u v:Base) : Prop :=
  (u.1=v.1 ∧ u.2≠v.2 ∧ (u.1=false ∨ u.2.val/2≠v.2.val/2)) ∨
  (u.1≠v.1 ∧ u.2=v.2)

instance (u v:Base) : Decidable (baseAdj u v) := by unfold baseAdj; infer_instance

def baseCode (u:Base) : ℕ := (if u.1 then 2002 else 0)+u.2.val

lemma baseCode_injective : Function.Injective baseCode := by
  rintro ⟨a,i⟩ ⟨b,j⟩ h
  have hi:=i.isLt; have hj:=j.isLt
  cases a <;> cases b <;> simp [baseCode] at h
  all_goals first | exact Prod.ext rfl (Fin.ext (by omega)) | omega

lemma baseAdj_symm {u v:Base} (h:baseAdj u v) : baseAdj v u := by
  rcases h with ⟨hb,hi,hp⟩|⟨hb,hi⟩
  · exact Or.inl ⟨hb.symm,hi.symm,hp.elim (fun h=>Or.inl (hb.symm.trans h)) (fun h=>Or.inr h.symm)⟩
  · exact Or.inr ⟨hb.symm,hi.symm⟩

lemma baseAdj_ne {u v:Base} (h:baseAdj u v) : u≠v := by
  intro he; subst v; simp [baseAdj] at h

def LiftEdge := {p:Base×Base // baseAdj p.1 p.2 ∧ baseCode p.1 < baseCode p.2}

instance : Fintype LiftEdge := inferInstanceAs (Fintype {p:Base×Base // baseAdj p.1 p.2 ∧ baseCode p.1 < baseCode p.2})
instance : DecidableEq LiftEdge := inferInstanceAs (DecidableEq {p:Base×Base // baseAdj p.1 p.2 ∧ baseCode p.1 < baseCode p.2})

abbrev LiftSample (N:ℕ) := LiftEdge → Equiv.Perm (Fin N)

def edgePerm {N:ℕ} (σ:LiftSample N) (u v:Base) (h:baseAdj u v) : Equiv.Perm (Fin N) :=
  if hlt:baseCode u<baseCode v then σ ⟨(u,v),h,hlt⟩
  else (σ ⟨(v,u),baseAdj_symm h, show baseCode v<baseCode u from
    lt_of_le_of_ne (Nat.le_of_not_gt hlt) (fun he=>baseAdj_ne h (baseCode_injective he.symm))⟩).symm

lemma edgePerm_symm {N:ℕ} (σ:LiftSample N) (u v:Base) (h:baseAdj u v) :
    edgePerm σ v u (baseAdj_symm h)=(edgePerm σ u v h).symm := by
  unfold edgePerm
  split <;> split
  · omega
  · rfl
  · simp
  · have hne:=baseAdj_ne h
    have he:baseCode u≠baseCode v:=fun he=>hne (baseCode_injective he)
    omega

def liftGraph {N:ℕ} (σ:LiftSample N) : SimpleGraph (Vertex N) where
  Adj x y := ∃ h:baseAdj x.1 y.1, edgePerm σ x.1 y.1 h x.2=y.2
  symm := ⟨by
    intro x y h
    obtain ⟨h,he⟩ := h
    refine ⟨baseAdj_symm h,?_⟩
    rw [edgePerm_symm σ x.1 y.1 h,←he,Equiv.symm_apply_apply]⟩
  loopless := ⟨by
    intro x hx
    exact baseAdj_ne hx.choose rfl⟩

instance {N:ℕ} (σ:LiftSample N) : DecidableRel (liftGraph σ).Adj :=
  fun x y => if h:baseAdj x.1 y.1 then
    if he:edgePerm σ x.1 y.1 h x.2=y.2 then isTrue ⟨h,he⟩
    else isFalse (fun h' => he h'.choose_spec)
  else isFalse (fun h' => h h'.choose)

lemma lift_adj_iff {N:ℕ} (σ:LiftSample N) (x y:Vertex N) :
    (liftGraph σ).Adj x y ↔ ∃ h:baseAdj x.1 y.1,edgePerm σ x.1 y.1 h x.2=y.2 := Iff.rfl

lemma lift_adj_oriented {N:ℕ} (σ:LiftSample N) (e:LiftEdge) (x y:Fin N) :
    (liftGraph σ).Adj (e.val.1,x) (e.val.2,y) ↔ σ e x=y := by
  constructor
  · rintro ⟨h,he⟩
    have heq : (⟨(e.val.1,e.val.2), h,e.property.2⟩:LiftEdge)=e := Subtype.ext (Prod.eta _)
    simpa only [edgePerm,dite_eq_left e.property.2,heq] using he
  · intro h
    refine ⟨e.property.1,?_⟩
    have heq : (⟨(e.val.1,e.val.2), e.property.1,e.property.2⟩:LiftEdge)=e := Subtype.ext (Prod.eta _)
    simpa only [edgePerm,dite_eq_left e.property.2,heq] using h

def blockGraph {N:ℕ} (σ:LiftSample N) (b:Bool) : SimpleGraph (BlockV N) where
  Adj x y := (liftGraph σ).Adj ((b,x.1),x.2) ((b,y.1),y.2)
  symm := ⟨fun _ _ h => (liftGraph σ).symm.symm _ _ h⟩
  loopless := ⟨fun _ h => (liftGraph σ).loopless.irrefl _ h⟩

instance {N:ℕ} (σ:LiftSample N) (b:Bool) : DecidableRel (blockGraph σ b).Adj :=
  fun x y => inferInstanceAs (Decidable ((liftGraph σ).Adj ((b,x.1),x.2) ((b,y.1),y.2)))

def crossPerm {N:ℕ} (σ:LiftSample N) (i:Fin 2002) : Equiv.Perm (Fin N) :=
  edgePerm σ (false,i) (true,i) (Or.inr ⟨by simp,rfl⟩)

lemma cross_adj_iff {N:ℕ} (σ:LiftSample N) (i j:Fin 2002) (x y:Fin N) :
    (liftGraph σ).Adj ((false,i),x) ((true,j),y) ↔ i=j ∧ crossPerm σ i x=y := by
  constructor
  · rintro ⟨h,hh⟩
    have he:i=j:=by simpa [baseAdj] using h
    subst j
    exact ⟨rfl,hh⟩
  · rintro ⟨rfl,h⟩
    exact ⟨Or.inr ⟨by simp,rfl⟩,h⟩

def blockNeighbors (b:Bool) (i:Fin 2002) :=
  Finset.univ.filter fun j:Fin 2002 => baseAdj (b,i) (b,j)

lemma block_neighbors_card (b:Bool) (i:Fin 2002) :
    (blockNeighbors b i).card = if b then 2000 else 2001 := by
  cases b with
  | false =>
    have he : blockNeighbors false i=Finset.univ.erase i := by
      ext j; simp [blockNeighbors,baseAdj,ne_comm]
    rw [he,Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  | true =>
    let a:Fin 2002:=⟨2*(i.val/2),by have :=i.isLt;omega⟩
    let c:Fin 2002:=⟨2*(i.val/2)+1,by have :=i.isLt;omega⟩
    have he : blockNeighbors true i=Finset.univ\({a,c}:Finset (Fin 2002)) := by
      ext j
      simp [blockNeighbors,baseAdj]
      have h1 : j.val/2=i.val/2 ↔ j=a∨j=c := by
        constructor
        · intro h
          have hh:j.val=2*(i.val/2)∨j.val=2*(i.val/2)+1:=by omega
          exact hh.elim (fun h=>Or.inl (Fin.ext h)) (fun h=>Or.inr (Fin.ext h))
        · rintro (rfl|rfl)
          · simp [a]
          · simp [c]
            omega
      rw [←show ¬(j=a∨j=c) ↔ ¬j=a ∧ ¬j=c from not_or,←h1]
      constructor
      · rintro ⟨_,h⟩; exact Ne.symm h
      · intro h
        exact ⟨fun he=>h (congrArg (fun k:Fin 2002=>k.val/2) he).symm,Ne.symm h⟩
    have hac:a≠c:=by intro h;have he:=congrArg Fin.val h;simp [a,c] at he
    rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [hac]


def blockNeighborEquiv {N:ℕ} (σ:LiftSample N) (b:Bool) (x:BlockV N) :
    {y:BlockV N // (blockGraph σ b).Adj x y} ≃ {j:Fin 2002 // baseAdj (b,x.1) (b,j)} where
  toFun y := ⟨y.val.1,y.property.choose⟩
  invFun j := ⟨(j.val,edgePerm σ (b,x.1) (b,j.val) j.property x.2),⟨j.property,rfl⟩⟩
  left_inv y := by
    apply Subtype.ext
    change ((y.val.1,edgePerm σ (b,x.1) (b,y.val.1) y.property.choose x.2):BlockV N) = y.val
    exact Prod.ext rfl y.property.choose_spec
  right_inv j := by rfl

theorem block_degree {N:ℕ} (σ:LiftSample N) (b:Bool) (x:BlockV N) :
    (blockGraph σ b).degree x=if b then 2000 else 2001 := by
  have he:=Fintype.card_congr (blockNeighborEquiv σ b x)
  rw [Fintype.card_subtype,Fintype.card_subtype] at he
  rw [←SimpleGraph.card_neighborFinset_eq_degree]
  rw [SimpleGraph.neighborFinset_eq_filter]
  rw [he]
  exact block_neighbors_card b x.1

#print axioms block_degree
#print axioms cross_adj_iff
end JiangPolyanskii
