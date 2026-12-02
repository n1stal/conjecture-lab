module
public import AttachDrawing
public import FamilyRec
@[expose] public section
namespace FractionalForest
noncomputable section

def treeRoot (b d:ℕ)(s:Bool):TreeVertex b d :=
  node 0 ⟨0,by change 0<b^0; simp⟩ s

theorem tree_root_level_iff {b d:ℕ}(v:TreeVertex b d):
    v.1.1.val=0 ↔ ∃s,v=treeRoot b d s := by
  constructor
  · rintro h
    rcases v with ⟨⟨j,i⟩,s⟩
    change j.val=0 at h
    have hj:j=0:=Fin.ext h
    subst j
    have hi:i.val<1:=by simpa using i.isLt
    have hv:i=⟨0,by change 0<b^0; simp⟩:=Fin.ext (by change i.val=0; omega)
    subst i
    exact ⟨s,rfl⟩
  · rintro ⟨s,rfl⟩
    rfl

theorem treeRoot_succ (b d:ℕ)(s:Bool): treeRoot b (d+1) s=rootEmbed s := rfl

theorem attachAdj_root_iff {V:Type*}{b:ℕ}{G:SimpleGraph V}{r:Bool→V}
    (s:Bool)(j:Fin b)(v:V):
    AttachAdj b G r (.inl s) (.inr (j,v)) ↔ ∃t,v=r t := by
  constructor
  · intro h
    cases h with
    | spoke s j t => exact ⟨t,rfl⟩
  · rintro ⟨t,rfl⟩
    exact .spoke s j t

theorem attachAdj_branch_iff {V:Type*}{b:ℕ}{G:SimpleGraph V}{r:Bool→V}
    (j k:Fin b)(v w:V):
    AttachAdj b G r (.inr (j,v)) (.inr (k,w)) ↔ j=k ∧ G.Adj v w := by
  constructor
  · intro h
    cases h with
    | inner j v w h => exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩
    exact .inner j v w h

theorem tree_attach_adj {b d:ℕ}(hb:0<b)(x y:BranchVertex b (TreeVertex b d)):
    (attachGraph b (treeGraph b d) (treeRoot b d)).Adj x y ↔
      (treeGraph b (d+1)).Adj (recEquiv b d x) (recEquiv b d y) := by
  rcases x with s|⟨j,v⟩ <;> rcases y with t|⟨k,w⟩
  · rw [recEquiv_root,recEquiv_root]
    constructor
    · intro h
      change AttachAdj b (treeGraph b d) (treeRoot b d) (.inl s) (.inl t) at h
      cases h
    · exact fun h=>False.elim (root_root_not_adj b d s t h)
  · rw [recEquiv_root,recEquiv_branch,root_branch_adj hb]
    change AttachAdj b (treeGraph b d) (treeRoot b d) (.inl s) (.inr (k,w)) ↔ _
    rw [attachAdj_root_iff,tree_root_level_iff]
  · rw [recEquiv_branch,recEquiv_root]
    constructor
    · intro h
      change AttachAdj b (treeGraph b d) (treeRoot b d) (.inr (j,v)) (.inl t) at h
      cases h with
      | spokeRev t j s =>
        exact ((root_branch_adj hb t j (treeRoot b d s)).2 rfl).symm
    · intro h
      have hv: v.1.1.val=0 := (root_branch_adj hb t j v).mp h.symm
      obtain ⟨s,rfl⟩:=(tree_root_level_iff v).mp hv
      exact AttachAdj.spokeRev t j s
  · rw [recEquiv_branch,recEquiv_branch,branch_branch_adj hb]
    exact attachAdj_branch_iff j k v w

theorem framed_transfer {V W:Type*}{G:SimpleGraph V}{H:SimpleGraph W}
    {r:Bool→V}{p:V→RPoint}(h:FramedDrawing G r p)
    (e:V≃W)(ha:∀ a b,G.Adj a b ↔ H.Adj (e a) (e b)):
    FramedDrawing H (e ∘ r) (p ∘ e.symm) := by
  have ha' : ∀ a b:W, H.Adj a b→G.Adj (e.symm a) (e.symm b) := by
    intro a b hh
    apply (ha _ _).mpr
    simpa using hh
  refine ⟨⟨h.1.1.comp e.symm.injective,?_,?_⟩,?_,?_,?_⟩
  · intro a b c hab hz
    rcases h.1.2.1 (e.symm a) (e.symm b) (e.symm c) (ha' _ _ hab) hz with h1|h2
    · exact Or.inl (e.symm.injective h1)
    · exact Or.inr (e.symm.injective h2)
  · intro a b c d hab hcd z hz1 hz2
    rcases h.1.2.2 (e.symm a) (e.symm b) (e.symm c) (e.symm d)
        (ha' _ _ hab) (ha' _ _ hcd) z hz1 hz2 with h1|h2|⟨v,hv1,hv2,hv3⟩
    · exact Or.inl ⟨e.symm.injective h1.1,e.symm.injective h1.2⟩
    · exact Or.inr (Or.inl ⟨e.symm.injective h2.1,e.symm.injective h2.2⟩)
    · refine Or.inr (Or.inr ⟨e v,?_,?_,?_⟩)
      · rcases hv1 with hv|hv
        · left; rw [hv,e.apply_symm_apply]
        · right; rw [hv,e.apply_symm_apply]
      · rcases hv2 with hv|hv
        · left; rw [hv,e.apply_symm_apply]
        · right; rw [hv,e.apply_symm_apply]
      · simpa [Function.comp_def] using hv3
  · intro s
    simpa [Function.comp_def] using h.2.1 s
  · intro v hv
    apply h.2.2.1 (e.symm v)
    intro s he
    apply hv s
    have hh:=congrArg e he
    simpa [Function.comp_def] using hh
  · intro he
    exact h.2.2.2 ((ha _ _).mpr he)

theorem tree_base_empty (b:ℕ)(v w:TreeVertex b 0):¬(treeGraph b 0).Adj v w := by
  intro h
  have hv:v.1.1.val=0:=by omega
  have hw:w.1.1.val=0:=by omega
  rcases h with h|h
  · have y:=h.1
    omega
  · have y:=h.1
    omega

theorem tree_framed (b:ℕ)(hb:0<b)(d:ℕ):
    ∃ p:TreeVertex b d→RPoint, FramedDrawing (treeGraph b d) (treeRoot b d) p := by
  induction d with
  | zero =>
    let p:TreeVertex b 0→RPoint:=fun v=>rootPoint v.2
    refine ⟨p,⟨?_,?_,?_⟩,?_,?_,?_⟩
    · intro v w he
      have hv:v.1.1.val=0:=by omega
      have hw:w.1.1.val=0:=by omega
      obtain ⟨s,rfl⟩:=(tree_root_level_iff v).mp hv
      obtain ⟨t,rfl⟩:=(tree_root_level_iff w).mp hw
      have hs:s=t:=rootPoint_injective he
      subst t
      rfl
    · intro a b' c hab _
      exact False.elim (tree_base_empty b a b' hab)
    · intro a b' c d hab
      exact False.elim (tree_base_empty b a b' hab)
    · intro s
      rfl
    · intro v hv
      have h0:v.1.1.val=0:=by omega
      obtain ⟨s,hs⟩:=(tree_root_level_iff v).mp h0
      exact False.elim (hv s hs)
    · exact tree_base_empty b _ _
  | succ d ih =>
    obtain ⟨p,hp⟩:=ih
    have h:=attach_framed hp b
    let e:=recEquiv b d
    have h' := framed_transfer h e (tree_attach_adj hb)
    have hr : e ∘ Sum.inl = treeRoot b (d+1) := by
      funext s
      exact (recEquiv_root s).trans (treeRoot_succ b d s).symm
    rw [hr] at h'
    exact ⟨_,h'⟩

theorem treeGraph_planar (b d:ℕ)(hb:0<b):StraightLinePlanar (treeGraph b d) := by
  obtain ⟨p,hp⟩:=tree_framed b hb d
  exact framed_planar hp

#print axioms treeGraph_planar
end
end FractionalForest
