module
public import SSCycleShapeBase

@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

/-- Literal cycle adjacency on k native vertices, with its closing edge. -/
def cycRel (k:ℕ) (a b:Fin k) : Prop :=
  a.val+1=b.val ∨ b.val+1=a.val ∨
  (a.val=0 ∧ b.val+1=k) ∨ (b.val=0 ∧ a.val+1=k)

lemma cycRel_symm {k:ℕ} {a b:Fin k} (h:cycRel k a b) : cycRel k b a := by
  unfold cycRel at h ⊢
  tauto

lemma cycRel_irrefl {k:ℕ} (hk:3≤k) (a:Fin k) : ¬cycRel k a a := by
  unfold cycRel
  omega

def cycPred {k:ℕ} (hk:3≤k) (a:Fin k) : Fin k :=
  ⟨if a.val=0 then k-1 else a.val-1,by have:=a.isLt;split_ifs <;> omega⟩
def cycSucc {k:ℕ} (hk:3≤k) (a:Fin k) : Fin k :=
  ⟨if a.val+1=k then 0 else a.val+1,by have:=a.isLt;split_ifs <;> omega⟩

lemma cycRel_iff_two {k:ℕ} (hk:3≤k) (a b:Fin k) :
    cycRel k a b ↔ b=cycPred hk a ∨ b=cycSucc hk a := by
  have ha:=a.isLt
  have hb:=b.isLt
  simp only [cycRel,cycPred,cycSucc,Fin.ext_iff,Fin.val_mk]
  split_ifs <;> omega

lemma cycPred_ne_succ {k:ℕ} (hk:3≤k) (a:Fin k) : cycPred hk a≠cycSucc hk a := by
  intro h
  have ha:=a.isLt
  have he:=congrArg Fin.val h
  change (cycPred hk a).val=(cycSucc hk a).val at he
  simp only [cycPred,cycSucc,Fin.val_mk] at he
  split_ifs at he <;> omega

noncomputable def cycleGraph {k n:ℕ} (e:Fin k↪Vtx n) : Graph n :=
  (univ.filter (fun p : Fin k×Fin k=>cycRel k p.1 p.2)).image
    (fun p=>edge (e p.1) (e p.2))

lemma cycleGraph_valid {k n:ℕ} (hk:3≤k) (e:Fin k↪Vtx n) : Valid (cycleGraph e) := by
  classical
  intro p hp
  obtain ⟨⟨a,b⟩,hab,rfl⟩:=mem_image.mp hp
  have hr:cycRel k a b := (mem_filter.mp hab).2
  have hne:e a≠e b := by intro he;have hh:=e.injective he;subst b;exact cycRel_irrefl hk a hr
  rcases lt_or_gt_of_ne hne with h|h
  · rw [edge_of_le h.le];exact h
  · rw [edge_comm,edge_of_le h.le];exact h

lemma cycleGraph_embedded {k n:ℕ} (hk:3≤k) (e:Fin k↪Vtx n) :
    Embedded (cycleGraph e) e (cycRel k) := by
  classical
  intro u v
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hab,he⟩:=mem_image.mp h.2
    have hr:cycRel k a b := (mem_filter.mp hab).2
    rcases edge_eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · exact ⟨a,b,h₁,h₂,hr⟩
    · exact ⟨b,a,h₂,h₁,cycRel_symm hr⟩
  · rintro ⟨a,b,rfl,rfl,hr⟩
    have hne:e a≠e b := by intro he;have hh:=e.injective he;subst b;exact cycRel_irrefl hk a hr
    exact ⟨hne,mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_univ _,hr⟩,rfl⟩⟩

lemma native_cycle_deg {k:ℕ} (hk:3≤k) (a:Fin k) :
    (univ.filter (cycRel k a)).card=2 := by
  classical
  have he : univ.filter (cycRel k a)={cycPred hk a,cycSucc hk a} := by
    ext b
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,cycRel_iff_two hk a b]
  rw [he]
  simp [cycPred_ne_succ hk a]

lemma cycleGraph_degree {k n:ℕ} (hk:3≤k) (e:Fin k↪Vtx n) (a:Fin k) :
    deg (cycleGraph e) (e a)=2 :=
  (embedded_degree (cycleGraph_embedded hk e) a).trans (native_cycle_deg hk a)

lemma cycleGraph_supp {k n:ℕ} (hk:3≤k) (e:Fin k↪Vtx n) :
    osupp (cycleGraph e)=univ.image e := by
  classical
  ext v
  constructor
  · intro hv
    rcases mem_union.mp hv with hv|hv
    · obtain ⟨p,hp,he⟩:=mem_image.mp hv
      obtain ⟨⟨a,b⟩,hab,rfl⟩:=mem_image.mp hp
      have hr:cycRel k a b := (mem_filter.mp hab).2
      rcases le_total (e a) (e b) with hl|hr'
      · rw [edge_of_le hl] at he
        exact mem_image.mpr ⟨a,mem_univ _,he⟩
      · rw [edge_comm,edge_of_le hr'] at he
        exact mem_image.mpr ⟨b,mem_univ _,he⟩
    · obtain ⟨p,hp,he⟩:=mem_image.mp hv
      obtain ⟨⟨a,b⟩,hab,rfl⟩:=mem_image.mp hp
      rcases le_total (e a) (e b) with hl|hr'
      · rw [edge_of_le hl] at he
        exact mem_image.mpr ⟨b,mem_univ _,he⟩
      · rw [edge_comm,edge_of_le hr'] at he
        exact mem_image.mpr ⟨a,mem_univ _,he⟩
  · intro hv
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hv
    have hr:cycRel k a (cycSucc hk a) := (cycRel_iff_two hk a _).mpr (Or.inr rfl)
    exact osupp_of_adj (adj_symm ((embedded_adj (cycleGraph_embedded hk e) a (cycSucc hk a)).mpr hr))

lemma cycleGraph_supp_card {k n:ℕ} (hk:3≤k) (e:Fin k↪Vtx n) :
    (osupp (cycleGraph e)).card=k := by
  classical
  rw [cycleGraph_supp hk e,card_image_of_injective _ e.injective]
  simp

lemma cycle_ball_extend {n:ℕ} {G:Graph n} {a v w:Vtx n} {r:ℕ}
    (hv:v∈oball G a r) (hw:adj G v w) : w∈oball G a (r+1) :=
  mem_union_right _ (mem_biUnion.mpr ⟨v,hv,mem_neighbors.mpr hw⟩)

lemma cycleGraph_reach {k n:ℕ} (hk:3≤k) (e:Fin k↪Vtx n) (a b:Fin k) :
    ∃r,e b∈oball (cycleGraph e) (e a) r := by
  have hEmb:=cycleGraph_embedded hk e
  have ha:=a.isLt
  have hb:=b.isLt
  by_cases h:a.val≤b.val
  · have hr : ∀ d (hd:a.val+d<k),e ⟨a.val+d,hd⟩∈oball (cycleGraph e) (e a) d := by
      intro d
      induction d with
      | zero => intro hd;simpa [oball] using (mem_singleton_self (e a))
      | succ d ih =>
        intro hd
        have hd0:a.val+d<k := by omega
        have hrel:cycRel k ⟨a.val+d,hd0⟩ ⟨a.val+(d+1),hd⟩ := by
          left;change a.val+d+1=a.val+(d+1);omega
        exact cycle_ball_extend (ih hd0) ((embedded_adj hEmb _ _).mpr hrel)
    let d:=b.val-a.val
    have hd:a.val+d<k := by dsimp [d];omega
    have he : (⟨a.val+d,hd⟩:Fin k)=b := Fin.ext (by dsimp [d];omega)
    exact ⟨d,by rw [←he];exact hr d hd⟩
  · have hr : ∀ d (hd:d≤a.val),e ⟨a.val-d,by omega⟩∈oball (cycleGraph e) (e a) d := by
      intro d
      induction d with
      | zero => intro hd;simpa [oball] using (mem_singleton_self (e a))
      | succ d ih =>
        intro hd
        have hd0:d≤a.val := by omega
        have hrel:cycRel k ⟨a.val-d,by omega⟩ ⟨a.val-(d+1),by omega⟩ := by
          right;left;change a.val-(d+1)+1=a.val-d;omega
        exact cycle_ball_extend (ih hd0) ((embedded_adj hEmb _ _).mpr hrel)
    let d:=a.val-b.val
    have hd:d≤a.val := by dsimp [d];omega
    have he : (⟨a.val-d,by omega⟩:Fin k)=b := Fin.ext (by dsimp [d];omega)
    exact ⟨d,by rw [←he];exact hr d hd⟩

lemma cycleGraph_isCycle {k n:ℕ} (hk:3≤k) (e:Fin k↪Vtx n) : OCycle (cycleGraph e) := by
  classical
  refine ⟨cycleGraph_valid hk e,?_,?_,?_⟩
  · let a:Fin k:=⟨0,by omega⟩
    let b:Fin k:=⟨1,by omega⟩
    have hrel:cycRel k a b := by left;rfl
    exact ⟨edge (e a) (e b),((embedded_adj (cycleGraph_embedded hk e) _ _).mpr hrel).2⟩
  · intro v hv
    rw [cycleGraph_supp hk e] at hv
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hv
    exact cycleGraph_degree hk e a
  · intro u hu v hv
    rw [cycleGraph_supp hk e] at hu hv
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hu
    obtain ⟨b,hb,rfl⟩:=mem_image.mp hv
    exact cycleGraph_reach hk e a b

end SSGraphIntersections.UnionCounterexample
