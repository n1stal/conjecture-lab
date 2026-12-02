module
public import Candidate
@[expose] public section
namespace HypergraphActivities
open Finset SimpleGraph

variable {n m : ℕ}
theorem full_degree_edges {G T : Graph n m} (hsub : T ⊆ G) {e : Fin m} (hh : ht T e = ht G e) :
    ∀ v, (v,e) ∈ G → (v,e) ∈ T := by
  have hs : T.filter (fun ve => ve.2=e) ⊆ G.filter (fun ve => ve.2=e) := by
    intro ve hv
    simp only [mem_filter] at hv ⊢
    exact ⟨hsub hv.1,hv.2⟩
  have hc : (T.filter (fun ve => ve.2=e)).card = (G.filter (fun ve => ve.2=e)).card := by
    simp only [ht] at hh
    omega
  have he := Finset.eq_of_subset_of_card_le hs hc.ge
  intro v hv
  have hm : (v,e) ∈ G.filter (fun ve => ve.2=e) := by simp [hv]
  rw [←he] at hm
  exact (mem_filter.mp hm).1

theorem no_square {T : Graph n m} (hT : (incGraph T).IsTree) {u v : Fin n} {a b : Fin m}
    (huv : u ≠ v) (hab : a ≠ b) (hua : (u,a) ∈ T) (hva : (v,a) ∈ T)
    (hub : (u,b) ∈ T) (hvb : (v,b) ∈ T) : False := by
  have ha1 : (incGraph T).Adj (.inl u) (.inr a) := hua
  have ha2 : (incGraph T).Adj (.inr a) (.inl v) := hva
  have hb1 : (incGraph T).Adj (.inl u) (.inr b) := hub
  have hb2 : (incGraph T).Adj (.inr b) (.inl v) := hvb
  let p : (incGraph T).Walk (.inl u) (.inl v) := .cons ha1 (.cons ha2 .nil)
  let q : (incGraph T).Walk (.inl u) (.inl v) := .cons hb1 (.cons hb2 .nil)
  have hp : p.IsPath := by simp [p, SimpleGraph.Walk.isPath_def, huv]
  have hq : q.IsPath := by simp [q, SimpleGraph.Walk.isPath_def, huv]
  have he : (⟨p,hp⟩ : (incGraph T).Path (.inl u) (.inl v)) = ⟨q,hq⟩ :=
    (hT.isAcyclic.subsingleton_path _ _).elim _ _
  have hsup := congrArg (fun z : (incGraph T).Path (.inl u) (.inl v) => z.val.support) he
  simp only [p,q,SimpleGraph.Walk.support_cons,SimpleGraph.Walk.support_nil,List.cons.injEq,Sum.inr.injEq,true_and,and_true] at hsup
  exact hab hsup

theorem no_full_pair {G : Graph n m} {h : HTree m} {u v : Fin n} {a b : Fin m}
    (huv : u ≠ v) (hab : a ≠ b) (hua : (u,a) ∈ G) (hva : (v,a) ∈ G)
    (hub : (u,b) ∈ G) (hvb : (v,b) ∈ G) (ha : h a = ht G a) (hb : h b = ht G b) : ¬hypertree G h := by
  rintro ⟨T,hsub,hT,he⟩
  have hfa : ht T a = ht G a := by rw [he,ha]
  have hfb : ht T b = ht G b := by rw [he,hb]
  exact no_square hT huv hab (full_degree_edges hsub hfa u hua) (full_degree_edges hsub hfa v hva)
    (full_degree_edges hsub hfb u hub) (full_degree_edges hsub hfb v hvb)

theorem no_B10 : ¬hypertree G (transfer (ht TB) 1 0) :=
  no_full_pair (u:=1) (v:=3) (a:=0) (b:=2) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem no_A21 : ¬hypertree G (transfer (ht TA) 2 1) :=
  no_full_pair (u:=0) (v:=3) (a:=1) (b:=3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem no_C13 : ¬hypertree G (transfer (ht TC) 1 3) :=
  no_full_pair (u:=3) (v:=4) (a:=2) (b:=3) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
end HypergraphActivities
