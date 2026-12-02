module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public section
namespace FractionalForest
open SimpleGraph

theorem fourCycle_not_acyclic {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (had : G.Adj a d) (hdc : G.Adj d c) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  let p : G.Walk a c := .cons hab (.cons hbc .nil)
  let q : G.Walk a c := .cons had (.cons hdc .nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hab.ne, hbc.ne, hac]
  have hq : q.IsPath := by
    rw [Walk.isPath_def]
    simp [q, had.ne, hdc.ne, hac]
  have heq := (isAcyclic_iff_subsingleton_path.mp hG a c).elim (⟨p,hp⟩ : G.Path a c) ⟨q,hq⟩
  have heq' := congrArg (fun w : G.Path a c => w.val.support) heq
  change [a,b,c] = [a,d,c] at heq'
  exact hbd (by simpa using heq')

theorem induced_no_four {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hG : (G.induce S).IsAcyclic) {a b c d : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : G.Adj a b) (hbc : G.Adj b c) (had : G.Adj a d) (hdc : G.Adj d c)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  exact fourCycle_not_acyclic hG
    (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) (c := ⟨c,hc⟩) (d := ⟨d,hd⟩)
    hab hbc had hdc (fun h => hac (congrArg Subtype.val h))
    (fun h => hbd (congrArg Subtype.val h))

theorem induced_no_six {V : Type*} {G : SimpleGraph V} {S : Set V}
    (hG : (G.induce S).IsAcyclic) {a b c d e f : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S) (hf : f ∈ S)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (haf : G.Adj a f) (hfe : G.Adj f e) (hed : G.Adj e d)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d)
    (hae : a ≠ e) (hfd : f ≠ d) (hbf : b ≠ f) : False := by
  let A : S := ⟨a,ha⟩
  let B : S := ⟨b,hb⟩
  let C : S := ⟨c,hc⟩
  let D : S := ⟨d,hd⟩
  let E : S := ⟨e,he⟩
  let F : S := ⟨f,hf⟩
  have hab' : (G.induce S).Adj A B := hab
  have hbc' : (G.induce S).Adj B C := hbc
  have hcd' : (G.induce S).Adj C D := hcd
  have haf' : (G.induce S).Adj A F := haf
  have hfe' : (G.induce S).Adj F E := hfe
  have hed' : (G.induce S).Adj E D := hed
  let p : (G.induce S).Walk A D := .cons hab' (.cons hbc' (.cons hcd' .nil))
  let q : (G.induce S).Walk A D := .cons haf' (.cons hfe' (.cons hed' .nil))
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p,A,B,C,D,hab.ne,hbc.ne,hcd.ne,hac,had,hbd]
  have hq : q.IsPath := by
    rw [Walk.isPath_def]
    simp [q,A,F,E,D,haf.ne,hfe.ne,hed.ne,hae,had,hfd]
  have heq := (isAcyclic_iff_subsingleton_path.mp hG A D).elim (⟨p,hp⟩ : (G.induce S).Path A D) ⟨q,hq⟩
  have heq' := congrArg (fun w : (G.induce S).Path A D => w.val.support) heq
  change [A,B,C,D] = [A,F,E,D] at heq'
  have hBF : B = F := by simpa using (List.cons.inj (List.cons.inj heq').2).1
  exact hbf (congrArg Subtype.val hBF)

end FractionalForest
