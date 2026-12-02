module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Max
@[expose] public section
namespace FractionalForest
open SimpleGraph

/-- A strict order with at most one earlier neighbor certifies a forest. -/
theorem acyclic_of_rank {V : Type*} (G : SimpleGraph V) (r:V→ℕ)
    (hr:Function.Injective r)
    (h : ∀ u v w, G.Adj u v → G.Adj u w → r v < r u → r w < r u → v = w) :
    G.IsAcyclic := by
  classical
  intro v p hp
  obtain ⟨u,hu,hm⟩ := Finset.exists_max_image p.support.toFinset r
    ⟨v,by simp⟩
  have hu' : u∈p.support := by simpa using hu
  let q := p.rotate u hu'
  have hq : q.IsCycle := hp.rotate hu'
  have hqs : G.Adj u q.snd := q.adj_snd hq.not_nil
  have hqp : G.Adj u q.penultimate := (q.adj_penultimate hq.not_nil).symm
  have hs : q.snd ∈ p.support :=
    (Walk.mem_support_rotate_iff p u hu').mp (q.getVert_mem_support 1)
  have ht : q.penultimate ∈ p.support :=
    (Walk.mem_support_rotate_iff p u hu').mp (q.getVert_mem_support (q.length-1))
  have hls : r q.snd < r u := lt_of_le_of_ne (hm _ (by simpa using hs))
    (fun he=>hqs.ne (hr he).symm)
  have hlt : r q.penultimate < r u := lt_of_le_of_ne (hm _ (by simpa using ht))
    (fun he=>hqp.ne (hr he).symm)
  exact hq.snd_ne_penultimate (h u q.snd q.penultimate hqs hqp hls hlt)

end FractionalForest
