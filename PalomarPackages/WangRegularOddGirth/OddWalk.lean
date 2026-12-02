module
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
@[expose] public section
namespace WangRegular
open SimpleGraph
noncomputable section
variable {V:Type*} (G:SimpleGraph V)

def NoShortOddWalk (h:ℕ) : Prop :=
  ∀v:V,∀ p:G.Walk v v,Odd p.length→h≤p.length

lemma oddwalk_three {v:V} (p:G.Walk v v) (ho:Odd p.length) : 3≤p.length := by
  by_contra h
  have hl:p.length=1:=by rcases ho with ⟨k,hk⟩;omega
  have ha:=p.adj_getVert_succ (show 0<p.length by omega)
  have h1:p.getVert 1=v:=by rw [←hl,p.getVert_length]
  rw [Walk.getVert_zero,h1] at ha
  exact G.loopless.irrefl _ ha

lemma minimal_odd_injective {v:V} (p:G.Walk v v) (ho:Odd p.length)
    (hmin:NoShortOddWalk G p.length) :
    ∀ i j:ℕ,i<p.length→j<p.length→p.getVert i=p.getVert j→i=j := by
  intro i j hi hj he
  suffices h : ∀ i j:ℕ,i<j→j<p.length→p.getVert i=p.getVert j→False by
    rcases lt_trichotomy i j with hlt|heq|hgt
    · exact (h i j hlt hj he).elim
    · exact heq
    · exact (h j i hgt hi he.symm).elim
  intro a b hab hb heq
  have hm:(p.drop a).getVert (b-a)=p.getVert a:=by
    rw [Walk.drop_getVert,show a+(b-a)=b by omega,←heq]
  let q:G.Walk (p.getVert a) (p.getVert a):=((p.drop a).take (b-a)).copy rfl hm
  let r:G.Walk v v:=(p.take a).append ((p.drop b).copy heq.symm rfl)
  have hq:q.length=b-a:=by
    simp [q,Walk.length_copy,Nat.min_eq_left (by omega : b-a≤p.length-a)]
  have hr:r.length=p.length-(b-a):=by
    simp [r,Nat.min_eq_left (by omega : a≤p.length)]
    omega
  have hodd:Odd q.length∨Odd r.length:=by
    rw [hq,hr]
    rcases ho with ⟨k,hk⟩
    simp only [Nat.odd_iff]
    omega
  rcases hodd with h|h
  · have :=hmin _ q h
    omega
  · have :=hmin _ r h
    omega

theorem minimal_odd_cycle {v:V} (p:G.Walk v v) (ho:Odd p.length)
    (hmin:NoShortOddWalk G p.length) : p.IsCycle := by
  have hg:=oddwalk_three G p ho
  have hinj:=minimal_odd_injective G p ho hmin
  apply Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr
  refine ⟨Walk.IsPath.mk' ?_,hg⟩
  apply List.nodup_iff_injective_getElem.mpr
  intro i j he
  have hlen:p.dropLast.support.length=p.length:=by
    rw [Walk.length_support,Walk.length_dropLast]
    omega
  have hi:i.val<p.length:=hlen ▸ i.isLt
  have hj:j.val<p.length:=hlen ▸ j.isLt
  have hi':i.val≤p.dropLast.length:=by rw [Walk.length_dropLast];omega
  have hj':j.val≤p.dropLast.length:=by rw [Walk.length_dropLast];omega
  change p.dropLast.support[i.val] = p.dropLast.support[j.val] at he
  rw [←Walk.getVert_eq_support_getElem _ hi',←Walk.getVert_eq_support_getElem _ hj',
    Walk.getVert_dropLast hi,Walk.getVert_dropLast hj] at he
  exact Fin.ext (hinj _ _ hi hj he)

theorem exists_shortest_odd (h:∃v:V,∃p:G.Walk v v,Odd p.length) :
    ∃v:V,∃p:G.Walk v v,Odd p.length ∧ NoShortOddWalk G p.length ∧ p.IsCycle := by
  classical
  let P:ℕ→Prop:=fun n=>∃v:V,∃p:G.Walk v v,Odd p.length∧p.length=n
  have he:∃n,P n:=by
    obtain ⟨v,p,hp⟩:=h
    exact ⟨p.length,v,p,hp,rfl⟩
  obtain ⟨v,p,ho,hp⟩:=Nat.find_spec he
  have hm:NoShortOddWalk G p.length:=by
    intro w q hq
    rw [hp]
    exact Nat.find_min' he ⟨w,q,hq,rfl⟩
  exact ⟨v,p,ho,hm,minimal_odd_cycle G p ho hm⟩

theorem odd_cycle_le_odd_walk {v:V} (p:G.Walk v v) (hp:Odd p.length) :
    ∃w:V,∃q:G.Walk w w,q.IsCycle∧Odd q.length∧q.length≤p.length := by
  obtain ⟨w,q,ho,hm,hc⟩:=exists_shortest_odd G ⟨v,p,hp⟩
  exact ⟨w,q,hc,ho,hm v p hp⟩

#print axioms odd_cycle_le_odd_walk
end
end WangRegular
