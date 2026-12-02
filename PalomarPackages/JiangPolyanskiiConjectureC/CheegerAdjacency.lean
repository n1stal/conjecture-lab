module
public import CheegerEnergy
@[expose] public section
namespace JiangPolyanskii
open Finset Matrix
open scoped BigOperators
variable {V:Type*} [Fintype V] [DecidableEq V]
variable (G:SimpleGraph V) [DecidableRel G.Adj]
noncomputable section

def adjForm (x:V→ℝ):ℝ := ∑ u:V,∑ v:V, if G.Adj u v then x u*x v else 0

omit [DecidableEq V] in
lemma adjForm_eq_dot (x:V→ℝ):adjForm G x = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  unfold adjForm
  simp only [dotProduct,Matrix.mulVec]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

omit [DecidableEq V] in
lemma dirEnergy_eq (d:ℕ)(hd:∀u:V,G.degree u=d)(x:V→ℝ):
    dirEnergy G x=2*(d:ℝ)*vecNorm x-2*adjForm G x:=by
  calc
    dirEnergy G x = ∑u:V,∑v:V,
      ((if G.Adj u v then (x u)^2 else 0)+(if G.Adj u v then (x v)^2 else 0)-
        2*(if G.Adj u v then x u*x v else 0)):=by
      unfold dirEnergy
      apply sum_congr rfl;intro u _
      apply sum_congr rfl;intro v _
      split_ifs <;> ring
    _ = _:=by
      simp only [sum_sub_distrib,sum_add_distrib,←mul_sum]
      rw [row_term G d hd,col_term G d hd]
      unfold vecNorm adjForm
      ring

theorem cheeger_adjacency (d:ℕ)(hd0:0<d)(hd:∀u:V,G.degree u=d)
    (h:ℝ)(hh:0≤h)(he:Expands G h)
    (f:V→ℝ)(hzero:∑u:V,f u=0):
    adjForm G f≤((d:ℝ)-h^2/(2*(d:ℝ)))*vecNorm f:=by
  have hE:=cheeger_directed G d hd h hh he f hzero
  rw [dirEnergy_eq G d hd] at hE
  have hdR:0<(d:ℝ):=by exact_mod_cast hd0
  apply (mul_le_mul_iff_of_pos_left (show 0<2*(d:ℝ) by positivity)).mp
  calc
    _≤(2*(d:ℝ)^2-h^2)*vecNorm f:=by nlinarith only [hE]
    _=_:=by field_simp

theorem expands_connected [Nonempty V] (h:ℝ)(hh:0<h)(he:Expands G h) :
    G.Connected:=by
  classical
  obtain ⟨x⟩:Nonempty V:=inferInstance
  refine (G.connected_iff_exists_forall_reachable).mpr ⟨x,?_⟩
  intro y
  by_contra hy
  let S:Finset V:=univ.filter fun u=>G.Reachable x u
  have hx:x∈S:=by simp [S]
  have hyn:y∉S:=by simp [S,hy]
  have hS:S.Nonempty:=⟨x,hx⟩
  have hT:(univ\S).Nonempty:=⟨y,by simp [hyn]⟩
  have hcut: directedBoundary G S=0:=by
    unfold directedBoundary
    apply sum_eq_zero;intro u _
    apply sum_eq_zero;intro v _
    by_cases ha:G.Adj u v
    · have hr:G.Reachable x u ↔ G.Reachable x v:=
        ⟨fun h=>h.trans ha.reachable,fun h=>h.trans ha.symm.reachable⟩
      simp [ha,S,hr]
    · simp [ha]
  have hcutT: directedBoundary G (univ\S)=0:=by
    have hh':directedBoundary G (univ\S)=directedBoundary G S:=by
      unfold directedBoundary
      apply sum_congr rfl;intro u _
      apply sum_congr rfl;intro v _
      by_cases hu:u∈S <;> by_cases hv:v∈S <;> simp [hu,hv]
    rw [hh',hcut]
  by_cases hsmall:2*S.card≤Fintype.card V
  · have hb:=he S hsmall
    rw [hcut] at hb
    have hpos:0<(S.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hS
    nlinarith
  · have hcard:=Finset.card_sdiff_add_card_eq_card (s:=S) (t:=univ) (Finset.subset_univ S)
    rw [Finset.card_univ] at hcard
    have htSmall:2*(univ\S).card≤Fintype.card V:=by omega
    have hb:=he (univ\S) htSmall
    rw [hcutT] at hb
    have hpos:0<((univ\S).card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hT
    nlinarith

#print axioms cheeger_adjacency
#print axioms expands_connected
end
end JiangPolyanskii
