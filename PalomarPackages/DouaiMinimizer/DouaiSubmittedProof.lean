module

public import DouaiOptimal
public import ProblemDefinitions

@[expose] public section


namespace DouaiProblem
open Finset Polynomial DouaiStellar DouaiStar DouaiSharp DouaiBarycentric

theorem exact_data {d:ℕ}(P:ReflexiveHV (Fin d)):ReflexiveData P.vertices P.normals:=by
  refine ⟨P.normals_nonempty,P.vertex_bound,?_⟩
  intro x hx
  obtain ⟨c,⟨hc,he⟩,hs⟩:=P.hv x hx
  exact ⟨c,hc,fun j=>congrFun he j,hs⟩
def toHV {d:ℕ}(V A:Finset (Fin d→ℤ))(p:ReflexiveData V A):ReflexiveHV (Fin d) where
  vertices:=V
  normals:=A
  normals_nonempty:=p.1
  vertex_bound:=p.2.1
  hv:=by
    intro x h
    obtain ⟨c,hc,hv,hs⟩:=p.2.2 x h
    exact ⟨c,⟨hc,funext hv⟩,hs⟩
theorem count_exact {d:ℕ}(P:ReflexiveHV (Fin d))(k:ℕ):L P.normals k=P.dilateCount k:=by
  unfold L ReflexiveHV.dilateCount
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun x=>(P.height_le_iff x k).symm)
theorem num_exact {d:ℕ}(P:ReflexiveHV (Fin d))(H:ℤ[X]):Numerator P.normals H↔IsEhrhartNumerator P H:=by
  unfold Numerator IsEhrhartNumerator dilatePoly
  simp_rw [Fintype.card_fin,count_exact]
theorem excess_exact {d:ℕ}(P:ReflexiveHV (Fin d))(H:ℤ[X])(h:IsEhrhartNumerator P H):
    excess d H=varianceExcess P:=by
  have he:=ehrhartNumerator_unique P h (ehrhartStar_spec P)
  subst H
  simp [excess,varianceExcess,hMass,centeredSecondMoment]
theorem values_exact:values=excessValues:=by
  ext r;constructor
  · rintro ⟨m,V,A,H,p,hH,rfl⟩
    let P:=toHV V A p
    have H':IsEhrhartNumerator P H:=(num_exact P H).mp hH
    exact ⟨m,P,excess_exact P H H'⟩
  · rintro ⟨m,P,rfl⟩
    exact ⟨m,P.vertices,P.normals,ehrhartStar P,exact_data P,(num_exact P _).mpr (ehrhartStar_spec _),(excess_exact P _ (ehrhartStar_spec _)).symm⟩
theorem K_eq (i:ℕ):K i=den i:=by
  induction i with
  | zero=>rfl
  | succ i ih=>
    change K i*(K i+1)=den i*(den i+1)
    rw [ih]
theorem c_exact:c=sharpConstant:=by unfold c sharpConstant squareSeries term;simp only [K_eq]

theorem resolved : (∀r∈values,c<r) ∧ (sInf values=c) ∧
    ∀ε:ℝ,0<ε→∃r∈values,r<c+ε := by
  rw [values_exact,c_exact]
  refine ⟨fun _ h=>sharpConstant_lt_mem h,sharp_uniform_variance.1,?_⟩
  intro ε hp
  apply exists_lt_of_csInf_lt ⟨_,sylvesterPoly_mem 0⟩
  rw [sharp_uniform_variance.1];linarith
end DouaiProblem
#print axioms DouaiProblem.resolved
