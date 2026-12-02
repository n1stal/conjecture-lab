module
public import UnitWeights
public import DouaiOptimal
@[expose] public section
namespace DouaiSharp
open DouaiBarycentric DouaiStellar DouaiStar Finset Matrix
theorem exposed_of_minimal_card {n:ℕ}(hn:0<n)(P:ReflexiveHV (Fin n))(hc:P.normals.card=n+1):
    ∀u∈P.normals,exposedAt P.normals u:=by
  classical
  intro u hu
  let h:(Fin n→ℤ)→ℝ:=fun z=>if z=u then 1 else 0
  obtain ⟨⟨a,w⟩,he⟩:=normalEval_surj P hc (fun i=>h i.1)
  have hh (z:Fin n→ℤ)(hz:z∈P.normals):a+scalar (castVec z) w=h z:=congrFun he (⟨z,hz⟩:P.normals)
  have hw:w≠0:=by
    rintro rfl
    have hu1:=hh u hu
    change a+(scalarMap (castVec u)) 0=h u at hu1
    simp [h] at hu1
    obtain ⟨z,hz,ne⟩:∃z∈P.normals,z≠u:=by
      by_contra! h0
      have hhsub:P.normals⊆{u}:=fun z hz=>by simp [h0 z hz]
      have hle:=card_le_card hhsub
      simp [hc] at hle;omega
    have hz0:=hh z hz
    change a+(scalarMap (castVec z)) 0=h z at hz0
    simp [h,ne] at hz0;linarith
  obtain ⟨z,hz,hpositive⟩:=P.positive_normal hw
  have ha:a<1:=by
    have hh1:h z≤1:=by dsimp [h];split <;> norm_num
    linarith [hh z hz]
  let x:Fin n→ℝ:=(1/(1-a)) • w
  have eval (i:Fin n→ℤ)(hi:i∈P.normals):dotProduct (castVec i) x=(h i-a)/(1-a):=by
    change scalar _ ((1/(1-a)) • w)=_
    rw [scalar_smul,show scalar (castVec i) w=h i-a by linarith [hh i hi]];ring
  refine ⟨x,?_,?_⟩
  · rw [eval u hu];simp [h,show 1-a≠0 by linarith]
  · intro v hv hne;rw [eval v hv];apply (div_lt_iff₀ (by linarith:0<1-a)).mpr
    simp [h,hne]
theorem simplex_minimum_actual {k:ℕ}(hk:2≤k)(P:ReflexiveHV (Dim k))
    (hcard:P.normals.card=k+3):
    varianceExcess (sylvesterPoly k)≤varianceExcess P:=by
  classical
  let Q:=reindexed P
  let A:=Q.normals
  have ca:A.card=(k+2)+1:=by
    change (P.normals.image reindexZ).card=k+3
    rw [card_image_of_injective _ reindexZ_injective,hcard]
  have exp:=exposed_of_minimal_card (by omega:0<k+2) Q ca
  have ps:∀u∈P.normals,FacetStrict P u:=by
    intro u hu
    have qu:reindexZ u∈A:=mem_image.mpr ⟨u,hu,rfl⟩
    obtain ⟨x,hx,hxs⟩:=exp _ qu
    let y:RV (Dim k):=fun j=>x ((dimEquiv k).symm j)
    have ry:reindexR y=x:=by funext j;simp [reindexR,y]
    have eq (z:L k):scalar (castVec z) y=dotProduct (castVec (reindexZ z)) x:=by rw [←ry];exact (reindex_scalar z y).symm
    refine ⟨y,(eq u).trans hx,?_⟩
    intro z hz hne;rw [eq z];apply hxs
    · exact mem_image.mpr ⟨z,hz,rfl⟩
    · exact fun he=>hne (reindexZ_injective he)
  obtain ⟨_,sm,bal,_,_⟩:=hv_weights_normalized Q A (fun _ hx=>hx) rfl exp
  have law:=simplex_support_of_card Q ca (areaWeight A) sm bal
  have units:=simplex_unit_weights Q _ law bal
  have score:=finite_unit_energy (n:=k+2) (by omega) A ca (areaWeight A) sm bal
    (fun z hz=>(units z hz).1) (fun z hz=>(units z hz).2)
  rw [simplex_excess P ps _ law,sylvesterPoly_excess]
  simp only [show k+2-1=k+1 by omega,cut,pref] at score
  change _ ≤ (∑i∈A,∑j∈A,if i=j then 0 else areaWeight A i*areaWeight A j*(latticeLength i j:ℝ)^2)/12
  linarith
#print axioms simplex_minimum_actual
end DouaiSharp
