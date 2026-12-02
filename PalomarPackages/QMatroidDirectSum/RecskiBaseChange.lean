module
public import RecskiMinor
public import RecskiSaturation
@[expose] public section
namespace RecskiRank
open Set Finset Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {K L E I : Type*} [Field K] [Field L] [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]

lemma map_independent_iff (f:K→+*L) (v:E→I→K) :
    LinearIndependent L (fun e i=>f (v e i)) ↔ LinearIndependent K v := by
  rw [independent_iff_square_minor,independent_iff_square_minor]
  have h (g:E→I) : (Matrix.of (fun j k=>f (v j (g k)))).det =
      f ((Matrix.of (fun j k=>v j (g k))).det) := by
    exact (RingHom.map_det f _).symm
  constructor <;> rintro ⟨g,hg,hd⟩
  · rw [h,map_ne_zero_iff _ f.injective] at hd
    exact ⟨g,hg,hd⟩
  · refine ⟨g,hg,?_⟩
    rw [h,map_ne_zero_iff _ f.injective]
    exact hd

lemma independent_card_le_rank {F A V:Type*} [Field F] [Fintype A] [DecidableEq A]
    [AddCommGroup V] [Module F V] [Module.Finite F V] (a:A→V) (T:Finset A)
    (ha:LinearIndependent F (fun e:↥(T:Set A)=>a e.val)) :
    T.card≤vrank (K:=F) a univ:=by
  classical
  have H:=finrank_span_eq_card ha
  rw [image_range_subtype] at H
  have hc:Fintype.card ↥(T:Set A)=T.card:=by simp
  rw [hc] at H
  have H':=Submodule.finrank_mono (span_mono (R:=F) (Set.image_mono (f:=a) (Set.subset_univ (T:Set A))))
  unfold vrank
  omega

theorem map_rank_eq (f:K→+*L) (v:E→I→K) (X:Set E) :
    vrank (K:=L) (fun e i=>f (v e i)) X = vrank (K:=K) v X := by
  classical
  have he:∀ Y:Set ↥X,LinearIndependent L (fun e:↥Y=>fun i=>f (v e.val.val i)) ↔
      LinearIndependent K (fun e:↥Y=>v e.val.val):=fun Y=>map_independent_iff f _
  have hX:Subtype.val '' (univ:Set ↥X)=X:=by ext x;simp
  rw [←hX,←vrank_restrict,←vrank_restrict]
  let u:↥X→I→K:=fun e=>v e.val
  let w:↥X→I→L:=fun e i=>f (u e i)
  change vrank (K:=L) w univ=vrank (K:=K) u univ
  obtain ⟨B,hB,hBc⟩:=rank_basis (K:=K) u
  obtain ⟨D,hD,hDc⟩:=rank_basis (K:=L) w
  have h1:=independent_card_le_rank w B ((he (B:Set ↥X)).mpr hB)
  have h2:=independent_card_le_rank u D ((he (D:Set ↥X)).mp hD)
  omega

#print axioms map_independent_iff
#print axioms map_rank_eq
end
end RecskiRank
