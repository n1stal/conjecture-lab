module
public import DangerousFull
public import HighTailLoss
public import TipClassifier
public import CircuitVolume
public import GeometricSharp
@[expose] public section
namespace DouaiSharp
open Matrix MeasureTheory Set Finset DouaiStellar DouaiVariance DouaiBarycentric
theorem sorted_shell_data {m:ℕ}(hm:2≤m)(P:ReflexiveHV (Fin (m+2)))
    (u:ℕ→Fin (m+2)→ℤ)(b:ℕ→ℝ)(hu:∀i≤m+2,u i∈P.normals)
    (hb:∀i≤m+2,0<b i)(ho:∀i<m+2,b (i+1)≤b i)(ht:pref b (m+3)=1)
    (hbal:∀j,∑i∈range (m+3),b i*(u i j:ℝ)=0)
    (haff:AffineIndependent ℝ (fun i:Fin (m+3)=>fun j:Fin (m+2)=>(u i j:ℝ)))
    (high:cut (m+1)<penalty (range (m+3)) (residue u) b):
    (∀i<m+1,b i≤term i) ∧ (cut (m+1)<∑i∈range (m+3),(b i)^2) ∧
    (∀v:↥P.vertices,slackNum (m+1) (primalSlack u Subtype.val v)≤den (m+1)) ∧
    (∀i<m+1,∃v:↥P.vertices,IsTip (k:=m+1) u Subtype.val i v) ∧
    ((m+2).factorial:ℝ)*HVolume P.normals (fun _=>1)≤2*(den (m+1):ℝ)^2:=by
  classical
  have hw(i:ℕ)(hi:i≤m+2)(v:↥P.vertices):dotZ (u i) v.val≤1:=by
    have H:=P.vertex_bound (u i) (hu i hi) v.1 v.2
    change (∑j,(u i j:ℝ)*(v.1 j:ℝ))≤1 at H
    exact_mod_cast H
  have hsep(z:Fin (m+2)→ℤ)(nz:z≠0):∃v:↥P.vertices,0<dotZ z v.val:=by
    obtain ⟨v,hv,gt⟩:=hv_separating_vertices P z nz;exact ⟨⟨v,hv⟩,gt⟩
  have hsq:cut (m+1)<∑i∈range (m+3),(b i)^2:=
    high.trans_le (penalty_le _ _ (fun i hi=>(hb i (by have:=mem_range.mp hi;omega)).le))
  have ft:= (Fin.sum_univ_eq_sum_range b (m+3)).trans ht
  have fb (j:Fin (m+2)): ∑i:Fin (m+3),b i*(u i j:ℝ)=0:=
    (Fin.sum_univ_eq_sum_range (fun i=>b i*(u i j:ℝ)) (m+3)).trans (hbal j)
  have huni:=strictUnique_of_vertices (I:=Fin (m+3)) (fun i=>u i) (fun v:↥P.vertices=>v.val) (fun i=>b i)
    ft fb (fun i v=>hw i (by have:=i.isLt;omega) v) hsep
  have hround:=rounding_of_simplex (d:=m+2) u b ht hbal haff huni
  have base:=high_prefix (d:=m+2) (n:=m+1) (by omega) (by omega) (by omega) b hb ho ht hround hsq
  have T:=high_tail_shell_strengthened (d:=m+2) (k:=m+1) (by omega) (by omega) b hb ho ht base hsq
  have H:=actual_corner_shell (d:=m+2) (k:=m+1) (by omega) (by omega) u (fun v:↥P.vertices=>v.val) b hb ht hbal haff hw hsep T.1
  refine ⟨base,hsq,H.1,H.2,?_⟩
  have V:=circuit_reflexive_volume P (fun i:Fin (m+3)=>u i) (fun i:Fin (m+3)=>b i)
    (fun i=>hu i (by have:=i.isLt;omega)) (fun i=>hb i (by have:=i.isLt;omega)) ft fb haff
  change _ ≤ (∏i:Fin (m+2),b i.val)⁻¹ at V
  change ((m+2).factorial:ℝ)*(volume (bodyOn P.normals)).toReal≤_
  apply V.trans
  rw [Fin.prod_univ_eq_prod_range b (m+2)]
  have pr:= (high_two_tail_bound (k:=m+1) (by omega) b hb ho ht base hsq).2.1
  have dp:0<(den (m+1):ℝ):=by exact_mod_cast den_pos (m+1)
  have Tpos:0<2*(den (m+1):ℝ)^2:=by positivity
  have pp:0<∏i∈range (m+2),b i:=prod_pos (fun i hi=>hb i (by have:=mem_range.mp hi;omega))
  rw [←one_div,div_le_iff₀ pp];have L:=(div_le_iff₀ Tpos).mp pr;linarith
#print axioms sorted_shell_data
end DouaiSharp
