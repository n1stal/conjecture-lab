module
public import FiniteBounded
@[expose] public section
open Set Matrix Module Finset MeasureTheory Filter Topology
open scoped Pointwise
namespace EhrhartCluster
def actualLaws (d:ℕ):Set (DistVec d):={p|∃S:Finset (ZVec d),0<volume.real (vertexHull S) ∧ distribution S=p}
theorem cluster_growing_sequence {d:ℕ}(p:DistVec d)(hp:AccPt p (𝓟 (actualLaws d))):
  ∃S:ℕ→Finset (ZVec d),(∀n,0<volume.real (vertexHull (S n))) ∧
    Tendsto (fun n=>volume.real (vertexHull (S n))) atTop atTop ∧ Tendsto (fun n=>distribution (S n)) atTop (𝓝 p):=by
  obtain ⟨x,hx,xt⟩:=mem_closure_iff_seq_limit.mp (mem_closure_iff_clusterPt.mpr (accPt_principal_iff_clusterPt.mp hp))
  choose S hs he using fun n=>(hx n).1
  refine ⟨S,hs,?_,by simpa only [he] using xt⟩
  apply tendsto_atTop.mpr
  intro B
  let T:={q:DistVec d | ∃s:Finset (ZVec d),0<volume.real (vertexHull s) ∧ volume.real (vertexHull s)≤B ∧ distribution s=q}
  have closed:IsClosed (T\{p}):=(finite_bounded_distributions d B).sdiff.isClosed
  have H:=xt.eventually (closed.isOpen_compl.mem_nhds (show p∈(T\{p})ᶜ by simp))
  filter_upwards [H] with n hn
  by_contra! h
  exact hn ⟨⟨S n,hs n,h.le,he n⟩,(hx n).2⟩
theorem hstar_zero {d:ℕ}(S:Finset (ZVec d))(h:0<volume.real (vertexHull S)):
  distribution S 0=1/((d.factorial:ℝ)*volume.real (vertexHull S)):=by
  have ne:(vertexHull S).Nonempty:=by
    by_contra! e
    simp [e] at h
  have count:Nat.card (latticePoints (0:Set (Fin d→ℝ)))=1:=by
    apply Nat.card_eq_one_iff_unique.mpr
    have z(x:latticePoints (0:Set (Fin d→ℝ))):x.val=0:=by
      have hh:castPoint x.val=0:=x.property
      funext i;exact_mod_cast (show (x.val i:ℝ)=0 from congrFun hh i)
    exact ⟨⟨fun x y=>Subtype.ext ((z x).trans (z y).symm)⟩,⟨⟨0,by change castPoint (0:ZVec d)=0;funext i;change ((0:ℤ):ℝ)=0;norm_num⟩⟩⟩
  simp [distribution,standardHStar,ehrhartDifference,Set.zero_smul_set ne,count]
theorem growing_sequence_cluster {d:ℕ}(S:ℕ→Finset (ZVec d))(h:∀n,0<volume.real (vertexHull (S n)))
   (v:Tendsto (fun n=>volume.real (vertexHull (S n))) atTop atTop)(p:DistVec d)
   (lim:Tendsto (fun n=>distribution (S n)) atTop (𝓝 p)):AccPt p (𝓟 (actualLaws d)):=by
  have v0:Tendsto (fun n=>distribution (S n) 0) atTop (𝓝 0):=by
    simp only [hstar_zero _ (h _),one_div]
    exact tendsto_inv_atTop_zero.comp (v.const_mul_atTop (by positivity))
  have pz:p 0=0:=tendsto_nhds_unique ((tendsto_pi_nhds.mp lim) 0) v0
  apply accPt_iff_nhds.mpr
  intro U hu
  obtain ⟨n,hn⟩:=(lim.eventually hu).exists
  refine ⟨distribution (S n),⟨hn,S n,h n,rfl⟩,?_⟩
  intro eq
  have bad:=congrFun eq 0
  rw [hstar_zero _ (h _),pz] at bad
  exact (div_ne_zero one_ne_zero (mul_ne_zero (by positivity) (h n).ne')) bad
#print axioms cluster_growing_sequence
#print axioms growing_sequence_cluster
end EhrhartCluster
