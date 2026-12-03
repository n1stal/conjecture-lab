module
public import FacetData
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Basic
@[expose] public section
namespace HLSmells
open scoped BigOperators Pointwise
noncomputable section
abbrev E:=Cell→ℝ
def delta (k:Cell):E:=fun e=>if e=k then 1 else 0
def project (a b:I→O):E:=fun e=>det a b e.1 e.2
def vertices:Set E:={z|∃ a b:I→O,z=project a b}
/-- The local projected equality polytope of the original conjecture. -/
def equalityLocal:Set E:=convexHull ℝ vertices
def qsum (T:List Cell):E→ₗ[ℝ]ℝ:=(T.map (fun e=>(LinearMap.proj e:E→ₗ[ℝ]ℝ))).sum
def sc:E→ₗ[ℝ]ℝ:=qsum pos-qsum neg
theorem qsum_eval (T:List Cell) (z:E):qsum T z=(T.map z).sum:=by
  induction T with
  | nil=>rfl
  | cons i T ih=>simp only [qsum,List.map_cons,List.sum_cons,LinearMap.add_apply,LinearMap.proj_apply] at *;rw [ih]
theorem sc_eval (z:E):sc z=score (fun i j=>z (i,j)):=by
  simp only [sc,LinearMap.sub_apply,qsum_eval,score,Prod.mk.eta]
theorem sc_pivot:sc (delta (9,9))=1:=by
  rw [sc_eval];norm_num [score,pos,neg,delta,Prod.ext_iff]
theorem sc_ne:sc≠0:=by
  intro h
  have hh:=sc_pivot
  rw [h] at hh
  exact zero_ne_one hh
theorem local_valid:∀z∈equalityLocal,sc z≤5:=by
  apply convexHull_min _ (convex_halfSpace_le sc.isLinear 5)
  rintro _ ⟨a,b,rfl⟩
  exact (sc_eval _).trans_le (classical_bound a b)
def face:Set E:={z|z∈equalityLocal∧sc z=5}
theorem inlocal (a b:I→O):project a b∈equalityLocal:=
  (subset_convexHull ℝ vertices) ⟨a,b,rfl⟩
def zword (w:Word):E:=project (col w.a) (col w.b)
theorem inface (w:Word) (hw:isTight w):zword w∈face:=by
  refine ⟨inlocal _ _,?_⟩
  rw [sc_eval]
  change score (det _ _)=5
  rw [score_det,show loss (col w.a) (col w.b)=1 from hw];norm_num
theorem expand (z:E):z=∑k:Cell,z k•delta k:=by
  funext e;simp [delta,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
theorem lift_eval (f:Module.Dual ℝ E) (w:Word):
  linDet (fun k=>f (delta k)) w=f (zword w):=by
  conv_rhs=>rw [expand (zword w)]
  simp only [map_sum,map_smul,smul_eq_mul,linDet]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h:col w.a e.1=col w.b e.2 <;>simp [hit,h,zword,project,det]
theorem coords_zero (f:Module.Dual ℝ E) (hf:∀i,f (delta i)=0):f=0:=by
  apply LinearMap.ext
  intro z
  conv_lhs=>rw [expand z]
  simp [hf]
theorem local0:(0:E)∈equalityLocal:=by
  convert inlocal (fun _=>0) (fun _=>1) using 1
  funext e;simp [project,det]
theorem localdelta (k:Cell):delta k∈equalityLocal:=by
  convert inlocal (fun i=>if i=k.1 then 2 else (0:O)) (fun j=>if j=k.2 then 2 else (1:O)) using 1
  funext e
  rcases e with ⟨i,j⟩
  rcases k with ⟨x,y⟩
  by_cases h:i=x <;>by_cases hh:j=y <;>simp_all [delta,project,det,Prod.ext_iff]
theorem local_span:vectorSpan ℝ equalityLocal=⊤:=by
  apply top_unique;intro z _
  rw [expand z]
  apply Submodule.sum_mem
  intro e _
  apply Submodule.smul_mem
  simpa using vsub_mem_vectorSpan ℝ (localdelta e) local0
theorem normal: (vectorSpan ℝ face).dualAnnihilator=Submodule.span ℝ {sc}:=by
  apply le_antisymm
  · intro f hf
    have van:∀z∈vectorSpan ℝ face,f z=0:=(Submodule.mem_dualAnnihilator f).mp hf
    have constant {u v:Word} (hu:isTight u)(hv:isTight v):f (zword u)=f (zword v):=by
      apply sub_eq_zero.mp
      rw [←map_sub]
      exact van _ (vsub_mem_vectorSpan ℝ (inface u hu) (inface v hv))
    let t:=f (delta (9,9))
    let g:=f-t•sc
    have norm0:g (delta (9,9))=0:=by simp [g,t,sc_pivot]
    have con (w:Word) (hw:isTight w):linDet (fun k=>g (delta k)) w=g (zword witness):=by
      rw [lift_eval]
      simp [g,(inface w hw).2,(inface witness witness_tight).2,constant hw witness_tight]
    have h0:∀k∈K0,g (delta k)=0:=by
      intro k hk
      have e:k=(9,9):=List.mem_singleton.mp hk
      rw [e]; exact norm0
    have hall:=complete (fun k=>g (delta k)) (g (zword witness)) con K0 S99 h0 all_checked
    have heq:f=t•sc:=sub_eq_zero.mp (coords_zero _ hall)
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    rintro f (rfl : f=sc)
    apply (Submodule.mem_dualAnnihilator _).mpr
    have hker:vectorSpan ℝ face ≤ LinearMap.ker sc:=by
      rw [vectorSpan_def]
      apply Submodule.span_le.mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      change sc (x-y)=0
      rw [map_sub,hx.2,hy.2,sub_self]
    exact fun z hz=>hker hz
theorem full_dim:Module.finrank ℝ E=100:=by simp [E,Cell,I]
theorem local_dim:Module.finrank ℝ (vectorSpan ℝ equalityLocal)=100:=by
  rw [local_span,finrank_top,full_dim]
theorem facet_dim:Module.finrank ℝ (vectorSpan ℝ face)=99:=by
  have hc:=Subspace.finrank_add_finrank_dualAnnihilator_eq (vectorSpan ℝ face)
  rw [normal,finrank_span_singleton sc_ne,full_dim] at hc
  omega
#print axioms local_valid
#print axioms local_dim
#print axioms facet_dim
end
end HLSmells
