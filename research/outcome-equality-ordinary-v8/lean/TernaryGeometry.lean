module
public import InfiniteNormal
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
@[expose] public section
namespace InfiniteEquality
open scoped BigOperators Pointwise
noncomputable section
variable {X Y C V:Type} [Fintype X][Fintype Y]
def atom (a:X→C)(b:Y→C):Arr X Y:=by classical exact fun p=>if a p.1=b p.2 then 1 else 0
def atoms (X Y C:Type):Set (Arr X Y):={z|∃a:X→C,∃b:Y→C,z=atom a b}
def localBody (X Y C:Type):Set (Arr X Y):=convexHull ℝ (atoms X Y C)
def scoreMap (f:Arr X Y):Arr X Y→ₗ[ℝ]ℝ:=
  ∑p,(f p)•(LinearMap.proj p)
def bound (w:Table X Y):ℝ:=(posCount w:ℝ)-1
def exposed (w:Table X Y)(C:Type):Set (Arr X Y):={z|z∈localBody X Y C∧scoreMap (realW w) z=bound w}
def cell (p:X×Y):Arr X Y:=by classical exact fun q=>if q=p then 1 else 0
theorem score_eval (f z:Arr X Y):scoreMap f z=∑p,f p*z p:=by simp[scoreMap,smul_eq_mul]
theorem score_atom (f:Arr X Y)(a:X→C)(b:Y→C):scoreMap f (atom a b)=lin f a b:=by
  classical
  rw[score_eval];unfold lin
  apply Finset.sum_congr rfl;intro p _
  by_cases h:a p.1=b p.2 <;>simp[atom,h]
theorem score_cell (f:Arr X Y)(p:X×Y):scoreMap f (cell p)=f p:=by
  classical simp[score_eval,cell,mul_ite]
omit [Fintype X][Fintype Y] in
theorem atom_mem (a:X→C)(b:Y→C):atom a b∈localBody X Y C:=
  (subset_convexHull ℝ _) ⟨a,b,rfl⟩
theorem valid (D:Shape X Y V)(P:impossible D C):∀z∈localBody X Y C,scoreMap (realW D.w) z≤bound D.w:=by
  apply convexHull_min _ (convex_halfSpace_le (scoreMap (realW D.w)).isLinear _)
  rintro _ ⟨a,b,rfl⟩
  have n:loss D.w a b≠0:=fun e=>P a b ((loss_zero_iff _ _ _).mp e)
  have one:1≤loss D.w a b:=by omega
  have R:(1:ℝ)≤(loss D.w a b:ℝ):=by exact_mod_cast one
  change scoreMap (realW D.w) (atom a b)≤bound D.w
  rw[score_atom,score_loss D.signs,bound]
  linarith
theorem tight_mem (D:Shape X Y V)(a:X→C)(b:Y→C)(h:loss D.w a b=1):
    atom a b∈exposed D.w C:=by
  refine ⟨atom_mem a b,?_⟩
  rw[score_atom,score_loss D.signs,h,bound];norm_num
theorem local_max (D:Shape X Y V)(P:impossible D C)
    (T:∃a:X→C,∃b:Y→C,loss D.w a b=1):
    IsGreatest (scoreMap (realW D.w) '' localBody X Y C) (bound D.w):=by
  obtain ⟨a,b,t⟩:=T
  refine ⟨⟨atom a b,(tight_mem D a b t).1,(tight_mem D a b t).2⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact valid D P z hz
theorem expand (z:Arr X Y):z=∑p,z p•cell p:=by
  classical funext i;simp[cell,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
omit [Fintype X][Fintype Y] in
theorem zero_mem (c d:C)(ne:c≠d):(0:Arr X Y)∈localBody X Y C:=by
  convert atom_mem (fun _:X=>c) (fun _:Y=>d) using 1
  funext p;simp[atom,ne]
omit [Fintype X][Fintype Y] in
theorem cell_mem (c d e:C)(cd:c≠d)(ce:c≠e)(de:d≠e)(p:X×Y):cell p∈localBody X Y C:=by
  classical
  convert atom_mem (fun i:X=>if i=p.1 then e else c) (fun j:Y=>if j=p.2 then e else d) using 1
  funext q;rcases p with ⟨i,j⟩;rcases q with ⟨x,y⟩
  by_cases h:x=i <;>by_cases k:y=j <;>simp[cell,atom,h,k,cd,ce,de.symm]
theorem full_span (pal:∃c d e:C,c≠d∧c≠e∧d≠e):
    vectorSpan ℝ (localBody X Y C)=⊤:=by
  classical
  obtain ⟨c,d,e,cd,ce,de⟩:=pal
  apply top_unique;intro z _
  rw[expand z]
  apply Submodule.sum_mem;intro p _
  apply Submodule.smul_mem
  simpa using vsub_mem_vectorSpan ℝ (cell_mem c d e cd ce de p) (zero_mem (X:=X) (Y:=Y) c d cd)
theorem dual_coords (f:Module.Dual ℝ (Arr X Y))(z:Arr X Y):
    f z=∑p,z p*f (cell p):=by
  conv_lhs=>rw[expand z]
  simp[map_sum,map_smul,smul_eq_mul]
theorem atom_coords (f:Module.Dual ℝ (Arr X Y))(a:X→C)(b:Y→C):
    f (atom a b)=lin (fun p=>f (cell p)) a b:=by
  classical rw[dual_coords];unfold lin
  apply Finset.sum_congr rfl;intro p _
  by_cases h:a p.1=b p.2 <;>simp[atom,h]
theorem normal_space (D:Shape X Y V)(T:∃a:X→C,∃b:Y→C,loss D.w a b=1)
    (N:normalProperty (C:=C) D.w):
    (vectorSpan ℝ (exposed D.w C)).dualAnnihilator=Submodule.span ℝ {scoreMap (realW D.w)}:=by
  classical
  apply le_antisymm
  · intro f hf
    have van:∀z∈vectorSpan ℝ (exposed D.w C),f z=0:=(Submodule.mem_dualAnnihilator f).mp hf
    obtain ⟨a0,b0,t0⟩:=T
    have H(a:X→C)(b:Y→C)(t:loss D.w a b=1):lin (fun p=>f (cell p)) a b=f (atom a0 b0):=by
      rw[←atom_coords]
      apply sub_eq_zero.mp;rw[←map_sub]
      exact van _ (vsub_mem_vectorSpan ℝ (tight_mem D a b t) (tight_mem D a0 b0 t0))
    obtain ⟨q,hq⟩:=N _ _ H
    have eq:f=q•scoreMap (realW D.w):=by
      apply LinearMap.ext;intro z;rw[dual_coords]
      simp only[hq,LinearMap.smul_apply,smul_eq_mul,score_eval,Finset.mul_sum]
      apply Finset.sum_congr rfl;intro p _;ring
    rw[eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    rintro f (rfl:f=scoreMap (realW D.w))
    apply (Submodule.mem_dualAnnihilator _).mpr
    have h:vectorSpan ℝ (exposed D.w C)≤LinearMap.ker (scoreMap (realW D.w)):=by
      rw[vectorSpan_def];apply Submodule.span_le.mpr
      rintro _ ⟨p,hp,q,hq,rfl⟩
      change scoreMap (realW D.w) (p-q)=0
      rw[map_sub,hp.2,hq.2,sub_self]
    exact fun z hz=>h hz
theorem facet_dims (D:Shape X Y V)(T:∃a:X→C,∃b:Y→C,loss D.w a b=1)
    (N:normalProperty (C:=C) D.w)(pal:∃c d e:C,c≠d∧c≠e∧d≠e)
    (nz:∃p:X×Y,D.w p≠0):
    Module.finrank ℝ (vectorSpan ℝ (localBody X Y C))=Fintype.card X*Fintype.card Y ∧
    Module.finrank ℝ (vectorSpan ℝ (exposed D.w C))+1=Fintype.card X*Fintype.card Y:=by
  obtain ⟨p,hp⟩:=nz
  have ne:scoreMap (realW D.w)≠0:=by
    intro z
    have h:=score_cell (realW D.w) p
    rw[z] at h
    have zz:(D.w p:ℝ)=0:=h.symm
    exact hp (by exact_mod_cast zz)
  have dim:Module.finrank ℝ (Arr X Y)=Fintype.card X*Fintype.card Y:=by simp[Arr]
  constructor
  · rw[full_span pal,finrank_top,dim]
  · have h:=Subspace.finrank_add_finrank_dualAnnihilator_eq (vectorSpan ℝ (exposed D.w C))
    rw[normal_space D T N,finrank_span_singleton ne,dim] at h
    exact h
end
end InfiniteEquality
