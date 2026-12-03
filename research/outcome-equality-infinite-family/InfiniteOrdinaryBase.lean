module
public import InfiniteOrdinaryLift
public import OrdinaryFacet
@[expose] public section
namespace InfiniteEquality
open scoped BigOperators Pointwise
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
/-- Convert the redundant affine score coordinates to a full joint-event
linear functional. Normalization is represented by the mass of cell (0,0),
and the one-party scores by one arbitrary opposite setting. -/
def baseFold (f:OrdForm I I O)(x y:I)(a b:O):ℝ:=
  f.F x y a b+(if y=0 then f.A x a else 0)+(if x=0 then f.B y b else 0)+
    if x=0∧y=0 then f.c else 0
def baseLinear (f:OrdForm I I O):BellOrdinary.Beh→ₗ[ℝ]ℝ where
  toFun:=fun p=>∑x:I,∑y:I,∑a:O,∑b:O,p x y a b*baseFold f x y a b
  map_add':=by intro p q;simp[add_mul,Finset.sum_add_distrib]
  map_smul':=by intro t p;simp[Finset.mul_sum,mul_assoc]
theorem baseLinear_eval (f:OrdForm I I O)(a b:I→O):
    baseLinear f (BellOrdinary.deterministic a b)=f.eval a b:=by
  classical
  change (∑x:I,∑y:I,∑u:O,∑v:O,(if u=a x∧v=b y then (1:ℝ) else 0)*baseFold f x y u v)=_
  have h(x y:I):(∑u:O,∑v:O,(if u=a x∧v=b y then (1:ℝ) else 0)*baseFold f x y u v)=baseFold f x y (a x) (b y):=by
    have A(u:O):(∑v:O,(if u=a x∧v=b y then (1:ℝ) else 0)*baseFold f x y u v)=
       if u=a x then baseFold f x y u (b y) else 0:=by
      by_cases z:u=a x<;>simp[z,ite_mul]
    simp_rw[A];simp
  simp_rw[h,baseFold,OrdForm.eval,Finset.sum_add_distrib]
  have B:(∑x:I,∑y:I,if x=0 then f.B y (b y) else 0)=∑y:I,f.B y (b y):=by
    rw[Finset.sum_comm];simp
  have C0:(∑x:I,∑y:I,if x=0∧y=0 then f.c else 0)=f.c:=by
    have H(x:I):(∑y:I,if x=0∧y=0 then f.c else 0)=if x=0 then f.c else 0:=by by_cases e:x=0 <;>simp[e]
    simp_rw[H];simp
  rw[B,C0]
  simp;ring
theorem baseOrd_score (a b:I→O):
    BellOrdinary.scFull (BellOrdinary.deterministic a b)=lin (realW baseW) a b:=by
  rw[BellOrdinary.scFull_eval,BellOrdinary.eqprob_det,base_w_loss]
theorem baseOrd_w_tight (i:BellOrdinary.W):
    loss baseW (BellOrdinary.asgA i.val) (BellOrdinary.asgB i.val)=1:=by
  rw[base_loss_eq]
  exact BellOrdinary.lossOK i
/-- Convert the sealed 960-independent-word certificate at the base
into the normalization-independent functional normal criterion. -/
theorem base_ordinary_normal:ordinaryNormal (C:=O) baseW:=by
  classical
  intro f c con
  let F:=baseLinear f
  let W:=BellOrdinary.scFull
  let U:=vectorSpan ℝ BellOrdinary.fullLocal
  let V:=vectorSpan ℝ (Set.range BellOrdinary.witnessTable)
  let Z:=U⊓LinearMap.ker W
  have VU:V≤U:=vectorSpan_mono ℝ (by rintro _ ⟨i,rfl⟩;exact (BellOrdinary.witness_face i).1)
  have Vker:V≤LinearMap.ker W:=(vectorSpan_mono ℝ (by rintro _ ⟨i,rfl⟩;exact BellOrdinary.witness_face i)).trans BellOrdinary.span_face_ker
  have VZ:V≤Z:=le_inf VU Vker
  have dV:Module.finrank ℝ V=959:=BellOrdinary.witness960.affineIndependent.finrank_vectorSpan (n:=959) (by simp[BellOrdinary.W])
  have dU:Module.finrank ℝ U=960:=BellOrdinary.full_probability_facet.1
  let P0:=BellOrdinary.witnessTable 0
  let P1:=BellOrdinary.deterministic (fun _=>0) (fun _=>0)
  let d:=P1-P0
  have dmem:d∈U:=vsub_mem_vectorSpan ℝ (BellOrdinary.det_local _ _) (BellOrdinary.witness_face 0).1
  have p0:W P0=5:=(BellOrdinary.witness_face 0).2
  have p1:W P1= -30:=by
    change BellOrdinary.scFull (BellOrdinary.deterministic (fun _=>0) (fun _=>0))=_
    rw[BellOrdinary.scFull_eval,BellOrdinary.eqprob_det,HLSmells.score_det,
       show HLSmells.loss (fun _=>0) (fun _=>0)=36 by decide +kernel]
    norm_num
  have dW:W d≠0:=by change W (P1-P0)≠0;rw[map_sub,p1,p0];norm_num
  have ZU:Z<U:=lt_of_le_of_ne inf_le_left (by intro e;have z:d∈Z:=e.symm ▸ dmem;exact dW z.2)
  have VZeq:V=Z:=by
    apply Submodule.eq_of_le_of_finrank_le VZ
    have h:=Submodule.finrank_lt_finrank_of_lt ZU
    omega
  have wf(i:BellOrdinary.W):F (BellOrdinary.witnessTable i)=c:=by
    change baseLinear f (BellOrdinary.deterministic (BellOrdinary.asgA i.val) (BellOrdinary.asgB i.val))=c
    rw[baseLinear_eval]
    exact con _ _ (baseOrd_w_tight i)
  have Fker:Z≤LinearMap.ker F:=by
    rw[←VZeq]
    change vectorSpan ℝ (Set.range BellOrdinary.witnessTable)≤_
    rw[vectorSpan_def]
    apply Submodule.span_le.mpr
    rintro _ ⟨p,⟨i,rfl⟩,q,⟨j,rfl⟩,rfl⟩
    change F (BellOrdinary.witnessTable i-BellOrdinary.witnessTable j)=0
    rw[map_sub,wf,wf,sub_self]
  let t:=F d/W d
  have prop(z:BellOrdinary.Beh)(hz:z∈U):F z=t*W z:=by
    let z':=z-(W z/W d)•d
    have q:z'∈Z:=by
      constructor
      · exact U.sub_mem hz (U.smul_mem _ dmem)
      · change W (z-(W z/W d)•d)=0
        rw[map_sub,map_smul,smul_eq_mul];field_simp;ring
    have eq:=Fker q
    change F (z-(W z/W d)•d)=0 at eq
    rw[map_sub,map_smul,smul_eq_mul] at eq
    unfold t
    field_simp at eq ⊢
    linarith
  refine ⟨t,c-t*5,?_⟩
  intro a b
  have z:=prop (BellOrdinary.deterministic a b-P0) (vsub_mem_vectorSpan ℝ (BellOrdinary.det_local _ _) (BellOrdinary.witness_face 0).1)
  rw[map_sub,map_sub,show F (BellOrdinary.deterministic a b)=f.eval a b from baseLinear_eval f a b,
     show F P0=c from wf 0,p0,show W (BellOrdinary.deterministic a b)=lin (realW baseW) a b from baseOrd_score a b] at z
  linarith
theorem stage_ordinary_normal(n:ℕ):ordinaryNormal (C:=Iter O n) (stage n).w:=by
  induction n with
  | zero =>exact base_ordinary_normal
  | succ n ih =>
    apply lift_ordinary_normal (stage n) (stageSeeds n) (stage_tight n) ih
    · rw[iter_card];simp
    · exact stage_nz n
#print axioms base_ordinary_normal
#print axioms stage_ordinary_normal
end
end InfiniteEquality

