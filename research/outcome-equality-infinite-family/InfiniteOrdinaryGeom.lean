module
public import InfiniteOrdinaryCoords
@[expose] public section
namespace InfiniteEquality
open scoped BigOperators Pointwise
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
variable {X Y C V:Type} [Fintype X][Fintype Y][Fintype C]
def diagLinear:Beh X Y C→ₗ[ℝ]Arr X Y where
  toFun:=diagZ
  map_add' p q:=by funext e;simp[diagZ,Finset.sum_add_distrib]
  map_smul' t p:=by funext e;simp[diagZ,Finset.mul_sum]
def fullScore (w:Table X Y):Beh X Y C→ₗ[ℝ]ℝ:=(scoreMap (realW w)).comp diagLinear
def fullFace (w:Table X Y)(C:Type)[Fintype C]:Set (Beh X Y C):={p|p∈fullBody X Y C∧fullScore w p=bound w}
omit [Fintype X][Fintype Y] in
theorem det_diag (a:X→C)(b:Y→C):diagZ (fullDet a b)=atom a b:=by
  classical funext e
  unfold diagZ fullDet atom
  by_cases h:a e.1=b e.2
  · rw[Finset.sum_eq_single (a e.1)]
    · simp[h]
    · intro u _ ne; simp[ne]
    · simp
  · have z(u:C):¬(u=a e.1∧u=b e.2):=fun ⟨p,q⟩=>h (p.symm.trans q)
    simp[z,h]
theorem det_fullScore (w:Table X Y)(a:X→C)(b:Y→C):fullScore w (fullDet a b)=lin (realW w) a b:=by
  change scoreMap (realW w) (diagZ (fullDet a b))=_
  rw[det_diag,score_atom]
theorem full_valid (D:Shape X Y V)(P:impossible D C):∀p∈fullBody X Y C,fullScore D.w p≤bound D.w:=by
  apply convexHull_min _ (convex_halfSpace_le (fullScore (C:=C) D.w).isLinear _)
  rintro _ ⟨a,b,rfl⟩
  change fullScore D.w (fullDet a b)≤_
  have h:=valid D P (atom a b) (atom_mem a b)
  rw[score_atom] at h
  rw[det_fullScore];exact h
theorem full_tight (D:Shape X Y V)(a:X→C)(b:Y→C)(t:loss D.w a b=1):
    fullDet a b∈fullFace D.w C:=by
  refine ⟨fullDet_mem _ _,?_⟩
  rw[det_fullScore,score_loss D.signs,t,bound];norm_num
def fullUnit (x:X)(y:Y)(u v:C):Beh X Y C:=by
  classical exact fun i j a b=>if i=x∧j=y∧a=u∧b=v then 1 else 0
omit [Fintype C] in
theorem full_det_expand (a:X→C)(b:Y→C):
    fullDet a b=∑x,∑y,fullUnit x y (a x) (b y):=by
  classical funext i j u v
  simp only[Finset.sum_apply]
  symm
  rw[Finset.sum_eq_single i]
  · rw[Finset.sum_eq_single j]
    · classical
      change (if i=i∧j=j∧u=a i∧v=b j then (1:ℝ) else 0)=(if u=a i∧v=b j then 1 else 0)
      by_cases z:u=a i∧v=b j
      · have h:i=i∧j=j∧u=a i∧v=b j:=⟨rfl,rfl,z⟩
        rw[ite_eq_left h,ite_eq_left z]
      · have h:¬(i=i∧j=j∧u=a i∧v=b j):=fun h=>z h.2.2
        rw[ite_eq_right h,ite_eq_right z]
    · intro y _ ne; simp[fullUnit,ne.symm]
    · simp
  · intro x _ ne
    apply Finset.sum_eq_zero
    intro y _; simp[fullUnit,ne.symm]
  · simp
def coeffForm (L:Module.Dual ℝ (Beh X Y C)):OrdForm X Y C:=
  ⟨0,fun _ _=>0,fun _ _=>0,fun x y u v=>L (fullUnit x y u v)⟩
omit [Fintype C] in
theorem dual_det (L:Module.Dual ℝ (Beh X Y C))(a:X→C)(b:Y→C):
    L (fullDet a b)=(coeffForm L).eval a b:=by
  rw[full_det_expand]
  simp[coeffForm,OrdForm.eval]
theorem full_face_ker (w:Table X Y):vectorSpan ℝ (fullFace w C)≤LinearMap.ker (fullScore (C:=C) w):=by
  rw[vectorSpan_def]
  apply Submodule.span_le.mpr
  rintro _ ⟨p,hp,q,hq,rfl⟩
  change fullScore w (p-q)=0
  rw[map_sub,hp.2,hq.2,sub_self]
theorem full_proper (D:Shape X Y V)(pal:∃a b c:C,a≠b∧a≠c∧b≠c)(nz:∃p:X×Y,D.w p≠0):
    vectorSpan ℝ (fullFace D.w C)<vectorSpan ℝ (fullBody X Y C):=by
  classical
  obtain ⟨a,b,c,ab,ac,bc⟩:=pal
  obtain ⟨⟨x,y⟩,nz⟩:=nz
  let A:X→C:=fun _=>a
  let B:Y→C:=fun _=>b
  let A':X→C:=patch A x c
  let B':Y→C:=patch B y c
  have zero:atom A B=0:=by funext p;simp[atom,A,B,ab]
  have one:atom A' B'=cell (x,y):=by
    funext p;rcases p with ⟨i,j⟩
    by_cases h:i=x<;>by_cases k:j=y<;>simp[atom,cell,A',B',patch,h,k,A,B,ab,ac,ac.symm,bc,bc.symm]
  refine lt_of_le_of_ne (vectorSpan_mono ℝ (fun _ h=>h.1)) ?_
  intro e
  have u:fullDet A' B'-fullDet A B∈vectorSpan ℝ (fullBody X Y C):=
    vsub_mem_vectorSpan ℝ (fullDet_mem _ _) (fullDet_mem _ _)
  have v:=full_face_ker (C:=C) D.w (e.symm ▸ u)
  change fullScore D.w (fullDet A' B'-fullDet A B)=0 at v
  rw[map_sub,show fullScore D.w (fullDet A' B')=scoreMap (realW D.w) (atom A' B') by rw[det_fullScore,score_atom],
     show fullScore D.w (fullDet A B)=scoreMap (realW D.w) (atom A B) by rw[det_fullScore,score_atom],
     zero,one,map_zero,sub_zero,score_cell] at v
  change (D.w (x,y):ℝ)=0 at v
  exact nz (by exact_mod_cast v)
theorem full_normal_space (D:Shape X Y V)(T:∃a:X→C,∃b:Y→C,loss D.w a b=1)
    (N:ordinaryNormal (C:=C) D.w):
    (vectorSpan ℝ (fullFace D.w C)).dualAnnihilator≤
    (vectorSpan ℝ (fullBody X Y C)).dualAnnihilator⊔Submodule.span ℝ {fullScore (C:=C) D.w}:=by
  classical
  intro L hL
  have vanish:∀z∈vectorSpan ℝ (fullFace D.w C),L z=0:=(Submodule.mem_dualAnnihilator L).mp hL
  obtain ⟨a0,b0,t0⟩:=T
  let p0:=fullDet a0 b0
  have const(a:X→C)(b:Y→C)(t:loss D.w a b=1):(coeffForm L).eval a b=L p0:=by
    rw[←dual_det]
    apply sub_eq_zero.mp;rw[←map_sub]
    exact vanish _ (vsub_mem_vectorSpan ℝ (full_tight D a b t) (full_tight D a0 b0 t0))
  obtain ⟨t,k,H⟩:=N _ _ const
  let g:=L-t•fullScore (C:=C) D.w
  have evalDet(a:X→C)(b:Y→C):g (fullDet a b)=k:=by
    change L (fullDet a b)-t*fullScore D.w (fullDet a b)=k
    rw[dual_det,det_fullScore,H];ring
  have hg:∀p∈fullBody X Y C,g p=k:=by
    apply convexHull_min _ (convex_hyperplane g.isLinear k)
    rintro _ ⟨a,b,rfl⟩;exact evalDet a b
  have mem:g∈(vectorSpan ℝ (fullBody X Y C)).dualAnnihilator:=by
    apply (Submodule.mem_dualAnnihilator _).mpr
    have sub:vectorSpan ℝ (fullBody X Y C)≤LinearMap.ker g:=by
      rw[vectorSpan_def]
      apply Submodule.span_le.mpr
      rintro _ ⟨p,hp,q,hq,rfl⟩
      change g (p-q)=0
      rw[map_sub,hg p hp,hg q hq,sub_self]
    exact fun z hz=>sub hz
  apply Submodule.mem_sup.mpr
  refine ⟨g,mem,t•fullScore D.w,Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)),?_⟩
  unfold g;abel
/-- The ordinary full local polytope has exactly a codimension-one exposed
face whenever the lifted normal criterion holds. -/
theorem full_face_dim (D:Shape X Y V)(T:∃a:X→C,∃b:Y→C,loss D.w a b=1)
    (N:ordinaryNormal (C:=C) D.w)(pal:∃a b c:C,a≠b∧a≠c∧b≠c)
    (nz:∃p:X×Y,D.w p≠0):
    Module.finrank ℝ (vectorSpan ℝ (fullFace D.w C))+1=
      Module.finrank ℝ (vectorSpan ℝ (fullBody X Y C)):=by
  classical
  let U:=vectorSpan ℝ (fullBody X Y C)
  let V':=vectorSpan ℝ (fullFace D.w C)
  let L:=Submodule.span ℝ {fullScore (C:=C) D.w}
  have ud:=Subspace.finrank_add_finrank_dualAnnihilator_eq U
  have vd:=Subspace.finrank_add_finrank_dualAnnihilator_eq V'
  have lt:Module.finrank ℝ V'<Module.finrank ℝ U:=Submodule.finrank_lt_finrank_of_lt (full_proper D pal nz)
  have a:=Submodule.finrank_mono (full_normal_space D T N)
  have b:=Submodule.finrank_sup_add_finrank_inf_eq U.dualAnnihilator L
  have c:Module.finrank ℝ L≤1:=by
    unfold L
    exact le_trans (finrank_span_le_card _) (by simp)
  change Module.finrank ℝ V'.dualAnnihilator≤Module.finrank ℝ (U.dualAnnihilator⊔L : Submodule ℝ (Module.Dual ℝ (Beh X Y C))) at a
  have sup_le:Module.finrank ℝ (U.dualAnnihilator⊔L : Submodule ℝ (Module.Dual ℝ (Beh X Y C)))≤
      Module.finrank ℝ U.dualAnnihilator+Module.finrank ℝ L:=by
    calc
      _≤Module.finrank ℝ (U.dualAnnihilator⊔L : Submodule ℝ (Module.Dual ℝ (Beh X Y C)))+
          Module.finrank ℝ (U.dualAnnihilator⊓L : Submodule ℝ (Module.Dual ℝ (Beh X Y C))):=Nat.le_add_right _ _
      _=_:=b
  have d:Module.finrank ℝ V'.dualAnnihilator≤Module.finrank ℝ U.dualAnnihilator+1:=
    a.trans (sup_le.trans (Nat.add_le_add_left c _))
  change Module.finrank ℝ V'+1=Module.finrank ℝ U
  omega
def stageLabel:(n:ℕ)→Iter O n
  | 0 =>(0:O)
  | n+1 =>some (stageLabel n)
theorem stage_ordinary_dims(n:ℕ):
    Module.finrank ℝ (vectorSpan ℝ (fullBody (Iter I n) (Iter I n) (Iter O n)))+1=
      (1+(10+n)*(3+n))^2∧
    Module.finrank ℝ (vectorSpan ℝ (fullFace (stage n).w (Iter O n)))+2=
      (1+(10+n)*(3+n))^2:=by
  have a:=fullBody_dim (stageLabel n) (baseInput n) (baseInput n)
  rw[iter_card,iter_card,show Fintype.card I=10 by simp,show Fintype.card O=4 by simp,
     show 4+n-1=3+n by omega,←pow_two] at a
  have b:=full_face_dim (stage n) (stage_tight n) (stage_ordinary_normal n) (stage_palette n) (stage_nz n)
  exact ⟨a,by omega⟩
theorem infinite_ordinary_facets (n:ℕ):
    Module.finrank ℝ (vectorSpan ℝ (fullBody (Iter I n) (Iter I n) (Iter O n)))+1=
      (1+(10+n)*(3+n))^2∧
    Module.finrank ℝ (vectorSpan ℝ (fullFace (stage n).w (Iter O n)))+2=
      (1+(10+n)*(3+n))^2∧
    IsGreatest (fullScore (C:=Iter O n) (stage n).w '' fullBody (Iter I n) (Iter I n) (Iter O n)) (5+n:ℝ) ∧
    ququart (stageP n)∧noSignal (stageP n)∧
    fullScore (stage n).w (stageP n)=6+n∧
    ∀P:Set (Beh (Iter I n) (Iter I n) (Iter O n)),stageP n∈P→(∀p∈P,normalised p)→
       IsGreatest (fullScore (stage n).w '' P) (6+n:ℝ):=by
  refine ⟨(stage_ordinary_dims n).1,(stage_ordinary_dims n).2,?_,stage_ququart n,stage_ns n,stage_score n,?_⟩
  · obtain ⟨a,b,t⟩:=stage_tight n
    have tight:=full_tight (stage n) a b t
    have eq:bound (stage n).w=5+n:=by unfold bound;rw[stage_count];push_cast;ring
    refine ⟨⟨fullDet a b,tight.1,tight.2.trans eq⟩,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    rw[←eq];exact full_valid (stage n) (stageSeeds n).bad p hp
  · exact stage_model_max n
#print axioms stage_ordinary_dims
#print axioms infinite_ordinary_facets
end
end InfiniteEquality

