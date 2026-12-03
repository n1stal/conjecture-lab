module
public import OrdinaryDiagonal
public import OrdinaryExcessSeeds
public import InfiniteOrdinaryGeom
public import ExcessSolution
@[expose] public section
namespace OrdinaryExcess
open InfiniteEquality ExcessSharp
open scoped BigOperators Pointwise
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
def Iter (T:Type):ℕ→Type
  | 0=>T
  | n+1=>Option (Iter T n)
instance iterFintype (T:Type)[Fintype T] : (n:ℕ)→Fintype (Iter T n)
  | 0=>inferInstanceAs (Fintype T)
  | n+1=>
    letI:=iterFintype T n
    inferInstanceAs (Fintype (Option (Iter T n)))
theorem iter_card (T:Type)[Fintype T](n:ℕ):Fintype.card (Iter T n)=Fintype.card T+n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change Fintype.card (Option (Iter T n))=Fintype.card T+(n+1)
    rw[Fintype.card_option,ih];omega
def stage:(n:ℕ)→Shape (Iter A0 n) (Iter B0 n) (Iter (V 0) n)
  | 0=>shape 0
  | n+1=>liftShape (stage n)
theorem stageSeeds:(n:ℕ)→Seeds (stage n) (Iter L0 n)
  | 0=>baseSeeds
  | n+1=>liftSeeds (stage n) (stageSeeds n)
theorem stage_tight(n:ℕ):∃a:Iter A0 n→Iter L0 n,∃b:Iter B0 n→Iter L0 n,loss (stage n).w a b=1:=by
  induction n with
  | zero=>exact tight_exists 0
  | succ n ih=>
    obtain ⟨a,b,h⟩:=ih
    exact ⟨reserve a,reserve b,(reserve_loss (stage n) a b).trans h⟩
theorem stage_normal(n:ℕ):normalProperty (C:=Iter L0 n) (stage n).w:=by
  induction n with
  | zero=>exact full_normal 0
  | succ n ih=>exact lift_normal (stage n) (stageSeeds n) (stage_tight n) ih
theorem stage_count(n:ℕ):posCount (stage n).w=12+n:=by
  induction n with
  | zero=>exact pos_count 0
  | succ n ih=>
    change posCount (liftW (stage n))=12+(n+1)
    rw[lift_posCount,ih];omega
theorem stage_palette(n:ℕ):∃c d e:Iter L0 n,c≠d∧c≠e∧d≠e:=by
  induction n with
  | zero=>
    change ∃c d e:L0,c≠d∧c≠e∧d≠e
    exact ⟨0,1,2,by decide,by decide,by decide⟩
  | succ n ih=>
    obtain ⟨c,d,e,x,y,z⟩:=ih
    exact ⟨some c,some d,some e,fun h=>x (Option.some.inj h),fun h=>y (Option.some.inj h),fun h=>z (Option.some.inj h)⟩
theorem stage_nz(n:ℕ):∃p:Iter A0 n×Iter B0 n,(stage n).w p≠0:=by
  classical
  by_contra! h
  have z:=stage_count n
  simp[posCount,h] at z
  omega
theorem stageCardA(n:ℕ):Fintype.card (Iter A0 n)=15+n:=by
  rw[iter_card];exact congrArg (·+n) (card_X 0)
theorem stageCardB(n:ℕ):Fintype.card (Iter B0 n)=76+n:=by
  rw[iter_card];exact congrArg (·+n) (card_Y 0)
theorem stageCardC(n:ℕ):Fintype.card (Iter L0 n)=12+n:=by
  rw[iter_card];exact congrArg (·+n) (card_C 0)
theorem stage_ordinary_normal (N:ordinaryNormal (C:=L0) (w 0))(n:ℕ):ordinaryNormal (C:=Iter L0 n) (stage n).w:=by
  induction n with
  | zero=>exact N
  | succ n ih=>
    exact lift_ordinary_normal (stage n) (stageSeeds n) (stage_tight n) ih
      (by rw[stageCardC];omega) (stage_nz n)
def baseInputA:(n:ℕ)→Iter A0 n
  | 0=>Sum.inl 0
  | n+1=>some (baseInputA n)
def baseInputB:(n:ℕ)→Iter B0 n
  | 0=>Sum.inl 0
  | n+1=>some (baseInputB n)
def stageLabel:(n:ℕ)→Iter L0 n
  | 0=>(0:L0)
  | n+1=>some (stageLabel n)
theorem stage_max(n:ℕ):IsGreatest (scoreMap (realW (stage n).w) '' localBody (Iter A0 n) (Iter B0 n) (Iter L0 n)) (11+n:ℝ):=by
  have h:=local_max (stage n) (stageSeeds n).bad (stage_tight n)
  have z:bound (stage n).w=11+n:=by unfold bound;rw[stage_count];push_cast;ring
  rwa[z] at h
theorem stage_dims (n:ℕ):
    Module.finrank ℝ (vectorSpan ℝ (localBody (Iter A0 n) (Iter B0 n) (Iter L0 n)))=(15+n)*(76+n) ∧
    Module.finrank ℝ (vectorSpan ℝ (exposed (stage n).w (Iter L0 n)))+1=(15+n)*(76+n):=by
  have h:=facet_dims (stage n) (stage_tight n) (stage_normal n) (stage_palette n) (stage_nz n)
  rw[stageCardA,stageCardB] at h
  exact h
theorem stage_ordinary_dims (N:ordinaryNormal (C:=L0) (w 0))(n:ℕ):
    Module.finrank ℝ (vectorSpan ℝ (fullBody (Iter A0 n) (Iter B0 n) (Iter L0 n)))+1=
      (1+(15+n)*(11+n))*(1+(76+n)*(11+n))∧
    Module.finrank ℝ (vectorSpan ℝ (fullFace (stage n).w (Iter L0 n)))+2=
      (1+(15+n)*(11+n))*(1+(76+n)*(11+n)):=by
  have a:=fullBody_dim (stageLabel n) (baseInputA n) (baseInputB n)
  rw[stageCardA,stageCardB,stageCardC,show 12+n-1=11+n by omega] at a
  have b:=full_face_dim (stage n) (stage_tight n) (stage_ordinary_normal N n) (stage_palette n) (stage_nz n)
  exact ⟨a,by omega⟩
attribute [local irreducible] shape phys scoreMap realW diagZ
def stageP:(n:ℕ)→Beh (Iter A0 n) (Iter B0 n) (Iter L0 n)
  | 0=>phys 0
  | n+1=>pad (stageP n) (baseInputA n) (baseInputB n)
theorem stage_ns(n:ℕ):noSignal (stageP n):=by
  induction n with
  | zero=>exact phys_ns 0
  | succ n h=>exact push_ns _ _ _ _ _ h
theorem stage_ququart(n:ℕ):ququart (stageP n):=by
  induction n with
  | zero=>exact phys_ququart 0
  | succ n h=>exact pad_ququart _ _ _ h
theorem stage_score(n:ℕ):scoreMap (realW (stage n).w) (diagZ (stageP n))=12+n:=by
  induction n with
  | zero=>
    rw[show (stage 0).w=w 0 by rw[stage,shape],show stageP 0=phys 0 by rfl]
    exact phys_score 0
  | succ n h=>
    change scoreMap (realW (liftW (stage n))) (diagZ (pad (stageP n) (baseInputA n) (baseInputB n)))=_
    rw[pad_score _ _ _ _ (stage_ns n).1,h];push_cast;ring
theorem stage_model_max(n:ℕ)(S:Set (Beh (Iter A0 n) (Iter B0 n) (Iter L0 n)))
    (h:stageP n∈S)(norm:∀p∈S,normalised p):
    IsGreatest ((fun p=>scoreMap (realW (stage n).w) (diagZ p)) '' S) (12+n:ℝ):=by
  refine ⟨⟨stageP n,h,stage_score n⟩,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have u:=probability_upper (stage n) p (norm p hp)
  rw[stage_count] at u
  push_cast at u
  exact u
theorem ordinary_sharp_from (N:ordinaryNormal (C:=L0) (w 0))(n:ℕ):
    Fintype.card (Iter L0 n)=12+n ∧
    Fintype.card (Iter A0 n)=15+n ∧ Fintype.card (Iter B0 n)=76+n ∧
    min (Fintype.card (Iter A0 n)) (Fintype.card (Iter B0 n))=Fintype.card (Iter L0 n)+3 ∧
    Module.finrank ℝ (vectorSpan ℝ (localBody (Iter A0 n) (Iter B0 n) (Iter L0 n)))=(15+n)*(76+n) ∧
    Module.finrank ℝ (vectorSpan ℝ (exposed (stage n).w (Iter L0 n)))+1=(15+n)*(76+n) ∧
    Module.finrank ℝ (vectorSpan ℝ (fullBody (Iter A0 n) (Iter B0 n) (Iter L0 n)))+1=
      (1+(15+n)*(11+n))*(1+(76+n)*(11+n))∧
    Module.finrank ℝ (vectorSpan ℝ (fullFace (stage n).w (Iter L0 n)))+2=
      (1+(15+n)*(11+n))*(1+(76+n)*(11+n))∧
    IsGreatest (scoreMap (realW (stage n).w) '' localBody (Iter A0 n) (Iter B0 n) (Iter L0 n)) (11+n:ℝ) ∧
    IsGreatest (fullScore (C:=Iter L0 n) (stage n).w '' fullBody (Iter A0 n) (Iter B0 n) (Iter L0 n)) (11+n:ℝ) ∧
    ququart (stageP n)∧noSignal (stageP n)∧
    fullScore (stage n).w (stageP n)=12+n∧
    IsGreatest (fullScore (C:=Iter L0 n) (stage n).w '' {p:Beh (Iter A0 n) (Iter B0 n) (Iter L0 n)|finiteQuantum p}) (12+n:ℝ)∧
    IsGreatest (fullScore (C:=Iter L0 n) (stage n).w '' {p:Beh (Iter A0 n) (Iter B0 n) (Iter L0 n)|noSignal p}) (12+n:ℝ)∧
    IsGreatest (fullScore (C:=Iter L0 n) (stage n).w '' {p:Beh (Iter A0 n) (Iter B0 n) (Iter L0 n)|normalised p}) (12+n:ℝ)∧
    (∀S:Set (Beh (Iter A0 n) (Iter B0 n) (Iter L0 n)),stageP n∈S→(∀p∈S,normalised p)→
       IsGreatest (fullScore (stage n).w '' S) (12+n:ℝ)):=by
  refine ⟨stageCardC n,stageCardA n,stageCardB n,?_,(stage_dims n).1,(stage_dims n).2,
    (stage_ordinary_dims N n).1,(stage_ordinary_dims N n).2,stage_max n,?_,
    stage_ququart n,stage_ns n,stage_score n,?_,?_,?_,stage_model_max n⟩
  · rw[stageCardA,stageCardB,stageCardC];omega
  · obtain ⟨a,b,t⟩:=stage_tight n
    have tight:=full_tight (stage n) a b t
    have eq:bound (stage n).w=11+n:=by unfold bound;rw[stage_count];push_cast;ring
    refine ⟨⟨fullDet a b,tight.1,tight.2.trans eq⟩,?_⟩
    rintro _ ⟨p,hp,rfl⟩
    rw[←eq];exact full_valid (stage n) (stageSeeds n).bad p hp
  · exact stage_model_max _ _ ⟨(stage_ququart n).1,4,4,(stage_ququart n).2⟩ (fun _ h=>h.1)
  · exact stage_model_max _ _ (stage_ns n) (fun _ h=>h.1)
  · exact stage_model_max _ _ (stage_ns n).1 (fun _ h=>h)
#print axioms ordinary_sharp_from
end
end OrdinaryExcess
