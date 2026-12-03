module
public import InfiniteGeometry
@[expose] public section
namespace InfiniteEquality
open scoped BigOperators Pointwise
noncomputable section
set_option maxRecDepth 5000
/-- Arbitrary iteration of the one-setting/one-output extension. -/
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
def stage : (n:ℕ)→Shape (Iter I n) (Iter I n) (Iter V n)
  | 0 =>baseShape
  | n+1 =>liftShape (stage n)
theorem stageSeeds : (n:ℕ)→Seeds (stage n) (Iter O n)
  | 0 =>baseSeeds
  | n+1 =>liftSeeds (stage n) (stageSeeds n)
theorem stage_tight(n:ℕ):∃a:Iter I n→Iter O n,∃b:Iter I n→Iter O n,loss (stage n).w a b=1:=by
  induction n with
  | zero =>exact base_tight
  | succ n ih =>
    obtain ⟨a,b,h⟩:=ih
    exact ⟨reserve a,reserve b,(reserve_loss (stage n) a b).trans h⟩
theorem stage_normal(n:ℕ):normalProperty (C:=Iter O n) (stage n).w:=by
  induction n with
  | zero =>exact base_normal
  | succ n ih =>exact lift_normal (stage n) (stageSeeds n) (stage_tight n) ih
theorem stage_count(n:ℕ):posCount (stage n).w=6+n:=by
  induction n with
  | zero =>exact base_count
  | succ n ih =>
    change posCount (liftW (stage n))=6+(n+1)
    rw[lift_posCount,ih];omega
theorem stage_palette(n:ℕ):∃c d e:Iter O n,c≠d∧c≠e∧d≠e:=by
  induction n with
  | zero =>
    change ∃c d e:O,c≠d∧c≠e∧d≠e
    exact ⟨0,1,2,by decide,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨c,d,e,x,y,z⟩:=ih
    exact ⟨some c,some d,some e,fun h=>x (Option.some.inj h),fun h=>y (Option.some.inj h),fun h=>z (Option.some.inj h)⟩
theorem stage_nz(n:ℕ):∃p:Iter I n×Iter I n,(stage n).w p≠0:=by
  classical
  by_contra! h
  have z:=stage_count n
  simp[posCount,h] at z
  omega
def baseInput: (n:ℕ)→Iter I n
  | 0 =>(0:I)
  | n+1 =>some (baseInput n)
theorem stage_max(n:ℕ):IsGreatest (scoreMap (realW (stage n).w) '' localBody (Iter I n) (Iter I n) (Iter O n)) (5+n:ℝ):=by
  have h:=local_max (stage n) (stageSeeds n).bad (stage_tight n)
  have z:bound (stage n).w=5+n:=by unfold bound;rw[stage_count];push_cast;ring
  rwa[z] at h
theorem stage_dims(n:ℕ):
    Module.finrank ℝ (vectorSpan ℝ (localBody (Iter I n) (Iter I n) (Iter O n)))=(10+n)^2 ∧
    Module.finrank ℝ (vectorSpan ℝ (exposed (stage n).w (Iter O n)))+1=(10+n)^2:=by
  have h:=facet_dims (stage n) (stage_tight n) (stage_normal n) (stage_palette n) (stage_nz n)
  rw[iter_card,show Fintype.card I=10 by simp,←pow_two] at h
  exact h
#print axioms stage_dims
#print axioms stage_max
end
end InfiniteEquality
