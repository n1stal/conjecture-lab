module
public import SN2Frame
public import QubitNullRigidity
public import QubitProductFaces
public import QubitFaceSeparation

@[expose] public section
open Matrix Finset Complex PPTBoundary QubitCollar Set
open scoped Topology BigOperators ComplexConjugate ComplexOrder Matrix.Norms.Elementwise
namespace SchmidtTwo
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option maxHeartbeats 400000
variable {K A B:Type*}[Fintype K][Fintype A][Fintype B][DecidableEq K][DecidableEq A][DecidableEq B]

def mass (x:K→ℂ):ℝ:=∑i,normSq (x i)
theorem mass_nonneg (x:K→ℂ):0≤mass x:=sum_nonneg fun _ _=>normSq_nonneg _
theorem mass_pos {x:K→ℂ}(h:x≠0):0<mass x:=normsum_pos h
theorem linf_mass (x:K→ℂ):linf x x=(mass x:ℂ):=self_linf_r x
theorem mass_cont:Continuous (mass (K:=K)):=continuous_finsetSum _ fun i _=>Complex.continuous_normSq.comp (continuous_apply i)

theorem normalized_or_zero (x:K→ℂ):
    ∃u:K→ℂ,∃r:ℝ,x=(r:ℂ) •u∧((0<r∧linf u u=1)∨(r=0∧u=0)):=by
  by_cases hx:x=0
  · exact ⟨0,0,by simp [hx],Or.inr ⟨rfl,rfl⟩⟩
  let r:=Real.sqrt (mass x)
  have rp:0<r:=Real.sqrt_pos_of_pos (mass_pos hx)
  let u:K→ℂ:=((r:ℂ)⁻¹) •x
  have rn:(r:ℂ)≠0:=by exact_mod_cast rp.ne'
  have u1:linf u u=1:=by
    unfold u
    rw [linf_smul_left,linf_smul,linf_mass,←Real.sq_sqrt (mass_nonneg x),Complex.ofReal_pow,map_inv₀,Complex.conj_ofReal]
    change (r:ℂ)⁻¹*((r:ℂ)⁻¹*(r:ℂ)^2)=1
    field_simp [rn]
  exact ⟨u,r,by unfold u;rw [smul_smul,mul_inv_cancel₀ rn,one_smul],Or.inl ⟨rp,u1⟩⟩

theorem linf_zero_left(x:K→ℂ):linf 0 x=0:=by simp [linf]
theorem linf_zero_right(x:K→ℂ):linf x 0=0:=by simp [linf]
theorem linf_add_left (x y z:K→ℂ):linf (x+y) z=linf x z+linf y z:=by simp [linf,add_dotProduct]
theorem linf_tensor (a c:A→ℂ)(b d:B→ℂ):
    linf (prodVec a b) (prodVec c d)=linf a c*linf b d:=by
  simp only [linf,dotProduct,Pi.star_apply,prodVec,Complex.star_def,map_mul,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply sum_congr rfl;intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl;intro j _
  ring

/-- Two true product factors can be replaced by orthogonal unit-or-zero
Alice factors with no loss of the Bob squared norms. This is a finite
Gram--Schmidt argument, including dependent and zero factors. -/
theorem bounded_two_factors {z:A×B→ℂ}(hz:rankTwo z)(hm:mass z≤1):
    ∃a c:A→ℂ,∃b d:B→ℂ,z=prodVec a b+prodVec c d∧
      mass a≤1∧mass c≤1∧mass b≤1∧mass d≤1:=by
  obtain ⟨u,v,p,q,rfl⟩:=hz
  obtain ⟨a,r,hu,ha⟩:=normalized_or_zero u
  let α:=linf a v
  let w:=v-α •a
  have aw:linf a w=0:=by
    rcases ha with h|h
    · simp [w,α,h.2]
    · simp [w,α,h.2,linf_zero_left]
  obtain ⟨c,s,hw,hc⟩:=normalized_or_zero w
  have ac:linf a c=0:=by
    rcases hc with h|h
    · rw [hw,linf_smul] at aw
      exact (mul_eq_zero.mp aw).resolve_left (by exact_mod_cast h.1.ne')
    · simp [h.2,linf_zero_right]
  have ca:linf c a=0:=by rw [←linf_conj,ac,map_zero]
  let b: B→ℂ:=(r:ℂ) •p+α •q
  let d: B→ℂ:=(s:ℂ) •q
  have ve:v=α •a+(s:ℂ) •c:=by rw [←hw];unfold w;abel
  have eq:prodVec u p+prodVec v q=prodVec a b+prodVec c d:=by
    rw [hu,ve]
    ext i; simp [prodVec,b,d,mul_add,add_mul];ring
  have ma:mass a≤1:=by
    rcases ha with h|h
    · have e:=congrArg Complex.re h.2
      simpa [linf_mass] using e.le
    · simp [h.2,mass]
  have mc:mass c≤1:=by
    rcases hc with h|h
    · have e:=congrArg Complex.re h.2
      simpa [linf_mass] using e.le
    · simp [h.2,mass]
  have aMul:linf a a*linf b b=linf b b:=by
    rcases ha with h|h
    · rw [h.2,one_mul]
    · have b0:b=0:=by simp [b,α,h.1,h.2,linf_zero_left]
      simp [b0,linf_zero_right]
  have cMul:linf c c*linf d d=linf d d:=by
    rcases hc with h|h
    · rw [h.2,one_mul]
    · have d0:d=0:=by simp [d,h.1]
      simp [d0,linf_zero_right]
  have all:mass (prodVec u p+prodVec v q)=mass b+mass d:=by
    have e:linf (prodVec u p+prodVec v q) (prodVec u p+prodVec v q)=linf b b+linf d d:=by
      rw [eq]
      simp only [linf_add_left,linf_add,linf_tensor,ac,ca,zero_mul,add_zero,zero_add,aMul,cMul]
    simp only [linf_mass,Complex.re_sum,Complex.ofReal_add] at e
    exact_mod_cast e
  rw [all] at hm
  exact ⟨a,c,b,d,eq,ma,mc,by linarith [mass_nonneg d],by linarith [mass_nonneg b]⟩

def massBall(K:Type*)[Fintype K]:Set (K→ℂ):={x|mass x≤1}
theorem massBall_compact(K:Type*)[Fintype K]:IsCompact (massBall K):=by
  classical
  apply (isCompact_closedBall (0:K→ℂ) 1).of_isClosed_subset (isClosed_Iic.preimage mass_cont)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  have h0:normSq (x i)≤1:=(single_le_sum (s:=univ) (fun j _=>normSq_nonneg (x j)) (mem_univ i)).trans hx
  rw [←Complex.sq_norm] at h0
  nlinarith only [h0,norm_nonneg (x i),sq_nonneg (‖x i‖-1)]

abbrev FourParams (A B:Type*):=(A→ℂ)×(A→ℂ)×(B→ℂ)×(B→ℂ)
def pairTensor(p:FourParams A B):A×B→ℂ:=
  prodVec p.1 p.2.2.1+prodVec p.2.1 p.2.2.2
theorem pairTensor_cont:Continuous (pairTensor (A:=A) (B:=B)):=by
  apply continuous_pi;intro i
  unfold pairTensor prodVec
  fun_prop
def params(A B:Type*)[Fintype A][Fintype B]:Set (FourParams A B):=
  (massBall A ×ˢ massBall A ×ˢ massBall B ×ˢ massBall B) ∩
    (mass ∘ pairTensor (A:=A) (B:=B)) ⁻¹' {1}
theorem params_compact:IsCompact (params A B):=
  ((massBall_compact A).prod ((massBall_compact A).prod ((massBall_compact B).prod (massBall_compact B)))).inter_right
    (isClosed_singleton.preimage (mass_cont.comp pairTensor_cont))

def unitRankTwo(A B:Type*)[Fintype A][Fintype B]:Set (A×B→ℂ):=
  {z|rankTwo z∧mass z=1}
theorem unitRankTwo_eq:unitRankTwo A B=pairTensor '' params A B:=by
  ext z
  constructor
  · rintro ⟨hr,hm⟩
    obtain ⟨a,c,b,d,eq,ha,hc,hb,hd⟩:=bounded_two_factors hr hm.le
    refine ⟨(a,c,b,d),⟨⟨ha,hc,hb,hd⟩,?_⟩,eq.symm⟩
    change mass (prodVec a b+prodVec c d)=1
    rw [←eq,hm]
  · rintro ⟨⟨a,c,b,d⟩,h,rfl⟩
    exact ⟨⟨a,c,b,d,rfl⟩,h.2⟩
theorem unitRankTwo_compact:IsCompact (unitRankTwo A B):=by
  rw [unitRankTwo_eq]
  exact params_compact.image pairTensor_cont
#print axioms unitRankTwo_compact
end
end SchmidtTwo
