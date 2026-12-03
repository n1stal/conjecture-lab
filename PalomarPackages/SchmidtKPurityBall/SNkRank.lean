module
public import SN2Rank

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
set_option maxHeartbeats 800000
variable {A B K:Type*}[Fintype A][Fintype B][Fintype K][DecidableEq A][DecidableEq B][DecidableEq K]

/-- Literal Schmidt rank at most k, with k (possibly zero) genuine
physical product tensors, allowing zero terms. -/
def rankK(k:ℕ)(z:A×B→ℂ):Prop:=
  ∃a:Fin k→A→ℂ,∃b:Fin k→B→ℂ,z=∑i,prodVec (a i) (b i)
theorem rankK_zero (k:ℕ):rankK k (0:A×B→ℂ):=by
  refine ⟨fun _=>0,fun _=>0,?_⟩
  ext p;simp [prodVec]
theorem rankK_smul (k:ℕ)(c:ℂ){z:A×B→ℂ}(h:rankK k z):rankK k (c •z):=by
  obtain ⟨a,b,rfl⟩:=h
  refine ⟨fun i=>c •a i,b,?_⟩
  rw [smul_sum]
  apply sum_congr rfl;intro i _
  ext p;simp [prodVec,mul_assoc]
theorem rankK_succ {k:ℕ}{z:A×B→ℂ}(h:rankK k z):rankK (k+1) z:=by
  obtain ⟨a,b,h⟩:=h
  refine ⟨Fin.cons 0 a,Fin.cons 0 b,?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [show prodVec (0:A→ℂ) (0:B→ℂ)=0 by ext p;simp [prodVec],zero_add]
  exact h
theorem rankK_mono {k l:ℕ}{z:A×B→ℂ}(hkl:k≤l)(h:rankK k z):rankK l z:=by
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le hkl
  induction d with
  | zero=>exact h
  | succ d ih=>exact rankK_succ (ih (by omega))
theorem rankK_prod (k:ℕ)(hk:1≤k)(a:A→ℂ)(b:B→ℂ):rankK k (prodVec a b):=by
  apply rankK_mono hk
  refine ⟨fun _=>a,fun _=>b,?_⟩
  simp [Fin.sum_univ_one]
theorem rankTwo_rankK {k:ℕ}(hk:2≤k){z:A×B→ℂ}(h:rankTwo z):rankK k z:=by
  obtain ⟨a,c,b,d,h⟩:=h
  apply rankK_mono hk
  refine ⟨![a,c],![b,d],?_⟩
  simpa [Fin.sum_univ_two] using h
theorem rankK_two {z:A×B→ℂ}:rankK 2 z↔rankTwo z:=by
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a 0,a 1,b 0,b 1,by simpa [Fin.sum_univ_two] using h⟩
  · exact rankTwo_rankK le_rfl
theorem rankK_fintype (k:ℕ){I:Type*}[Fintype I](hk:Fintype.card I≤k)
    (a:I→A→ℂ)(b:I→B→ℂ):rankK k (∑i,prodVec (a i) (b i)):=by
  apply rankK_mono hk
  let e:=Fintype.equivFin I
  refine ⟨a ∘ e.symm,b ∘ e.symm,?_⟩
  simpa only [Function.comp_apply,Equiv.symm_apply_apply] using e.sum_comp (fun j=>prodVec (a (e.symm j)) (b (e.symm j)))

theorem prod_add_l (a c:A→ℂ)(b:B→ℂ):prodVec (a+c) b=prodVec a b+prodVec c b:=by ext p;simp [prodVec,add_mul]
theorem prod_add_r (a:A→ℂ)(b d:B→ℂ):prodVec a (b+d)=prodVec a b+prodVec a d:=by ext p;simp [prodVec,mul_add]
theorem prod_smul_swap (c:ℂ)(a:A→ℂ)(b:B→ℂ):prodVec (c •a) b=prodVec a (c •b):=by ext p;simp [prodVec,mul_assoc,mul_left_comm]
theorem prod_sum_r {I:Type*}[Fintype I](a:A→ℂ)(b:I→B→ℂ):prodVec a (∑i,b i)=∑i,prodVec a (b i):=by
  ext p;simp [prodVec,Finset.mul_sum]
def innerMap(u:K→ℂ):(K→ℂ)→ₗ[ℂ]ℂ where
  toFun:=linf u
  map_add' _ _:=linf_add _ _ _
  map_smul' c x:=by simp [linf_smul,smul_eq_mul]

/-- Finite Gram--Schmidt applied to a tensor decomposition. The resulting
Alice factors are pairwise orthogonal, unit or zero, the Bob factor at a
zero Alice slot also vanishes, and the construction preserves membership
in every complex linear subspace containing the original Alice factors. -/
theorem orthogonal_prod_decomp (k:ℕ)(a:Fin k→A→ℂ)(b:Fin k→B→ℂ):
    ∃u:Fin k→A→ℂ,∃v:Fin k→B→ℂ,
      (∑i,prodVec (a i) (b i))=∑i,prodVec (u i) (v i) ∧
      (∀i,linf (u i) (u i)=1∨(u i=0∧v i=0)) ∧
      (∀i j,i≠j→linf (u i) (u j)=0) ∧
      ∀L:Submodule ℂ (A→ℂ),(∀i,a i∈L)→∀i,u i∈L:=by
  induction k with
  | zero =>
    refine ⟨Fin.elim0,Fin.elim0,by simp,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,fun L _ i=>Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨u0,r,hu,hun⟩:=normalized_or_zero (a 0)
    let α(i:Fin k):ℂ:=linf u0 (a i.succ)
    let w(i:Fin k):A→ℂ:=a i.succ-α i •u0
    have uMem(L:Submodule ℂ (A→ℂ))(h:a 0∈L):u0∈L:=by
      rcases hun with h1|h1
      · have rn:(r:ℂ)≠0:=by exact_mod_cast h1.1.ne'
        have e:u0=(r:ℂ)⁻¹ •a 0:=by rw [hu,smul_smul,inv_mul_cancel₀ rn,one_smul]
        rw [e]
        exact L.smul_mem _ h
      · rw [h1.2];exact L.zero_mem
    have wu(i:Fin k):linf u0 (w i)=0:=by
      rcases hun with h|h
      · simp [w,α,h.2]
      · simp [w,α,h.2,linf_zero_left]
    obtain ⟨u,v,he,hn,ho,mem⟩:=ih w (fun i=>b i.succ)
    let O:Submodule ℂ (A→ℂ):=(innerMap u0).ker
    have ort(i:Fin k):linf u0 (u i)=0:=mem O (fun j=>wu j) i
    have tor(i:Fin k):linf (u i) u0=0:=by rw [←linf_conj,ort,map_zero]
    let v0:B→ℂ:=(r:ℂ) •b 0+∑i,α i •b i.succ
    have tailEq:(∑i:Fin k,prodVec (a i.succ) (b i.succ))=
        (∑i:Fin k,prodVec (w i) (b i.succ))+prodVec u0 (∑i:Fin k,α i •b i.succ):=by
      have eq(i:Fin k):a i.succ=w i+α i •u0:=by unfold w;abel
      calc
        _=∑i:Fin k,(prodVec (w i) (b i.succ)+prodVec u0 (α i •b i.succ)):=by
          apply sum_congr rfl;intro i _
          rw [eq i,prod_add_l,prod_smul_swap]
        _=_:=by rw [sum_add_distrib,prod_sum_r]
    have headEq:prodVec (a 0) (b 0)=prodVec u0 ((r:ℂ) •b 0):=by rw [hu,prod_smul_swap]
    refine ⟨Fin.cons u0 u,Fin.cons v0 v,?_,?_,?_,?_⟩
    · rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      rw [headEq,tailEq,he]
      unfold v0
      rw [prod_add_r]
      abel
    · intro i
      refine Fin.cases ?_ (fun j=>?_) i
      · simp only [Fin.cons_zero]
        rcases hun with h|h
        · exact Or.inl h.2
        · exact Or.inr ⟨h.2,by simp [v0,α,h.1,h.2,linf_zero_left]⟩
      · simpa only [Fin.cons_succ] using hn j
    · intro i j
      refine Fin.cases ?_ (fun i'=>?_) i <;> refine Fin.cases ?_ (fun j'=>?_) j
      · intro ne;exact (ne rfl).elim
      · intro _;simpa only [Fin.cons_zero,Fin.cons_succ] using ort j'
      · intro _;simpa only [Fin.cons_zero,Fin.cons_succ] using tor i'
      · intro ne
        simp only [Fin.cons_succ]
        apply ho
        intro e;apply ne;rw [e]
    · intro L h i
      have um:u0∈L:=uMem L (h 0)
      refine Fin.cases ?_ (fun j=>?_) i
      · simpa only [Fin.cons_zero] using um
      · simp only [Fin.cons_succ]
        apply mem L _ j
        intro j
        exact L.sub_mem (h j.succ) (L.smul_mem _ um)

theorem linf_sum_left {I:Type*}[Fintype I](u:I→K→ℂ)(v:K→ℂ):
    linf (∑i,u i) v=∑i,linf (u i) v:=by
  classical
  let s:Finset I:=univ
  change linf (∑i∈s,u i) v=∑i∈s,linf (u i) v
  induction s using Finset.induction_on with
  | empty=>simp [linf_zero_left]
  | insert i s hi ih=>rw [sum_insert hi,sum_insert hi,linf_add_left,ih]
theorem linf_sum_right {I:Type*}[Fintype I](u:K→ℂ)(v:I→K→ℂ):
    linf u (∑i,v i)=∑i,linf u (v i):=by
  classical
  let s:Finset I:=univ
  change linf u (∑i∈s,v i)=∑i∈s,linf u (v i)
  induction s using Finset.induction_on with
  | empty=>simp [linf_zero_right]
  | insert i s hi ih=>rw [sum_insert hi,sum_insert hi,linf_add,ih]

theorem mass_orthogonal_sum (k:ℕ)(u:Fin k→A→ℂ)(v:Fin k→B→ℂ)
    (hn:∀i,linf (u i) (u i)=1∨(u i=0∧v i=0))
    (ho:∀i j,i≠j→linf (u i) (u j)=0):
    mass (∑i,prodVec (u i) (v i))=∑i,mass (v i):=by
  have ei:linf (∑i,prodVec (u i) (v i)) (∑i,prodVec (u i) (v i))=
      ∑i,linf (v i) (v i):=by
    rw [linf_sum_left]
    apply sum_congr rfl;intro i _
    rw [linf_sum_right]
    simp_rw [linf_tensor]
    rw [Finset.sum_eq_single i]
    · rcases hn i with h|h
      · rw [h,one_mul]
      · simp [h.2,linf_zero_right]
    · intro j _ hne
      rw [ho i j hne.symm,zero_mul]
    · simp
  simp only [linf_mass] at ei
  exact_mod_cast ei

theorem bounded_rankK {k:ℕ}{z:A×B→ℂ}(hz:rankK k z)(hm:mass z≤1):
    ∃a:Fin k→A→ℂ,∃b:Fin k→B→ℂ,z=∑i,prodVec (a i) (b i)∧
      (∀i,mass (a i)≤1)∧(∀i,mass (b i)≤1):=by
  obtain ⟨a,b,rfl⟩:=hz
  obtain ⟨u,v,he,hn,ho,_⟩:=orthogonal_prod_decomp k a b
  rw [he,mass_orthogonal_sum k u v hn ho] at hm
  refine ⟨u,v,he,?_,?_⟩
  · intro i
    rcases hn i with h|h
    · rw [linf_mass] at h;exact (by exact_mod_cast h :mass (u i)=1).le
    · simp [h.1,mass]
  · intro i
    exact (single_le_sum (fun j _=>mass_nonneg (v j)) (mem_univ i)).trans hm
abbrev Kparams(k:ℕ)(A B:Type*):=(Fin k→A→ℂ)×(Fin k→B→ℂ)
def kTensor(k:ℕ)(p:Kparams k A B):A×B→ℂ:=∑i,prodVec (p.1 i) (p.2 i)
theorem kTensor_cont(k:ℕ):Continuous (kTensor (A:=A) (B:=B) k):=by
  unfold kTensor
  apply continuous_finsetSum
  intro i _
  apply continuous_pi
  intro ij
  unfold prodVec
  fun_prop
def kParamSet(k:ℕ)(A B:Type*)[Fintype A][Fintype B]:Set (Kparams k A B):=
  (Set.pi Set.univ (fun _=>massBall A) ×ˢ Set.pi Set.univ (fun _=>massBall B)) ∩
    (mass ∘ kTensor (A:=A) (B:=B) k) ⁻¹' {1}
theorem kParamSet_compact(k:ℕ):IsCompact (kParamSet k A B):=
  ((isCompact_univ_pi (fun _:Fin k=>massBall_compact A)).prod
    (isCompact_univ_pi (fun _:Fin k=>massBall_compact B))).inter_right
      (isClosed_singleton.preimage (mass_cont.comp (kTensor_cont k)))
def unitRankK(k:ℕ)(A B:Type*)[Fintype A][Fintype B]:Set (A×B→ℂ):=
  {z|rankK k z∧mass z=1}
theorem unitRankK_eq(k:ℕ):unitRankK k A B=(kTensor k) '' kParamSet k A B:=by
  ext z
  constructor
  · rintro ⟨hr,hm⟩
    obtain ⟨a,b,eq,ha,hb⟩:=bounded_rankK hr hm.le
    refine ⟨(a,b),⟨⟨fun i _=>ha i,fun i _=>hb i⟩,?_⟩,eq.symm⟩
    change mass (∑i,prodVec (a i) (b i))=1
    rw [←eq,hm]
  · rintro ⟨⟨a,b⟩,h,rfl⟩
    exact ⟨⟨a,b,rfl⟩,h.2⟩
theorem unitRankK_compact(k:ℕ):IsCompact (unitRankK k A B):=by
  rw [unitRankK_eq]
  exact (kParamSet_compact k).image (kTensor_cont k)
#print axioms unitRankK_compact
end
end SchmidtTwo
