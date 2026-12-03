module
public import ClarisseRankThree
public import ClarisseAzimuth

@[expose] public section
open Finset Matrix Set
open scoped BigOperators
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1500000
variable {I:Type*}[Fintype I][DecidableEq I]

def isActive (a:I→ℝ)(q:ℝ)(i:I):Prop:=∃j:I,i≠j∧q<a i*a j
abbrev Active (a:I→ℝ)(q:ℝ):= {i:I // isActive a q i}
theorem inactive_cap {a:I→ℝ}{q:ℝ}{i j:I}(hi:¬isActive a q i)(hne:i≠j):
    a i*a j≤q:=le_of_not_gt fun h=>hi ⟨j,hne,h⟩

/-- Finite weighted physical Bloch directions with every prescribed
offdiagonal population cap. -/
def blochEnvelope (a:I→ℝ)(q:ℝ):Prop:=
  ∃ N:ℕ,∃w:Fin N→ℝ,∃n:Fin N→I→Fin 3→ℝ,
    (∀s,0≤w s)∧(∑s,w s)=1∧(∀s i,unit3 (n s i))∧
      ∀i j,i≠j→a i*a j*(∑s,w s*dot3 (n s i) (n s j))≤q-a i*a j

theorem envelope_of_fintype {T:Type*}[Fintype T]{a:I→ℝ}{q:ℝ}
    (w:T→ℝ)(n:T→I→Fin 3→ℝ)(hw:∀s,0≤w s)(hw1:∑s,w s=1)
    (hn:∀s i,unit3 (n s i))
    (hc:∀i j,i≠j→a i*a j*(∑s,w s*dot3 (n s i) (n s j))≤q-a i*a j):
    blochEnvelope a q:=by
  let e:=Fintype.equivFin T
  refine ⟨Fintype.card T,w ∘ e.symm,n ∘ e.symm,fun s=>hw _,?_,fun s i=>hn _ _,?_⟩
  · change (∑s,w (e.symm s))=1
    exact (e.symm.sum_comp w).trans hw1
  · intro i j hne
    change a i*a j*(∑s,w (e.symm s)*dot3 (n (e.symm s) i) (n (e.symm s) j))≤q-a i*a j
    rw [e.symm.sum_comp (fun s=>w s*dot3 (n s i) (n s j))]
    exact hc i j hne

theorem active_sum_le {a:I→ℝ}{q:ℝ}[Fintype (Active a q)](f:I→ℝ)(hf:∀i,0≤f i):
    (∑i:Active a q,f i.val)≤∑i,f i:=by
  classical
  have e:(∑i∈univ.filter (isActive a q),f i)=∑i:Active a q,f i.val:=
    sum_subtype _ (by intro i;simp) f
  rw [←e]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _=>hf i)

/-- Extend a convex mixture of active three-dimensional correlations by
independent zero-mean azimuths on all inactive coordinates. -/
theorem extend_active_mix {a:I→ℝ}{q:ℝ}(ha:∀i,0<a i)
    (G:Matrix (Active a q) (Active a q) ℝ)
    (hG:letI:Fintype (Active a q):=Fintype.ofFinite _
        G∈convexHull ℝ (rankThreeSet (Active a q)))
    (hcap:∀i j:Active a q,i≠j→a i.val*a j.val*G i j≤q-a i.val*a j.val):
    blochEnvelope a q:=by
  classical
  letI:Fintype (Active a q):=Fintype.ofFinite _
  obtain ⟨T,hT,w,Z,hw,hw1,hZ,hZG⟩:=mem_convexHull_iff_exists_fintype.mp hG
  letI:=hT
  choose v hvunit hvg using hZ
  let C:ℝ:=(Fintype.card (I→Fin 4):ℝ)⁻¹
  have cp:0<C:=inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  let w' (p:T×(I→Fin 4)):ℝ:=w p.1*C
  let n (p:T×(I→Fin 4))(i:I):Fin 3→ℝ:=
    if hi:isActive a q i then v p.1 ⟨i,hi⟩ else azim 0 (p.2 i)
  have hn(p:T×(I→Fin 4))(i:I):unit3 (n p i):=by
    by_cases hi:isActive a q i
    · simp only [n,hi,dite_true]
      have h:=hvunit p.1 ⟨i,hi⟩
      exact (by simpa [realGram,unit3,pow_two] using h)
    · simp only [n,hi,dite_false]
      exact azim_unit 0 (by norm_num) _
  have ww:∑p,w' p=1:=by
    rw [Fintype.sum_prod_type]
    change (∑s,∑θ:I→Fin 4,w s*C)=1
    have e(s:T):(∑θ:I→Fin 4,w s*C)=w s:=by
      rw [←mul_sum]
      have hc:∑_θ:I→Fin 4,C=1:=by
        simpa [avg4,C,mul_sum] using avg4_const (I:=I) (1:ℝ)
      rw [hc,mul_one]
    simp_rw [e]
    exact hw1
  have avg_formula (i j:I):
      (∑p,w' p*dot3 (n p i) (n p j))=
        ∑s,w s*avg4 (fun θ=>dot3 (n (s,θ) i) (n (s,θ) j)):=by
    rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro s _
    change (∑θ:I→Fin 4,(w s*C)*dot3 (n (s,θ) i) (n (s,θ) j))=
      w s*(C*(∑θ:I→Fin 4,dot3 (n (s,θ) i) (n (s,θ) j)))
    rw [←mul_assoc,mul_sum]
  apply envelope_of_fintype w' n (fun p=>mul_nonneg (hw _) cp.le) ww hn
  intro i j hne
  rw [avg_formula i j]
  by_cases hi:isActive a q i <;> by_cases hj:isActive a q j
  · have he(s:T):avg4 (fun θ=>dot3 (n (s,θ) i) (n (s,θ) j))=
        dot3 (v s ⟨i,hi⟩) (v s ⟨j,hj⟩):=by
      simp only [n,hi,hj,dite_true]
      exact avg4_const _
    simp_rw [he]
    have entry:=congrArg (fun M:Matrix (Active a q) (Active a q) ℝ=>M ⟨i,hi⟩ ⟨j,hj⟩) hZG
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at entry
    simp_rw [hvg] at entry
    change (∑s,w s*dot3 (v s ⟨i,hi⟩) (v s ⟨j,hj⟩))=G ⟨i,hi⟩ ⟨j,hj⟩ at entry
    rw [entry]
    exact hcap ⟨i,hi⟩ ⟨j,hj⟩ (fun e=>hne (congrArg (fun x:Active a q=>x.val) e))
  · have e(s:T):avg4 (fun θ=>dot3 (n (s,θ) i) (n (s,θ) j))=0:=by
      simp only [n,hi,hj,dite_true,dite_false]
      rw [azim_avg_fixed,mul_zero]
    simp_rw [e,mul_zero,sum_const_zero]
    rw [mul_zero]
    exact sub_nonneg.mpr (by simpa [mul_comm] using inactive_cap hj (Ne.symm hne))
  · have e(s:T):avg4 (fun θ=>dot3 (n (s,θ) i) (n (s,θ) j))=0:=by
      simp only [n,hi,hj,dite_true,dite_false]
      simp_rw [dot3_comm (azim 0 _)]
      rw [azim_avg_fixed,mul_zero]
    simp_rw [e,mul_zero,sum_const_zero]
    rw [mul_zero]
    exact sub_nonneg.mpr (inactive_cap hi hne)
  · have e(s:T):avg4 (fun θ=>dot3 (n (s,θ) i) (n (s,θ) j))=0:=by
      simp only [n,hi,hj,dite_false]
      rw [azim_avg_dot hne,mul_zero]
    simp_rw [e,mul_zero,sum_const_zero]
    rw [mul_zero]
    exact sub_nonneg.mpr (inactive_cap hi hne)

theorem small_active_envelope {a:I→ℝ}{alpha:ℝ}
    (ha:∀i,0<a i)(hm:∑i,(a i)^2=1)(h1:1<alpha)(h14:alpha<14)
    (hf:alphaF alpha (fun i=>a i^2)=1)
    (hc:letI:Fintype (Active a (2/(14-alpha))):=Fintype.ofFinite _
        Fintype.card (Active a (2/(14-alpha)))≤9):
    blochEnvelope a (2/(14-alpha)):=by
  classical
  let q:ℝ:=2/(14-alpha)
  have hp:0<14-alpha:=by linarith
  have qp:0<q:=by dsimp [q];positivity
  let J:=Active a q
  letI:Fintype J:=Fintype.ofFinite _
  let x:J→ℝ:=fun i=>(a i.val)^2
  have hx(i:J):0<x i:=sq_pos_of_pos (ha _)
  have hmass:∑i:J,x i≤1:=by
    have e:=active_sum_le (a:=a) (q:=q) (fun i=>a i^2) (fun i=>sq_nonneg _)
    rw [hm] at e
    exact e
  have hpen:∑i:J,penalty alpha (x i)≤1:=by
    have e:=active_sum_le (a:=a) (q:=q) (fun i=>penalty alpha (a i^2)) (fun i=>penalty_nonneg h1 (sq_nonneg _))
    rw [penalty_sum h1 (fun i=>sq_nonneg (a i)) hm hf] at e
    exact e
  obtain ⟨c,hcval,hcb⟩:=capBudget_exists h1 h14 hx hmass hpen
  have c1:1<c:=by rcases hcval with h|h <;> rw [h] <;> norm_num
  have c2:c≤2:=by rcases hcval with h|h <;> rw [h] <;> norm_num
  let G:=corrMatrix q c x
  have hpsd:G.PosSemidef:=corrMatrix_psd qp c1 c2 hx hcb
  have hdiag(i:J):G i i=1:=corrMatrix_diag _ _ _ _
  have hG:G∈convexHull ℝ (rankThreeSet J):=realPSD_rankThree hc hpsd hdiag
  apply extend_active_mix ha G hG
  intro i j hne
  exact corrMatrix_cap qp (by linarith) (fun (i:J)=>ha i.val) hne

#print axioms small_active_envelope
end
end ClarisseK2

