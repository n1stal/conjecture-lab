module
public import WeightedDiag
import Mathlib.Tactic.FieldSimp
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder
namespace PlatypusPPT
namespace General
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unnecessarySimpa false
set_option linter.unreachableTactic false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

variable {m:ℕ}
structure SplitCert (a b:Coeff m) where
  l0:ℝ
  l:Coeff m
  cross:∀i,l0*l i=a i*b i
  flagTrace:(∑i,a i*a i)+l0*l0=1
  labelTrace:∀i,b i*b i+l i*l i=1

/-- Exact complete-positive difference of the transposed physical map. -/
theorem wc_transpose_split (a b:Coeff m) (c:SplitCert a b):
    transQ.comp (wc a b)=splitPlus a b c.l0 c.l-splitMinus c.l0 c.l:=by
  have hc (i:Fin m):(c.l0:ℂ)*(c.l i:ℂ)=(a i:ℂ)*(b i:ℂ):=by exact_mod_cast c.cross i
  ext X i j
  cases i <;> cases j <;>
    simp[splitPlus,splitMinus,LinearMap.comp_apply,wc_ff,wc_if,wc_fi,wc_ij,wcDiag_ff,wcDiag_if,wcDiag_fi,wcDiag_ij,
      filter_apply,signedFilter_apply,diagAmp,zsign,Matrix.transpose_apply,eq_comm]
  · rename_i i
    rw[←hc i]
    ring
  · rename_i i
    rw[mul_comm (b i:ℂ) (a i:ℂ),←hc i]
    ring
  · split_ifs with h
    · subst_vars
      ring
    · rfl

theorem split_sum_TP (a b:Coeff m) (c:SplitCert a b):
    TP (splitPlus a b c.l0 c.l+splitMinus c.l0 c.l):=by
  intro X
  have h1 (i:Fin m):(b i:ℂ)*(b i:ℂ)+(c.l i:ℂ)*(c.l i:ℂ)=1:=by exact_mod_cast c.labelTrace i
  have h0:(∑i:Fin m,(a i:ℂ)*(a i:ℂ))+(c.l0:ℂ)*(c.l0:ℂ)=1:=by exact_mod_cast c.flagTrace
  have ht:(adMap (filter c.l0 c.l) X).trace=(c.l0:ℂ)*(c.l0:ℂ)*X none none+∑i:Fin m,(c.l i:ℂ)*(c.l i:ℂ)*X (some i) (some i):=by
    simp only[Matrix.trace,Matrix.diag,Fintype.sum_option,filter_apply,diagAmp]
    congr 1
    · ring
    · apply sum_congr rfl;intro i _;ring
  have ht':(adMap (signedFilter c.l0 c.l) X).trace=(adMap (filter c.l0 c.l) X).trace:=by
    unfold Matrix.trace Matrix.diag
    apply sum_congr rfl;intro i _
    cases i <;> simp[signedFilter_apply,filter_apply,diagAmp,zsign]
  change (wcDiag a b X+(1/2:ℂ) • adMap (filter c.l0 c.l) X+
    (1/2:ℂ) • adMap (signedFilter c.l0 c.l) X).trace=X.trace
  rw[Matrix.trace_add,Matrix.trace_add,Matrix.trace_smul,Matrix.trace_smul,ht',ht,
    wcDiag_trace,wc_trace]
  have eX:X.trace=X none none+∑i:Fin m,X (some i) (some i):=by simp[Matrix.trace,Matrix.diag,Fintype.sum_option]
  rw[eX]
  calc
    _ = ((∑i:Fin m,(a i:ℂ)*(a i:ℂ))+(c.l0:ℂ)*(c.l0:ℂ))*X none none+
        ∑i:Fin m,((b i:ℂ)*(b i:ℂ)+(c.l i:ℂ)*(c.l i:ℂ))*X (some i) (some i) := by
      simp only[add_mul,Finset.sum_add_distrib,smul_eq_mul]
      ring
    _ = _ := by simp[h0,h1]

def tau (z:Coeff m):ℝ:=1/(1+∑i,z i)
def u (z:Coeff m):Coeff m:=fun i=>tau z*z i
def v (z:Coeff m):Coeff m:=fun i=>1/(1+z i)
def tiltedA (z:Coeff m):Coeff m:=fun i=>Real.sqrt (u z i)
def tiltedB (z:Coeff m):Coeff m:=fun i=>Real.sqrt (v z i)
def tilt (z:Coeff m):QMap (Label m) (Label m):=wc (tiltedA z) (tiltedB z)

theorem tau_pos (z:Coeff m) (hz:∀i,0<z i):0<tau z:=by
  unfold tau
  exact one_div_pos.mpr (by have hh:0≤∑i:Fin m,z i:=sum_nonneg (fun i _=>(hz i).le); linarith)
theorem u_pos (z:Coeff m) (hz:∀i,0<z i) (i:Fin m):0<u z i:=mul_pos (tau_pos z hz) (hz i)
theorem v_pos (z:Coeff m) (hz:∀i,0<z i) (i:Fin m):0<v z i:=by unfold v;exact one_div_pos.mpr (by linarith[hz i])

def tilt_cert (z:Coeff m) (hz:∀i,0<z i):SplitCert (tiltedA z) (tiltedB z) :=by
  let l0:=Real.sqrt (tau z)
  have hl0:0<l0:=Real.sqrt_pos.2 (tau_pos z hz)
  let l:Coeff m:=fun i=>tiltedA z i*tiltedB z i/l0
  have ha (i:Fin m):tiltedA z i*tiltedA z i=u z i:=by
    unfold tiltedA;rw[←pow_two,Real.sq_sqrt (u_pos z hz i).le]
  have hb (i:Fin m):tiltedB z i*tiltedB z i=v z i:=by
    unfold tiltedB;rw[←pow_two,Real.sq_sqrt (v_pos z hz i).le]
  have hl:l0*l0=tau z:=by unfold l0;rw[←pow_two,Real.sq_sqrt (tau_pos z hz).le]
  refine ⟨l0,l,?_,?_,?_⟩
  · intro i;unfold l;field_simp[hl0.ne'] <;> ring
  · rw[show (∑i:Fin m,tiltedA z i*tiltedA z i)=∑i,u z i by exact sum_congr rfl fun i _=>ha i,hl]
    simp only[u,←Finset.mul_sum]
    unfold tau
    have hp:0<1+∑i:Fin m,z i:=by have hh:0≤∑i:Fin m,z i:=sum_nonneg (fun i _=>(hz i).le);linarith
    field_simp[hp.ne'] <;> ring
  · intro i
    rw[hb]
    have hh:l i*l i=u z i*v z i/tau z:=by
      unfold l
      calc
       _=(tiltedA z i*tiltedA z i)*(tiltedB z i*tiltedB z i)/(l0*l0):=by ring
       _=_:=by rw[ha,hb,hl]
    rw[hh]
    unfold u v
    field_simp[(tau_pos z hz).ne',show 1+z i≠0 by linarith[hz i]] <;> ring

#print axioms wc_transpose_split
#print axioms split_sum_TP
#print axioms tilt_cert
end
end General
end PlatypusPPT
