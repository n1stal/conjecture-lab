module
public import MomentGroupedSupport
public import MomentMinimalSupport

@[expose] public section
open Finset Polynomial
open scoped BigOperators
namespace WangMomentSharp
noncomputable section
variable {I:Type*}[Fintype I][DecidableEq I]

def liftedVelocity (x:I→ℝ)(v:SquareIndex x→ℝ)(i:I):ℝ:=
  if hx:x i≠0 then v (squareIndex x i hx) else 0

theorem grouped_velocity_sum (x:I→ℝ)
    (heq:∀i j,x i≠0 → x j≠0 → x i^2=x j^2 → x i=x j)
    (v:SquareIndex x→ℝ)(F:ℝ→ℝ→ℝ)(hF:∀z,F z 0=0):
    ∑i,F (x i) (liftedVelocity x v i)=
      ∑j,(squareMult x j:ℝ)*F (squareRep x j) (v j):=by
  have he(i:I):F (x i) (liftedVelocity x v i)=
      if hx:x i≠0 then F (squareRep x (squareIndex x i hx)) (v (squareIndex x i hx)) else 0:=by
    unfold liftedVelocity
    by_cases h:x i≠0
    · rw [dite_eq_left h,dite_eq_left h,squareIndex_value x heq i h]
    · rw [dite_eq_right h,dite_eq_right h,hF]
  simp_rw [he]
  exact square_group_sum x (fun j=>F (squareRep x j) (v j))

theorem grouped_conditions {k:ℕ}{τ:I}{x:I→ℝ}{h:ℝ[X]}
    (hk:1≤k)(hx:MomentFeasible k τ x)(hc:0<momentObjective τ x)
    (D:MomentStationaryData k τ x h)(σ:I)(hσ:x σ= -1)
    (hT:∀v:I→ℝ,freeTangent x v→(∀j:Fin k,∑i,x i^(2*j.val+2)*v i=0)→
      2*(v τ)^2≤∑i,slopeR (momentObjective τ x) h (x i)*(v i)^2)
    (hS:∀i j:I,i≠j → x i=x j → i≠τ → -1<x i → 0≤slopeR (momentObjective τ x) h (x i)):
    SupportConditions k (squareIndex x τ (by linarith [D.top]))
      (squareIndex x σ (by linarith)) (squareRep x) (squareMult x)
      (momentObjective τ x) h:=by
  let T:=squareIndex x τ (show x τ≠0 by linarith [D.top])
  let S:=squareIndex x σ (show x σ≠0 by linarith)
  let r:=squareRep x
  let m:=squareMult x
  let c:=momentObjective τ x
  have hτ0:x τ≠0:=by linarith [D.top]
  have hσ0:x σ≠0:=by linarith
  have hrt:r T=x τ:=squareIndex_value x D.distinctSquares τ hτ0
  have hrs:r S=x σ:=squareIndex_value x D.distinctSquares σ hσ0
  have hjrep (j:SquareIndex x): (r j)^2=j.val:=(squareRep_spec x j).2
  have hjne (j:SquareIndex x)(hj:j≠T):squareRepIndex x j≠τ:=by
    intro he;apply hj;apply Subtype.ext
    change j.val=x τ^2
    rw [←hjrep j]
    change (x (squareRepIndex x j))^2=x τ^2
    rw [he]
  have hrepmin (j:SquareIndex x)(hj:j≠S):r j≠ -1:=by
    intro he;apply hj;apply Subtype.ext
    change j.val=x σ^2
    rw [←hjrep j,he,hσ]
  have hinj:Function.Injective (sqNodes r):=by
    intro i j hh;apply Subtype.ext
    change (r i)^2=(r j)^2 at hh
    rwa [hjrep i,hjrep j] at hh
  change SupportConditions k T S r m c h
  refine ⟨hk,?_,?_,?_,?_,?_,hinj,?_,?_,hc,D.degree,D.zero,?_,?_,?_,?_,?_,?_⟩
  · rw [hrt]; exact D.top
  · rwa [hrs]
  · intro j;exact hx.1 _
  · intro j hj
    rw [hrt]
    exact D.uniqueTop _ (hjne j hj)
  · intro j;exact (squareRep_spec x j).1
  · exact squareMult_pos x
  · exact squareMult_at_top D
  · rw [hrt]
    exact D.topR
  · have hh:=D.minR
    rw [←squareMult_at_min D σ hσ] at hh
    rw [hrt]
    simpa [Rval] using hh
  · intro j hj hjs
    have hlt:-1<r j:=lt_of_le_of_ne (hx.1 _) (Ne.symm (hrepmin j hjs))
    have hh:=D.innerR _ (hjne j hj) hlt
    change 2*c*(r j-h.eval ((r j)^2))=0 at hh
    have hc':2*c≠0:=by positivity
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hc') |>.symm
  · intro j hj
    have H:=square_group_fun x D.distinctSquares (fun z=>z^(2*j+3)) (by simp)
    rw [hx.2.2.2 ⟨j,hj⟩] at H
    exact H.symm
  · intro v hv hM
    let V:=liftedVelocity x v
    have hVt:V τ=v T:=by unfold V liftedVelocity;rw [dite_eq_left hτ0]
    have hfree:freeTangent x V:=by
      intro i hi
      have hn:x i≠0:=by linarith
      unfold V liftedVelocity
      rw [dite_eq_left hn]
      have he:squareIndex x i hn=S:=by
        apply Subtype.ext
        change x i^2=x σ^2
        rw [hi,hσ]
      rw [he,hv]
    have hmoment(j:Fin k):∑i,x i^(2*j.val+2)*V i=0:=by
      rw [show (∑i,x i^(2*j.val+2)*V i)=∑l,(m l:ℝ)*(r l)^(2*j.val+2)*v l by
        have H:=grouped_velocity_sum x D.distinctSquares v (fun z w=>z^(2*j.val+2)*w) (by simp)
        simpa only [V,m,r,mul_assoc] using H]
      exact hM j j.isLt
    have HH:=hT V hfree hmoment
    have H:=grouped_velocity_sum x D.distinctSquares v
      (fun z w=>slopeR c h z*w^2) (by simp)
    rw [hVt,H] at HH
    simpa only [c,m,r,mul_assoc] using HH
  · intro j hj hjs hmj
    change 2≤(univ.filter fun i=>x i^2=j.val).card at hmj
    obtain ⟨i,l,hi,hl,hil⟩:=Finset.one_lt_card_iff.mp (show 1<(univ.filter fun i=>x i^2=j.val).card from by omega)
    have hi':x i^2=j.val:=(Finset.mem_filter.mp hi).2
    have hl':x l^2=j.val:=(Finset.mem_filter.mp hl).2
    have hni:x i≠0:=by intro hz;rw[hz,←hjrep j] at hi';have hn:(r j)≠0:=(squareRep_spec x j).1; exact hn (by nlinarith)
    have hnl:x l≠0:=by intro hz;rw[hz,←hjrep j] at hl';have hn:(r j)≠0:=(squareRep_spec x j).1; exact hn (by nlinarith)
    have hir:x i=r j:=D.distinctSquares i _ hni (squareRep_spec x j).1 (hi'.trans (hjrep j).symm)
    have hlr:x l=r j:=D.distinctSquares l _ hnl (squareRep_spec x j).1 (hl'.trans (hjrep j).symm)
    have hiT:i≠τ:=by
      intro he;subst i
      apply hj;apply Subtype.ext
      exact hi'.symm
    have hlt:-1<x i:=by rw [hir];exact lt_of_le_of_ne (hx.1 _) (Ne.symm (hrepmin j hjs))
    rw [←hir]
    exact hS i l hil (hir.trans hlr.symm) hiT hlt

theorem actual_minimal_support {k:ℕ}{τ:I}{x:I→ℝ}{h:ℝ[X]}
    (hk:1≤k)(hx:MomentFeasible k τ x)(hc:0<momentObjective τ x)
    (D:MomentStationaryData k τ x h)
    (hT:∀v:I→ℝ,freeTangent x v→(∀j:Fin k,∑i,x i^(2*j.val+2)*v i=0)→
      2*(v τ)^2≤∑i,slopeR (momentObjective τ x) h (x i)*(v i)^2)
    (hS:∀i j:I,i≠j → x i=x j → i≠τ → -1<x i → 0≤slopeR (momentObjective τ x) h (x i)):
    (nonzeroSquares x).card=k+1:=by
  obtain ⟨σ,hσ⟩:=hx.2.1
  have H:=grouped_conditions hk hx hc D σ hσ hT hS
  simpa using minimal_support H

#print axioms actual_minimal_support
end
end WangMomentSharp
