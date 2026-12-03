import RecoveredPhysicalTailClosed
import RecoveredActualCut
import RecoveredBaseDominance
open Real FranklEntropy
open scoped BigOperators
noncomputable section
namespace FranklRecovery.Features
open Rank Scalar Native Verified RecoveredMask
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2200000

/-- Empty peel is impossible in any nontrivial union-closed family all of
whose original coordinates fail the desired frequency threshold. This case
does not use an asymptotic approximation to the random cut weights. -/
theorem no_empty_core {V:Type}[Fintype V][Nonempty V]{r:ℕ}
    (read:V→Fin 0→Bool)(tail:V→Fin r→Bool)
    (hg:Function.Injective (fullOrder read tail (Equiv.refl _)))(join:V→V→V)
    (htj:∀u v i,tail (join u v) i=(tail u i||tail v i))
    (hcard:1<Fintype.card V)
    (hs:∀j:Fin r,s0-eps≤(push (uniformLaw V) (bit tail j)).mass false)
    (hlow:∀j:Fin r,(tailProfile (uniformLaw V) read tail (Equiv.refl _) j).e≤z0)
    (hT:∀s t:ℝ,0≤s→s≤1→0≤t→t≤1→Q*T s*T t≤q*binEntropy (adaptiveZero DKnot s t))
    (hA:∀s t:ℝ,0≤s→s≤1→0≤t→t≤1→entropyDefect s t+amp s*amp t-1/1250≤q*binEntropy (adaptiveZero DArc s t)):
    False:=by
  classical
  let σ:Equiv.Perm (Fin 0):=Equiv.refl _
  let g:=fullOrder read tail σ
  let P:=uniformLaw V
  let X:=tailProfile P read tail σ
  let G:=∑i:Fin (0+r),nativeGlobal (push P g) coreIndicator i
  let L:=localMaskScore P read tail DBase DArc (1/2) 0 0 (maskAt 0 0 σ) σ
  have hj:∀u v i,read (join u v) i=(read u i||read v i):=fun _ _ i=>Fin.elim0 i
  have hjoin:=fullOrder_join read tail join hj htj σ
  have GB:=global_profile_budget g hg join hjoin (fun i:Fin (0+r)=>coreIndicator i)
    DBase DKnot DArc (1/1250) (by norm_num) baseline hT hA
  have GB':G≤0:=by simpa only [card_coreIndicator,Nat.cast_zero,mul_zero,G,g,P] using GB
  have LB:=actual_random_cut read tail hg join hj htj DBase DArc (1/1250) (1/2) 0 0
    (by norm_num) (by norm_num) (by norm_num) native_base_dom hA
  have mass00(t:ℝ):mass 0 0 t=1:=by simpa using mass_sum 0 t
  have rEq:(1:Equiv.Perm (Fin 0))=Equiv.refl _:=Subsingleton.elim _ _
  have LB':L≤0:=by
    simpa [L,P,σ,Fin.sum_univ_one,mass00,sum_zero_perms,rEq] using LB
  have Tlo:=actual_mask_tail P read tail 0 (by omega) σ hs hlow
  have M:=actual_mask_lower P read tail 0 (by omega) σ (1/2) 0 0 (by norm_num) (by norm_num) (by norm_num) Tlo
  have MH:(∑j:Fin r,(X j).e/25000)≤G+L:=by
    simpa [G,L,X,g,P,Rank.freshSum] using M
  have pos:0<H (push P g):=by
    rw [H_push_inj _ hg,H_uniformLaw]
    apply log_pos;exact_mod_cast hcard
  have eq:(∑j:Fin r,(X j).e)=H (push P g):=by
    have e:=sum_nativeH (push P g)
    rw [Fin.sum_univ_add] at e
    simpa [X,tailProfile,g,P] using e
  rw [←Finset.sum_div,eq] at MH
  linarith only [MH,pos,GB',LB']

#print axioms native_base_dom
#print axioms no_empty_core
end FranklRecovery.Features

