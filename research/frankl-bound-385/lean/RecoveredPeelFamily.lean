import RecoveredCoreContradiction
import RecoveredPeel
import RecoveredNativeFixedOffers
import RecoveredProbeRank
open Real Set MeasureTheory
open scoped BigOperators Interval
noncomputable section
set_option maxHeartbeats 3300000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace FranklRecovery.Features
open Rank Scalar FranklEntropy Native Verified

theorem covered_read_injective {V:Type}[Fintype V]{n N:ℕ}{a:V→Fin n→Bool}{b:V→Fin N→Bool}
    (C:Covers a b)(h:Function.Injective a):Function.Injective b:=by
  intro v w hv
  apply h
  funext i
  obtain ⟨j,hj⟩:=C i
  exact (hj v).trans ((congrFun hv j).trans (hj w).symm)

theorem finite_family_not_all_absent {V:Type}[Fintype V][Nonempty V]{N:ℕ}
    (read:V→Fin N→Bool)(hg:Function.Injective read)(join:V→V→V)
    (hj:∀v w i,read (join v w) i=(read v i||read w i))
    (hcard:1<Fintype.card V)
    (hS:ScalarWitness)(hA:ArcWitness):
    ¬∀i:Fin N,s0-eps≤(push (uniformLaw V) (bit read i)).mass false:=by
  intro hf
  let P:=uniformLaw V
  obtain ⟨n,r,a,b,ha,hb,hcore,htail⟩:=peel_exists N P read z0
  let g:=fullOrder a b (Equiv.refl _)
  have hg':Function.Injective g:=covered_read_injective hb hg
  have aE(i:Fin n):∃l:Fin N,∀v,a v i=read v l:=by
    obtain ⟨l,hl⟩:=ha (i.castAdd r)
    exact ⟨l,fun v=>by simpa only [fullOrder_core,Equiv.refl_apply] using hl v⟩
  have bE(i:Fin r):∃l:Fin N,∀v,b v i=read v l:=by
    obtain ⟨l,hl⟩:=ha (i.natAdd n)
    exact ⟨l,fun v=>by simpa only [fullOrder_tail] using hl v⟩
  have aj:∀v w i,a (join v w) i=(a v i||a w i):=by
    intro v w i
    obtain ⟨l,hl⟩:=aE i
    rw [hl,hl,hl]
    exact hj v w l
  have bj:∀v w i,b (join v w) i=(b v i||b w i):=by
    intro v w i
    obtain ⟨l,hl⟩:=bE i
    rw [hl,hl,hl]
    exact hj v w l
  have af:∀i:Fin n,s0-eps≤(push P (bit a i)).mass false:=by
    intro i
    obtain ⟨l,hl⟩:=aE i
    have E:bit a i=bit read l:=funext hl
    rw [E]
    exact hf _
  have bf:∀i:Fin r,s0-eps≤(push P (bit b i)).mass false:=by
    intro i
    obtain ⟨l,hl⟩:=bE i
    have E:bit b i=bit read l:=funext hl
    rw [E]
    exact hf _
  have hC:∀σ:Equiv.Perm (Fin n),∀j:Fin n,z0≤(coreProfile P a b σ j).e:=hcore
  have hT:∀σ:Equiv.Perm (Fin n),∀j:Fin r,(tailProfile P a b σ j).e≤z0:=htail
  cases n with
  | zero =>
    exact no_empty_core a b hg' join bj hcard bf (hT _) knot_verified hA
  | succ n =>
    exact core_contradiction n a b hg' join aj bj af bf hC hT hS broad knot_verified hA (fun i=>probeDensity_monotone n P a b i)

theorem finite_family_frequency_gt {V:Type}[Fintype V][Nonempty V]{N:ℕ}
    (read:V→Fin N→Bool)(hg:Function.Injective read)(join:V→V→V)
    (hj:∀v w i,read (join v w) i=(read v i||read w i))
    (hcard:1<Fintype.card V)
    (hS:ScalarWitness)(hA:ArcWitness):
    ∃i:Fin N,(385/1000+eps:ℝ)<(push (uniformLaw V) (bit read i)).mass true:=by
  have H:=finite_family_not_all_absent read hg join hj hcard hS hA
  push Not at H
  obtain ⟨i,hi⟩:=H
  refine ⟨i,?_⟩
  have h:= (push (uniformLaw V) (bit read i)).total
  rw [Fintype.sum_bool] at h
  unfold s0 at hi
  linarith only [hi,h]

#print axioms finite_family_frequency_gt
end FranklRecovery.Features
