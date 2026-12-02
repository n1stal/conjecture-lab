module
public import RestrictAverage
public import DoubleBases
@[expose] public section
namespace BinaryMW
open Finset Module Submodule Classical
noncomputable section

theorem product_one_sub_lower {I:Type*}[DecidableEq I](S:Finset I)(a:I→ℝ)
    (ha:∀i∈S,0≤a i)(hb:∀i∈S,a i≤1) :
    1-∑ i∈S,a i≤∏ i∈S,(1-a i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    have ha0:=ha i (Finset.mem_insert_self ..)
    have hb0:=hb i (Finset.mem_insert_self ..)
    have hA:∀j∈S,0≤a j:=fun j hj=>ha j (Finset.mem_insert_of_mem hj)
    have hB:∀j∈S,a j≤1:=fun j hj=>hb j (Finset.mem_insert_of_mem hj)
    have hs:0≤∑ j∈S,a j:=Finset.sum_nonneg hA
    have hh:=mul_le_mul_of_nonneg_left (ih hA hB) (by linarith : 0≤1-a i)
    nlinarith

theorem sum_half_geom (r:ℕ) :
    (∑i:Fin r,(2:ℝ)^i.val)=2^r-1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    rw [ih,pow_succ]
    ring

theorem independent_fraction (r:ℕ) :
    (1/4:ℝ)≤∏ i:Fin r,(1-(2:ℝ)^i.val/2^r) := by
  cases r with
  | zero => norm_num
  | succ r =>
    rw [Fin.prod_univ_castSucc]
    have hp:0<(2:ℝ)^r:=by positivity
    have h2 : (1-(2:ℝ)^(Fin.last r).val/2^(r+1))=1/2:=by
      simp only [Fin.val_last,pow_succ]
      field_simp; ring
    rw [h2]
    have hsum:(∑ i:Fin r,(2:ℝ)^i.val/2^(r+1))≤1/2:=by
      rw [←Finset.sum_div,sum_half_geom,pow_succ]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith
    have hprod:=product_one_sub_lower (univ:Finset (Fin r)) (fun i=>(2:ℝ)^i.val/2^(r+1))
      (fun _ _=>by positivity) (fun i _=>by
        apply (div_le_iff₀ (by positivity)).mpr
        simp only [one_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega))
    have he : (∏ i:Fin r, (1-(2:ℝ)^(Fin.castSucc i).val/2^(r+1)))≥1/2:=by
      simp only [Fin.val_castSucc]
      linarith
    linarith

theorem avg_indicator_count {X:Type*}[Fintype X](p:X→Prop) [DecidablePred p] :
    avg (fun x:X=>if p x then (1:ℝ) else 0)=Fintype.card {x // p x}/(Fintype.card X:ℝ) := by
  unfold avg
  rw [Finset.sum_ite]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 1
  exact_mod_cast (Fintype.card_of_subtype _ (by simp)).symm

theorem avg_LI_fin (r:ℕ) :
    (1/4:ℝ)≤avg (fun f:Fin r→Fin r→F=>if LinearIndependent F f then 1 else 0) := by
  classical
  rw [avg_indicator_count]
  have hN:Nat.card {f:Fin r→Fin r→F //LinearIndependent F f}=
      ∏ i:Fin r,(2^r-2^i.val):=by
    have h:=card_linearIndependent (K:=F) (V:=Fin r→F) (k:=r) (by simp [finrank_fintype_fun_eq_card])
    simpa [finrank_fintype_fun_eq_card,ZMod.card] using h
  rw [←Nat.card_eq_fintype_card,hN]
  have hcard:Fintype.card (Fin r→Fin r→F)=(2^r)^r:=by simp [ZMod.card]
  rw [hcard,Nat.cast_prod,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  have hp:0<(2:ℝ)^r:=by positivity
  have hsub:∀i:Fin r,2^i.val≤(2:ℕ)^r:=fun i=>Nat.pow_le_pow_right (by decide) (by omega)
  simp only [Nat.cast_sub (hsub _),Nat.cast_pow,Nat.cast_ofNat]
  have hpdiv : (∏i:Fin r,((2:ℝ)^r-2^i.val))/((2:ℝ)^r)^r =
      ∏i:Fin r,(1-(2:ℝ)^i.val/2^r):=by
    rw [←show (∏_i:Fin r,(2:ℝ)^r)=((2:ℝ)^r)^r by simp,←Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i _
    field_simp
  rw [hpdiv]
  exact independent_fraction r

theorem avg_LI_indexed {I:Type*}[Fintype I][DecidableEq I](r:ℕ)(hi:Fintype.card I=r) :
    (1/4:ℝ)≤avg (fun f:I→Fin r→F=>if LinearIndependent F f then 1 else 0) := by
  classical
  let e:=Fintype.equivFinOfCardEq hi
  let g:(I→Fin r→F)≃(Fin r→Fin r→F):=Equiv.arrowCongr e (Equiv.refl _)
  have he:∀f:I→Fin r→F,LinearIndependent F f↔LinearIndependent F (g f):=by
    intro f
    change LinearIndependent F f↔LinearIndependent F (f∘e.symm)
    constructor
    · intro h;exact h.comp e.symm e.symm.injective
    · intro h
      have hh:=h.comp e e.injective
      simpa [Function.comp_def] using hh
  unfold avg
  rw [Fintype.card_congr g]
  have hs:(∑ f:I→Fin r→F,if LinearIndependent F f then (1:ℝ) else 0)=
      ∑ f:Fin r→Fin r→F,if LinearIndependent F f then (1:ℝ) else 0:=by
    apply Fintype.sum_equiv g
    intro f
    rw [he f]
  rw [hs]
  exact avg_LI_fin r

theorem avg_full_indicator {n r:ℕ}(S:Finset (Fin n))(hS:S.card=r) :
    (1/4:ℝ)≤avg (fun A:Columns n r=>if rk A S=r then 1 else 0) := by
  classical
  have he:∀A:Columns n r,rk A S=r ↔ LinearIndependent F (A∘(Subtype.val:↥S→Fin n)) := by
    intro A
    rw [linearIndependent_iff_card_eq_finrank_span]
    have hh:Set.range (A∘(Subtype.val:↥S→Fin n))=A '' (S:Set (Fin n)):=by aesop
    rw [hh,Fintype.card_coe,hS,rk,Set.finrank]
    exact eq_comm
  have hfun:(fun A:Columns n r=>if rk A S=r then (1:ℝ) else 0)=
    fun A=> (fun B:↥S→Fin r→F=>if LinearIndependent F B then (1:ℝ) else 0) (A∘Subtype.val) := by
      funext A; simp only [he A]
  rw [hfun,avg_restrict S (fun B:↥S→Fin r→F=>if LinearIndependent F B then (1:ℝ) else 0)]
  exact avg_LI_indexed r (by simp [hS])

theorem avg_bases {n r:ℕ} :
    (n.choose r:ℝ)/4≤avg (fun A:Columns n r=>fullBases A) := by
  classical
  let Bs:Finset (Finset (Fin n)) := (univ:Finset (Fin n)).powersetCard r
  have he:∀A:Columns n r,(fullBases A:ℝ)=∑ S∈Bs,if rk A S=r then (1:ℝ) else 0:=by
    intro A;unfold fullBases
    rw [Finset.sum_ite]
    simp [Bs]
  unfold avg
  simp_rw [he]
  rw [Finset.sum_comm,Finset.sum_div]
  have hsum : (∑ S∈Bs,(1/4:ℝ)) ≤ ∑ S∈Bs,(∑ A:Columns n r,if rk A S=r then (1:ℝ) else 0)/Fintype.card (Columns n r) :=
    Finset.sum_le_sum (fun S hS=>avg_full_indicator S (Finset.mem_powersetCard.mp hS).2)
  have hcard:Bs.card=n.choose r:=by simp [Bs,Finset.card_powersetCard]
  simpa only [Finset.sum_const,nsmul_eq_mul,hcard,div_eq_mul_inv,one_mul] using hsum
#print axioms avg_bases
end
end BinaryMW
