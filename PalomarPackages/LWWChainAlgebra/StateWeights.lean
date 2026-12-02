module
public import StateSplit
public import Grading
@[expose] public section
namespace LWWAlgebra
open Finset Classical
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {E:Type*} [Fintype E] [DecidableEq E] [LinearOrder E]

def rawWeight (M:Matroid E){m:ℕ}(a:RawState E m)(p q:Fin m→ℤ)(t:ℤ):ℤ :=
  t^a.2.2.card * ∏ i:Fin m,p i^rk M (a.1 i.castSucc)*q i^(rk M (a.1 i.castSucc)+(a.2.1 i).card)

def weightSum (M:Matroid E)(U:Finset E)(m:ℕ)(odd:Bool)(p q:Fin m→ℤ)(t:ℤ):ℤ :=
  ∑ a:State M U m odd,rawWeight M a.val p q t

def zeroRaw (U S:Finset E):RawState E 0 := (fun _=>U,fun i=>Fin.elim0 i,S)

theorem zero_valid (M:Matroid E)(U:Finset E)(hU:flat M U)(odd:Bool)(S:Finset E)
    (h:if odd then good M ∅ U S else S=∅):Valid M U 0 odd (zeroRaw U S) := by
  refine ⟨fun _=>hU,fun _ _ _=>Subset.rfl,rfl,fun i=>Fin.elim0 i,?_⟩
  exact h

theorem zero_raw_eq (M:Matroid E)(U:Finset E)(odd:Bool)(a:State M U 0 odd):
    a.val=zeroRaw U a.val.2.2 := by
  apply Prod.ext
  · funext i
    have hi:i=Fin.last 0:=by apply Fin.ext; omega
    rw [hi]
    exact valid_top M a.property
  · apply Prod.ext
    · funext i; exact Fin.elim0 i
    · rfl

theorem weightSum_zero_even (M:Matroid E)(U:Finset E)(hU:flat M U)(p q:Fin 0→ℤ)(t:ℤ):
    weightSum M U 0 false p q t=1 := by
  let a:State M U 0 false:=⟨zeroRaw U ∅,zero_valid M U hU false ∅ rfl⟩
  unfold weightSum
  rw [sum_eq_single a]
  · simp [a,zeroRaw,rawWeight]
  · intro b _ hb
    have he:b=a:=Subtype.ext ((zero_raw_eq M U false b).trans (by rw [valid_even M b.property]))
    exact False.elim (hb he)
  · intro h; exact False.elim (h (mem_univ _))

def zeroOddEquiv (M:Matroid E)(U:Finset E)(hU:flat M U):
    State M U 0 true ≃ ↥(goodChoices M ∅ U) where
  toFun a:=⟨a.val.2.2,by
    have hg:=valid_odd M a.property
    have hu:a.val.1 0=U:=valid_top M a.property
    rw [hu] at hg
    exact mem_filter.mpr ⟨mem_powerset.mpr hg.1,hg⟩⟩
  invFun S:=⟨zeroRaw U S.val,zero_valid M U hU true _ (mem_filter.mp S.property).2⟩
  left_inv a:=Subtype.ext (zero_raw_eq M U true a).symm
  right_inv a:=rfl

theorem weightSum_zero_odd (M:Matroid E)(U:Finset E)(hU:flat M U)(p q:Fin 0→ℤ)(t:ℤ):
    weightSum M U 0 true p q t=∑ S∈goodChoices M ∅ U,t^S.card := by
  unfold weightSum
  calc
    _ = ∑ S:↥(goodChoices M ∅ U),t^S.val.card := by
      apply Fintype.sum_equiv (zeroOddEquiv M U hU)
      intro a
      simp [rawWeight]
      rfl
    _ = _ := by
      change (∑ S∈(goodChoices M ∅ U).attach,t^S.val.card)=_
      exact sum_attach (goodChoices M ∅ U) (fun S:Finset E=>t^S.card)

theorem rawWeight_split (M:Matroid E){m:ℕ}(a:RawState E (m+1))(p q:Fin (m+1)→ℤ)(t:ℤ):
    rawWeight M a p q t =
    p (Fin.last m)^rk M (lastFlat a)*q (Fin.last m)^(rk M (lastFlat a)+(lastDecor a).card)*
    rawWeight M (prefixRaw a) (fun i=>p i.castSucc) (fun i=>q i.castSucc) t := by
  unfold rawWeight lastFlat lastDecor prefixRaw
  rw [Fin.prod_univ_castSucc]
  simp only
  ring

theorem weightSum_succ (M:Matroid E)(U:Finset E)(hU:flat M U)(m:ℕ)(odd:Bool)
    (p q:Fin (m+1)→ℤ)(t:ℤ):
    weightSum M U (m+1) odd p q t =
    ∑ F∈flatChoices M U,∑ S∈goodChoices M F U,
      p (Fin.last m)^rk M F*q (Fin.last m)^(rk M F+S.card)*
      weightSum M F m odd (fun i=>p i.castSucc) (fun i=>q i.castSucc) t := by
  unfold weightSum
  calc
    _ = ∑ a:Σ F:↥(flatChoices M U),State M F.val m odd × ↥(goodChoices M F.val U),
        p (Fin.last m)^rk M a.1.val*q (Fin.last m)^(rk M a.1.val+a.2.2.val.card)*
        rawWeight M a.2.1.val (fun i=>p i.castSucc) (fun i=>q i.castSucc) t := by
      apply Fintype.sum_equiv (splitEquiv M U hU m odd)
      intro a
      exact rawWeight_split M a.val p q t
    _ = _ := by
      rw [Fintype.sum_sigma]
      simp_rw [Fintype.sum_prod_type]
      change (∑ F∈(flatChoices M U).attach,_) = _
      have hinner (F:↥(flatChoices M U)):
          (∑ a:State M F.val m odd,∑ S:↥(goodChoices M F.val U),
            p (Fin.last m)^rk M F.val*q (Fin.last m)^(rk M F.val+S.val.card)*
            rawWeight M a.val (fun i=>p i.castSucc) (fun i=>q i.castSucc) t) =
          ∑ S∈goodChoices M F.val U,
            p (Fin.last m)^rk M F.val*q (Fin.last m)^(rk M F.val+S.card)*
              ∑ a:State M F.val m odd,rawWeight M a.val (fun i=>p i.castSucc) (fun i=>q i.castSucc) t := by
        rw [sum_comm]
        simp_rw [←mul_sum]
        change (∑ S∈(goodChoices M F.val U).attach,_) = _
        exact sum_attach (goodChoices M F.val U) (fun S:Finset E=>p (Fin.last m)^rk M F.val*q (Fin.last m)^(rk M F.val+S.card)*∑ a:State M F.val m odd,rawWeight M a.val (fun i=>p i.castSucc) (fun i=>q i.castSucc) t)
      calc
        _ = ∑ F∈(flatChoices M U).attach,∑ S∈goodChoices M F.val U,
            p (Fin.last m)^rk M F.val*q (Fin.last m)^(rk M F.val+S.card)*
            ∑ a:State M F.val m odd,rawWeight M a.val (fun i=>p i.castSucc) (fun i=>q i.castSucc) t := by
          apply sum_congr rfl; intro F _; exact hinner F
        _ = _ := sum_attach (flatChoices M U) (fun F:Finset E=>∑ S∈goodChoices M F U,p (Fin.last m)^rk M F*q (Fin.last m)^(rk M F+S.card)*∑ a:State M F m odd,rawWeight M a.val (fun i=>p i.castSucc) (fun i=>q i.castSucc) t)

def varList {R:Type*} : (m:ℕ)→(Fin m→R)→(Fin m→R)→Bool→R→List R
  | 0,_,_,odd,t=>if odd then [t] else []
  | m+1,p,q,odd,t=>q (Fin.last m)::p (Fin.last m)::varList m (fun i=>p i.castSucc) (fun i=>q i.castSucc) odd t

theorem weightSum_eq_norm (M:Matroid E)(hG:M.E=Set.univ)(U:Finset E)(hU:flat M U)
    (m:ℕ)(odd:Bool)(p q:Fin m→ℤ)(t:ℤ):
    normEval M U (varList m p q odd t)=weightSum M U m odd p q t := by
  induction m generalizing U with
  | zero =>
    cases odd
    · simpa [varList,normEval] using (weightSum_zero_even M U hU p q t).symm
    · rw [varList,ite_eq_left rfl,normEval_one M hG,weightSum_zero_odd M U hU]
  | succ m ih =>
    rw [varList,normEval_pair M hG U hU,weightSum_succ M U hU]
    apply sum_congr rfl
    intro F hF
    apply sum_congr rfl
    intro S _
    rw [ih F (mem_filter.mp hF).2]

#print axioms weightSum_eq_norm
end
end LWWAlgebra
