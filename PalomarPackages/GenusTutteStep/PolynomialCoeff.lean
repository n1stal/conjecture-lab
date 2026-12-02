module
public import ProfileBridge
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid MvPolynomial
noncomputable section
set_option linter.unusedSectionVars false

variable {E:Type*} [Fintype E] [DecidableEq E]
variable {k:ℕ}

def expFun (r:ℕ) (p:Test k→ℕ×ℕ) (i:Test k×Bool) : ℕ :=
  if i.2 then (p i.1).1-(p i.1).2 else r-(p i.1).2

def expFinsupp (r:ℕ) (p:Test k→ℕ×ℕ) : (Test k×Bool)→₀ℕ :=
  Finsupp.onFinset univ (expFun r p) (fun _ _=>mem_univ _)

@[simp] theorem expFinsupp_apply (r:ℕ) (p:Test k→ℕ×ℕ)(i:Test k×Bool) :
    expFinsupp r p i=expFun r p i := by simp [expFinsupp]

def translatePlus (k:ℕ) : MvPolynomial (Test k×Bool) ℤ →+* MvPolynomial (Test k×Bool) ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i=>X i+1)

theorem translated_profileWeight (r:ℕ) (p:Test k→ℕ×ℕ) :
    translatePlus k (profileWeight r p)=monomial (expFinsupp r p) 1 := by
  unfold profileWeight translatePlus
  simp only [map_prod,map_mul,map_pow,map_sub,map_one,MvPolynomial.eval₂Hom_X',add_sub_cancel_right]
  have hp:(∏i:Test k×Bool,(X i:MvPolynomial (Test k×Bool) ℤ)^(expFun r p i))=
      monomial (expFinsupp r p) 1:=by
    rw [MvPolynomial.prod_X_pow]
    apply congrArg (fun z=>monomial z (1:ℤ))
    ext i
    simp [Finsupp.indicator]
  rw [←hp,Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro t _
  rw [Fintype.prod_bool]
  simp [expFun,mul_comm]

theorem translated_genus (M:Matroid E)(k:ℕ) :
    translatePlus k (genusTutte M k)=∑ A:Tuple E k,monomial (expFinsupp M.eRank.toNat (genusProfile M A)) 1 := by
  change translatePlus k (∑ A:Tuple E k,profileWeight M.eRank.toNat (genusProfile M A))=_
  rw [map_sum]
  exact Finset.sum_congr rfl (fun A _=>translated_profileWeight _ _)

theorem exp_profile_inj (r:ℕ) (p q:Test k→ℕ×ℕ) (hp:ValidProfile r p)(hq:ValidProfile r q)
    (he:expFinsupp r p=expFinsupp r q) : p=q := by
  funext t
  have hb(p':Test k→ℕ×ℕ)(hv:ValidProfile r p'):(p' t).2 ≤ r ∧ (p' t).2≤(p' t).1:=by
    rcases hv t with h|⟨h₁,h₂⟩
    · rw [h]; exact ⟨min_le_left _ _,min_le_right _ _⟩
    · omega
  have hb₁:=hb p hp
  have hb₂:=hb q hq
  have he₁:=congrArg (fun f: (Test k×Bool)→₀ℕ=>f (t,false)) he
  have he₂:=congrArg (fun f: (Test k×Bool)→₀ℕ=>f (t,true)) he
  simp [expFun] at he₁ he₂
  exact Prod.ext (by omega) (by omega)

theorem coeff_profile_count (M:Matroid E)(r:ℕ)(hr:M.eRank.toNat=r)
    (hv:∀A:Tuple E k,ValidProfile r (genusProfile M A))
    (p:Test k→ℕ×ℕ) (hp:ValidProfile r p) :
    (translatePlus k (genusTutte M k)).coeff (expFinsupp r p) = (profileCount M k p:ℤ) := by
  rw [translated_genus,hr,profileCount_filter]
  change coeffAddMonoidHom (expFinsupp r p) (∑ A:Tuple E k,monomial (expFinsupp r (genusProfile M A)) (1:ℤ)) = _
  rw [map_sum]
  simp only [coeffAddMonoidHom_apply,coeff_monomial]
  have hiff(A:Tuple E k): expFinsupp r (genusProfile M A)=expFinsupp r p ↔ genusProfile M A=p:=
    ⟨exp_profile_inj r _ _ (hv A) hp,fun h=>congrArg (expFinsupp r) h⟩
  simp_rw [hiff]
  rw [←Finset.sum_filter]
  simp

theorem genus_ne_of_profile_count {E':Type*} [Fintype E'] [DecidableEq E']
    (M:Matroid E)(M':Matroid E')(r:ℕ)(hr:M.eRank.toNat=r)(hr':M'.eRank.toNat=r)
    (hv:∀A:Tuple E k,ValidProfile r (genusProfile M A))
    (hv':∀A:Tuple E' k,ValidProfile r (genusProfile M' A))
    (p:Test k→ℕ×ℕ) (hp:ValidProfile r p)(hne:profileCount M k p≠profileCount M' k p) :
    genusTutte M k≠genusTutte M' k := by
  intro h
  have hh:=congrArg (fun T: MvPolynomial (Test k×Bool) ℤ=>(translatePlus k T).coeff (expFinsupp r p)) h
  change (translatePlus k (genusTutte M k)).coeff (expFinsupp r p)=
    (translatePlus k (genusTutte M' k)).coeff (expFinsupp r p) at hh
  rw [coeff_profile_count M r hr hv p hp,coeff_profile_count M' r hr' hv' p hp] at hh
  exact hne (Int.ofNat.inj hh)

end
end GenusTutteStep
