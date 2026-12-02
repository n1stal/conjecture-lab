module
public import PolynomialCoeff
public import Mathlib.Combinatorics.Matroid.Loop
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid MvPolynomial
noncomputable section
set_option linter.unusedSectionVars false

variable {E E':Type*} [Fintype E] [DecidableEq E] [Fintype E'] [DecidableEq E']
variable {k:ℕ}

def RankValid (r:ℕ) (p:Test k→ℕ×ℕ) : Prop :=
  ∀t,(p t).2 ≤ r ∧ (p t).2≤(p t).1

theorem rankN_le_rank (M:Matroid E)(S:Finset E):rankN M S≤M.eRank.toNat :=
  ENat.toNat_le_toNat (M.eRk_le_eRank _) ((M.eRank_ne_top_iff).2 inferInstance)

theorem rankN_le_card (M:Matroid E)(S:Finset E):rankN M S≤S.card := by
  have h:=M.eRk_le_encard (S:Set E)
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast ENat.toNat_le_toNat h (by simp)

theorem actual_rank_valid (M:Matroid E)(A:Tuple E k) : RankValid M.eRank.toNat (genusProfile M A) :=
  fun _t=>⟨rankN_le_rank M _,rankN_le_card M _⟩

theorem exp_rank_inj (r:ℕ)(p q:Test k→ℕ×ℕ)(hp:RankValid r p)(hq:RankValid r q)
    (he:expFinsupp r p=expFinsupp r q) : p=q := by
  funext t
  have hb₁:=hp t
  have hb₂:=hq t
  have he₁:=congrArg (fun f:(Test k×Bool)→₀ℕ=>f (t,false)) he
  have he₂:=congrArg (fun f:(Test k×Bool)→₀ℕ=>f (t,true)) he
  simp [expFun] at he₁ he₂
  exact Prod.ext (by omega) (by omega)

def expCount (M:Matroid E)(k:ℕ)(e:(Test k×Bool)→₀ℕ):ℕ :=
  (univ.filter (fun A:Tuple E k=>expFinsupp M.eRank.toNat (genusProfile M A)=e)).card

theorem coeff_exp_count (M:Matroid E)(e:(Test k×Bool)→₀ℕ) :
    (translatePlus k (genusTutte M k)).coeff e=(expCount M k e:ℤ) := by
  rw [translated_genus]
  change coeffAddMonoidHom e (∑ A:Tuple E k,monomial (expFinsupp M.eRank.toNat (genusProfile M A)) (1:ℤ))=_
  rw [map_sum]
  simp only [coeffAddMonoidHom_apply,coeff_monomial]
  unfold expCount
  rw [←Finset.sum_boole (R:=ℤ) (fun A:Tuple E k=>expFinsupp M.eRank.toNat (genusProfile M A)=e) univ]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h:expFinsupp M.eRank.toNat (genusProfile M A)=e <;> simp [h]

theorem exp_count_eq (M:Matroid E)(M':Matroid E')(he:genusTutte M k=genusTutte M' k)
    (e:(Test k×Bool)→₀ℕ):expCount M k e=expCount M' k e := by
  have h:=congrArg (fun T:MvPolynomial (Test k×Bool) ℤ=>(translatePlus k T).coeff e) he
  rw [coeff_exp_count,coeff_exp_count] at h
  exact Int.ofNat.inj h

theorem exp_exists_other (M:Matroid E)(M':Matroid E')(he:genusTutte M k=genusTutte M' k)(A:Tuple E k) :
    ∃ B:Tuple E' k,expFinsupp M'.eRank.toNat (genusProfile M' B)=expFinsupp M.eRank.toNat (genusProfile M A) := by
  let e:=expFinsupp M.eRank.toNat (genusProfile M A)
  have hp:0<expCount M k e:=by
    apply card_pos.mpr
    exact ⟨A,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  rw [exp_count_eq M M' he] at hp
  obtain ⟨B,hB⟩:=card_pos.mp hp
  exact ⟨B,(mem_filter.mp hB).2⟩

theorem rank_le_of_genus (M:Matroid E)(M':Matroid E')(hk:0<k)
    (he:genusTutte M k=genusTutte M' k):M.eRank.toNat≤M'.eRank.toNat := by
  let A:Tuple E k:=fun _=>∅
  obtain ⟨B,hB⟩:=exp_exists_other M M' he A
  let t:Test k:=Sum.inl ⟨0,hk⟩
  have h:=congrArg (fun f:(Test k×Bool)→₀ℕ=>f (t,false)) hB
  simp [expFun,genusProfile,testSet,t,A,rankN] at h
  omega

theorem rank_eq_of_genus (M:Matroid E)(M':Matroid E')(hk:0<k)
    (he:genusTutte M k=genusTutte M' k):M.eRank.toNat=M'.eRank.toNat :=
  le_antisymm (rank_le_of_genus M M' hk he) (rank_le_of_genus M' M hk he.symm)

theorem card_le_of_genus (M:Matroid E)(M':Matroid E')(hM:M.E=Set.univ)(hk:0<k)
    (he:genusTutte M k=genusTutte M' k):Fintype.card E≤Fintype.card E' := by
  have hr:=rank_eq_of_genus M M' hk he
  let A:Tuple E k:=fun _=>univ
  obtain ⟨B,hB⟩:=exp_exists_other M M' he A
  let i:Fin k:=⟨0,hk⟩
  let t:Test k:=Sum.inl i
  have huniv:rankN M (univ:Finset E)=M.eRank.toNat:=by
    unfold rankN
    rw [Finset.coe_univ,←hM,←Matroid.eRank_def]
  have h:=congrArg (fun f:(Test k×Bool)→₀ℕ=>f (t,false)) hB
  have h':=congrArg (fun f:(Test k×Bool)→₀ℕ=>f (t,true)) hB
  simp [expFun,genusProfile,testSet,t,A,huniv] at h h'
  have hb:=rankN_le_rank M' (B i)
  have hc:=rankN_le_card M' (B i)
  have hbound: (B i).card≤Fintype.card E':=card_le_univ _
  have hMbound:M.eRank.toNat≤Fintype.card E:=by
    rw [←huniv]
    simpa using rankN_le_card M (univ:Finset E)
  omega

theorem card_eq_of_genus (M:Matroid E)(M':Matroid E')(hM:M.E=Set.univ)(hM':M'.E=Set.univ)(hk:0<k)
    (he:genusTutte M k=genusTutte M' k):Fintype.card E=Fintype.card E' :=
  le_antisymm (card_le_of_genus M M' hM hk he) (card_le_of_genus M' M hM' hk he.symm)

theorem general_profile_count_eq (M:Matroid E)(M':Matroid E')(hk:0<k)
    (he:genusTutte M k=genusTutte M' k)(p:Test k→ℕ×ℕ) :
    profileCount M k p=profileCount M' k p := by
  have hr:=rank_eq_of_genus M M' hk he
  let r:=M.eRank.toNat
  have hv'(A:Tuple E' k):RankValid r (genusProfile M' A):=by
    change RankValid M.eRank.toNat (genusProfile M' A)
    rw [hr]
    exact actual_rank_valid M' A
  by_cases hp:RankValid r p
  · have h₁:expCount M k (expFinsupp r p)=profileCount M k p:=by
      rw [profileCount_filter]
      unfold expCount
      congr 1
      ext A
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨exp_rank_inj r _ _ (actual_rank_valid M A) hp,fun h=>congrArg (expFinsupp r) h⟩
    have h₂:expCount M' k (expFinsupp r p)=profileCount M' k p:=by
      rw [profileCount_filter]
      unfold expCount
      rw [←hr]
      congr 1
      ext A
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨exp_rank_inj r _ _ (hv' A) hp,fun h=>congrArg (expFinsupp r) h⟩
    rw [←h₁,←h₂,exp_count_eq M M' he]
  · rw [profileCount_filter,profileCount_filter]
    have h₁:(univ.filter (fun A:Tuple E k=>genusProfile M A=p))=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      exact hp ((mem_filter.mp hA).2 ▸ actual_rank_valid M A)
    have h₂:(univ.filter (fun A:Tuple E' k=>genusProfile M' A=p))=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      exact hp ((mem_filter.mp hA).2 ▸ (hv' A))
    simp [h₁,h₂]

theorem general_event_eq (M:Matroid E)(M':Matroid E')(hk:0<k)
    (he:genusTutte M k=genusTutte M' k)(P:(Test k→ℕ×ℕ)→Prop) :
    Nat.card {A:Tuple E k // P (genusProfile M A)}=
    Nat.card {A:Tuple E' k // P (genusProfile M' A)} := by
  let f:Tuple E k→(Test k→ℕ×ℕ):=genusProfile M
  let g:Tuple E' k→(Test k→ℕ×ℕ):=genusProfile M'
  let Q:Finset (Test k→ℕ×ℕ):=(univ.image f∪univ.image g).filter P
  have hQf(A:Tuple E k):f A∈Q ↔ P (f A):=by
    simp [Q,mem_image_of_mem f (mem_univ A)]
  have hQg(A:Tuple E' k):g A∈Q ↔ P (g A):=by
    simp [Q,mem_image_of_mem g (mem_univ A)]
  have h₁:=Finset.sum_card_fiberwise_eq_card_filter (univ:Finset (Tuple E k)) Q f
  have h₂:=Finset.sum_card_fiberwise_eq_card_filter (univ:Finset (Tuple E' k)) Q g
  have hsum:(∑p∈Q,(univ.filter (fun A:Tuple E k=>f A=p)).card)=
      ∑p∈Q,(univ.filter (fun A:Tuple E' k=>g A=p)).card:=by
    apply sum_congr rfl
    intro p _
    exact (profileCount_filter M p).symm.trans ((general_profile_count_eq M M' hk he p).trans (profileCount_filter M' p))
  simp_rw [hQf] at h₁
  simp_rw [hQg] at h₂
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_subtype,Fintype.card_subtype]
  exact h₁.symm.trans (hsum.trans h₂)

end
end GenusTutteStep
