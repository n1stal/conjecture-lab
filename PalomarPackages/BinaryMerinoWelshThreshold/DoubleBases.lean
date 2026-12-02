module
public import Axes
@[expose] public section
namespace BinaryMW
open Matroid Finset Module Submodule Classical
noncomputable section
variable {n r:ℕ}

def fullBaseFamily (A:Columns n r) : Finset (Finset (Fin n)) :=
  ((univ:Finset (Fin n)).powersetCard r).filter (fun S=>rk A S=r)

theorem mem_fullBaseFamily (A:Columns n r) (S:Finset (Fin n)) :
    S∈fullBaseFamily A ↔ S.card=r ∧ rk A S=r := by
  simp [fullBaseFamily,Finset.mem_powersetCard]

theorem fullBases_card (A:Columns n r) : (fullBaseFamily A).card=fullBases A := rfl

theorem fullBases_spans (A:Columns n r) (h:0<fullBases A) : span F (Set.range A)=⊤ := by
  obtain ⟨S,hS⟩:=Finset.card_pos.mp (show 0<(fullBaseFamily A).card from h)
  have hr := (mem_fullBaseFamily A S).mp hS
  have hle:span F (A '' (S:Set (Fin n)))≤span F (Set.range A):=span_mono (Set.image_subset_range _ _)
  have hh:=Submodule.finrank_mono hle
  have ht:=Submodule.finrank_le (span F (Set.range A))
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at ht
  change rk A S≤_ at hh
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin]
  omega

def singleCopies (U:Finset (Fin n)) (f:↥U→Bool) : Finset (Fin n×Bool) :=
  fromCoords U (fun e=>⟨{f e},by simp⟩)

theorem singleCopies_support (U:Finset (Fin n)) (f:↥U→Bool) :
    support (singleCopies U f)=U:=support_fromCoords _ _

theorem singleCopies_card (U:Finset (Fin n)) (f:↥U→Bool) :
    (singleCopies U f).card=U.card:=by
  rw [singleCopies,fromCoords_card]
  simp

def DoubleBaseType (A:Columns n r) := {S:Finset (Fin n×Bool)//S.card=r ∧ rk A (support S)=r}

noncomputable instance (A:Columns n r):Fintype (DoubleBaseType A):=by unfold DoubleBaseType; infer_instance

theorem one_one_count (A:Columns n r) (hV:span F (Set.range A)=⊤) :
    tutte (doubled A) 1 1 = Fintype.card (DoubleBaseType A) := by
  unfold tutte
  rw [doubled_full_rank A hV]
  simp only [rank_doubled_eq,sub_self]
  have hterm:∀ S:Finset (Fin n×Bool), (0:ℝ)^(r-rk A (support S))*0^(S.card-rk A (support S)) =
    if S.card=r ∧ rk A (support S)=r then 1 else 0:=by
    intro S
    have hle:=rk_le_r A (support S)
    have hs:rk A (support S)≤S.card:=(rk_le_card A _).trans (support_card_le _)
    by_cases h:S.card=r ∧ rk A (support S)=r
    · rw [ite_eq_left h,h.1,h.2,Nat.sub_self,pow_zero];norm_num
    · rw [ite_eq_right h]
      by_cases h0:rk A (support S)=r
      · have hn:S.card-r≠0:=by omega
        rw [h0,Nat.sub_self,zero_pow hn,pow_zero,mul_zero]
      · have hn:r-rk A (support S)≠0:=by omega
        rw [zero_pow hn,zero_mul]
  simp only [hterm]
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 1
  exact (Fintype.card_of_subtype _ (fun S=>by simp)).symm

def choiceInject (A:Columns n r)
    (p:(Σ B:↥(fullBaseFamily A),↥B.val→Bool)) : DoubleBaseType A := by
  refine ⟨singleCopies p.1.val p.2,?_⟩
  rw [singleCopies_card,singleCopies_support]
  exact (mem_fullBaseFamily A p.1.val).mp p.1.property

theorem choiceInject_injective (A:Columns n r) : Function.Injective (choiceInject A) := by
  rintro ⟨B,f⟩ ⟨C,g⟩ h
  have he:singleCopies B.val f=singleCopies C.val g:=congrArg Subtype.val h
  have hBC:B=C:=Subtype.ext (by
    have hs:=congrArg support he
    rw [singleCopies_support,singleCopies_support] at hs
    exact hs)
  subst C
  congr 1
  funext e
  have hp: (supportFiberEquiv B.val ⟨singleCopies B.val f,singleCopies_support _ _⟩) e =
    (supportFiberEquiv B.val ⟨singleCopies B.val g,singleCopies_support _ _⟩) e:=by simp only [he]
  have hf : (supportFiberEquiv B.val ⟨singleCopies B.val f,singleCopies_support _ _⟩) =
    fun e=>⟨{f e},by simp⟩:= (supportFiberEquiv B.val).right_inv _
  have hg : (supportFiberEquiv B.val ⟨singleCopies B.val g,singleCopies_support _ _⟩) =
    fun e=>⟨{g e},by simp⟩:= (supportFiberEquiv B.val).right_inv _
  rw [hf,hg] at hp
  exact Finset.singleton_injective (congrArg Subtype.val hp)

theorem doubled_bases_lower (A:Columns n r)(hV:span F (Set.range A)=⊤) :
    (2:ℝ)^r*fullBases A ≤ tutte (doubled A) 1 1 := by
  rw [one_one_count A hV]
  have hc:=Fintype.card_le_of_injective (choiceInject A) (choiceInject_injective A)
  rw [Fintype.card_sigma] at hc
  have hs : (∑ B:↥(fullBaseFamily A),Fintype.card (↥B.val→Bool)) =
    2^r*fullBases A :=by
    simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe]
    have hB:∀B:↥(fullBaseFamily A),B.val.card=r:=fun B=>((mem_fullBaseFamily A _).mp B.property).1
    simp [hB,fullBases_card,mul_comm]
  rw [hs] at hc
  exact_mod_cast hc
#print axioms doubled_bases_lower
end
end BinaryMW
