import UCSizeProjection
import UCSizeKraft
import UCSizeOutside
import UCSizeLocalize

/-! All ledgers below are instantiated by the original tracked rows of a
true finite union-closed family in a full finite ground, not by an abstract
edge or entropy witness. Arithmetic is integral. Source only. -/
namespace UCSizeStability
open Finset FalgasRavry
open scoped BigOperators
open EcclesDimensionFree (weight)
open EcclesDimensionFree.Elem (W W_eq_colex)
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]

def upperComplements (F:Family α) (l:List α) : Family α := F.image (upperMissing F l)
def width (F:Family α) (l:List α) (A:Finset α) : ℕ := (tracked F l A).card-A.card
def excess (F:Family α) (k:ℕ) : ℤ :=
  weight F+(W F.card:ℤ)+(2:ℤ)^k-((k:ℤ)+1)*F.card

theorem missing_inj {F:Family α} (hF:UnionClosed F) (l:List α) :
    Set.InjOn (upperMissing F l) (↑F : Set (Finset α)) := by
  intro A hA B hB he
  apply tracked_injOn hF l hA hB
  have h:=congrArg (fun Z:Finset α=>(univ:Finset α)\Z) he
  simpa only [upperMissing,Hered.reflect_twice (subset_univ _)] using h

theorem complements_card {F:Family α} (hF:UnionClosed F) (l:List α) :
    (upperComplements F l).card=F.card := card_image_of_injOn (missing_inj hF l)

omit [Fintype α] in
private theorem rise_up {F:Family α} (l:List α) (hall:∀i:α,i∈l)
    {A:Finset α} (hA:A∈imageAt F l) {B:Finset α} (hAB:A⊆B) :
    B∈imageAt F l := by
  have hh (Z:Finset α): A∪Z∈imageAt F l := by
    induction Z using Finset.induction_on with
    | empty => simpa using hA
    | @insert i Z _ ih =>
      rw [union_insert]
      exact final_up_at F l (hall i) _ ih
  simpa only [union_eq_right.mpr hAB] using hh B

theorem complements_lower (F:Family α) (l:List α) (hall:∀i:α,i∈l) :
    EcclesDimensionFree.IsLower (upperComplements F l) := by
  intro A ha Z hz
  obtain ⟨X,hX,rfl⟩:=mem_image.mp ha
  have hi : tracked F l X⊆(univ:Finset α)\Z := by
    intro i hm
    exact mem_sdiff.mpr ⟨mem_univ _,fun h=>(mem_sdiff.mp (hz h)).2 hm⟩
  have hZ:=rise_up l hall (original_into l hX) hi
  obtain ⟨Y,hY,he⟩:=mem_image.mp hZ
  refine mem_image.mpr ⟨Y,hY,?_⟩
  unfold upperMissing
  rw [he,Hered.reflect_twice (subset_univ _)]

theorem sum_missing_weight {F H:Family α} (hF:UnionClosed F) (hh:H⊆F) (l:List α) :
    weight (H.image (upperMissing F l))=∑ A∈H,(upperMissing F l A).card := by
  unfold weight
  rw [sum_image]
  intro A hA B hB he
  exact missing_inj hF l (hh hA) (hh hB) he

theorem row_excess {F:Family α} (l:List α) (k:ℕ) (hk:k≤Fintype.card α) (A:Finset α) :
    freeExcess (Fintype.card α-k) (width F l A)+(A.card:ℤ)+(upperMissing F l A).card=k := by
  have htr:=card_le_card (tracked_extends F l A)
  have hcom := card_sdiff_add_card_eq_card (subset_univ (tracked F l A))
  rw [card_univ] at hcom
  unfold width freeExcess upperMissing
  omega

theorem sum_row_excess {F H:Family α} (hF:UnionClosed F) (hh:H⊆F)
    (l:List α) (k:ℕ) (hk:k≤Fintype.card α) :
    (∑ A∈H,freeExcess (Fintype.card α-k) (width F l A))+(weight H:ℤ)+
      (weight (H.image (upperMissing F l)):ℤ)=(k:ℤ)*H.card := by
  have he:(∑ A∈H,(freeExcess (Fintype.card α-k) (width F l A)+(A.card:ℤ)+
      (upperMissing F l A).card))=∑ _A∈H,(k:ℤ):=sum_congr rfl
        (fun A _=>row_excess l k hk A)
  rw [sum_missing_weight hF hh l]
  unfold weight
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_sum] at he ⊢
  simpa only [mul_comm (H.card:ℤ) (k:ℤ)] using he

theorem actual_kraft {F:Family α} (hF:UnionClosed F) (l:List α)
    (k:ℕ) (hk:k≤Fintype.card α) :
    (∑ A∈F,(2:ℤ)^(width F l A))≤2^(Fintype.card α-k)*2^k := by
  have hp:=packing_count hF (R:=F) Subset.rfl l
  rw [←pow_add,show Fintype.card α-k+k=Fintype.card α by omega]
  exact_mod_cast hp

theorem deficit_identity {F:Family α} (hF:UnionClosed F) (l:List α) (hall:∀i:α,i∈l)
    (k:ℕ) (hk:k≤Fintype.card α) :
    excess F k=(Hered.deficit (upperComplements F l):ℤ)+((2:ℤ)^k-F.card-
      ∑A∈F,freeExcess (Fintype.card α-k) (width F l A)) := by
  have he:=sum_row_excess hF (H:=F) Subset.rfl l k hk
  change (∑ A∈F,freeExcess (Fintype.card α-k) (width F l A))+(weight F:ℤ)+
      (weight (upperComplements F l):ℤ)=(k:ℤ)*F.card at he
  have hw:=Hered.weight_add_deficit (complements_lower F l hall)
  rw [complements_card hF l] at hw
  have hwr : (weight (upperComplements F l):ℤ)+Hered.deficit (upperComplements F l)=W F.card := by exact_mod_cast hw
  unfold excess
  linarith only [he,hwr]

theorem actual_downset_le {F:Family α} (hF:UnionClosed F) (l:List α)
    (hall:∀i:α,i∈l) (k:ℕ) (hk:k≤Fintype.card α) :
    (Hered.deficit (upperComplements F l):ℤ)≤excess F k := by
  rw [deficit_identity hF l hall k hk]
  have h:=free_excess_nonnegative_gap (Fintype.card α-k) k F (width F l) (actual_kraft hF l k hk)
  omega

def badRows (F:Family α) (l:List α) (J:Finset α) : Family α := F\goodRows F l J

theorem bad_complements (F:Family α) (l:List α) (J:Finset α) :
    (badRows F l J).image (upperMissing F l)=upperComplements F l\J.powerset := by
  ext T
  constructor
  · intro h
    obtain ⟨A,hA,rfl⟩:=mem_image.mp h
    obtain ⟨ha,hn⟩:=mem_sdiff.mp hA
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨A,ha,rfl⟩,
      fun hp=>hn (mem_filter.mpr ⟨ha,mem_powerset.mp hp⟩)⟩
  · intro h
    obtain ⟨ht,hn⟩:=mem_sdiff.mp h
    obtain ⟨A,ha,rfl⟩:=mem_image.mp ht
    exact mem_image.mpr ⟨A,mem_sdiff.mpr ⟨ha,fun hh=>hn (mem_powerset.mpr (mem_filter.mp hh).2)⟩,rfl⟩

theorem bad_complements_card {F:Family α} (hF:UnionClosed F) (l:List α) (J:Finset α) :
    (badRows F l J).card=(upperComplements F l\J.powerset).card := by
  rw [←bad_complements,card_image_of_injOn]
  intro A ha B hb he
  exact missing_inj hF l (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 he

theorem bad_weight_lower {F:Family α} (hF:UnionClosed F) (l:List α)
    (hall:∀i:α,i∈l) (k:ℕ) (hk:k≤Fintype.card α) (J:Finset α) :
    let H:=badRows F l J
    (k:ℤ)*H.card-2*(H.card:ℤ)-(W H.card:ℤ)-excess F k≤weight H := by
  let H:=badRows F l J
  have hf:H⊆F:=sdiff_subset
  have hs:=subset_excess_bound (Fintype.card α-k) k F H hf (width F l) (actual_kraft hF l k hk)
  have hi:=deficit_identity hF l hall k hk
  have hd : 0≤(Hered.deficit (upperComplements F l):ℤ):=by positivity
  have hh:=sum_row_excess hF hf l k hk
  have hT:=weight_outside_le (upperComplements F l) (complements_lower F l hall) J
  rw [←bad_complements_card hF l J,←W_eq_colex] at hT
  have hr0 : (weight (H.image (upperMissing F l)):ℤ)≤H.card+(W H.card:ℤ) := by
    dsimp only [H]
    rw [bad_complements]
    exact_mod_cast hT
  change (k:ℤ)*H.card-2*(H.card:ℤ)-(W H.card:ℤ)-excess F k≤weight H
  linarith only [hs,hi,hd,hh,hr0]

#print axioms actual_downset_le
#print axioms bad_weight_lower
end
end UCSizeStability
