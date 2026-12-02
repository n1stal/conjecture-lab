module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section
set_option linter.unusedSectionVars false
open Finset
namespace CapeZemel
noncomputable section
variable {α:Type*} [DecidableEq α]

abbrev Layer (S:Finset α) (r:ℕ) := ↥(S.powersetCard r)

lemma layer_sub {S:Finset α} {r:ℕ} (A:Layer S r) : A.val⊆S := (mem_powersetCard.mp A.property).1
lemma layer_card {S:Finset α} {r:ℕ} (A:Layer S r) : A.val.card=r := (mem_powersetCard.mp A.property).2
def mkLayer {S B:Finset α} {r:ℕ} (hB:B⊆S) (hc:B.card=r) : Layer S r := ⟨B,mem_powersetCard.mpr ⟨hB,hc⟩⟩

lemma card_layer (S:Finset α) (r:ℕ) : Fintype.card (Layer S r)=S.card.choose r := by
  unfold Layer
  rw [Fintype.card_coe,card_powersetCard]

lemma erase_sum_insert (f:Finset α→ℚ) (R:Finset α) (a:α) (ha:a∉R) :
    (∑ c∈insert a R,f ((insert a R).erase c)) =
      f R + ∑ c∈R,f (insert a (R.erase c)) := by
  rw [sum_insert ha,erase_insert ha]
  congr 1
  apply sum_congr rfl
  intro c hc
  rw [erase_insert_of_ne (show a≠c from fun h=>ha (h.symm ▸ hc))]

/-- Elementary full-row-rank proof for the Boolean layer incidence matrix,
by subtracting the equations obtained after inserting two distinct labels. -/
theorem up_zero_aux (k:ℕ) (S:Finset α) (hn:2*k+1≤S.card)
    (f:Finset α→ℚ)
    (h:∀ B:Finset α,B⊆S → B.card=k+1 → ∑ a∈B,f (B.erase a)=0) :
    ∀ A:Finset α,A⊆S → A.card=k → f A=0 := by
  induction k generalizing S f with
  | zero =>
    intro A hA hc
    have hS:S.Nonempty:=Finset.card_pos.mp (by omega)
    obtain ⟨b,hb⟩:=hS
    have he:=h {b} (singleton_subset_iff.mpr hb) (by simp)
    have hA0:A=∅:=Finset.card_eq_zero.mp hc
    simpa [hA0] using he
  | succ k ih =>
    have exchange (T:Finset α) (hT:T⊆S) (ht:T.card=k) (a b:α)
        (ha:a∈S) (hb:b∈S) (hat:a∉T) (hbt:b∉T) (hab:a≠b) :
        f (insert a T)=f (insert b T) := by
      let U:Finset α:=(S.erase a).erase b
      let g:Finset α→ℚ:=fun R=>f (insert a R)-f (insert b R)
      have hca:(S.erase a).card=S.card-1:=card_erase_of_mem ha
      have hb':b∈S.erase a:=mem_erase.mpr ⟨Ne.symm hab,hb⟩
      have hcu:U.card=S.card-2:=by
        dsimp [U]
        rw [card_erase_of_mem hb',hca]
        omega
      have hn':2*k+1≤U.card:=by omega
      have hh (R:Finset α) (hr:R⊆U) (hrc:R.card=k+1) :
          ∑ c∈R,g (R.erase c)=0 := by
        have har:a∉R:=fun hR=>by have hx:=hr hR; simp [U,hab] at hx
        have hbr:b∉R:=fun hR=>by have hx:=hr hR; simp [U] at hx
        have hrS:R⊆S:=fun c hc=>(mem_erase.mp (mem_erase.mp (hr hc)).2).2
        have h1:=h (insert a R) (insert_subset_iff.mpr ⟨ha,hrS⟩) (by rw [card_insert_of_notMem har,hrc])
        have h2:=h (insert b R) (insert_subset_iff.mpr ⟨hb,hrS⟩) (by rw [card_insert_of_notMem hbr,hrc])
        rw [erase_sum_insert _ _ _ har] at h1
        rw [erase_sum_insert _ _ _ hbr] at h2
        dsimp [g]
        rw [sum_sub_distrib]
        linarith
      have hTU:T⊆U:=by
        intro c hc
        apply mem_erase.mpr
        refine ⟨fun e=>hbt (e ▸ hc),?_⟩
        exact mem_erase.mpr ⟨fun e=>hat (e ▸ hc),hT hc⟩
      have he:=ih U hn' g hh T hTU ht
      exact sub_eq_zero.mp he
    intro A hA hc
    have hex : (S\A).Nonempty:=by
      rw [←card_pos,card_sdiff_of_subset hA]
      omega
    obtain ⟨b,hb⟩:=hex
    have hbS: b∈S:=(mem_sdiff.mp hb).1
    have hbA:b∉A:=(mem_sdiff.mp hb).2
    let B:=insert b A
    have hB:B⊆S:=insert_subset_iff.mpr ⟨hbS,hA⟩
    have hBc:B.card=k+2:=by dsimp [B]; rw [card_insert_of_notMem hbA,hc]
    have hz:=h B hB hBc
    have hconst (a:α) (ha:a∈B) : f (B.erase a)=f A := by
      by_cases hab:a=b
      · subst a
        simp [B,hbA]
      · have haA:a∈A:=(mem_insert.mp ha).resolve_left hab
        have haS:=hA haA
        have he:=exchange (A.erase a) ((erase_subset _ _).trans hA)
          (by rw [card_erase_of_mem haA,hc]; omega)
          a b haS hbS (notMem_erase _ _) (fun hmem=>hbA (mem_of_mem_erase hmem)) hab
        rw [insert_erase haA] at he
        rw [show B.erase a=insert b (A.erase a) by dsimp [B]; rw [erase_insert_of_ne (Ne.symm hab)]]
        exact he.symm
    rw [sum_congr rfl hconst,sum_const,nsmul_eq_mul,hBc] at hz
    have hnonzero:((k+2:ℕ):ℚ)≠0:=by positivity
    exact (mul_eq_zero.mp hz).resolve_left hnonzero

def incidence (S:Finset α) (r:ℕ) : Matrix (Layer S (r-1)) (Layer S r) ℚ :=
  fun A B=> if A.val⊆B.val then 1 else 0

def downMap (S:Finset α) (r:ℕ) : (Layer S r→ℚ)→ₗ[ℚ](Layer S (r-1)→ℚ) :=
  if r=0 then 0 else (incidence S r).mulVecLin

def Harmonic (S:Finset α) (r:ℕ) := LinearMap.ker (downMap S r)

lemma downMap_apply (S:Finset α) (r:ℕ) (hr:0<r) (f:Layer S r→ℚ) (A:Layer S (r-1)) :
    downMap S r f A=∑ B:Layer S r, if A.val⊆B.val then f B else 0 := by
  simp [downMap,show r≠0 by omega,Matrix.mulVec, dotProduct,incidence]

lemma erase_mem_layer {S:Finset α} {r:ℕ} (B:Layer S r) (b:α) (hb:b∈B.val) :
    B.val.erase b ∈ S.powersetCard (r-1) :=
  mem_powersetCard.mpr ⟨(erase_subset _ _).trans (layer_sub B),by rw [card_erase_of_mem hb,layer_card B]⟩

lemma incidence_transpose_injective (S:Finset α) (r:ℕ) (hr:0<r) (hn:2*r≤S.card) :
    Function.Injective (Matrix.transpose (incidence S r)).mulVecLin := by
  classical
  rw [←LinearMap.ker_eq_bot]
  apply le_antisymm _ bot_le
  intro f hf
  rw [LinearMap.mem_ker] at hf
  rw [Submodule.mem_bot]
  let ext:Finset α→ℚ:=fun A=>if h:A∈S.powersetCard (r-1) then f ⟨A,h⟩ else 0
  have hzero (B:Finset α) (hB:B⊆S) (hc:B.card=(r-1)+1) :
      ∑ a∈B,ext (B.erase a)=0 := by
    let BL:Layer S r:=mkLayer hB (by omega)
    have hF:=congrFun hf BL
    change (∑ A:Layer S (r-1), (if A.val⊆B then 1 else 0)*f A)=0 at hF
    have hfilter : (∑ A:Layer S (r-1), (if A.val⊆B then 1 else 0)*f A) =
        ∑ A∈(Finset.univ.filter fun A:Layer S (r-1)=>A.val⊆B),f A := by
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro A _
      split <;> simp_all
    have he : (∑ A∈(Finset.univ.filter fun A:Layer S (r-1)=>A.val⊆B),f A) =
        ∑ a∈B,ext (B.erase a) := by
      symm
      let toLayer : ∀ a:α,a∈B→Layer S (r-1) := fun a ha=>⟨B.erase a,erase_mem_layer BL a ha⟩
      have ht : (∑ a∈B,ext (B.erase a)) = ∑ a:B,f (toLayer a a.property) := by
        rw [←Finset.sum_attach B]
        apply sum_congr rfl
        intro a _
        dsimp [ext,toLayer]
        have hh:B.erase a.val ∈ S.powersetCard (r-1):=erase_mem_layer BL a a.property
        rw [dite_eq_left hh]
      rw [ht]
      refine Finset.sum_bij (fun a _=>toLayer a a.property) ?_ ?_ ?_ ?_
      · intro a ha
        exact mem_filter.mpr ⟨mem_univ _,erase_subset _ _⟩
      · intro a ha b hb hab
        apply Subtype.ext
        have heq := congrArg Subtype.val hab
        by_contra hne
        have hma:a.val∈B.erase b.val:=mem_erase.mpr ⟨hne,a.property⟩
        change B.erase a.val=B.erase b.val at heq
        rw [←heq] at hma
        exact notMem_erase _ _ hma
      · intro A hA
        have hsub:A.val⊆B:=(mem_filter.mp hA).2
        have hcard : (B\A.val).card=1:=by rw [card_sdiff_of_subset hsub,hc,layer_card]; omega
        obtain ⟨a,ha⟩:=card_eq_one.mp hcard
        have hh:a∈B\A.val:=by rw [ha]; simp
        have haB:a∈B:=(mem_sdiff.mp hh).1
        refine ⟨⟨a,haB⟩,mem_univ _,?_⟩
        apply Subtype.ext
        change B.erase a=A.val
        ext b
        by_cases hb:b=a
        · subst b
          have hn:a∉A.val:=(mem_sdiff.mp hh).2
          simp [hn]
        · constructor
          · intro hb'
            by_contra hbA
            have hs:b∈B\A.val:=mem_sdiff.mpr ⟨mem_of_mem_erase hb',hbA⟩
            rw [ha,mem_singleton] at hs
            contradiction
          · intro hbA
            exact mem_erase.mpr ⟨hb,hsub hbA⟩
      · intro a ha
        rfl
    rw [hfilter,he] at hF
    exact hF
  have h0:=up_zero_aux (r-1) S (by omega) ext hzero
  funext A
  have hh:=h0 A.val (layer_sub A) (layer_card A)
  dsimp [ext] at hh
  rw [ite_eq_left A.property] at hh
  exact hh

theorem finrank_harmonic (S:Finset α) (r:ℕ) (hr:0<r) (hn:2*r≤S.card) :
    Module.finrank ℚ (Harmonic S r)=S.card.choose r-S.card.choose (r-1) := by
  classical
  have hu:=incidence_transpose_injective S r hr hn
  have hker:=LinearMap.ker_eq_bot.mpr hu
  have he:=LinearMap.finrank_range_add_finrank_ker (Matrix.transpose (incidence S r)).mulVecLin
  rw [hker,finrank_bot,add_zero,Module.finrank_fintype_fun_eq_card,card_layer] at he
  change (Matrix.transpose (incidence S r)).rank = _ at he
  rw [Matrix.rank_transpose] at he
  change Module.finrank ℚ (LinearMap.range (incidence S r).mulVecLin) = _ at he
  unfold Harmonic downMap
  rw [ite_eq_right (show r≠0 by omega)]
  have hf:=LinearMap.finrank_range_add_finrank_ker (incidence S r).mulVecLin
  rw [he,Module.finrank_fintype_fun_eq_card,card_layer] at hf
  omega

theorem finrank_harmonic_zero (S:Finset α) : Module.finrank ℚ (Harmonic S 0)=1 := by
  classical
  unfold Harmonic downMap
  rw [ite_eq_left rfl,LinearMap.ker_zero,finrank_top,Module.finrank_fintype_fun_eq_card,card_layer,Nat.choose_zero_right]

#print axioms finrank_harmonic
#print axioms finrank_harmonic_zero

end
end CapeZemel
