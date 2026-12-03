import UCSizeProjectionBudget
import UCSizeCanonical

/-!
All-cardinality stability for the actual union-closed size problem. This is
a source-only proof draft, not a verification receipt. It uses no external
isoperimetric stability premise. Credit: Balla--Bollobás--Eccles exact
minimizer, Reimer disjoint intervals, Eccles rooted compression, and the
Ellis--Keller--Lifshitz hereditary stability method reconstructed locally.
-/
namespace UCSizeStability
open Finset FalgasRavry
open EcclesDimensionFree (weight SimplyRooted rootFamily IsLower)
open EcclesDimensionFree.Elem (W)
open scoped BigOperators
noncomputable section
universe v
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Inclusive of the one-row family and of exact powers of two. The shape
allows only permutation of coordinates and unused coordinates, not flips. -/
def MinimizerShape (m:ℕ) (G:Family α) : Prop :=
  (m=1 ∧ G={∅}) ∨ ∃ (J:Finset α) (x:α) (l:List α),
    x∈J ∧ l.Nodup ∧ l.toFinset=J.erase x ∧ m≤2^J.card ∧ 2^J.card<2*m ∧
      G=canonical J x l (2^J.card-m)

def oneRate : ℕ := 2*Hered.scale+(2*rootRate+2*Hered.scale+1)*(2+3*Hered.scale)
def shapeRate : ℕ := 2*(oneRate+1)

private theorem combine (r d e h s E z:ℕ)
    (hr:r≤rootRate*d) (he:e≤d) (hh:h≤Hered.scale*E) (hs:s+d≤2*E+3*h)
    (hz:z≤2*h+s+2*r+2*(Hered.scale*e)) : z≤oneRate*E := by
  let A:=2*rootRate+2*Hered.scale+1
  have hsa : s+(2*rootRate+2*Hered.scale)*d≤A*(s+d) := by
    have h₀ : 1≤A := by dsimp [A];omega
    have h₁ : (2*rootRate+2*Hered.scale)≤A := by dsimp [A];omega
    have hu:=Nat.mul_le_mul_right s h₀
    have hv:=Nat.mul_le_mul_right d h₁
    rw [Nat.mul_add]
    simp only [one_mul] at hu
    omega
  have hR := Nat.mul_le_mul_left 2 hr
  have hE := Nat.mul_le_mul_left (2*Hered.scale) he
  have hzb : z≤2*h+A*(s+d) := by
    rw [Nat.add_mul] at hsa
    rw [Nat.mul_assoc] at hE
    rw [←Nat.mul_assoc] at hR
    omega
  have hsum : 2*E+3*h≤2*E+3*(Hered.scale*E) :=
    Nat.add_le_add_left (Nat.mul_le_mul_left 3 hh) _
  calc
    z≤2*h+A*(s+d) := hzb
    _≤2*(Hered.scale*E)+A*(2*E+3*(Hered.scale*E)) :=
      Nat.add_le_add (Nat.mul_le_mul_left 2 hh) (Nat.mul_le_mul_left A (hs.trans hsum))
    _=oneRate*E := by unfold oneRate A;ring

private theorem cross_ground_nonneg {β:Type v} [DecidableEq β] [Fintype β]
    (U:Family β) (hU:UnionClosed U) (k:ℕ) (hm:2^k<2*U.card) :
    0≤excess U k := by
  have hco : U.card≤2^(Fintype.card β) := by
    calc U.card≤(univ:Finset β).powerset.card :=
            card_le_card (fun _ _=>mem_powerset.mpr (subset_univ _))
         _=_ := by simp
  have hk:k≤Fintype.card β := by
    by_contra! h
    have h':=Nat.pow_le_pow_right (by decide : 0<2) (show Fintype.card β+1≤k by omega)
    rw [pow_succ] at h'
    omega
  let l:=(univ:Finset β).toList
  have hall(i:β):i∈l:=by simp [l]
  have he:=actual_downset_le hU l hall k hk
  exact (show (0:ℤ)≤Hered.deficit (upperComplements U l) by positivity).trans he

/-- No surrogate families: arbitrary finite UC input, exact minimizer *also of
global minimum weight among UC families on any finite ground*, genuine
symmetric-difference control by the exact integer excess, every cardinality. -/
theorem all_cardinality_linear_stability (F:Family α) (hF:UnionClosed F) (hn:F.Nonempty) :
    ∃G:Family α, UnionClosed G ∧ G.card=F.card ∧ MinimizerShape F.card G ∧
      (∀ {β:Type v} [DecidableEq β] [Fintype β],∀U:Family β,UnionClosed U→
          U.card=F.card→weight G≤weight U) ∧
      Hered.familyDistance F G≤shapeRate*(weight F-weight G) := by
  classical
  by_cases hone:F.card=1
  · obtain ⟨A,he⟩:=card_eq_one.mp hone
    subst F
    let G:Family α:={∅}
    have hGC : UnionClosed G := by
      intro X hx Y hy
      obtain rfl: X=∅:=mem_singleton.mp hx
      obtain rfl: Y=∅:=mem_singleton.mp hy
      simp [G]
    have hG0:weight G=0:=by simp [G,weight]
    refine ⟨G,hGC,by simp [G],Or.inl ⟨by simp,rfl⟩,?_,?_⟩
    · intro β _ _ U _ _
      rw [hG0]
      exact Nat.zero_le _
    · by_cases hA:A=∅
      · subst A;simp [Hered.familyDistance,G,hG0]
      · have ha:0<A.card:=card_pos.mpr (nonempty_iff_ne_empty.mpr hA)
        have hmiss : Hered.familyDistance ({A}:Family α) G≤2 := by
          unfold Hered.familyDistance
          have h1:=card_le_card (show ({A}:Family α)\G⊆{A} from sdiff_subset)
          have h2:=card_le_card (show G\({A}:Family α)⊆G from sdiff_subset)
          simpa [G] using Nat.add_le_add h1 h2
        have hK : 2≤shapeRate := by unfold shapeRate;omega
        have hmul:=Nat.mul_le_mul_left shapeRate (show 1≤A.card by omega)
        simp only [Nat.mul_one] at hmul
        rw [hG0,Nat.sub_zero,weight,sum_singleton]
        exact hmiss.trans (hK.trans hmul)
  · obtain ⟨J,hM,hM',hEn,herr⟩:=localization hF hn
    let M:=2^J.card
    let E:=(excess F J.card).toNat
    have hEc : (E:ℤ)=excess F J.card:=Int.toNat_of_nonneg hEn
    have hJ : J.Nonempty := by
      by_contra h
      have hj:J=∅:=not_nonempty_iff_eq_empty.mp h
      have hpos:=card_pos.mpr hn
      simp only [hj,card_empty,pow_zero] at hM
      omega
    let C:=projected F J
    let B:=J.powerset\C
    let h:=F.card-C.card
    let t:=M-F.card
    let Δ:=rootLoss B
    let s:=exteriorSpill F J
    have hC : C⊆J.powerset:=fun _ ha=>mem_powerset.mpr (projected_support F J _ ha)
    have hCsize:C.card≤F.card:=card_image_le
    have hCsum:C.card+h=F.card:=by dsimp [h];omega
    have hBsum:B.card+C.card=M:=by
      simpa only [B,M,card_powerset] using card_sdiff_add_card_eq_card hC
    have hbd:t≤B.card:=by change M-F.card≤B.card;omega
    have hBh:B.card-t=h:=by change B.card-(M-F.card)=F.card-C.card;omega
    have hroot:SimplyRooted B:=complement_simplyRooted J (projected_unionClosed hF J)
    have hBs:Hered.support B J:=fun _ ha=>mem_powerset.mp (mem_sdiff.mp ha).1
    obtain ⟨x,hx,hr₀⟩:=actual_majority_root J hJ B hroot hBs
    let r:=B.card-(rootFamily B x).card
    have hr:r≤rootRate*Δ:=by dsimp only [r,Δ];omega
    let l₀:=(univ:Finset α).toList
    let ord:=l₀++[x]
    have hall (i:α):i∈ord:=by simp [ord,l₀]
    let D:=EcclesDimensionFree.downImage B ord
    have hD:IsLower D:=EcclesDimensionFree.final_downset B ord hall
    have hDs:Hered.support D J:=down_preserves_support hBs ord
    have hDc:D.card=B.card:=EcclesDimensionFree.downImage_card B ord
    have hT:rootTail B x⊆D:=rootTail_in_first B x l₀
    have hEdown:Hered.deficit D≤Δ:=down_deficit_le hroot ord hall
    have hhalf : 2*2^(J.erase x).card=M := by
      dsimp only [M]
      rw [←card_erase_add_one hx,pow_succ,Nat.mul_comm]
    have htJ : t≤2^(J.erase x).card := by dsimp only [M] at hhalf;dsimp [t,M];omega
    obtain ⟨l,hl,hord,hh⟩:=root_shape J B D x hx hD hDs hDc hT t hbd htJ
    let H:=Hered.orderedColex l t
    let cone:=rootCone x H
    let G:=canonical J x l t
    have hGC:=canonical_unionClosed J x l t hord
    have hshape:=canonical_card_weight J x l t hx hl hord htJ
    change G.card+t=M ∧ weight G+W G.card+M=(J.card+1)*G.card at hshape
    have hMt : M-F.card=t := rfl
    have hMG : G.card+t=M:=hshape.1
    have hMf : F.card≤M:=hM
    have hGc:G.card=F.card:=by omega
    have hzero : (weight G:ℤ)+(W F.card:ℤ)+(2:ℤ)^J.card=((J.card:ℤ)+1)*F.card := by
      have hh':=hshape.2
      rw [hGc] at hh'
      exact_mod_cast hh'
    have hEe:excess F J.card=(weight F:ℤ)-(weight G:ℤ) := by
      unfold excess
      linarith only [hzero]
    have hNat:E=weight F-weight G:=by omega
    have hsl:=actual_projection_loss hF J
    change (s:ℤ)+Δ≤2*excess F J.card+3*h at hsl
    rw [←hEc] at hsl
    have hs:s+Δ≤2*E+3*h:=by exact_mod_cast hsl
    have hFG: (F\C).card≤h+s:=projection_missing hF J
    have hcone: cone⊆J.powerset:=cone_in_cube (t:=t) hx hord
    have hConeSize:cone.card=t:=by
      have h0:=card_sdiff_add_card_eq_card hcone
      change G.card+cone.card=J.powerset.card at h0
      rw [card_powerset] at h0
      omega
    have hCG : (C\G).card≤(B\cone).card := by
      have hsub : C\G⊆cone\B := by
        intro A ha
        obtain ⟨hc,hnA⟩:=mem_sdiff.mp ha
        have hg:A∈cone:=by
          by_contra hnot
          exact hnA (mem_sdiff.mpr ⟨hC hc,hnot⟩)
        exact mem_sdiff.mpr ⟨hg,fun hBA=>(mem_sdiff.mp hBA).2 hc⟩
      have h₁:=card_sdiff_add_card_inter B cone
      have h₂:=card_sdiff_add_card_inter cone B
      rw [inter_comm cone B] at h₂
      exact (card_le_card hsub).trans (by omega)
    have hdiag:=Hered.missing_triangle F C G
    have hfinal0:(F\G).card≤2*h+s+2*r+2*(Hered.scale*Hered.deficit D) := by
      change (B\cone).card≤2*r+2*(Hered.scale*Hered.deficit D)+(B.card-t) at hh
      omega
    have hFinal:=combine r Δ (Hered.deficit D) h s E (F\G).card hr hEdown herr hs hfinal0
    refine ⟨G,hGC,hGc,Or.inr ⟨J,x,l,hx,hl,hord,hM,hM',rfl⟩,?_,?_⟩
    · intro β _ _ U hU huc
      have hpos:=cross_ground_nonneg U hU J.card (by rw [huc];exact hM')
      unfold excess at hpos
      rw [huc] at hpos
      have hres:(weight G:ℤ)≤weight U:=by linarith only [hzero,hpos]
      exact_mod_cast hres
    · rw [Hered.distance_eq_double hGc.symm,←hNat]
      have hmul:=Nat.mul_le_mul_left 2 hFinal
      unfold shapeRate
      have hp : 2*oneRate≤2*(oneRate+1):=by omega
      exact hmul.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right E hp)

#print axioms all_cardinality_linear_stability
end
end UCSizeStability
