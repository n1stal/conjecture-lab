module
public import Rectangle
public import NegativeShapes

@[expose] public section
open Finset Polynomial
namespace BrentiHilbert

theorem rowLen_le_Dcol_succ (μ:YoungDiagram) : μ.rowLen 0≤Dcol μ+1 := by
  let E : ℕ ↪ (ℕ×ℕ) := ⟨fun j=>(0,j+1),fun i j h=>by have hh:i+1=j+1:=congrArg Prod.snd h;omega⟩
  let S := (range (μ.rowLen 0-1)).map E
  have hS : S⊆outsideCol μ := by
    intro a ha
    obtain ⟨j,hj,rfl⟩:=mem_map.mp ha
    have hh:j<μ.rowLen 0-1:=mem_range.mp hj
    refine mem_filter.mpr ⟨?_,?_⟩
    · exact YoungDiagram.mem_iff_lt_rowLen.mpr (show j+1<μ.rowLen 0 by omega)
    · change j+1≠0
      omega
  have hcard: S.card=μ.rowLen 0-1:=by simp [S]
  have hh:=card_le_card hS
  change S.card≤Dcol μ at hh
  omega

theorem firstRow_two (μ:YoungDiagram) (H:0<Dcol μ) : 2≤μ.rowLen 0 := by
  obtain ⟨a,ha⟩:=outside_col_mem μ H
  have hm:(0,a.val.2)∈μ:=μ.up_left_mem (Nat.zero_le _) (le_refl _) a.property
  have hlt:=YoungDiagram.mem_iff_lt_rowLen.mp hm
  omega

def LowerClaim (μ:YoungDiagram):Prop := μ.card*(μ.card-3)≤2*fcount μ

theorem lower_near_two (μ:YoungDiagram) (hn:11≤μ.card)
    (hr:Drow μ=2)
    (ih:∀ν:YoungDiagram,9≤ν.card→ν.card<μ.card→2≤Drow ν→2≤Dcol ν→LowerClaim ν) :
    LowerClaim μ := by
  have hsum:=top_rowLen_sum μ
  have hdc:=rowLen_le_Dcol_succ μ
  obtain ⟨c,hc⟩:=top_corner μ (by omega) (by omega)
  obtain ⟨e,he⟩:=outside_corner μ (by omega)
  have hne:c≠e:=by intro h;exact he (h ▸ hc)
  have hr1:Drow (drop μ c)=2:=by rw [drop_Drow_exact,ite_eq_left hc,hr]
  have hr2:Drow (drop μ e)=1:=by rw [drop_Drow_exact,ite_eq_right he,hr]
  have hdc1:=drop_Dcol_bound μ c
  have hsize1:=drop_card μ c
  have hsize2:=drop_card μ e
  have hf1:=ih (drop μ c) (by omega) (by omega) (by omega) (by omega)
  have hf2:=near_row_count (drop μ e) hr2
  have hsumf:=fcount_ge_two μ c e hne
  unfold LowerClaim at hf1 ⊢
  rw [hsize1,show μ.card-1-3=μ.card-4 by omega] at hf1
  rw [hsize2,show μ.card-1-1=μ.card-2 by omega] at hf2
  have hidentity : (μ.card-1)*(μ.card-4)+2*(μ.card-2)=μ.card*(μ.card-3) := by
    have h1:μ.card-1+1=μ.card:=by omega
    have h2:μ.card-4+4=μ.card:=by omega
    have h3:μ.card-2+2=μ.card:=by omega
    have h4:μ.card-3+3=μ.card:=by omega
    nlinarith
  omega

theorem lower_two_corners (μ:YoungDiagram) (hn:11≤μ.card)
    (hr:3≤Drow μ) (hc:3≤Dcol μ)
    (c e:Corner μ) (hne:c≠e)
    (ih:∀ν:YoungDiagram,9≤ν.card→ν.card<μ.card→2≤Drow ν→2≤Dcol ν→LowerClaim ν) :
    LowerClaim μ := by
  have hrc:=drop_Drow_bound μ c
  have hcc:=drop_Dcol_bound μ c
  have hre:=drop_Drow_bound μ e
  have hce:=drop_Dcol_bound μ e
  have hsize1:=drop_card μ c
  have hsize2:=drop_card μ e
  have hf1:=ih (drop μ c) (by omega) (by omega) (by omega) (by omega)
  have hf2:=ih (drop μ e) (by omega) (by omega) (by omega) (by omega)
  have hsum:=fcount_ge_two μ c e hne
  unfold LowerClaim at hf1 hf2 ⊢
  rw [hsize1,show μ.card-1-3=μ.card-4 by omega] at hf1
  rw [hsize2,show μ.card-1-3=μ.card-4 by omega] at hf2
  have hineq:μ.card*(μ.card-3)≤2*((μ.card-1)*(μ.card-4)):=by
    have h1:μ.card-1+1=μ.card:=by omega
    have h2:μ.card-4+4=μ.card:=by omega
    have h3:μ.card-3+3=μ.card:=by omega
    have hs:0≤(μ.card-11)*(μ.card-7):=Nat.zero_le _
    have h4:μ.card-11+11=μ.card:=by omega
    have h5:μ.card-7+7=μ.card:=by omega
    nlinarith
  omega

theorem lower_rect (μ:YoungDiagram) (hn:11≤μ.card)
    (hr:3≤Drow μ) (hc:3≤Dcol μ) (c:Corner μ)
    (H:∀e:Corner μ,e=c)
    (ih:∀ν:YoungDiagram,9≤ν.card→ν.card<μ.card→2≤Drow ν→2≤Dcol ν→LowerClaim ν) :
    LowerClaim μ := by
  obtain ⟨ha,hb⟩:=rectangle_positive μ c H (by omega) (by omega)
  obtain ⟨hR,hC⟩:=rectangle_defect μ c H hn (by omega) (by omega)
  obtain ⟨a,b,hne⟩:=drop_rectangle_two μ c H ha hb
  have hr1:=drop_Drow_bound μ c
  have hc1:=drop_Dcol_bound μ c
  have hRa:=drop_Drow_bound (drop μ c) a
  have hCa:=drop_Dcol_bound (drop μ c) a
  have hRb:=drop_Drow_bound (drop μ c) b
  have hCb:=drop_Dcol_bound (drop μ c) b
  have hd0:=drop_card μ c
  have hd1:=drop_card (drop μ c) a
  have hd2:=drop_card (drop μ c) b
  have hf1:=ih (drop (drop μ c) a) (by omega) (by omega) (by omega) (by omega)
  have hf2:=ih (drop (drop μ c) b) (by omega) (by omega) (by omega) (by omega)
  have hfg:=fcount_ge_two (drop μ c) a b hne
  have hfc:=fcount_ge_drop μ c
  unfold LowerClaim at hf1 hf2 ⊢
  rw [hd1,hd0,show μ.card-1-1=μ.card-2 by omega,show μ.card-2-3=μ.card-5 by omega] at hf1
  rw [hd2,hd0,show μ.card-1-1=μ.card-2 by omega,show μ.card-2-3=μ.card-5 by omega] at hf2
  have hh:μ.card*(μ.card-3)≤2*((μ.card-2)*(μ.card-5)):=by
    have h1:μ.card-2+2=μ.card:=by omega
    have h2:μ.card-5+5=μ.card:=by omega
    have h3:μ.card-3+3=μ.card:=by omega
    have h4:μ.card-11+11=μ.card:=by omega
    have hs:0≤(μ.card-11)*(μ.card-11):=Nat.zero_le _
    nlinarith
  omega

theorem lower_all_of_bases
    (base:∀μ:YoungDiagram,(μ.card=9∨μ.card=10)→2≤Drow μ→2≤Dcol μ→LowerClaim μ)
    (μ:YoungDiagram) (hn:9≤μ.card) (hr:2≤Drow μ) (hc:2≤Dcol μ) : LowerClaim μ := by
  induction he:μ.card using Nat.strong_induction_on generalizing μ with
  | ind n ih =>
    by_cases hn':n≤10
    · exact base μ (by omega) hr hc
    · have hlarge:11≤μ.card:=by omega
      have hi:∀ν:YoungDiagram,9≤ν.card→ν.card<μ.card→2≤Drow ν→2≤Dcol ν→LowerClaim ν:=by
        intro ν h9 hs hR hC
        exact ih ν.card (by omega) ν h9 hR hC rfl
      by_cases hr2:Drow μ=2
      · exact lower_near_two μ hlarge hr2 hi
      · by_cases hc2:Dcol μ=2
        · have hnT:11≤μ.transpose.card:=by rwa [transpose_card]
          have hrT:Drow μ.transpose=2:=by rwa [Drow_transpose]
          have hiT:∀ν:YoungDiagram,9≤ν.card→ν.card<μ.transpose.card→2≤Drow ν→2≤Dcol ν→LowerClaim ν:=by
            intro ν h1 h2 h3 h4
            rw [transpose_card] at h2
            exact hi ν h1 h2 h3 h4
          have hh:=lower_near_two μ.transpose hnT hrT hiT
          unfold LowerClaim at hh ⊢
          rwa [transpose_card,fcount_transpose] at hh
        · by_cases ht:∃c e:Corner μ,c≠e
          · obtain ⟨c,e,hne⟩:=ht
            exact lower_two_corners μ hlarge (by omega) (by omega) c e hne hi
          · obtain ⟨c⟩:=exists_corner μ (by omega)
            have H:∀e:Corner μ,e=c:=by
              intro e
              by_contra hn
              exact ht ⟨e,c,hn⟩
            exact lower_rect μ hlarge (by omega) (by omega) c H hi

theorem hilbert_shape_of_lower (μ:YoungDiagram) (hn:10≤μ.card)
    (_hr:2≤Drow μ) (hc:2≤Dcol μ) (H:LowerClaim μ) :
    MacaulayAt μ.card (schurSpecialization μ) := by
  have h2:=firstRow_two μ (by omega)
  have hs:=top_rowLen_sum μ
  unfold LowerClaim at H
  apply hilbert_large_shape μ
  · have hi:32≤μ.card*(μ.card-3):=by
      exact le_trans (by decide : 32≤10*7) (Nat.mul_le_mul hn (by omega))
    omega
  · have hi:2*(4*Drow μ+2)≤μ.card*(μ.card-3):=by
      have h1:μ.card-3+3=μ.card:=by omega
      have h2:μ.card-10+10=μ.card:=by omega
      have h3:0≤(μ.card-10)*(μ.card-1):=Nat.zero_le _
      have h4:μ.card-1+1=μ.card:=by omega
      nlinarith
    omega

#print axioms lower_all_of_bases
end BrentiHilbert
