module
public import SSExtBase

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

theorem apPart_card_sum {k n : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hbig : 2≤F.card) (hk : 2≤k) :
    (apPart F).card = ∑ d ∈ Icc 1 n, (apDir F d).card := by
  classical
  have hu : apPart F = (Icc 1 n).biUnion (apDir F) := by
    ext S
    constructor
    · intro h
      obtain ⟨hS,hP⟩ := mem_filter.mp h
      obtain ⟨d,hd⟩ := hasStep_of_prog hP (hk.trans (ext_row_card hF hbig hS))
      exact mem_biUnion.mpr ⟨d,mem_Icc.mpr ⟨hd.1,hasStep_le_n hF hS hd⟩,
        mem_filter.mpr ⟨hS,hd⟩⟩
    · intro h
      obtain ⟨d,_,hS⟩ := mem_biUnion.mp h
      obtain ⟨hmem,hrep⟩ := mem_filter.mp hS
      exact mem_filter.mpr ⟨hmem,hasStep_prog hrep⟩
  rw [hu]
  apply Finset.card_biUnion
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro S hS hT
  exact hij (hasStep_unique (mem_filter.mp hS).2 (mem_filter.mp hT).2)

theorem apPart_add_croatPart (F : Finset (Finset ℕ)) :
    (apPart F).card + (croatPart F).card = F.card := by
  classical
  simpa [apPart,croatPart] using Finset.card_filter_add_card_filter_not (s:=F) IsProg

private theorem sat_amgm (a b : ℕ) : 4*(a*b)≤(a+b)^2 := by
  zify
  nlinarith [sq_nonneg ((a:ℤ)-(b:ℤ))]

theorem apDir_upper {k n d : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hd : 0<d) :
    (apDir F d).card ≤ upperCell n d := by
  classical
  let A := apDir F d
  change A.card ≤ _
  by_cases hem : A.Nonempty
  · have hex : ∀ S : Finset ℕ, ∃ r b : ℕ, S∈A →
        r<d ∧ S=nativeAP d r b S.card := by
      intro S
      by_cases h : S∈A
      · obtain ⟨_,_,r,b,hr,he⟩ := (Finset.mem_filter.mp h).2
        exact ⟨r,b,fun _ => ⟨hr,he⟩⟩
      · exact ⟨0,0,fun z => (h z).elim⟩
    choose r b hrep using hex
    have hsize : ∀ S∈A, 2≤S.card := fun S h => (mem_filter.mp h).2.2.1
    obtain ⟨T,hT,hmax⟩ := A.exists_max_image b hem
    let c := b T
    have common : ∀ S∈A, r S=r T ∧ b S≤c ∧ c<b S+S.card := by
      intro S hS
      have hn : (S∩T).Nonempty := by
        by_cases hh : S=T
        · subst S; simpa using Finset.card_pos.mp (by have := hsize T hT; omega : 0<T.card)
        · exact arithInter_nonempty hF.1 (mem_filter.mp hS).1 (mem_filter.mp hT).1 hh
      obtain ⟨x,hx⟩ := hn
      obtain ⟨hxS,hxT⟩ := Finset.mem_inter.mp hx
      have a := native_index hd (hrep S hS).1 ((hrep S hS).2 ▸ hxS)
      have z := native_index hd (hrep T hT).1 ((hrep T hT).2 ▸ hxT)
      change r S=r T ∧ b S≤b T ∧ b T<b S+S.card
      have hle := hmax S hS
      omega
    let last := fun S : Finset ℕ => b S + S.card - 1
    have last_le : ∀ S∈A, last S≤n/d := by
      intro S hS
      have hc := hsize S hS
      have hm : r S+d*last S∈S := by
        apply (congrArg (fun V : Finset ℕ => r S+d*last S∈V) (hrep S hS).2).mpr
        apply mem_nativeAP.mpr
        refine ⟨last S,?_,?_,rfl⟩ <;> dsimp [last] <;> omega
      have hn := (mem_Icc.mp (ext_row_ground hF (mem_filter.mp hS).1 hm)).2
      apply (Nat.le_div_iff_mul_le hd).2
      rw [Nat.mul_comm]
      omega
    have c_le : c≤n/d := by
      have hh:=last_le T hT
      have hc:=hsize T hT
      dsimp [last,c] at *
      omega
    let f := fun S : Finset ℕ => (b S,last S-c)
    have hi : A.card ≤ ((range (c+1)).product (range (n/d-c+1))).card := by
      apply Finset.card_le_card_of_injOn f
      · intro S hS
        apply Finset.mem_product.mpr
        have h1 := (common S hS).2.1
        have h2 := last_le S hS
        change (b S∈range (c+1)) ∧ (last S-c∈range (n/d-c+1))
        simp only [mem_range]
        omega
      · intro S hS U hU hf
        have hb : b S=b U := congrArg Prod.fst hf
        have hl : last S-c=last U-c := congrArg Prod.snd hf
        obtain ⟨hrS,_,hcS⟩ := common S hS
        obtain ⟨hrU,_,hcU⟩ := common U hU
        have hcs := hsize S hS
        have hcu := hsize U hU
        dsimp [last] at hl
        have hc : S.card=U.card := by omega
        calc S = nativeAP d (r S) (b S) S.card := (hrep S hS).2
             _ = nativeAP d (r U) (b U) U.card := by rw [hrS,hrU,hb,hc]
             _ = U := (hrep U hU).2.symm
    have hcprod : ((range (c+1)).product (range (n/d-c+1))).card=(c+1)*(n/d-c+1) := by
      calc _ = (range (c+1)).card*(range (n/d-c+1)).card := Finset.card_product _ _
           _ = _ := by simp
    rw [hcprod] at hi
    apply hi.trans
    unfold upperCell
    apply (Nat.le_div_iff_mul_le (by decide : 0<4)).2
    rw [Nat.mul_comm _ 4]
    apply (sat_amgm _ _).trans
    exact Nat.pow_le_pow_left (by omega : c+1+(n/d-c+1)≤n/d+3) 2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hem,Finset.card_empty]
    exact Nat.zero_le _

end SimonovitsSos
