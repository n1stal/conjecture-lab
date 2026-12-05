module
public import SSExtFinal

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

private theorem uniform_amgm (a b : ℕ) : 4*(a*b)≤(a+b)^2 := by
  zify
  nlinarith [sq_nonneg ((a:ℤ)-(b:ℤ))]

theorem apDir_lowerLength_upper {k n d : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hbig : 2≤F.card) (hk : 2≤k) (hkn : k≤n) (hd : 0<d) :
    4*(apDir F d).card ≤ ((n-k)/d+3)^2 := by
  classical
  let A := apDir F d
  change 4*A.card ≤ _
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
    have span : ∀ S∈A,c+k≤b S+S.card := by
      intro S hS
      have ht : k≤(S∩T).card := by
        by_cases heq : S=T
        · subst S
          simpa using ext_row_card hF hbig (mem_filter.mp hT).1
        · exact hF.2 S (mem_filter.mp hS).1 T (mem_filter.mp hT).1 heq
      have hsub : S∩T⊆(Ico c (b S+S.card)).image (fun i=>r S+d*i) := by
        intro x hx
        obtain ⟨hs0,ht0⟩:=mem_inter.mp hx
        have hs:=native_index hd (hrep S hS).1 ((hrep S hS).2 ▸ hs0)
        have htt:=native_index hd (hrep T hT).1 ((hrep T hT).2 ▸ ht0)
        exact mem_image.mpr ⟨x/d,mem_Ico.mpr ⟨htt.2.1,hs.2.2⟩,by rw [←hs.1,Nat.mod_add_div]⟩
      have hb := ht.trans ((card_le_card hsub).trans card_image_le)
      rw [Nat.card_Ico] at hb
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
    let c' := c+k-1
    have last_lo : ∀ S∈A,c'≤last S := by
      intro S hS; have := span S hS; dsimp [last,c']; omega
    have c'le : c'≤n/d := (last_lo T hT).trans (last_le T hT)
    let f := fun S : Finset ℕ => (b S,last S-c')
    have hi : A.card ≤ ((range (c+1)).product (range (n/d-c'+1))).card := by
      apply Finset.card_le_card_of_injOn f
      · intro S hS
        apply Finset.mem_product.mpr
        have h1 := (common S hS).2.1
        have h2 := last_le S hS
        change (b S∈range (c+1)) ∧ (last S-c'∈range (n/d-c'+1))
        simp only [mem_range]
        omega
      · intro S hS U hU hf
        have hb : b S=b U := congrArg Prod.fst hf
        have hl : last S-c'=last U-c' := congrArg Prod.snd hf
        obtain ⟨hrS,_,hcS⟩ := common S hS
        obtain ⟨hrU,_,hcU⟩ := common U hU
        have hcs := hsize S hS
        have hcu := hsize U hU
        have ls := last_lo S hS
        have lu := last_lo U hU
        dsimp [last] at hl ls lu
        have hc : S.card=U.card := by omega
        calc S = nativeAP d (r S) (b S) S.card := (hrep S hS).2
             _ = nativeAP d (r U) (b U) U.card := by rw [hrS,hrU,hb,hc]
             _ = U := (hrep U hU).2.symm
    have hcprod : ((range (c+1)).product (range (n/d-c'+1))).card=(c+1)*(n/d-c'+1) := by
      calc _ = (range (c+1)).card*(range (n/d-c'+1)).card := Finset.card_product _ _
           _ = _ := by simp
    rw [hcprod] at hi
    have hqd : n/d ≤ (n-k)/d +k := by
      let a:=(n-k)/d
      have ha:=Nat.mod_add_div (n-k) d
      have hm:=Nat.mod_lt (n-k) hd
      have hdiv:=Nat.div_mul_le_self n d
      have hkn' : n-k+k=n := by omega
      have hk' := Nat.mul_le_mul_right k hd
      have hlt : n < (a+k+1)*d := by
        dsimp [a];nlinarith only [ha,hm,hkn',hk']
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).2 hlt)
    calc
      _ ≤ 4*((c+1)*(n/d-c'+1)) := Nat.mul_le_mul_left 4 hi
      _ ≤ (c+1+(n/d-c'+1))^2 := uniform_amgm _ _
      _ ≤ _ := Nat.pow_le_pow_left (by dsimp [c'] at *;omega : _≤(n-k)/d+3) 2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hem,card_empty,Nat.mul_zero]; exact Nat.zero_le _

/-- Native d spans k−1 gaps inside [n]. -/
lemma middle_step_cap {k n d : ℕ} {F : Finset (Finset ℕ)} (hF : AdmissibleK k n F)
    (hbig : 2≤F.card) (hk : 2≤k) {S : Finset ℕ} (hS : S∈F) (hs : HasStep S d) :
    d≤n/(k-1) := by
  obtain ⟨hd,h2,r,b,hr,he⟩:=hs
  have hsk:=ext_row_card hF hbig hS
  have hx : r+d*(b+(k-1))∈S := by
    apply (congrArg (fun V : Finset ℕ => r+d*(b+(k-1))∈V) he).mpr
    exact mem_nativeAP.mpr ⟨b+(k-1),by omega,by omega,rfl⟩
  have hN:=(mem_Icc.mp (ext_row_ground hF hS hx)).2
  exact (Nat.le_div_iff_mul_le (by omega : 0<k-1)).2 (by rw [Nat.mul_add] at hN;omega)

end SimonovitsSos
