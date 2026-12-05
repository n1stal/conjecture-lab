module
public import SSExtFringe

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

noncomputable def strongSteps (n m : ℕ) (F : Finset (Finset ℕ)) : Finset ℕ :=
  (Icc 1 n).filter fun d => ∃ S∈apDir F d,S⊆safeSet n m

lemma strongSteps_spec {n m d : ℕ} {F : Finset (Finset ℕ)}
    (hd : d∈strongSteps n m F) :
    0<d ∧ d≤n ∧ ∃ S∈apDir F d,S⊆safeSet n m := by
  obtain ⟨h1,h2⟩:=mem_filter.mp hd
  exact ⟨(mem_Icc.mp h1).1,(mem_Icc.mp h1).2,h2⟩

/-- If a direction has no entirely safe member, all its native intervals
touch an endpoint fringe, which gives a linear-width rectangle bound. -/
theorem nonstrong_upper {k n m d : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hd : 0<d) (hdn : d≤n) (hm : m≤n)
    (hno : d∉strongSteps n m F) :
    (apDir F d).card≤2*(m/d+2)*(n/d+1) := by
  classical
  let A := apDir F d
  change A.card≤_
  by_cases hA : A.Nonempty
  · have hex : ∀ S : Finset ℕ, ∃ r b : ℕ,S∈A →
        r<d ∧ S=nativeAP d r b S.card := by
      intro S
      by_cases hS:S∈A
      · obtain ⟨_,_,r,b,hr,hrep⟩:=(mem_filter.mp hS).2
        exact ⟨r,b,fun _=>⟨hr,hrep⟩⟩
      · exact ⟨0,0,fun h=>False.elim (hS h)⟩
    choose r b hrep using hex
    obtain ⟨T,hT⟩:=hA
    let r0 := r T
    have hr0 : r0<d := (hrep T hT).1
    have hres : ∀ S∈A,r S=r0 := by
      intro S hS
      by_cases he:S=T
      · subst S; rfl
      · obtain ⟨x,hx⟩:=arithInter_nonempty hF.1 (mem_filter.mp hS).1 (mem_filter.mp hT).1 he
        have hxS := (mem_inter.mp hx).1
        have hxT := (mem_inter.mp hx).2
        rw [(hrep S hS).2] at hxS
        rw [(hrep T hT).2] at hxT
        exact (native_index hd (hrep S hS).1 hxS).1.symm.trans (native_index hd hr0 hxT).1
    let last := fun S : Finset ℕ=>b S+S.card-1
    have hsize : ∀ S∈A,2≤S.card := fun S hS=>(mem_filter.mp hS).2.2.1
    have hrep0 : ∀ S∈A,S=nativeAP d r0 (b S) S.card := by
      intro S hS
      simpa only [hres S hS] using (hrep S hS).2
    have hlo : ∀ S∈A,r0+d*b S∈S := by
      intro S hS
      have hh := native_start_mem (d:=d) (r:=r0) (b:=b S) (k:=S.card)
        (by have :=hsize S hS;omega)
      exact Eq.mpr (congrArg (fun P : Finset ℕ=>r0+d*b S∈P) (hrep0 S hS)) hh
    have hhi : ∀ S∈A,r0+d*last S∈S := by
      intro S hS
      have hh : r0+d*last S∈nativeAP d r0 (b S) S.card := by
        refine mem_nativeAP.mpr ⟨last S,?_,?_,rfl⟩ <;> have :=hsize S hS <;> dsimp [last] <;> omega
      exact Eq.mpr (congrArg (fun P : Finset ℕ=>r0+d*last S∈P) (hrep0 S hS)) hh
    have hlast : ∀ S∈A,last S≤n/d := by
      intro S hS
      have hh:=(mem_Icc.mp (ext_row_ground hF (mem_filter.mp hS).1 (hhi S hS))).2
      exact (Nat.le_div_iff_mul_le hd).mpr (by nlinarith)
    have hb : ∀ S∈A,b S≤last S := by
      intro S hS
      have :=hsize S hS
      dsimp [last]
      omega
    have hend : ∀ S∈A,∀ x∈S,r0+d*b S≤x ∧ x≤r0+d*last S := by
      intro S hS x hx
      rw [(hrep S hS).2,hres S hS] at hx
      obtain ⟨i,hi,hj,he⟩:=mem_nativeAP.mp hx
      have hg : i≤last S := by dsimp [last]; omega
      have hl := Nat.mul_le_mul_left d hi
      have hu := Nat.mul_le_mul_left d hg
      omega
    let L := A.filter fun S=>r0+d*b S≤m
    let R := A.filter fun S=>¬r0+d*b S≤m
    have hrbad : ∀ S∈R,n-m<r0+d*last S := by
      intro S hS
      obtain ⟨hSA,hstart⟩:=mem_filter.mp hS
      by_contra hh
      have hsafe : S⊆safeSet n m := by
        intro x hx
        have h := hend S hSA x hx
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      exact hno (mem_filter.mpr ⟨mem_Icc.mpr ⟨hd,hdn⟩,S,hSA,hsafe⟩)
    have hinj : Set.InjOn (fun S : Finset ℕ=>(b S,last S)) A := by
      intro S hS U hU he
      have h1 := congrArg Prod.fst he
      have h2 := congrArg Prod.snd he
      change b S=b U at h1
      change last S=last U at h2
      have hs:=hsize S hS
      have hu:=hsize U hU
      have hcard : S.card=U.card := by dsimp [last] at h2; omega
      calc S=nativeAP d (r S) (b S) S.card := (hrep S hS).2
           _=nativeAP d (r U) (b U) U.card := by rw [hres S hS,hres U hU,h1,hcard]
           _=U := (hrep U hU).2.symm
    have hLcard : L.card≤(m/d+1)*(n/d+1) := by
      have hcount : L.card≤((range (m/d+1)).product (range (n/d+1))).card := by
        apply card_le_card_of_injOn (fun S : Finset ℕ=>(b S,last S))
        · intro S hS
          obtain ⟨hSA,hl⟩:=mem_filter.mp hS
          have hh : b S≤m/d := (Nat.le_div_iff_mul_le hd).mpr (by nlinarith)
          change (b S,last S)∈(range (m/d+1)).product (range (n/d+1))
          exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by have:=hlast S hSA; omega)⟩
        · intro S hS U hU he
          exact hinj (mem_filter.mp hS).1 (mem_filter.mp hU).1 he
      simpa [card_product] using hcount
    have hRcard : R.card≤(n/d+1)*(m/d+2) := by
      have hcount : R.card≤((range (n/d+1)).product (range (m/d+2))).card := by
        apply card_le_card_of_injOn (fun S : Finset ℕ=>(b S,n/d-last S))
        · intro S hS
          have hSA: S∈A :=(mem_filter.mp hS).1
          have hle := hlast S hSA
          have h1 := (hb S hSA).trans hle
          have hh := hrbad S hS
          have hdiv := Nat.div_mul_le_self n d
          have hsum : n-m+m=n := by omega
          have heq : (n/d-last S)*d+last S*d=(n/d)*d := by
            rw [←Nat.add_mul,Nat.sub_add_cancel hle]
          have hdiff : (n/d-last S)*d≤m+d := by nlinarith
          have hmd : n/d-last S≤m/d+1 := by
            by_contra hnot
            have hc : m/d+2≤n/d-last S := by omega
            have hm0:=Nat.mul_le_mul_right d hc
            have hm1:=Nat.mod_add_div m d
            have hm2:=Nat.mod_lt m hd
            nlinarith
          change (b S,n/d-last S)∈(range (n/d+1)).product (range (m/d+2))
          exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_range.mpr (by omega)⟩
        · intro S hS U hU hf
          have hd1 := congrArg Prod.fst hf
          have hd2 := congrArg Prod.snd hf
          change b S=b U at hd1
          change n/d-last S=n/d-last U at hd2
          have hs:=hlast S (mem_filter.mp hS).1
          have hu:=hlast U (mem_filter.mp hU).1
          have hl : last S=last U := by omega
          exact hinj (mem_filter.mp hS).1 (mem_filter.mp hU).1 (Prod.ext hd1 hl)
      simpa [card_product] using hcount
    have he : L.card+R.card=A.card := Finset.card_filter_add_card_filter_not (s:=A) (fun S=>r0+d*b S≤m)
    rw [←he]
    calc
      _ ≤ (m/d+1)*(n/d+1)+(n/d+1)*(m/d+2) := Nat.add_le_add hLcard hRcard
      _ ≤ (m/d+2)*(n/d+1)+(n/d+1)*(m/d+2) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right (n/d+1) (by omega)) _
      _ = _ := by ring
  · rw [not_nonempty_iff_eq_empty.mp hA,card_empty]
    omega

end SimonovitsSos
