module
public import SSUnifDenseMap

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- The integer balanced rectangle bound is strictly larger than a rectangle
with one side of length 1 whenever the slack n-k is at least 2. -/
theorem dense_balanced_strict {h : ℕ} (hh : 2≤h) :
    h+1 < ((h+2)/2)*((h+3)/2) := by
  let q:=(h+2)/2
  let r:=(h+3)/2
  have hq : 2≤q := by dsimp [q];omega
  have hr : 2≤r := by dsimp [r];omega
  have hsum : q+r=h+2 := by dsimp [q,r];omega
  have h1 : q*r≥q+r := by
    have h3 : 2*r≤q*r := Nat.mul_le_mul_right r hq
    have h4 : 2*q≤q*r := by simpa only [Nat.mul_comm 2 q] using Nat.mul_le_mul_left q hr
    omega
  show h+1 < q*r
  omega

/-- Without any asymptotic assumption, if every pair intersection has more
than half the ambient sites (with the endpoint rounding specified), all
members of an extremal family are actual integer progressions. -/
theorem extremizer_pure_dense {k n : ℕ} {F : Finset (Finset ℕ)}
    (hk : 2≤k) (hkn : k<n) (hdense : n+1<2*k)
    (hF : IsExtremalK k n F) : ∀ S∈F,IsProg S := by
  classical
  have hlow := balanced_interval_lower hk hkn.le hF
  have hbig : 2≤F.card := by
    have h1 : 1≤(n-k+2)/2 := by omega
    have h2 : 2≤(n-k+3)/2 := by omega
    have hh := Nat.mul_le_mul h1 h2
    simpa only [one_mul] using hh.trans hlow
  obtain ⟨u,hu,hv,hcore⟩:=dense_common_core hF.1 hk hdense hbig
  let v:=u+k-1
  have huv : u<v := by dsimp [v];omega
  let Q:=denseRect n u v
  have hcodes : ∀ S∈F,∃ p : ℕ×ℕ,denseCodeSpec F S n u v p :=
    fun S hS=>dense_code_exists hk hdense hF.1 hu hv hcore hS
  choose code hcode using hcodes
  let f : Finset ℕ→ℕ×ℕ := fun S=>if hS:S∈F then code S hS else (0,0)
  have hf : ∀ S∈F,denseCodeSpec F S n u v (f S) := by
    intro S hS
    simp only [f,dite_eq_left hS]
    exact hcode S hS
  have hin : Set.InjOn f (F : Set (Finset ℕ)) := by
    intro S hS T hT he
    exact dense_code_inj hk hdense hF.1 huv.le hcore hS hT (hf S hS) (he.symm ▸ hf T hT)
  have hsub : F.image f ⊆ Q := by
    intro p hp
    obtain ⟨S,hS,rfl⟩:=mem_image.mp hp
    exact (hf S hS).1
  have himg : (F.image f).card=F.card:=card_image_of_injOn hin
  have hcard : F.card≤Q.card := by rw [←himg]; exact card_le_card hsub
  intro S hS
  by_contra hbad
  by_cases hmiddle : 1<u ∧ v<n
  · obtain ⟨z,hz⟩:=dense_has_bad huv (hcore S hS) hbad
    have hzg := ext_row_ground hF.1 hS hz.1
    have hout := denseBad_outside (hcore S hS) hz
    let p : ℕ×ℕ := if z<u then (z,v+1) else (u-1,z)
    have hp : p∈Q ∧ p.1<u ∧ v<p.2 ∧ z∈Icc p.1 p.2 := by
      rcases hout with hl|hr
      · simp only [p,ite_eq_left hl,Q,denseRect_mem,mem_Icc]
        exact ⟨⟨(mem_Icc.mp hzg).1,hl.le,by omega,by omega⟩,
          hl,by omega,le_rfl,by omega⟩
      · have hzr : ¬z<u := by omega
        simp only [p,ite_eq_right hzr,Q,denseRect_mem,mem_Icc]
        exact ⟨⟨by omega,by omega,hr.le,(mem_Icc.mp hzg).2⟩,
          by omega,hr,by omega,le_rfl⟩
    have hmiss : Icc p.1 p.2∉F :=
      dense_bad_interval_missing hk hdense hF.1 huv hcore hS hbad hz hp.1 hp.2.2.2
    have hno : p∉F.image f := by
      intro hmem
      obtain ⟨T,hT,he⟩:=mem_image.mp hmem
      have hh : denseCodeSpec F T n u v p := he ▸ hf T hT
      rcases hh.2 with ⟨_,hrep⟩|⟨_,w,hw,hm,_⟩
      · exact hmiss (hrep ▸ hT)
      · by_cases hwl : w<u
        · rw [denseMark,ite_eq_left hwl] at hm
          have hh := congrArg Prod.snd hm
          exact (ne_of_gt hp.2.2.1) hh
        · rw [denseMark,ite_eq_right hwl] at hm
          have hh := congrArg Prod.fst hm
          exact (ne_of_lt hp.2.1) hh
    have hproper : F.image f ⊂ Q := Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub,fun he=>hno (he.symm ▸ hp.1)⟩
    have hlt : F.card<Q.card := by rw [←himg]; exact card_lt_card hproper
    have hcomp := hF.2 _ (denseFamily_ok hk hu hv)
    rw [denseFamily_card huv.le] at hcomp
    exact (Nat.not_lt_of_ge hcomp) hlt
  · have hboundary : u=1 ∨ v=n := by omega
    have hQ : Q.card=n-k+1 := by
      change (denseRect n u v).card=n-k+1
      rw [denseRect_card hv]
      rcases hboundary with hu1|hvn
      · rw [hu1,one_mul]
        omega
      · have he : u+k-1=n := hvn
        rw [he,Nat.sub_self,zero_add,mul_one]
        omega
    by_cases hslack : 2≤n-k
    · have hlt := dense_balanced_strict hslack
      rw [hQ] at hcard
      omega
    · have hsmall : n=k+1 := by omega
      have hUsub : Icc u v⊆S := hcore S hS
      have hUc : (Icc u v).card=k := by rw [Nat.card_Icc]; dsimp [v];omega
      have hproper : Icc u v ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨hUsub,fun he=>hbad (he ▸ hasStep_prog (interval_hasStep huv))⟩
      have hSc := card_lt_card hproper
      rw [hUc] at hSc
      have hground := ext_row_ground hF.1 hS
      have hg : (Icc 1 n).card=n := by simp [Nat.card_Icc]
      have he : S=Icc 1 n := Finset.eq_of_subset_of_card_le hground (by rw [hg];omega)
      apply hbad
      rw [he]
      exact hasStep_prog (interval_hasStep (by omega))

end SimonovitsSos

#print axioms SimonovitsSos.extremizer_pure_dense
