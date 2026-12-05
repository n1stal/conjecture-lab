module
public import SSUnifFinal
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

def phaseBox (l r : ℕ) := (range (l+1)).product (range (r+1))
def phaseClip (l r t : ℕ) := (phaseBox l r).filter (fun p => p.1+p.2≤t)
def phaseHalfSquare (c : ℕ) := ((range c).product (range c)).filter (fun p => p.1≤p.2)

lemma phase_half_card (c : ℕ) : c^2≤2*(phaseHalfSquare c).card := by
  classical
  let S:=(range c).product (range c)
  let H:=phaseHalfSquare c
  let swap:=fun p : ℕ×ℕ => (p.2,p.1)
  have hsub : S⊆H∪H.image swap := by
    intro p hp
    by_cases he:p.1≤p.2
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,he⟩)
    · apply mem_union_right;apply mem_image.mpr
      refine ⟨(p.2,p.1),mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp hp).2,(mem_product.mp hp).1⟩,?_⟩,?_⟩
      · exact Nat.le_of_lt (Nat.lt_of_not_ge he)
      · cases p;rfl
  have hc : S.card=c*c := by calc S.card=(range c).card*(range c).card := card_product _ _
                                  _=c*c := by simp
  have h1:=(card_le_card hsub).trans (card_union_le H _)
  have h2 : (H.image swap).card≤H.card := card_image_le
  change c^2≤2*H.card
  rw [hc] at h1
  rw [pow_two];omega

lemma phase_clip_defect {l r t : ℕ} (hl:l≤t) (hr:r≤t) :
    2*(phaseClip l r t).card+(l+r-t)^2 ≤ 2*((l+1)*(r+1)) := by
  classical
  let c:=l+r-t
  let Q:=phaseBox l r
  let G:=phaseClip l r t
  let B:=Q.filter (fun p=>¬p.1+p.2≤t)
  have hs : G.card+B.card=Q.card := card_filter_add_card_filter_not (s:=Q) (fun p=>p.1+p.2≤t)
  have hQ : Q.card=(l+1)*(r+1) := by
    calc Q.card=(range (l+1)).card*(range (r+1)).card := card_product _ _
         _=_ := by simp
  have hc : (phaseHalfSquare c).card≤B.card := by
    apply card_le_card_of_injOn (fun p : ℕ×ℕ => (l-p.1,r-(c-1-p.2)))
    · intro p h
      obtain ⟨hp,hij⟩:=mem_filter.mp h
      have hi:=mem_range.mp (mem_product.mp hp).1
      have hj:=mem_range.mp (mem_product.mp hp).2
      have hlc : c≤l := by dsimp [c];omega
      have hrc : c≤r := by dsimp [c];omega
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (by dsimp;omega),
        mem_range.mpr (by dsimp;omega)⟩,?_⟩
      dsimp; dsimp [c] at *;omega
    · intro p hp z hz h
      obtain ⟨hp,_⟩:=mem_filter.mp hp
      obtain ⟨hz,_⟩:=mem_filter.mp hz
      have hp1:=mem_range.mp (mem_product.mp hp).1
      have hp2:=mem_range.mp (mem_product.mp hp).2
      have hz1:=mem_range.mp (mem_product.mp hz).1
      have hz2:=mem_range.mp (mem_product.mp hz).2
      have he1 : l-p.1=l-z.1 := congrArg Prod.fst h
      have he2 : r-(c-1-p.2)=r-(c-1-z.2) := congrArg Prod.snd h
      apply Prod.ext <;> dsimp [c] at * <;> omega
  have hh:=phase_half_card c
  rw [hQ] at hs
  change 2*G.card+c^2≤2*((l+1)*(r+1))
  omega

/-- Scaled rectangle and triangular cap; exact up to linear endpoint effects. -/
theorem phase_two_algebra {X s L R U V a b : ℕ}
    (hspan : 2*s≤X) (hLR : L+R≤X-s) (hUV : U+V≤X-2*s)
    (hcross1 : L+V≤X-2*s) (hcross2 : U+R≤X-2*s)
    (hunit : 2*a+(L+R-(X-2*s))^2 ≤ 2*((L+1)*(R+1)))
    (htwo : b≤(U/2+1)*(V/2+1)) :
    16*(a+b)+3*(X-3*s)^2 ≤ 8*(X-2*s)^2+100*(X+1) := by
  let A:=L+R
  let B:=U+V
  let T:=X-2*s
  have hsum : A+B≤2*T := by dsimp [A,B,T];omega
  have hA : A≤X-s := hLR
  have hB : B≤T := hUV
  have hAX : A≤X := hA.trans (Nat.sub_le _ _)
  have hBX : B≤X := hB.trans (Nat.sub_le _ _)
  have hamgm (l r : ℕ) : 4*(l*r)≤(l+r)^2 := by
    zify;nlinarith [sq_nonneg ((l:ℤ)-(r:ℤ))]
  have hu0:=hamgm L R
  have hu : 16*a+8*(A-T)^2≤4*A^2+16*(X+1) := by
    dsimp only [A,T] at *
    nlinarith only [hunit,hu0,hAX]
  have hpair := hamgm (U/2+1) (V/2+1)
  have h2 : 2*(U/2+1+(V/2+1)) ≤ B+4 := by dsimp [B];omega
  have h2' := Nat.pow_le_pow_left h2 2
  have hv : 16*b≤ B^2+16*(X+1) := by
    nlinarith only [htwo,hpair,h2',hBX]
  have hc : X-3*s≤T := by dsimp [T];omega
  by_cases hAT : A≤T
  · have h1:=Nat.pow_le_pow_left hAT 2
    have h2:=Nat.pow_le_pow_left hB 2
    have h3:=Nat.pow_le_pow_left hc 2
    nlinarith only [hu,hv,h1,h2,h3,Nat.zero_le ((A-T)^2),Nat.zero_le X]
  · have hAT' : A-T+T=A := by omega
    let J:=2*T-A
    have hJ : J+A=2*T := by dsimp [J];omega
    have hBJ : B≤J := by dsimp [J];omega
    have hQJ : X-3*s≤J := by dsimp [J,T];omega
    have hJ1:=Nat.pow_le_pow_left hBJ 2
    have hJ2:=Nat.pow_le_pow_left hQJ 2
    have he : 4*A^2+J^2+3*J^2 = 8*T^2+8*(A-T)^2 := by
      zify at *
      linear_combination (4*(J:ℤ)-4*(A:ℤ)+8*(T:ℤ))*hJ -
        (8*((A-T:ℕ):ℤ)+8*(A:ℤ)-8*(T:ℤ))*hAT'
    nlinarith only [hu,hv,hJ1,hJ2,he,Nat.zero_le X]

end SimonovitsSos
