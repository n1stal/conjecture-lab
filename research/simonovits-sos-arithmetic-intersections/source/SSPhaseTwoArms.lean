module
public import SSPhaseLargeGeometry
public import SSPhaseTwoCount
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

noncomputable def armL (S : Finset ℕ) : ℕ := phaseLo S - 1
noncomputable def armR (n : ℕ) (S : Finset ℕ) : ℕ := n - phaseHi S

lemma phase_arm_inj {k n d : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) :
    Set.InjOn (fun S=>(armL S,armR n S)) (apDir F d : Set (Finset ℕ)) := by
  intro S hs T ht he
  have hend (U : Finset ℕ) (h : U∈apDir F d) : 1≤phaseLo U ∧ phaseHi U≤n := by
    have hne:=phase_hasStep_nonempty (mem_filter.mp h).2
    exact ⟨(mem_Icc.mp (ext_row_ground hF (mem_filter.mp h).1 (phaseLo_mem hne))).1,
      (mem_Icc.mp (ext_row_ground hF (mem_filter.mp h).1 (phaseHi_mem hne))).2⟩
  obtain ⟨hs1,hs2⟩:=hend S hs
  obtain ⟨ht1,ht2⟩:=hend T ht
  have hl : phaseLo S-1=phaseLo T-1 := congrArg Prod.fst he
  have hr : n-phaseHi S=n-phaseHi T := congrArg Prod.snd he
  apply phase_endpoints_inj F d hs ht
  apply Prod.ext
  · change phaseLo S=phaseLo T;omega
  · change phaseHi S=phaseHi T;omega

lemma phase_even_arm_inj {k n : ℕ} {F : Finset (Finset ℕ)} (hF : AdmissibleK k n F) :
    Set.InjOn (fun S=>(armL S/2,armR n S/2)) (apDir F 2 : Set (Finset ℕ)) := by
  intro S hs T ht he
  have hres:=phase_same_residue hF hs ht
  have hhres:=(phase_hi_modEq_lo (mem_filter.mp hs).2).trans
    (hres.trans (phase_hi_modEq_lo (mem_filter.mp ht).2).symm)
  have h1 : (phaseLo S-1)/2=(phaseLo T-1)/2 := congrArg Prod.fst he
  have h2 : (n-phaseHi S)/2=(n-phaseHi T)/2 := congrArg Prod.snd he
  have hEnd (W : Finset ℕ) (hw : W∈apDir F 2) : 1≤phaseLo W ∧ phaseHi W≤n := by
    have hne:=phase_hasStep_nonempty (mem_filter.mp hw).2
    exact ⟨(mem_Icc.mp (ext_row_ground hF (mem_filter.mp hw).1 (phaseLo_mem hne))).1,
      (mem_Icc.mp (ext_row_ground hF (mem_filter.mp hw).1 (phaseHi_mem hne))).2⟩
  have hm1:(phaseLo S-1)%2=(phaseLo T-1)%2 := Nat.ModEq.sub_right (hEnd S hs).1 (hEnd T ht).1 hres
  have hm2:(n-phaseHi S)%2=(n-phaseHi T)%2 := Nat.ModEq.sub_left (hEnd S hs).2 (hEnd T ht).2 hhres
  apply phase_arm_inj hF hs ht
  apply Prod.ext
  · change phaseLo S-1=phaseLo T-1
    rw [←Nat.mod_add_div (phaseLo S-1) 2,←Nat.mod_add_div (phaseLo T-1) 2,hm1,h1]
  · change n-phaseHi S=n-phaseHi T
    rw [←Nat.mod_add_div (n-phaseHi S) 2,←Nat.mod_add_div (n-phaseHi T) 2,hm2,h2]

lemma two_mixed_bound {k n : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hk : 2≤k) (hbig : 2≤F.card)
    (h1 : (apDir F 1).Nonempty) (h2 : (apDir F 2).Nonempty) :
    16*((apDir F 1).card+(apDir F 2).card)+3*((n-1)-3*(k-1))^2 ≤
      8*((n-1)-2*(k-1))^2 +100*n := by
  classical
  let X:=n-1
  let s:=k-1
  let t:=X-2*s
  obtain ⟨P,hP,hLP⟩ := (apDir F 1).exists_max_image armL h1
  obtain ⟨Q,hQ,hRQ⟩ := (apDir F 1).exists_max_image (armR n) h1
  obtain ⟨R,hR,hLR⟩ := (apDir F 2).exists_max_image armL h2
  obtain ⟨V,hV,hRV⟩ := (apDir F 2).exists_max_image (armR n) h2
  let l:=armL P
  let r:=armR n Q
  let u:=armL R
  let v:=armR n V
  have hcross11 : s+l+r≤X := by simpa [s,l,r,X,armL,armR] using phase_margin_cross hk hbig hF hP hQ
  have hcross22 : 2*s+u+v≤X := by simpa [s,u,v,X,armL,armR,Nat.mul_comm] using phase_margin_cross hk hbig hF hR hV
  have hcross12 : 2*s+l+v≤X := by simpa [s,l,v,X,armL,armR,Nat.mul_comm] using phase_margin_cross hk hbig hF hP hV
  have hcross21 : 2*s+u+r≤X := by simpa [s,u,r,X,armL,armR,Nat.mul_comm] using phase_margin_cross hk hbig hF hR hQ
  have hspan : 2*s≤X := by omega
  have hunitcard : (apDir F 1).card ≤ (phaseClip l r t).card := by
    apply card_le_card_of_injOn (fun S=>(armL S,armR n S)) _ (phase_arm_inj hF)
    intro S hs
    have hmax:=phase_margin_self_against hk hbig hF hs hR
    have hlen : 2*s+armL S+armR n S≤X := by simpa [s,X,armL,armR,Nat.mul_comm] using hmax
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hLP S hs)),
      mem_range.mpr (Nat.lt_succ_of_le (hRQ S hs))⟩,by dsimp [t];omega⟩
  have heven : (apDir F 2).card≤(u/2+1)*(v/2+1) := by
    let B:=(range (u/2+1)).product (range (v/2+1))
    have hb:(apDir F 2).card≤B.card := by
      apply card_le_card_of_injOn (fun S=>(armL S/2,armR n S/2)) _ (phase_even_arm_inj hF)
      intro S hs
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hLR S hs))),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hRV S hs)))⟩
    have hc : B.card=(u/2+1)*(v/2+1) := by
      calc B.card=(range (u/2+1)).card*(range (v/2+1)).card := card_product _ _
           _=_ := by simp
    exact hb.trans_eq hc
  have hh:=phase_clip_defect (l:=l) (r:=r) (t:=t) (by dsimp [t];omega) (by dsimp [t];omega)
  have hmain:=phase_two_algebra (X:=X) (s:=s) (L:=l) (R:=r) (U:=u) (V:=v)
    (a:=(apDir F 1).card) (b:=(apDir F 2).card)
    hspan (by omega) (by omega) (by omega) (by omega)
    (by change 2*(apDir F 1).card+(l+r-t)^2≤2*((l+1)*(r+1));omega) heven
  have hn : 1≤n := by
    obtain ⟨S,hs⟩:=h1
    exact hasStep_le_n hF (mem_filter.mp hs).1 (mem_filter.mp hs).2
  simpa [X,s,Nat.sub_add_cancel hn] using hmain

end SimonovitsSos
