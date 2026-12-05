module
public import SSExtStrong

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

lemma hasStep_modEq {P : Finset ℕ} {d x y : ℕ} (h : HasStep P d)
    (hx : x∈P) (hy : y∈P) : x≡y [MOD d] := by
  obtain ⟨hd,_,r,b,hr,he⟩:=h
  rw [he] at hx hy
  exact (native_index hd hr hx).1.trans (native_index hd hr hy).1.symm

lemma extension_step_le_n {k n : ℕ} {F : Finset (Finset ℕ)} {S U : Finset ℕ}
    (hF : AdmissibleK k n F) (hS : S∈croatPart F)
    (E : NativeExtension S (S∩U)) : E.d≤n := by
  obtain ⟨y,hy,hy'⟩:=hasStep_adjacent_exists E.stepP
  have hn := (mem_Icc.mp (ext_row_ground hF (mem_filter.mp hS).1 (E.subS hy'))).2
  omega

/-- An actual strong row meets the extended native progression at least twice,
so its direction constrains both lcm and residue. -/
theorem strong_inter_extension {k n m e : ℕ} {F : Finset (Finset ℕ)}
    {S U Q : Finset ℕ} (hF : AdmissibleK k n F) (hk : 2≤k)
    (hS : S∈croatPart F) (E : NativeExtension S (S∩U))
    (htrace : S∩safeSet n m=E.P∩safeSet n m)
    (hQ : Q∈apDir F e) (hQsafe : Q⊆safeSet n m) :
    E.d*e≤n*Nat.gcd E.d e ∧
      ∀ y∈E.P,∀ z∈Q,y≡z [MOD Nat.gcd E.d e] := by
  have hQc := (mem_filter.mp hQ).2
  have hne : S≠Q := fun hh=>(mem_filter.mp hS).2 (by rw [hh]; exact hasStep_prog hQc)
  have htwo := hk.trans (hF.2 S (mem_filter.mp hS).1 Q (mem_filter.mp hQ).1 hne)
  have hp : S∩Q⊆E.P := by
    intro x hx
    obtain ⟨hxS,hxQ⟩:=mem_inter.mp hx
    have hh : x∈S∩safeSet n m := mem_inter.mpr ⟨hxS,hQsafe hxQ⟩
    rw [htrace] at hh
    exact (mem_inter.mp hh).1
  obtain ⟨a,ha,b,hb,hab⟩:=Finset.one_lt_card.mp (show 1<(S∩Q).card by omega)
  let x:=min a b
  let y:=max a b
  have hxy : x<y := by dsimp [x,y];omega
  have hx : x∈S∩Q := by
    dsimp [x]
    rcases le_total a b with h|h
    · simpa [min_eq_left h] using ha
    · simpa [min_eq_right h] using hb
  have hy : y∈S∩Q := by
    dsimp [y]
    rcases le_total a b with h|h
    · simpa [max_eq_right h] using hb
    · simpa [max_eq_left h] using ha
  have hL : Nat.lcm E.d e∣y-x := Nat.lcm_dvd
    (hasStep_dvd_diff E.stepP (hp hx) (hp hy) hxy.le)
    (hasStep_dvd_diff hQc (mem_inter.mp hx).2 (mem_inter.mp hy).2 hxy.le)
  have hLle := Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) hL
  have hyn := (mem_Icc.mp (ext_row_ground hF (mem_filter.mp hS).1 (mem_inter.mp hy).1)).2
  have hLn : Nat.lcm E.d e≤n := hLle.trans (by omega)
  have hmul := Nat.mul_le_mul_left (Nat.gcd E.d e) hLn
  rw [Nat.gcd_mul_lcm] at hmul
  refine ⟨by simpa [Nat.mul_comm] using hmul,?_⟩
  intro u hu v hv
  have h1 := (hasStep_modEq E.stepP hu (hp hx)).of_dvd (Nat.gcd_dvd_left E.d e)
  have h2 := (hasStep_modEq hQc (mem_inter.mp hx).2 hv).of_dvd (Nat.gcd_dvd_right E.d e)
  exact h1.trans h2

lemma extension_allowed {k n m : ℕ} {F : Finset (Finset ℕ)}
    {S U : Finset ℕ} {Eset : Finset ℕ}
    (hF : AdmissibleK k n F) (hk : 2≤k)
    (hS : S∈croatPart F) (E : NativeExtension S (S∩U))
    (htrace : S∩safeSet n m=E.P∩safeSet n m)
    (hset : Eset⊆strongSteps n m F) :
    E.d∈allowedSteps n Eset := by
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨E.stepP.1,extension_step_le_n hF hS E⟩,?_⟩
  intro e he
  obtain ⟨_,_,Q,hQ,hQs⟩:=strongSteps_spec (hset he)
  exact (strong_inter_extension hF hk hS E htrace hQ hQs).1

lemma clipped_next {P : Finset ℕ} {d a b x z : ℕ} (hP : HasStep P d)
    (hx : x∈P∩Icc a b) (hz : z∈P∩Icc a b) (hlt : x<z) :
    x+d∈P∩Icc a b := by
  have hdiv := hasStep_dvd_diff hP (mem_inter.mp hx).1 (mem_inter.mp hz).1 hlt.le
  have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdiv
  have hsum : x+d≤z := by omega
  exact mem_inter.mpr ⟨hasStep_between hP (mem_inter.mp hx).1 (mem_inter.mp hz).1
    (by omega) hsum (by simp),
    mem_Icc.mpr ⟨by have :=(mem_Icc.mp (mem_inter.mp hx).2).1;omega,
      hsum.trans (mem_Icc.mp (mem_inter.mp hz).2).2⟩⟩

lemma clipped_prev {P : Finset ℕ} {d a b x z : ℕ} (hP : HasStep P d)
    (hx : x∈P∩Icc a b) (hz : z∈P∩Icc a b) (hlt : x<z) :
    z-d∈P∩Icc a b ∧ d≤z := by
  have hdiv := hasStep_dvd_diff hP (mem_inter.mp hx).1 (mem_inter.mp hz).1 hlt.le
  have hd := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdiv
  have hsum : x+d≤z := by omega
  have hdx : d∣z-d-x := by
    have he : z-d-x=(z-x)-d := by omega
    rw [he]
    exact Nat.dvd_sub hdiv (dvd_refl d)
  exact ⟨mem_inter.mpr ⟨hasStep_between hP (mem_inter.mp hx).1 (mem_inter.mp hz).1
    (by omega) (Nat.sub_le _ _) hdx,
    mem_Icc.mpr ⟨by have :=(mem_Icc.mp (mem_inter.mp hx).2).1;omega,
      (Nat.sub_le _ _).trans (mem_Icc.mp (mem_inter.mp hz).2).2⟩⟩,by omega⟩

/-- Actual consecutive native points in a clipped progression, with lower
point confined to a central window expanded by at most one step. -/
lemma central_pair_exists {P : Finset ℕ} {d a b l u : ℕ}
    (hP : HasStep P d) (hlu : l≤u) (hcard : 2≤(P∩Icc a b).card)
    (hleft : ∃ x∈P∩Icc a b,x≤u) (hright : ∃ z∈P∩Icc a b,l≤z) :
    ∃ y,y∈P∩Icc a b ∧ y+d∈P∩Icc a b ∧ l-d≤y ∧ y≤u := by
  classical
  let G := P∩Icc a b
  change 2≤G.card at hcard
  by_cases hmid : ∃ z∈G,l≤z ∧ z≤u
  · obtain ⟨z,hz,hzl,hzu⟩:=hmid
    obtain ⟨w,hw,hwz⟩:=Finset.exists_mem_ne (by omega : 1<G.card) z
    by_cases hzw : z<w
    · exact ⟨z,hz,clipped_next hP hz hw hzw,by omega,hzu⟩
    · have hwlt : w<z := by omega
      obtain ⟨hprev,hdz⟩:=clipped_prev hP hw hz hwlt
      exact ⟨z-d,hprev,by rw [Nat.sub_add_cancel hdz]; exact hz,by omega,by omega⟩
  · obtain ⟨x,hx,hxu⟩:=hleft
    obtain ⟨z,hz,hlz⟩:=hright
    have hxl : x<l := by
      by_contra hh
      exact hmid ⟨x,hx,by omega,hxu⟩
    have hzu : u<z := by
      by_contra hh
      exact hmid ⟨z,hz,hlz,by omega⟩
    let B := G.filter fun y=>y<l
    have hB : B.Nonempty := ⟨x,mem_filter.mpr ⟨hx,hxl⟩⟩
    let y:=B.max' hB
    have hyB : y∈B := Finset.max'_mem _ _
    have hy := (mem_filter.mp hyB).1
    have hyl := (mem_filter.mp hyB).2
    have hyz : y<z := by omega
    have hnext : y+d∈G := clipped_next hP hy hz hyz
    have hn : l≤y+d := by
      by_contra hh
      have hy' : y+d∈B := mem_filter.mpr ⟨hnext,by omega⟩
      have hmax := Finset.le_max' B _ hy'
      change y+d≤y at hmax
      have hd:=hP.1
      omega
    exact ⟨y,hy,hnext,by omega,by omega⟩

/-- Two actual central strip members force a common numeric window ticket. -/
theorem row_central_ticket {k n m c H : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hk : 2≤k) (R : UnitRows n c H F)
    (hmid : centralSafe n⊆safeSet n m)
    {S : Finset ℕ} (hS : S∈croatPart F)
    (E : NativeExtension S (S∩Icc R.u R.v))
    (htrace : S∩safeSet n m=E.P∩safeSet n m) :
    ∃ y,y∈E.P∩safeSet n m ∧ y+E.d∈E.P∩safeSet n m ∧
      c-H*(n.sqrt+1)-E.d≤y ∧ y≤c+H*(n.sqrt+1) := by
  let L:=Icc R.leftU R.leftV
  let V:=Icc R.rightU R.rightV
  have hLprog:=hasStep_prog (interval_hasStep (by have :=R.left_bounds;omega : R.leftU<R.leftV))
  have hVprog:=hasStep_prog (interval_hasStep (by have :=R.right_bounds;omega : R.rightU<R.rightV))
  have hneL : S≠L := fun he =>(mem_filter.mp hS).2 (by rw [he];exact hLprog)
  have hneV : S≠V := fun he =>(mem_filter.mp hS).2 (by rw [he];exact hVprog)
  have hSL := hk.trans (hF.2 S (mem_filter.mp hS).1 L R.left_mem hneL)
  have hSV := hk.trans (hF.2 S (mem_filter.mp hS).1 V R.right_mem hneV)
  have hLs : L⊆safeSet n m := leftRight_interval_sub R.left_bounds.1 R.left_bounds.2.2.2 |>.trans hmid
  have hVs : V⊆safeSet n m := leftRight_interval_sub R.right_bounds.1 R.right_bounds.2.2.2 |>.trans hmid
  have hsubL : S∩L⊆E.P∩safeSet n m := by rw [←htrace];exact inter_subset_inter Subset.rfl hLs
  have hsubV : S∩V⊆E.P∩safeSet n m := by rw [←htrace];exact inter_subset_inter Subset.rfl hVs
  have hcard := hSL.trans (card_le_card hsubL)
  obtain ⟨x,hx⟩:=card_pos.mp (show 0<(S∩L).card by omega)
  obtain ⟨z,hz⟩:=card_pos.mp (show 0<(S∩V).card by omega)
  have hleft : x≤c+H*(n.sqrt+1) :=
    (mem_Icc.mp (mem_inter.mp hx).2).2.trans R.left_short
  have hright : c-H*(n.sqrt+1)≤z :=
    R.right_short.trans (mem_Icc.mp (mem_inter.mp hz).2).1
  exact central_pair_exists E.stepP (by omega) hcard ⟨x,hsubL hx,hleft⟩ ⟨z,hsubV hz,hright⟩

end SimonovitsSos
