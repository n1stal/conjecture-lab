module
public import SSUnifSparseStrips
public import SSExtTicketGeometry

@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- A genuine k-point common progression has native span at least
(k-1) lcm(d,e), rather than just lcm(d,e). -/
theorem strong_inter_extension_eff {k n m e : ℕ} {F : Finset (Finset ℕ)}
    {S U Q : Finset ℕ} (hF : AdmissibleK k n F) (hk : 2≤k)
    (hS : S∈croatPart F) (E : NativeExtension S (S∩U))
    (htrace : S∩safeSet n m=E.P∩safeSet n m)
    (hQ : Q∈apDir F e) (hQsafe : Q⊆safeSet n m) :
    E.d≤n/(k-1) ∧ E.d*e≤(n/(k-1))*Nat.gcd E.d e ∧
      ∀ y∈E.P,∀ z∈Q,y≡z [MOD Nat.gcd E.d e] := by
  have hQc := (mem_filter.mp hQ).2
  have hne : S≠Q := fun hh=>(mem_filter.mp hS).2 (by rw [hh]; exact hasStep_prog hQc)
  have hsize := hF.2 S (mem_filter.mp hS).1 Q (mem_filter.mp hQ).1 hne
  have hp : S∩Q⊆E.P := by
    intro x hx
    obtain ⟨hxS,hxQ⟩:=mem_inter.mp hx
    have hh : x∈S∩safeSet n m := mem_inter.mpr ⟨hxS,hQsafe hxQ⟩
    rw [htrace] at hh
    exact (mem_inter.mp hh).1
  obtain ⟨l,_,hl⟩:=hF.1.2 (mem_filter.mp hS).1 (mem_filter.mp hQ).1 hne
  obtain ⟨j,hj⟩:=hasStep_of_prog ⟨l,hl⟩ (hk.trans hsize)
  obtain ⟨x,hx,hx'⟩:=hasStep_adjacent_exists hj
  have hdvd := hasStep_dvd_diff E.stepP (hp hx) (hp hx') (by omega : x≤x+j)
  have hedvd := hasStep_dvd_diff hQc (mem_inter.mp hx).2 (mem_inter.mp hx').2 (by omega : x≤x+j)
  simp only [Nat.add_sub_cancel_left] at hdvd hedvd
  have hL := Nat.lcm_dvd hdvd hedvd
  have hjpos := hj.1
  have hLle := Nat.le_of_dvd hjpos hL
  have hdle := Nat.le_of_dvd hjpos hdvd
  have hjspan : j*(k-1)≤n := by
    obtain ⟨hj0,hjcard,r,b,hr,he⟩:=hj
    let last:=b+((S∩Q).card-1)
    have hlast : r+j*last∈S∩Q := by
      have hh : r+j*last∈nativeAP j r b (S∩Q).card := by
        refine mem_nativeAP.mpr ⟨last,?_,?_,rfl⟩ <;> dsimp [last] <;> omega
      exact Eq.mpr (congrArg (fun P : Finset ℕ=>r+j*last∈P) he) hh
    have hn := (mem_Icc.mp (ext_row_ground hF (mem_filter.mp hS).1 (mem_inter.mp hlast).1)).2
    have hl : k-1≤last := by dsimp [last];omega
    exact (Nat.mul_le_mul_left j hl).trans (by omega)
  have hjs : j≤n/(k-1) := (Nat.le_div_iff_mul_le (by omega : 0<k-1)).mpr hjspan
  have hmul := Nat.mul_le_mul_left (Nat.gcd E.d e) (hLle.trans hjs)
  rw [Nat.gcd_mul_lcm] at hmul
  refine ⟨hdle.trans hjs,by simpa [Nat.mul_comm] using hmul,?_⟩
  intro u hu v hv
  have h1 := (hasStep_modEq E.stepP hu (hp hx)).of_dvd (Nat.gcd_dvd_left E.d e)
  have h2 := (hasStep_modEq hQc (mem_inter.mp hx).2 hv).of_dvd (Nat.gcd_dvd_right E.d e)
  exact h1.trans h2

lemma extension_allowed_eff {k n m : ℕ} {F : Finset (Finset ℕ)}
    {S U : Finset ℕ} {Eset : Finset ℕ} (hF : AdmissibleK k n F) (hk : 2≤k)
    (hS : S∈croatPart F) (E : NativeExtension S (S∩U))
    (htrace : S∩safeSet n m=E.P∩safeSet n m)
    (hset : Eset⊆strongSteps n m F) (hne : Eset.Nonempty) :
    E.d∈allowedSteps (n/(k-1)) Eset := by
  obtain ⟨e,he⟩:=hne
  obtain ⟨_,_,Q,hQ,hQs⟩:=strongSteps_spec (hset he)
  have hle := (strong_inter_extension_eff hF hk hS E htrace hQ hQs).1
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨E.stepP.1,hle⟩,?_⟩
  intro f hf
  obtain ⟨_,_,R,hR,hRs⟩:=strongSteps_spec (hset hf)
  exact (strong_inter_extension_eff hF hk hS E htrace hR hRs).2.1

theorem row_central_ticket_scaled {k n m c H w : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hk : 2≤k) (R : ScaledUnitRows n c H w F)
    (hmid : centralSafe n⊆safeSet n m)
    {S : Finset ℕ} (hS : S∈croatPart F)
    (E : NativeExtension S (S∩Icc R.u R.v))
    (htrace : S∩safeSet n m=E.P∩safeSet n m) :
    ∃ y,y∈E.P∩safeSet n m ∧ y+E.d∈E.P∩safeSet n m ∧
      c-H*w-E.d≤y ∧ y≤c+H*w := by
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
  have hleft : x≤c+H*w :=
    (mem_Icc.mp (mem_inter.mp hx).2).2.trans R.left_short
  have hright : c-H*w≤z :=
    R.right_short.trans (mem_Icc.mp (mem_inter.mp hz).2).1
  exact central_pair_exists E.stepP (by omega) hcard ⟨x,hsubL hx,hleft⟩ ⟨z,hsubV hz,hright⟩


end SimonovitsSos
