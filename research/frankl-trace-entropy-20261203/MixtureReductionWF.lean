import ProfileSamplingWF
open scoped BigOperators
noncomputable section
namespace FranklJoinImage
open FranklWeighted FranklBranch
variable {α V : Type} [Fintype α] [Fintype V] [DecidableEq V]

theorem nondegenerate_reduce (noEmpty : Bool) (c : ℝ) (hc : 0<c)
    (hub : UniformBound noEmpty c)
    (H : Finset (Finset V)) (hH : UnionClosed H) (hTop : Finset.univ∈H)
    (hV : Nonempty V) (B : α→Finset V) (W : α→Finset (Finset V))
    (hup : ∀ a,UpperIn (maskImage H (B a)) (W a))
    (hcard : ∀ a,1<(W a).card)
    (w : α→ℝ) (hw : ∀ a,0≤w a) (hn : ∑ a,w a=1) :
    ∃ x:V, c≤∑ a,w a*rate (W a) x := by
  classical
  by_contra! hfail
  let _ : Nonempty V := hV
  let p (x : V) := ∑ a,w a*rate (W a) x
  obtain ⟨x0,_,hxmax⟩ := Finset.univ.exists_max_image p Finset.univ_nonempty
  let δ := (c-p x0)/2
  have hδ : 0<δ := by dsimp [δ,p]; linarith [hfail x0]
  have hp0 : 0≤p x0 := Finset.sum_nonneg
    (fun a _=>mul_nonneg (hw a) (rate_bounds _ (Finset.card_pos.mp (Nat.zero_lt_of_lt (hcard a))) _).1)
  have hδc : δ≤c := by dsimp [δ]; linarith
  have hp : ∀ x,p x+δ ≤ c-δ := by intro x; have := hxmax x (Finset.mem_univ x); dsimp [δ]; linarith
  obtain ⟨m,hm⟩ := exists_nat_gt ((Fintype.card V:ℝ)/δ^2 + 2/δ)
  have ha : (Fintype.card V:ℝ)/δ^2 < m := by linarith [show 0<2/δ by positivity]
  have hb : 2/δ < (m:ℝ) := by linarith [show 0≤(Fintype.card V:ℝ)/δ^2 by positivity]
  have hmpos : 0<m := by exact_mod_cast (lt_trans (show 0<2/δ by positivity) hb)
  have hsize : (Fintype.card V:ℝ) ≤ m*δ^2 := ((div_lt_iff₀ (by positivity : 0<δ^2)).mp ha).le
  have hmass : 2 < (m:ℝ)*δ := (div_lt_iff₀ hδ).mp hb
  obtain ⟨a,ha⟩ := sample_approx w hw hn (fun x a=>rate (W a) x)
    (fun x a=>rate_bounds _ (Finset.card_pos.mp (Nat.zero_lt_of_lt (hcard a))) x) m hmpos δ hδ hsize
  let B' : Fin (m+1)→Finset V := Fin.cons Finset.univ (fun j=>B (a j))
  let W' : Fin (m+1)→Finset (Finset V) := Fin.cons {Finset.univ} (fun j=>W (a j))
  have hne : ∀ i,(W' i).Nonempty := by
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [W']
    · simp only [W',Fin.cons_succ]
      exact Finset.card_pos.mp (Nat.zero_lt_of_lt (hcard _))
  have hupper : ∀ i, UpperIn (maskImage H (B' i)) (W' i) := by
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · change UpperIn (maskImage H Finset.univ) {Finset.univ}
      rw [maskImage_top H ⟨_,hTop⟩]
      exact ⟨fun _ h=>h,fun _ _ _ h _=>h⟩
    · simp only [B',W',Fin.cons_succ]
      exact hup _
  have hnonmarker : ∀ i:Fin (m+1), i≠0 → 1<(W' i).card := by
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp
    · simp only [W',Fin.cons_succ]; exact fun _=>hcard _
  have hother : ∃ i:Fin (m+1), i≠0 :=
    ⟨(⟨0,hmpos⟩:Fin m).succ,Fin.succ_ne_zero _⟩
  let e := (ZMod.finEquiv (m+1)).toEquiv
  let shift (i : Fin (m+1)) : Equiv.Perm (Fin (m+1)) :=
    e.trans ((Equiv.addLeft (e i)).trans e.symm)
  have hsep : ∀ t, Function.Injective (fun i => shift i t) := by
    intro t i j hh
    have h := congrArg e hh
    have he : e i+e t=e j+e t := by simpa [shift] using h
    exact e.injective (add_right_cancel he)
  have hmark : W' 0={Finset.univ} := rfl
  have hsel : 1+(1:ℝ) ≤ c*Fintype.card (Fin (m+1)) := by
    rw [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_left hδc (show 0≤(m:ℝ) by positivity)]
  have hfreq : ∀ x, (∑ i:Fin (m+1),rate (W' i) x)+1≤c*Fintype.card (Fin (m+1)) := by
    intro x
    rw [Fin.sum_univ_succ,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    have hzero : rate (W' 0) x=1 := by simp [W',rate,Finset.filter_singleton]
    have hsucc : ∑ j:Fin m,rate (W' j.succ) x = ∑ j:Fin m,rate (W (a j)) x := by
      apply Finset.sum_congr rfl; intro j _; rfl
    rw [hzero,hsucc]
    have hs := ha x
    change ∑ j:Fin m,rate (W (a j)) x ≤ (m:ℝ)*(p x+δ) at hs
    nlinarith [mul_le_mul_of_nonneg_left (hp x) (show 0≤(m:ℝ) by positivity)]
  obtain ⟨k,huc,hnt,hno,hr⟩ := marked_reduce c 1 hc zero_lt_one H hH B' W' hne hupper shift hsep
    0 hother hmark hnonmarker hsel hfreq
  obtain ⟨z,hz⟩ := hub (Ground (Fin (m+1)) V k) (actual (shiftedCross W' shift) k)
    huc hnt (fun _=>hno)
  exact not_lt_of_ge hz (hr z)

#print axioms nondegenerate_reduce
end FranklJoinImage
