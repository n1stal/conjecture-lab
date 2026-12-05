module
public import SSUnifMiddleTicketBase
@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

/-- Each crooked row emits k−1 distinct genuine adjacent pairs on S∩U.
Collisions between different rows contradict native maximal extension. -/
theorem mid_frame_tickets {L G k n u v : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) (hk : 2≤k) (hn : 0<n)
    (hg : n/(k-1)≤G) (hU : Icc u v∈F) (huv : u<v)
    (hu : n≤L*u) (hv : n≤L*(n-v+1)) :
    (croatPart F).card*(k-1) ≤ 2*L*G*(missingSupersets n u v F).card := by
  classical
  let C := croatPart F
  let U := Icc u v
  let t := (missingSupersets n u v F).card
  let m := L*t/n
  have hprog : IsProg U := hasStep_prog (interval_hasStep huv)
  obtain ⟨ext⟩ := rowExtensions_exists hF hk hU hprog
  let E := fun S : {S // S∈C} => ext S.1 S.2
  have hx0 : ∀ S : {S // S∈C}, ∃ x : ℕ, x∈S.1\(E S).P := by
    intro S
    exact anomaly_nonempty (hS:=S.2) (E S)
  choose x hx using hx0
  have hvn : v≤n := (mem_Icc.mp (ext_row_ground hF hU
    (mem_Icc.mpr ⟨huv.le,le_rfl⟩))).2
  have hxF (S : {S // S∈C}) : x S∈fringeSet n m :=
    mid_anomalies_in_fringe hF hk hu hv huv hvn hn S.2 (E S) (hx S)
  have hprefix (S : {S // S∈C}) : ∃ a : ℕ, ∀ j : ℕ, j<k →
      a+(E S).d*j∈S.1∩U := by
    have he : S.1≠U := fun hh => (mem_filter.mp S.2).2 (hh.symm ▸ hprog)
    exact mid_native_prefix (E S).step0 (hF.2 _ (mem_filter.mp S.2).1 U hU he)
  choose a ha using hprefix
  let y := fun (S : {S // S∈C}) (i : Fin (k-1)) => a S + (E S).d*i.val
  have hY (S : {S // S∈C}) (i : Fin (k-1)) : y S i∈S.1∩U :=
    ha S i.val (by have:=i.isLt;omega)
  have hY' (S : {S // S∈C}) (i : Fin (k-1)) : y S i+(E S).d∈S.1∩U := by
    have hh:=ha S (i.val+1) (by have:=i.isLt;omega)
    simpa [y,Nat.mul_add,Nat.add_assoc] using hh
  have hground (S : {S // S∈C}) := ext_row_ground hF (mem_filter.mp S.2).1
  have hdS (S : {S // S∈C}) : (E S).d≤G := by
    have hh:=ha S (k-1) (by omega)
    have hyN:=(mem_Icc.mp (hground S (mem_inter.mp hh).1)).2
    apply le_trans _ hg
    exact (Nat.le_div_iff_mul_le (by omega : 0<k-1)).mpr (by omega)
  let f : ({S // S∈C} × Fin (k-1)) → ℕ×(ℕ×ℕ) :=
    fun b => (x b.1,((E b.1).d,y b.1 b.2))
  let pool := (fringeSet n m).product ((Icc 1 G).product (Icc 1 n))
  have hin (b : {S // S∈C} × Fin (k-1)) : f b∈pool := by
    exact mem_product.mpr ⟨hxF b.1,mem_product.mpr
      ⟨mem_Icc.mpr ⟨(E b.1).stepP.1,hdS b.1⟩,hground b.1 (mem_inter.mp (hY b.1 b.2)).1⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨S,i⟩ ⟨V,j⟩ he
    have hxe : x S=x V := congrArg Prod.fst he
    have hde : (E S).d=(E V).d := congrArg (fun w : ℕ×(ℕ×ℕ)=>w.2.1) he
    have hye : y S i=y V j := congrArg (fun w : ℕ×(ℕ×ℕ)=>w.2.2) he
    by_cases hEq : S=V
    · subst V
      have hij : i=j := by
        apply Fin.ext
        apply Nat.eq_of_mul_eq_mul_left (E S).stepP.1
        dsimp [y] at hye
        omega
      exact congrArg (fun v : Fin (k-1)=>(S,v)) hij
    · have hne : S.1≠V.1 := fun hh=>hEq (Subtype.ext hh)
      apply False.elim
      apply mid_ticket_conflict hF (mem_filter.mp S.2).1 (mem_filter.mp V.2).1 hne
        (E S) (hx S) (hxe.symm ▸ (mem_sdiff.mp (hx V)).1) (hY S i) (hY' S i)
      · rw [hye]
        exact (mem_inter.mp (hY V j)).1
      · rw [hye,hde]
        exact (mem_inter.mp (hY' V j)).1
  have hcard := card_le_card_of_injOn f
    (fun b _ => hin b : Set.MapsTo f (univ : Finset ({S // S∈C} × Fin (k-1))) pool) inj.injOn
  have hq : C.card*(k-1) ≤ (fringeSet n m).card*(G*n) := by
    simpa [pool,Finset.card_product,Nat.card_Icc] using hcard
  have hfr := mid_fringe_card_any n m
  have hmn : m*n≤L*t := Nat.div_mul_le_self _ _
  have b1 := Nat.mul_le_mul_right (G*n) hfr
  have b2 := Nat.mul_le_mul_left (2*G) hmn
  change C.card*(k-1) ≤ 2*L*G*t
  nlinarith

theorem middle_frame_purity (L G : ℕ) :
    ∃ N : ℕ, ∀ k n : ℕ, ∀ F : Finset (Finset ℕ),
    N≤n → 2≤k → k<n → n/(k-1)≤G → IsExtremalK k n F →
    ∀ u v : ℕ, Icc u v∈F → n≤L*u → n≤L*(n-v+1) → ∀ S∈F, IsProg S := by
  classical
  refine ⟨(G+1)*(2*L*G+2),?_⟩
  intro k n F hN hk hkn hg hF u v hU hu hv
  have hbig := extremal_card_two hk (by omega) hF
  have hcU:=ext_row_card hF.1 hbig hU
  rw [Nat.card_Icc] at hcU
  have huv : u<v := by omega
  have hcap:=mid_frame_tickets hF.1 hk (by omega) hg hU huv hu hv
  have hmiss:=missingSupersets_le_croat hF hk hbig hU huv
  have hbad := hcap.trans (Nat.mul_le_mul_left (2*L*G) hmiss)
  have hs : 2*L*G<k-1 := by
    by_contra hh
    have hb : k-1≤2*L*G := Nat.le_of_not_gt hh
    have hlt := Nat.lt_mul_div_succ n (by omega : 0<k-1)
    have h1 := Nat.mul_le_mul hb (Nat.succ_le_succ hg)
    nlinarith
  intro S hS
  by_contra hno
  have hSc : S∈croatPart F := mem_filter.mpr ⟨hS,hno⟩
  have hc : 0<(croatPart F).card := card_pos.mpr ⟨S,hSc⟩
  have hgt := Nat.mul_lt_mul_of_pos_left hs hc
  rw [Nat.mul_comm (2*L*G) (croatPart F).card] at hbad
  omega

end SimonovitsSos

