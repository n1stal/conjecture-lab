module
public import SSNearGeometry
@[expose] public section

namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical
namespace NearModel

/-- Same native bucket means a common run of h/2 actual progression points. -/
lemma same_key_run {G : Finset (Finset ℕ)} (M : NearModel G) {h : ℕ}
    {S T : Finset ℕ} (hS : S∈G) (hT : T∈G)
    (hh : 64≤h) (hloS : h≤S.card) (hloT : h≤T.card)
    (hk : M.key h S=M.key h T) :
    ∀ i<h/2, M.r S+M.d S*(max (M.b S) (M.b T)+i)∈M.P S∩M.P T := by
  have hd : M.d S=M.d T := congrArg Prod.fst hk
  have hr : M.r S=M.r T := congrArg (fun q : Key => q.2.1) hk
  have hb : M.b S/(h/8)=M.b T/(h/8) := congrArg (fun q : Key => q.2.2) hk
  have hbs:=bin_bounds (b:=M.b S) (w:=h/8) (by omega)
  have hbt:=bin_bounds (b:=M.b T) (w:=h/8) (by omega)
  rw [←hb] at hbt
  have hnearS:=M.near S hS
  have hnearT:=M.near T hT
  intro i hi
  have hmiS : max (M.b S) (M.b T)+i<M.b S+(M.P S).card := by omega
  have hmiT : max (M.b S) (M.b T)+i<M.b T+(M.P T).card := by omega
  have hxS : M.r S+M.d S*(max (M.b S) (M.b T)+i)∈
      nativeAP (M.d S) (M.r S) (M.b S) (M.P S).card :=
    mem_nativeAP.mpr ⟨_,by omega,hmiS,rfl⟩
  have hxT : M.r S+M.d S*(max (M.b S) (M.b T)+i)∈
      nativeAP (M.d T) (M.r T) (M.b T) (M.P T).card :=
    mem_nativeAP.mpr ⟨_,by omega,hmiT,by rw [hd,hr]⟩
  rw [←M.rep S hS] at hxS
  rw [←M.rep T hT] at hxT
  exact Finset.mem_inter.mpr ⟨hxS,hxT⟩

/-- Exterior sets of distinct near rows in one bucket are disjoint. -/
lemma same_key_tips_disjoint {n h : ℕ} {G : Finset (Finset ℕ)}
    (M : NearModel G) (hG : Admissible n G) {S T : Finset ℕ}
    (hS : S∈G) (hT : T∈G) (hST : S≠T) (hh : 64≤h)
    (hloS : h≤S.card) (hloT : h≤T.card)
    (hhiS : S.card<2*h) (hk : M.key h S=M.key h T) :
    Disjoint (M.tips S) (M.tips T) := by
  apply Finset.disjoint_left.mpr
  intro z hzS hzT
  let p : ℕ → ℕ := fun i=>M.r S+M.d S*(max (M.b S) (M.b T)+i)
  have hp : ∀ i<h/2,p i∈M.P S∩M.P T := M.same_key_run hS hT hh hloS hloT hk
  have hpA : ∀ i<h/2,p i∈S∩T := fun i hi=>
    Finset.mem_inter.mpr ⟨(M.longest S hS).1 (Finset.mem_inter.mp (hp i hi)).1,
      (M.longest T hT).1 (Finset.mem_inter.mp (hp i hi)).2⟩
  have hpstep : ∀ i,p (i+1)=p i+M.d S := by
    intro i
    dsimp [p]
    rw [←Nat.add_assoc,Nat.mul_add,Nat.mul_one,Nat.add_assoc]
  have hp0 : p 0∈S∩T := hpA 0 (by omega)
  have hp1 : p 1∈S∩T := hpA 1 (by omega)
  have h01 : p 1=p 0+M.d S := by simpa using hpstep 0
  obtain ⟨l,hl,hAP⟩:=hG.1.2 hS hT hST
  obtain ⟨e,r',b',he,hr',hRep⟩:=prog_native_rep ⟨l,hAP⟩ (hG.2.2 S hS T hT hST)
  have hediv : e∣M.d S := by
    have hd:=native_dvd_diff (hRep ▸ hp0) (hRep ▸ hp1) (by omega : p 0≤p 1)
    simpa [h01] using hd
  by_cases hstep : e=M.d S
  · have hp0P := (Finset.mem_inter.mp (hp 0 (by omega))).1
    have hresP := (native_index (M.pos S hS) (M.res S hS) (M.rep S hS ▸ hp0P)).1
    have hresA := (native_index he hr' (hRep ▸ hp0)).1
    rw [hstep] at hresA
    have hres : r'=M.r S := hresA.symm.trans hresP
    rw [hstep,hres] at hRep
    have hhne : (M.P S∩(S∩T)).Nonempty := ⟨p 0,Finset.mem_inter.mpr ⟨hp0P,hp0⟩⟩
    have hsub : S∩T⊆M.P S := longest_same_step_sub (M.longest S hS)
      Finset.inter_subset_left (M.pos S hS) (M.res S hS) (M.rep S hS) hRep hhne
    exact (Finset.mem_sdiff.mp hzS).2 (hsub (Finset.mem_inter.mpr
      ⟨(Finset.mem_sdiff.mp hzS).1,(Finset.mem_sdiff.mp hzT).1⟩))
  · have hlt : e<M.d S := lt_of_le_of_ne (Nat.le_of_dvd (M.pos S hS) hediv) hstep
    let U : Finset ℕ := (range (h/2-1)).image (fun i=>p i+e)
    have hUc : U.card=h/2-1 := by
      unfold U
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hij
        dsimp [p] at hij
        have hh' := Nat.add_right_cancel hij
        have hh'' := Nat.add_left_cancel hh'
        have hi := Nat.eq_of_mul_eq_mul_left (M.pos S hS) hh''
        omega
    have hUsub : U⊆M.tips S := by
      intro x hx
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
      have hir := Finset.mem_range.mp hi
      have hpix : p i∈S∩T := hpA i (by omega)
      have hpnext : p (i+1)∈S∩T := hpA (i+1) (by omega)
      have hpmid : p i+e∈nativeAP e r' b' (S∩T).card :=
        native_between he (hRep ▸ hpix) (hRep ▸ hpnext) (by omega)
          (by rw [hpstep];omega) (by simp)
      have hmid : p i+e∈S∩T := by rwa [←hRep] at hpmid
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hmid).1,?_⟩
      intro hmidP
      have hip : p i∈M.P S := (Finset.mem_inter.mp (hp i (by omega))).1
      have hdiv := native_dvd_diff (M.rep S hS ▸ hip) (M.rep S hS ▸ hmidP)
        (by omega : p i≤p i+e)
      have hdiv' : M.d S∣e := by simpa using hdiv
      exact (not_le_of_gt hlt) (Nat.le_of_dvd he hdiv')
    have hcard := Finset.card_le_card hUsub
    rw [hUc,M.tips_card hS] at hcard
    have hn:=M.near S hS
    have hPcard:=Finset.card_le_card (M.longest S hS).1
    omega

end NearModel
end SimonovitsSos
