module
public import SSNearGeometry
@[expose] public section

namespace SimonovitsSos
open Finset
open scoped Classical

/-- A larger-step progression can occupy at most one half-rounded-up of
    the smaller-step progression's native positions. -/
lemma native_inter_le_half {d e r t b c k l : ℕ} (hd : 0<d) (hr : r<d)
    (hde : d<e) : ((nativeAP d r b k)∩(nativeAP e t c l)).card≤(k+1)/2 := by
  let f : ℕ→ℕ:=fun x=>(x/d-b)/2
  rw [←Finset.card_range ((k+1)/2)]
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    have hxP := native_index hd hr (Finset.mem_inter.mp hx).1
    apply Finset.mem_range.mpr
    dsimp [f]
    omega
  · intro x hx y hy heq
    have hxP := native_index hd hr (Finset.mem_inter.mp hx).1
    have hyP := native_index hd hr (Finset.mem_inter.mp hy).1
    have hxx : x=r+d*(x/d) := by rw [←hxP.1,Nat.mod_add_div]
    have hyy : y=r+d*(y/d) := by rw [←hyP.1,Nat.mod_add_div]
    dsimp [f] at heq
    by_contra hne
    have hidx : x/d≠y/d := fun h=>hne (by rw [hxx,hyy,h])
    have hcases : x/d=y/d+1 ∨ y/d=x/d+1 := by omega
    rcases hcases with h|h
    · have hxy : x=y+d := by
        calc
          x = r+d*(x/d) := hxx
          _ = r+d*(y/d+1) := by rw [h]
          _ = (r+d*(y/d))+d := by ring
          _ = y+d := congrArg (fun z : ℕ=>z+d) hyy.symm
      have hdiv := native_dvd_diff (Finset.mem_inter.mp hy).2 (Finset.mem_inter.mp hx).2
        (by omega : y≤x)
      have hdiv' : e∣d := by simpa [hxy] using hdiv
      exact (not_le_of_gt hde) (Nat.le_of_dvd hd hdiv')
    · have hxy : y=x+d := by
        calc
          y = r+d*(y/d) := hyy
          _ = r+d*(x/d+1) := by rw [h]
          _ = (r+d*(x/d))+d := by ring
          _ = x+d := congrArg (fun z : ℕ=>z+d) hxx.symm
      have hdiv := native_dvd_diff (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
        (by omega : x≤y)
      have hdiv' : e∣d := by simpa [hxy] using hdiv
      exact (not_le_of_gt hde) (Nat.le_of_dvd hd hdiv')

/-- In a large row, any AP containing >95% of the points is contained in
    every chosen longest AP, since overlap forces identical step/residue. -/
lemma longest_contains_big_prog {P K S : Finset ℕ} (hP : Longest S P)
    (hK : IsProg K) (hKS : K⊆S) (hs : 128≤S.card) (hbig : 20*K.card>19*S.card) : K⊆P := by
  have hkP := hP.2.2 K hKS hK
  have hps := Finset.card_le_card hP.1
  have hks := Finset.card_le_card hKS
  have hpc : 2≤P.card := by omega
  have hkc : 2≤K.card := by omega
  have hu : (P∪K).card≤S.card := Finset.card_le_card (Finset.union_subset hP.1 hKS)
  have hi := Finset.card_union_add_card_inter P K
  have hlargeP : (P.card+1)/2<(P∩K).card := by omega
  have hlargeK : (K.card+1)/2<(K∩P).card := by rw [Finset.inter_comm K P];omega
  obtain ⟨d,r,b,hd,hr,hPr⟩:=prog_native_rep hP.2.1 hpc
  obtain ⟨e,t,c,he,ht,hKr⟩:=prog_native_rep hK hkc
  have hstep : d=e := by
    rcases lt_trichotomy d e with h|h|h
    · have hbound := native_inter_le_half (r:=r) (t:=t) (b:=b) (c:=c)
        (k:=P.card) (l:=K.card) hd hr h
      rw [←hPr,←hKr] at hbound
      omega
    · exact h
    · have hbound := native_inter_le_half (r:=t) (t:=r) (b:=c) (c:=b)
        (k:=K.card) (l:=P.card) he ht h
      rw [←hKr,←hPr] at hbound
      omega
  have hne : (P∩K).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,hx⟩:=hne
  have hxP := (native_index hd hr (hPr ▸ (Finset.mem_inter.mp hx).1)).1
  have hxK := (native_index he ht (hKr ▸ (Finset.mem_inter.mp hx).2)).1
  rw [←hstep] at hxK hKr
  have hres : t=r := hxK.symm.trans hxP
  rw [hres] at hKr
  exact longest_same_step_sub hP hKS hd hr hPr hKr ⟨x,hx⟩

end SimonovitsSos
