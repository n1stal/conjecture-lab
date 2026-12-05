module
public import SSUnifFinal

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

noncomputable def phaseLo (S : Finset ℕ) : ℕ :=
  if h:S.Nonempty then S.min' h else 0

noncomputable def phaseHi (S : Finset ℕ) : ℕ :=
  if h:S.Nonempty then S.max' h else 0

theorem phaseLo_mem {S : Finset ℕ} (h : S.Nonempty) : phaseLo S∈S := by
  rw [phaseLo,dite_eq_left h]
  exact min'_mem _ _

theorem phaseHi_mem {S : Finset ℕ} (h : S.Nonempty) : phaseHi S∈S := by
  rw [phaseHi,dite_eq_left h]
  exact max'_mem _ _

theorem phaseLo_le {S : Finset ℕ} {x : ℕ} (hx : x∈S) : phaseLo S≤x := by
  rw [phaseLo,dite_eq_left (show S.Nonempty from ⟨x,hx⟩)]
  exact min'_le _ _ hx

theorem phaseHi_ge {S : Finset ℕ} {x : ℕ} (hx : x∈S) : x≤phaseHi S := by
  rw [phaseHi,dite_eq_left (show S.Nonempty from ⟨x,hx⟩)]
  exact le_max' _ _ hx

theorem phase_hasStep_nonempty {S : Finset ℕ} {d : ℕ} (h : HasStep S d) : S.Nonempty :=
  card_pos.mp (by have := h.2.1;omega)

theorem phase_span_self {S : Finset ℕ} {d k : ℕ} (hk : 2≤k) (hd : HasStep S d)
    (hcard : k≤S.card) : (k-1)*d+phaseLo S≤phaseHi S := by
  obtain ⟨hpos,hs,r,b,hr,hrep⟩:=hd
  have hstart : r+d*b∈S := by
    rw [hrep]
    exact native_start_mem (by omega)
  have hend : r+d*(b+(k-1))∈S := by
    have hmem : r+d*(b+(k-1))∈nativeAP d r b S.card :=
      mem_nativeAP.mpr ⟨b+(k-1),by omega,by omega,rfl⟩
    exact Eq.mpr (congrArg (fun A : Finset ℕ=>r+d*(b+(k-1))∈A) hrep) hmem
  have hl := phaseLo_le hstart
  have hh := phaseHi_ge hend
  rw [Nat.mul_add] at hh
  rw [Nat.mul_comm (k-1) d]
  omega

/-- All four possible lower/upper combinations for two present rows obey
the common physical minimum span. Includes identical rows. -/
theorem phase_span_all {k n d e : ℕ} {F : Finset (Finset ℕ)} {S T : Finset ℕ}
    (hk : 2≤k) (hbig : 2≤F.card) (hF : AdmissibleK k n F)
    (hS : S∈apDir F d) (hT : T∈apDir F e) :
    (k-1)*max d e+phaseLo S≤phaseHi T ∧
    (k-1)*max d e+phaseLo T≤phaseHi S ∧
    (k-1)*max d e+phaseLo S≤phaseHi S ∧
    (k-1)*max d e+phaseLo T≤phaseHi T := by
  obtain ⟨hSF,hs⟩:=mem_filter.mp hS
  obtain ⟨hTF,ht⟩:=mem_filter.mp hT
  by_cases hST : S=T
  · subst T
    have he : d=e:=hasStep_unique hs ht
    subst e
    have h:=phase_span_self hk hs (ext_row_card hF hbig hSF)
    simpa only [max_self,and_self] using (show
      (k-1)*d+phaseLo S≤phaseHi S ∧ (k-1)*d+phaseLo S≤phaseHi S ∧
      (k-1)*d+phaseLo S≤phaseHi S ∧ (k-1)*d+phaseLo S≤phaseHi S from ⟨h,h,h,h⟩)
  · obtain ⟨l,_,hl⟩:=hF.1.2 hSF hTF hST
    have hcard := hF.2 S hSF T hTF hST
    obtain ⟨j,hj⟩:=hasStep_of_prog ⟨l,hl⟩ (hk.trans hcard)
    obtain ⟨x,hx,hy⟩:=hasStep_adjacent_exists hj
    have hd := hasStep_dvd_diff hs (mem_inter.mp hx).1 (mem_inter.mp hy).1 (by omega : x≤x+j)
    have he := hasStep_dvd_diff ht (mem_inter.mp hx).2 (mem_inter.mp hy).2 (by omega : x≤x+j)
    simp only [Nat.add_sub_cancel_left] at hd he
    have hjmax : max d e≤j := max_le (Nat.le_of_dvd hj.1 hd) (Nat.le_of_dvd hj.1 he)
    have hmul := Nat.mul_le_mul_left (k-1) hjmax
    have hspan:=phase_span_self hk hj hcard
    have hIlo := phaseLo_mem (phase_hasStep_nonempty hj)
    have hIhi := phaseHi_mem (phase_hasStep_nonempty hj)
    have hlS := phaseLo_le (mem_inter.mp hIlo).1
    have hlT := phaseLo_le (mem_inter.mp hIlo).2
    have hhS := phaseHi_ge (mem_inter.mp hIhi).1
    have hhT := phaseHi_ge (mem_inter.mp hIhi).2
    exact ⟨by omega,by omega,by omega,by omega⟩

theorem phase_span_cross {k n d e : ℕ} {F : Finset (Finset ℕ)} {S T : Finset ℕ}
    (hk : 2≤k) (hbig : 2≤F.card) (hF : AdmissibleK k n F)
    (hS : S∈apDir F d) (hT : T∈apDir F e) :
    (k-1)*max d e+phaseLo S≤phaseHi T :=
  (phase_span_all hk hbig hF hS hT).1

theorem phase_margin_cross {k n d e : ℕ} {F : Finset (Finset ℕ)} {S T : Finset ℕ}
    (hk : 2≤k) (hbig : 2≤F.card) (hF : AdmissibleK k n F)
    (hS : S∈apDir F d) (hT : T∈apDir F e) :
    (k-1)*max d e+(phaseLo S-1)+(n-phaseHi T)≤n-1 := by
  have hspan:=phase_span_cross hk hbig hF hS hT
  have hl:=(mem_Icc.mp (ext_row_ground hF (mem_filter.mp hS).1
    (phaseLo_mem (phase_hasStep_nonempty (mem_filter.mp hS).2)))).1
  have hh:=(mem_Icc.mp (ext_row_ground hF (mem_filter.mp hT).1
    (phaseHi_mem (phase_hasStep_nonempty (mem_filter.mp hT).2)))).2
  omega

theorem phase_margin_self_against {k n d e : ℕ} {F : Finset (Finset ℕ)} {S T : Finset ℕ}
    (hk : 2≤k) (hbig : 2≤F.card) (hF : AdmissibleK k n F)
    (hS : S∈apDir F d) (hT : T∈apDir F e) :
    (k-1)*max d e+(phaseLo S-1)+(n-phaseHi S)≤n-1 := by
  have hspan:=(phase_span_all hk hbig hF hS hT).2.2.1
  have hl:=(mem_Icc.mp (ext_row_ground hF (mem_filter.mp hS).1
    (phaseLo_mem (phase_hasStep_nonempty (mem_filter.mp hS).2)))).1
  have hh:=(mem_Icc.mp (ext_row_ground hF (mem_filter.mp hS).1
    (phaseHi_mem (phase_hasStep_nonempty (mem_filter.mp hS).2)))).2
  omega

theorem phase_same_residue {k n d : ℕ} {F : Finset (Finset ℕ)} {S T : Finset ℕ}
    (hF : AdmissibleK k n F) (hS : S∈apDir F d) (hT : T∈apDir F d) :
    phaseLo S≡phaseLo T [MOD d] := by
  obtain ⟨hSF,hs⟩:=mem_filter.mp hS
  obtain ⟨hTF,ht⟩:=mem_filter.mp hT
  by_cases he : S=T
  · subst T; exact Nat.ModEq.refl _
  · obtain ⟨x,hx⟩:=arithInter_nonempty hF.1 hSF hTF he
    exact (hasStep_modEq hs (phaseLo_mem (phase_hasStep_nonempty hs)) (mem_inter.mp hx).1).trans
      (hasStep_modEq ht (mem_inter.mp hx).2 (phaseLo_mem (phase_hasStep_nonempty ht)))

theorem phase_hi_modEq_lo {S : Finset ℕ} {d : ℕ} (h : HasStep S d) :
    phaseHi S≡phaseLo S [MOD d] :=
  hasStep_modEq h (phaseHi_mem (phase_hasStep_nonempty h)) (phaseLo_mem (phase_hasStep_nonempty h))

theorem phase_endpoints_inj (F : Finset (Finset ℕ)) (d : ℕ) :
    Set.InjOn (fun S : Finset ℕ=>(phaseLo S,phaseHi S)) (apDir F d : Set (Finset ℕ)) := by
  intro S hS T hT he
  have hs := (mem_filter.mp hS).2
  have ht := (mem_filter.mp hT).2
  have hl : phaseLo S=phaseLo T := congrArg Prod.fst he
  have hh : phaseHi S=phaseHi T := congrArg Prod.snd he
  have incl {A B : Finset ℕ} (ha : HasStep A d) (hb : HasStep B d)
      (hL : phaseLo A=phaseLo B) (hR : phaseHi A=phaseHi B) : A⊆B := by
    intro x hx
    have hlo := phaseLo_le hx
    have hhi := phaseHi_ge hx
    have hd := hasStep_dvd_diff ha (phaseLo_mem (phase_hasStep_nonempty ha)) hx hlo
    rw [hL] at hlo hd
    rw [hR] at hhi
    exact hasStep_between hb (phaseLo_mem (phase_hasStep_nonempty hb))
      (phaseHi_mem (phase_hasStep_nonempty hb)) hlo hhi hd
  exact Finset.Subset.antisymm (incl hs ht hl hh) (incl ht hs hl.symm hh.symm)

/-- Native endpoint-index code, injective within a present direction class. -/
noncomputable def phaseCode (n d : ℕ) (S : Finset ℕ) : ℕ×ℕ :=
  (phaseLo S/d,n/d-phaseHi S/d)

theorem phase_code_inj {k n d : ℕ} {F : Finset (Finset ℕ)}
    (hF : AdmissibleK k n F) :
    Set.InjOn (phaseCode n d) (apDir F d : Set (Finset ℕ)) := by
  intro S hS T hT he
  have hs := (mem_filter.mp hS).2
  have ht := (mem_filter.mp hT).2
  have hl : phaseLo S/d=phaseLo T/d := congrArg Prod.fst he
  have hh : n/d-phaseHi S/d=n/d-phaseHi T/d := congrArg Prod.snd he
  have hUS : phaseHi S/d≤n/d := Nat.div_le_div_right
    (mem_Icc.mp (ext_row_ground hF (mem_filter.mp hS).1 (phaseHi_mem (phase_hasStep_nonempty hs)))).2
  have hUT : phaseHi T/d≤n/d := Nat.div_le_div_right
    (mem_Icc.mp (ext_row_ground hF (mem_filter.mp hT).1 (phaseHi_mem (phase_hasStep_nonempty ht)))).2
  have hh' : phaseHi S/d=phaseHi T/d := by omega
  have hmod : phaseLo S%d=phaseLo T%d := phase_same_residue hF hS hT
  have hmod' : phaseHi S%d=phaseHi T%d :=
    (phase_hi_modEq_lo hs).trans ((phase_same_residue hF hS hT).trans (phase_hi_modEq_lo ht).symm)
  apply phase_endpoints_inj F d hS hT
  apply Prod.ext
  · change phaseLo S=phaseLo T
    rw [←Nat.mod_add_div (phaseLo S) d,←Nat.mod_add_div (phaseLo T) d,hmod,hl]
  · change phaseHi S=phaseHi T
    rw [←Nat.mod_add_div (phaseHi S) d,←Nat.mod_add_div (phaseHi T) d,hmod',hh']

end SimonovitsSos

#print axioms SimonovitsSos.phase_span_all
#print axioms SimonovitsSos.phase_code_inj
