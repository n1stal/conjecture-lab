module
public import CPPDescents
@[expose] public section
namespace CPP
open Finset

def gaps (p t d:ℕ) : Finset (Fin (p+2)→Fin t) :=
  univ.filter (fun g=>(∑ j:Fin (p+2),(g j).val)+d+1=t)

def gapWeight (p t d:ℕ) : ℕ := (gaps p t d).card

def gapMinSum (p t d:ℕ) : ℕ := ∑ g∈gaps p t d,((g 0).val+1)

lemma mem_gaps {p t d:ℕ} {g:Fin (p+2)→Fin t} :
    g∈gaps p t d ↔ (∑ j:Fin (p+2),(g j).val)+d+1=t := by simp [gaps]

lemma gapWeight_anti (p t:ℕ) : Antitone (gapWeight p t) := by
  classical
  intro d1 d2 hd
  let bound (g:Fin (p+2)→Fin t) (h:g∈gaps p t d2) : (g 0).val+(d2-d1)<t := by
    have hg:=mem_gaps.mp h
    have hs:(g 0).val≤∑ j:Fin (p+2),(g j).val:=
      single_le_sum (f:=fun j:Fin (p+2)=>(g j).val) (fun _ _=>Nat.zero_le _) (mem_univ 0)
    omega
  let f (g:Fin (p+2)→Fin t) : Fin (p+2)→Fin t :=
    if h:g∈gaps p t d2 then Function.update g 0 ⟨(g 0).val+(d2-d1), bound g h⟩ else g
  have hf (g:Fin (p+2)→Fin t) (hg:g∈gaps p t d2) :
      f g=Function.update g 0 ⟨(g 0).val+(d2-d1),bound g hg⟩:=by
    dsimp only [f]; rw [dite_eq_left hg]
  apply card_le_card_of_injOn (s:=gaps p t d2) (t:=gaps p t d1) f
  · intro g hg
    have hg':g∈gaps p t d2:=hg
    change f g∈gaps p t d1
    rw [hf g hg']
    have hh:=mem_gaps.mp hg'
    apply mem_gaps.mpr
    rw [Fin.sum_univ_succ] at hh ⊢
    rw [Function.update_self]
    have hsum : ∑ i:Fin (p+1), (Function.update g 0 ⟨(g 0).val+(d2-d1),bound g hg'⟩ i.succ).val =
        ∑ i:Fin (p+1),(g i.succ).val:=by
      apply sum_congr rfl
      intro j hj
      rw [Function.update_of_ne (Fin.succ_ne_zero j)]
    rw [hsum]
    change (g 0).val+(d2-d1)+(∑ i:Fin (p+1),(g i.succ).val)+d1+1=t
    omega
  · intro g hg h hh heq
    have hg':g∈gaps p t d2:=hg
    have hh':h∈gaps p t d2:=hh
    change f g=f h at heq
    rw [hf g hg',hf h hh'] at heq
    funext j
    have hv:=congrFun heq j
    by_cases hj:j=0
    · subst j
      simp only [Function.update_self] at hv
      have hc:=congrArg Fin.val hv
      change (g 0).val+(d2-d1)=(h 0).val+(d2-d1) at hc
      apply Fin.ext
      omega
    · simpa [Function.update_of_ne hj] using hv

lemma gap_sym (p t d:ℕ) (j:Fin (p+2)) :
    ∑ g∈gaps p t d,((g j).val+1) = gapMinSum p t d := by
  classical
  let e : (Fin (p+2)→Fin t) ≃ (Fin (p+2)→Fin t) :=
    Equiv.arrowCongr (Equiv.swap 0 j) (Equiv.refl (Fin t))
  unfold gapMinSum
  apply sum_equiv e (f:=fun g=> (g j).val+1) (g:=fun g=>(g 0).val+1)
  · intro g
    rw [mem_gaps,mem_gaps]
    have hh : ∑ i:Fin (p+2),(e g i).val = ∑ i:Fin (p+2),(g i).val := by
      simpa [e,Equiv.arrowCongr_apply] using Equiv.sum_comp (Equiv.swap (0:Fin (p+2)) j) (fun i=>(g i).val)
    rw [hh]
  · intro g hg
    simp [e,Equiv.arrowCongr_apply]

theorem gap_balance (p t d:ℕ) :
    (p+2)*gapMinSum p t d + d*gapWeight p t d = (t+p+1)*gapWeight p t d := by
  classical
  have h1:(p+2)*gapMinSum p t d = ∑ j:Fin (p+2), ∑ g∈gaps p t d,((g j).val+1) := by
    calc
      _ = ∑ _j:Fin (p+2),gapMinSum p t d := by simp
      _ = _ := sum_congr rfl (fun j _=>(gap_sym p t d j).symm)
  rw [h1,sum_comm]
  unfold gapWeight
  rw [mul_comm d,mul_comm (t+p+1),card_eq_sum_ones, sum_mul, sum_mul]
  simp only [one_mul]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro g hg
  have hm:=mem_gaps.mp hg
  rw [sum_add_distrib]
  simp
  omega

theorem weighted_mean {α:Type*} (s:Finset α) (d:α→ℕ) (p:ℕ) (w:ℕ→ℕ)
    (hw:Antitone w) (hs:2*(∑ a∈s,d a)≤p*s.card) :
    2*(∑ a∈s,d a*w (d a))≤p*(∑ a∈s,w (d a)) := by
  classical
  have hterm (a:α) : (2*(d a:ℤ)-p)*(w (d a):ℤ) ≤ (2*(d a:ℤ)-p)*(w (p/2):ℤ) := by
    by_cases hd:d a≤p/2
    · have hc:2*(d a:ℤ)-p≤0:=by omega
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast hw hd) hc
    · have hc:0≤2*(d a:ℤ)-p:=by omega
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hw (show p/2≤d a by omega)) hc
  have h:=sum_le_sum (s:=s) (fun a _=>hterm a)
  simp_rw [sub_mul,mul_assoc] at h
  rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum,←mul_sum] at h
  have hu: (∑ a∈s,(d a:ℤ)*(w (p/2):ℤ))=(∑ a∈s,(d a:ℤ))*(w (p/2):ℤ):=by rw [sum_mul]
  rw [hu] at h
  simp only [sum_const,nsmul_eq_mul] at h
  have hn: 2*(∑ a∈s,(d a:ℤ)) ≤ (p:ℤ)*s.card := by exact_mod_cast hs
  have hz:0≤(w (p/2):ℤ):=by positivity
  have hh:=mul_nonneg (sub_nonneg.mpr hn) hz
  have hfinal:2*(∑ a∈s,(d a:ℤ)*(w (d a):ℤ)) ≤ (p:ℤ)*(∑ a∈s,(w (d a):ℤ)):=by nlinarith
  exact_mod_cast hfinal

theorem gap_aggregate {α:Type*} (s:Finset α) (d:α→ℕ) (p t:ℕ)
    (hs:2*(∑ a∈s,d a)≤p*s.card) :
    (2*t+p+2)*(∑ a∈s,gapWeight p t (d a)) ≤
      2*(p+2)*(∑ a∈s,gapMinSum p t (d a)) := by
  have hw:=weighted_mean s d p (gapWeight p t) (gapWeight_anti p t) hs
  have hsum: (p+2)*(∑ a∈s,gapMinSum p t (d a))+(∑ a∈s,d a*gapWeight p t (d a)) =
      (t+p+1)*(∑ a∈s,gapWeight p t (d a)) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl (fun a _=>gap_balance p t (d a))
  nlinarith

#print axioms gap_aggregate
end CPP
