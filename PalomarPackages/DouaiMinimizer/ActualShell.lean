module
public import TwoTailShell
@[expose] public section
namespace DouaiSharp
open Finset
open DouaiVariance

def primalSlack {n:ℕ}{V:Type*}(u:ℕ→Fin n→ℤ)(x:V→Fin n→ℤ)(v:V)(i:ℕ):ℕ:=
  (1-dotZ (u i) (x v)).toNat

theorem primalSlack_int {n:ℕ}{V:Type*}(u:ℕ→Fin n→ℤ)(x:V→Fin n→ℤ)(v:V)(i:ℕ)
    (hw:dotZ (u i) (x v)≤1):(primalSlack u x v i:ℤ)=1-dotZ (u i) (x v):=
  Int.toNat_of_nonneg (sub_nonneg.mpr hw)

theorem primalSlack_real {n:ℕ}{V:Type*}(u:ℕ→Fin n→ℤ)(x:V→Fin n→ℤ)(v:V)(i:ℕ)
    (hw:dotZ (u i) (x v)≤1):(primalSlack u x v i:ℝ)=1-(dotZ (u i) (x v):ℝ):=by
  exact_mod_cast primalSlack_int u x v i hw

theorem primalSlack_total {d n:ℕ}{V:Type*}(u:ℕ→Fin n→ℤ)(x:V→Fin n→ℤ)(b:ℕ→ℝ)
    (ht:pref b (d+1)=1)(hbal:∀j,∑i∈range (d+1),b i*(u i j:ℝ)=0)
    (hw:∀i≤d,∀v,dotZ (u i) (x v)≤1)(v:V):
    ∑i∈range (d+1),b i*(primalSlack u x v i:ℝ)=1:=by
  have he:(∑i∈range (d+1),b i*(dotZ (u i) (x v):ℝ))=0:=by
    simp only [dotZ,Int.cast_sum,Int.cast_mul,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    simp only [←mul_assoc,←sum_mul,hbal,zero_mul]
  calc
    _=∑i∈range (d+1),b i*(1-(dotZ (u i) (x v):ℝ)):=by
      apply sum_congr rfl
      intro i hi
      rw [primalSlack_real u x v i (hw i (by have:=mem_range.mp hi;omega) v)]
    _=1:=by
      simp only [mul_sub,mul_one,sum_sub_distrib,he,sub_zero]
      exact ht

theorem actual_corner_shell {d k n:ℕ}{V:Type*}(hk:3≤k)(hkd:k≤d)
    (u:ℕ→Fin n→ℤ)(x:V→Fin n→ℤ)(b:ℕ→ℝ)
    (hb:∀i≤d,0<b i)(ht:pref b (d+1)=1)
    (hbal:∀j,∑i∈range (d+1),b i*(u i j:ℝ)=0)
    (haff:AffineIndependent ℝ (fun i:Fin (d+1)=>fun j:Fin n=>(u i j:ℝ)))
    (hw:∀i≤d,∀v,dotZ (u i) (x v)≤1)
    (hsep:∀z:Fin n→ℤ,z≠0→∃v,0<dotZ z (x v))
    (hwin:∀i<k,((den k:ℝ)+2)*b i>(den k:ℝ)*term i):
    (∀v,slackNum k (primalSlack u x v)≤den k) ∧
    ∀i<k,∃v,primalSlack u x v i=syl i ∧ ∀j<k,j≠i→primalSlack u x v j=0:=by
  have shell(v:V):slackNum k (primalSlack u x v)<den k+2:=by
    apply weighted_slack_shell b _ hwin
    rw [←primalSlack_total u x b ht hbal hw v]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun j hj _=>mul_nonneg (hb j (by have:=mem_range.mp hj;omega)).le (Nat.cast_nonneg _))
  refine ⟨fun v=>slack_inside hk _ (shell v),?_⟩
  apply slack_corner_forcing hk V _ shell
  intro i hi
  let f:ℕ→ℕ:=fun j=>if j<k then coef k j+(if j=i then 1 else 0) else 0
  let z:Fin n→ℤ:=fun j=> -(∑l∈range (d+1),(f l:ℤ)*u l j)
  have hfs:∑l∈range (d+1),f l=den k:=by
    have hz:(∑l∈range (d+1),f l)=∑l∈range k,f l:=by
      symm;apply sum_subset (range_mono (by omega))
      intro j hj hjk
      simp [f,show ¬j<k from (fun h=>hjk (mem_range.mpr h))]
    rw [hz]
    simp only [f]
    rw [sum_congr rfl (fun l hl=>ite_eq_left (mem_range.mp hl)),sum_add_distrib,coef_sumNat]
    rw [sum_ite_eq' (range k) i (fun _=>1)]
    simp [mem_range.mpr hi]
    have:=den_pos k
    omega
  have nz:z≠0:=by
    intro zz
    let c:ℕ→ℝ:=fun j=>(f j:ℝ)/(den k:ℝ)
    have hc:∑j∈range (d+1),c j=1:=by
      simp only [c,←sum_div,←Nat.cast_sum,hfs]
      exact div_self (by exact_mod_cast (den_pos k).ne')
    have hcz(j:Fin n):∑l∈range (d+1),c l*(u l j:ℝ)=0:=by
      have ee:∑l∈range (d+1),(f l:ℝ)*(u l j:ℝ)=0:=by
        have e:=congrFun zz j
        simp [z] at e
        exact_mod_cast e
      simp only [c,div_mul_eq_mul_div,←sum_div,ee,zero_div]
    let p:=fun j:Fin (d+1)=>fun t:Fin n=>(u j t:ℝ)
    have hm:(∑j:Fin (d+1),c j)=∑j:Fin (d+1),b j:=by
      rw [Fin.sum_univ_eq_sum_range c,Fin.sum_univ_eq_sum_range b,hc]
      exact ht.symm
    have hv:(∑j:Fin (d+1),c j • p j)=∑j:Fin (d+1),b j • p j:=by
      funext t
      rw [Finset.sum_apply t univ (fun j:Fin (d+1)=>c j • p j),Finset.sum_apply t univ (fun j:Fin (d+1)=>b j • p j)]
      dsimp [p]
      rw [Fin.sum_univ_eq_sum_range (fun j=>c j*(u j t:ℝ)),Fin.sum_univ_eq_sum_range (fun j=>b j*(u j t:ℝ)),hcz,hbal]
    have e:=haff.eq_of_sum_eq_sum hm hv ⟨k,by omega⟩ (mem_univ _)
    change c k=b k at e
    simp [c,f] at e
    linarith [hb k hkd]
  obtain ⟨v,hv⟩:=hsep z nz
  have dot_eq:dotZ z (x v)= -(∑l∈range (d+1),(f l:ℤ)*dotZ (u l) (x v)):=by
    unfold dotZ
    dsimp [z]
    calc
      _ = -(∑j:Fin n, (∑l∈range (d+1),(f l:ℤ)*u l j)*x v j):=by
        rw [←sum_neg_distrib]
        apply sum_congr rfl
        intro j hj
        ring
      _ = -(∑l∈range (d+1),(f l:ℤ)*∑j:Fin n,u l j*x v j):=by
        congr 1
        simp only [sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro l hl
        rw [mul_sum]
        apply sum_congr rfl
        intro j hj
        ring
  have H:(∑l∈range (d+1),(f l:ℤ)*(primalSlack u x v l:ℤ))=(den k:ℤ)+dotZ z (x v):=by
    calc
      _=∑l∈range (d+1),(f l:ℤ)*(1-dotZ (u l) (x v)):=by
        apply sum_congr rfl;intro l hl;rw [primalSlack_int u x v l (hw l (by have:=mem_range.mp hl;omega) v)]
      _=_:=by simp only [mul_sub,mul_one,sum_sub_distrib,dot_eq,←Nat.cast_sum,hfs];ring
  have E:∑l∈range (d+1),f l*primalSlack u x v l=slackNum k (primalSlack u x v)+primalSlack u x v i:=by
    rw [←sum_subset (range_mono (show k≤d+1 by omega)) (f:=fun l=>f l*primalSlack u x v l)
      (fun l hl hlk=>by simp [f,show ¬l<k from fun h=>hlk (mem_range.mpr h)])]
    unfold slackNum
    rw [sum_congr rfl (fun l hl=>show f l*primalSlack u x v l=(coef k l+(if l=i then 1 else 0))*primalSlack u x v l by simp [f,mem_range.mp hl])]
    simp only [add_mul,sum_add_distrib]
    congr 1
    rw [sum_eq_single i]
    · simp
    · intro l hl hne;simp [hne]
    · intro h;exact False.elim (h (mem_range.mpr hi))
  have EU:(∑l∈range (d+1),(f l:ℤ)*(primalSlack u x v l:ℤ))=
      (slackNum k (primalSlack u x v):ℤ)+(primalSlack u x v i:ℤ):=by exact_mod_cast E
  rw [EU] at H
  refine ⟨v,?_⟩
  exact_mod_cast (show (den k:ℤ)<(slackNum k (primalSlack u x v):ℤ)+(primalSlack u x v i:ℤ) by omega)

#print axioms actual_corner_shell
end DouaiSharp
