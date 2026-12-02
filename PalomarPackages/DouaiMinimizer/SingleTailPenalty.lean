module
public import TailStructure
public import MonotoneCircuit
@[expose] public section
namespace DouaiSharp
open Finset

theorem codim_tail_parity {k:ℕ}(hk:3≤k)(b:ℕ→ℝ)(u:ℕ→ℤ)
    (early:∀i<k-1,b i=term i)
    (last:b (k-1)=((den (k-1):ℝ)-1)/(den (k-1):ℝ)^2)
    (tail:b k=1/(den (k-1):ℝ)^2)
    (hbal:∑i∈range (k+1),b i*(u i:ℝ)=0):
    (u (k-1):ZMod 2)=(u k:ZMod 2):=by
  let L:ℕ:=den (k-1)
  have hL:0<(L:ℝ):=by exact_mod_cast den_pos (k-1)
  have hLn:1≤L:=den_pos _
  have hmod:(L:ZMod 2)=0:=den_mod_two (by omega)
  have hS:∑i∈range (k-1),((L*coef (k-1) i:ℕ):ℝ)*(u i:ℝ)+
      (((L-1:ℕ):ℝ)*(u (k-1):ℝ))+(u k:ℝ)=0:=by
    have hscale:((L:ℝ)^2)*(∑i∈range (k+1),b i*(u i:ℝ))=0:=by rw [hbal,mul_zero]
    rw [sum_range_succ,show k=(k-1)+1 by omega,sum_range_succ] at hscale
    simp only [show k-1+1=k by omega] at hscale
    rw [mul_add,mul_add,mul_sum,last,tail] at hscale
    change ∑i∈range (k-1),(L:ℝ)^2*(b i*(u i:ℝ))+
      (L:ℝ)^2*((((L:ℝ)-1)/(L:ℝ)^2)*(u (k-1):ℝ))+
      (L:ℝ)^2*((1/(L:ℝ)^2)*(u k:ℝ))=0 at hscale
    have hterm (i:ℕ)(hi:i∈range (k-1)):
        (L:ℝ)^2*(b i*(u i:ℝ))=((L*coef (k-1) i:ℕ):ℝ)*(u i:ℝ):=by
      rw [early i (mem_range.mp hi),Nat.cast_mul,coef_eq _ _ (mem_range.mp hi)]
      change _=(L:ℝ)*((L:ℝ)*term i)*(u i:ℝ)
      ring
    rw [sum_congr rfl hterm] at hscale
    rw [Nat.cast_sub hLn]
    push_cast
    have e1:(L:ℝ)^2*((((L:ℝ)-1)/(L:ℝ)^2)*(u (k-1):ℝ))=((L:ℝ)-1)*(u (k-1):ℝ):=by field_simp
    have e2:(L:ℝ)^2*((1/(L:ℝ)^2)*(u k:ℝ))=(u k:ℝ):=by field_simp
    rw [e1,e2] at hscale
    simpa only [Nat.cast_mul] using hscale
  have hInt:∑i∈range (k-1),((L*coef (k-1) i:ℕ):ℤ)*u i+
      (((L-1:ℕ):ℤ)*u (k-1))+u k=0:=by exact_mod_cast hS
  have z:=congrArg (fun v:ℤ=>(v:ZMod 2)) hInt
  push_cast at z
  rw [show ((L-1:ℕ):ZMod 2)=(1:ZMod 2) by rw [Nat.cast_sub hLn,hmod];decide] at z
  simp [hmod] at z
  have e:(-(u k:ZMod 2))=(u k:ZMod 2):=by
    exact neg_eq_iff_add_eq_zero.mpr (by rw [←two_mul,show (2:ZMod 2)=0 by decide,zero_mul])
  exact (eq_neg_of_add_eq_zero_left z).trans e

theorem codim_tail_score {k:ℕ}(hk:3≤k)(b:ℕ→ℝ)
    (early:∀i<k-1,b i=term i)
    (last:b (k-1)=((den (k-1):ℝ)-1)/(den (k-1):ℝ)^2)
    (tail:b k=1/(den (k-1):ℝ)^2):
    (∑i∈range (k+1),(b i)^2)-2*b (k-1)*b k≤cut k:=by
  let L:ℝ:=den (k-1)
  let H:ℝ:=den k
  have hL:6≤L:=by dsimp [L];exact_mod_cast den_mono (show 2≤k-1 by omega)
  have hH:H=L*(L+1):=by
    obtain ⟨m,rfl⟩ : ∃m,k=m+1:=⟨k-1,by omega⟩
    simp [H,L,den]
  have hpre:(∑i∈range (k-1),(b i)^2)=∑i∈range (k-1),(term i)^2:=by
    apply sum_congr rfl;intro i hi;rw [early i (mem_range.mp hi)]
  have htotal:(∑i∈range (k+1),(b i)^2)=(∑i∈range (k-1),(term i)^2)+(b (k-1))^2+(b k)^2:=by
    rw [sum_range_succ,show k=k-1+1 by omega,sum_range_succ]
    simpa only [show k-1+1=k by omega] using congrArg (fun z:ℝ=>z+b (k-1)^2+b k^2) hpre
  have hcut:cut k=(∑i∈range (k-1),(term i)^2)+(1/(L+1))^2-1/H^2:=by
    unfold cut
    conv_lhs => rw [show k=k-1+1 by omega,pref_succ]
    rw [show k-1+1=k by omega]
    rfl
  rw [htotal,hcut,last,tail]
  change _+((L-1)/L^2)^2+(1/L^2)^2-2*((L-1)/L^2)*(1/L^2)≤_
  rw [hH]
  have hlo:0<L:=by linarith
  have hs:0<L+1:=by linarith
  have e1:((L-1)/L^2)^2+(1/L^2)^2-2*((L-1)/L^2)*(1/L^2)=(L-2)^2/L^4:=by
    field_simp
    ring
  have e2:(1/(L+1))^2-1/(L*(L+1))^2=(L-1)/(L^2*(L+1)):=by
    field_simp
    ring
  have cmp:(L-2)^2/L^4≤(L-1)/(L^2*(L+1)):=by
    have e:(L-2)^2*(L+1)≤(L-1)*L^2:=by nlinarith [sq_nonneg (L-2)]
    apply (div_le_div_iff₀ (show 0<L^4 by positivity) (show 0<L^2*(L+1) by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_right e (show 0≤L^2 by positivity)]
  linarith only [e1,e2,cmp]

theorem high_single_tail_excluded {k n:ℕ}(hk:3≤k)(b:ℕ→ℝ)(u:ℕ→Fin n→ℤ)
    (hb:∀i≤k,0<b i)(base:∀i<k,b i≤term i)(ht:pref b (k+1)=1)
    (Dsmall:pref term k-pref b k<1/((den k:ℝ)*((den (k-1):ℝ)-2)))
    (z:ℕ→ℕ)(heq:∀i<k,b k*(z i:ℝ)=(syl i:ℝ)*(term i-b i))
    (hbal:∀j,∑i∈range (k+1),b i*(u i j:ℝ)=0):
    penalty (range (k+1)) (residue u) b≤cut k:=by
  obtain ⟨early,shape⟩:=single_tail_shape hk b hb base ht Dsmall z heq
  rcases shape with ⟨last,tail⟩|⟨last,tail⟩
  · have eq(i:ℕ)(hi:i≤k):b i=model k i:=by
      by_cases e:i=k
      · subst i;simp [model,tail]
      by_cases e':i=k-1
      · subst i;simp [model,last,show k-1<k by omega]
      · exact (early i (by omega)).trans (by simp [model,show i<k by omega])
    have mb(j:Fin n):(∑i∈range (k+1),model k i*(u i j:ℝ))=0:=by
      rw [←hbal j];apply sum_congr rfl;intro i hi;rw [eq i (by have:=mem_range.mp hi;omega)]
    have hres:residue u 0=residue u k:=funext (fun j=>greedy_collision_of_balance (by omega) (fun i=>u i j) (mb j))
    apply greedy_cut_all (show 1≤k by omega)
    have p:=penalty_pair (A:=range (k+1)) (residue u) b
      (fun i hi=>(hb i (by have:=mem_range.mp hi;omega)).le) (mem_range.mpr (by omega):0∈range (k+1))
      (mem_range.mpr (by omega):k∈range (k+1)) (by omega) hres
    have E:(∑i∈range (k+1),(b i)^2)=∑i∈range (k+1),(model k i)^2:=by
      apply sum_congr rfl;intro i hi;rw [eq i (by have:=mem_range.mp hi;omega)]
    simpa only [E,eq 0 (by omega),eq k le_rfl] using p
  · have hres:residue u (k-1)=residue u k:=funext (fun j=>codim_tail_parity hk b (fun i=>u i j) early last tail (hbal j))
    exact (penalty_pair (A:=range (k+1)) (residue u) b
      (fun i hi=>(hb i (by have:=mem_range.mp hi;omega)).le) (mem_range.mpr (by omega):k-1∈range (k+1))
      (mem_range.mpr (by omega):k∈range (k+1)) (by omega) hres).trans (codim_tail_score hk b early last tail)

#print axioms high_single_tail_excluded
end DouaiSharp
