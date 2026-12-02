module
public import MonotoneCut
public import EhrhartDegree
@[expose] public section
namespace DouaiSharp
open Finset
def seqNum : ℕ→ℤ
  | 0=>2
  | n+1=>((den n:ℤ)+1)*seqNum n-2
theorem seqNum_eq (n:ℕ):(seqNum n:ℝ)=(den n:ℝ)*(1-cut n):=by
  induction n with
  | zero=>norm_num [seqNum,cut,pref,den]
  | succ n ih=>
    rw [seqNum];push_cast;rw [ih,cut_succ,den];push_cast
    have d:(0:ℝ)<den n:=by exact_mod_cast den_pos n
    field_simp;ring
theorem den_even_int {n:ℕ}(hn:1≤n):2∣(den n:ℤ):=by
  exact_mod_cast den_dvd hn
theorem seq_even (n:ℕ):2∣seqNum n:=by
  induction n with
  | zero=>norm_num [seqNum]
  | succ n ih=>rw [seqNum];exact dvd_sub (dvd_mul_of_dvd_right ih _) (by norm_num)
theorem seq_mod_four {n:ℕ}(hn:1≤n):4∣seqNum n-2*(n:ℤ):=by
  induction n,hn using Nat.le_induction with
  | base=>norm_num [seqNum,den]
  | succ n hn ih=>
    obtain ⟨x,hx⟩:=ih
    obtain ⟨y,hy⟩:=den_even_int hn
    obtain ⟨z,hz⟩:=seq_even n
    use x+y*z-1
    rw [seqNum];push_cast
    nlinarith [show (den n:ℤ)*seqNum n=4*y*z by rw [hy,hz];ring]
theorem det_mod_four {n:ℕ}(hn:1≤n)(W V B C:ℤ)(hw:W=2*B)(hv:(n:ℤ)*V=2*C):
    4∣seqNum n*V-W*(den n:ℤ):=by
  obtain ⟨a,ha⟩:=seq_mod_four hn
  obtain ⟨z,hz⟩:=den_even_int hn
  use a*V+C-B*z
  have H:=congrArg (·*V) ha
  rw [hw,hz];nlinarith
theorem simplex_tail_bound (n:ℕ):1-cut n-12*sharpConstant≤2/(den n:ℝ)^2:=by
  have ht:=series_tail_enclosure n
  have d:(0:ℝ)<den n:=by exact_mod_cast den_pos n
  have e:term n/(den n:ℝ)≤1/(den n:ℝ)^2:=by
    unfold term;rw [div_div]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  unfold cut pref sharpConstant
  dsimp only;ring_nf at ht e ⊢;linarith
theorem farey_forces {n:ℕ}(hn:2≤n)(W V B C:ℤ)(hw:W=2*B)(hv:(n:ℤ)*V=2*C)
    (vp:0<V)(bound:(V:ℝ)≤2*(den n:ℝ))(low:12*sharpConstant<(W:ℝ)/(V:ℝ)):
    1-cut n≤(W:ℝ)/(V:ℝ):=by
  by_contra! hhi
  have d:(0:ℝ)<den n:=by exact_mod_cast den_pos n
  have v:(0:ℝ)<V:=by exact_mod_cast vp
  have hr:=seqNum_eq n
  have detpos:0<(seqNum n*V-W*(den n:ℤ):ℤ):=by
    have h:=((div_lt_iff₀ v).mp hhi)
    have h2:0<(seqNum n:ℝ)*(V:ℝ)-(W:ℝ)*(den n:ℝ):=by
      rw [hr];nlinarith [mul_pos d (sub_pos.mpr h)]
    exact_mod_cast h2
  obtain ⟨a,ha⟩:=det_mod_four (by omega:1≤n) W V B C hw hv
  have hge:4≤seqNum n*V-W*(den n:ℤ):=by omega
  have hge':(4:ℝ)≤(seqNum n:ℝ)*(V:ℝ)-(W:ℝ)*(den n:ℝ):=by exact_mod_cast hge
  have hsep:4/((den n:ℝ)*(V:ℝ))≤1-cut n-(W:ℝ)/(V:ℝ):=by
    apply (div_le_iff₀ (mul_pos d v)).mpr
    rw [hr] at hge'
    field_simp at * <;> try nlinarith
  have hsep':2/(den n:ℝ)^2≤4/((den n:ℝ)*(V:ℝ)):=by
    apply (div_le_div_iff₀ (by positivity) (mul_pos d v)).mpr
    nlinarith [mul_nonneg d.le (sub_nonneg.mpr bound)]
  have he:=simplex_tail_bound n
  linarith
end DouaiSharp
#print axioms DouaiSharp.farey_forces
