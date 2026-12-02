module
public import TipEndpoints
public import LatticeLength
@[expose] public section
namespace DouaiSharp
open DouaiBarycentric DouaiStellar DouaiStar Finset
theorem latticeLength_symm {n:ℕ}(u v:Fin n→ℤ):latticeLength u v=latticeLength v u:=by
  unfold latticeLength;congr 1;funext j;rw [←Int.natAbs_neg];congr 1;ring
theorem lattice_scaled_segment {n:ℕ}(u v o:Fin n→ℤ)(t:ℝ)(ht:0<t)(hne:u≠v)
    (hc:∀j,(o j:ℝ)-(u j:ℝ)=t*((v j:ℝ)-(u j:ℝ))):
    (latticeLength o u:ℝ)=t*(latticeLength v u:ℝ):=by
  obtain ⟨j,hj⟩:∃j,v j≠u j:=by by_contra! h;exact hne (funext h).symm
  let Q:ℕ:=(v j-u j).natAbs
  let N:ℕ:=(o j-u j).natAbs
  have q:0<Q:=Int.natAbs_pos.mpr (sub_ne_zero.mpr hj)
  have he (i:Fin n):((o i-u i).natAbs:ℝ)=t*((v i-u i).natAbs:ℝ):=by
    simp only [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,hc i,abs_mul,abs_of_pos ht]
  have qr:0<(Q:ℝ):=by exact_mod_cast q
  have hn:(N:ℝ)=t*(Q:ℝ):=he j
  have pairs (i:Fin n): Q*(o i-u i).natAbs=N*(v i-u i).natAbs:=by
    have rr:(Q:ℝ)*((o i-u i).natAbs:ℝ)=(N:ℝ)*((v i-u i).natAbs:ℝ):=by rw [he i,hn]; ring
    exact_mod_cast rr
  have hg: (univ.gcd fun i=>Q*(o i-u i).natAbs)=(univ.gcd fun i=>N*(v i-u i).natAbs):=by simp_rw [pairs]
  rw [Finset.gcd_mul_left,Finset.gcd_mul_left] at hg
  have eq:Q*latticeLength o u=N*latticeLength v u:=by simpa [latticeLength] using hg
  have real:(Q:ℝ)*(latticeLength o u:ℝ)=(N:ℝ)*(latticeLength v u:ℝ):=by exact_mod_cast eq
  apply mul_left_cancel₀ qr.ne'
  rw [real,hn];ring
theorem interior_lattice_segment {n:ℕ}(u v o:Fin n→ℤ)(t:ℝ)(ht:0<t)(h1:t<1)(hne:u≠v)
    (hc:∀j,(o j:ℝ)-(u j:ℝ)=t*((v j:ℝ)-(u j:ℝ))):
    1≤t*(latticeLength u v:ℝ) ∧ 1≤(1-t)*(latticeLength u v:ℝ):=by
  have diff:∃j,v j≠u j:=by by_contra! h;exact hne (funext h).symm
  obtain ⟨j,hj⟩:=diff
  have hi:(v j:ℝ)≠(u j:ℝ):=by exact_mod_cast hj
  have ho:o≠u :=by
    intro he;have hh:=hc j;rw [he,sub_self] at hh
    exact (mul_ne_zero ht.ne' (sub_ne_zero.mpr hi)) hh.symm
  have hov:o≠v :=by
    intro he;have hh:=hc j;rw [he] at hh
    exact (mul_ne_zero (show 1-t≠0 by linarith) (sub_ne_zero.mpr hi)) (by linarith)
  have flip(i:Fin n):(o i:ℝ)-(v i:ℝ)=(1-t)*((u i:ℝ)-(v i:ℝ)):=by linarith [hc i]
  have hu:=lattice_scaled_segment u v o t ht hne hc
  have hv:=lattice_scaled_segment v u o (1-t) (by linarith) hne.symm flip
  rw [latticeLength_symm v u] at hu
  rw [←hu,←hv]
  exact ⟨by exact_mod_cast length_pos ho,by exact_mod_cast length_pos hov⟩
#print axioms interior_lattice_segment
end DouaiSharp
