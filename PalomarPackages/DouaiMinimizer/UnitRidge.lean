module
public import UnitGreedy
public import LatticeLength
@[expose] public section
namespace DouaiSharp
open Finset
theorem scaled_tail_length {d:ℕ} (u v:Fin d→ℤ)(K q:ℕ)(hK:0<K)(hne:u≠v)
   (hz:∀j:Fin d,∃m:ℤ,((K:ℝ)/(q:ℝ))*((u j:ℝ)-(v j:ℝ))=m)(hq:0<q):
   (q:ℝ)≤(K:ℝ)*(latticeLength u v:ℝ):=by
  have hqr:0<(q:ℝ):=by exact_mod_cast hq
  have hg:q ∣ univ.gcd (fun j:Fin d=>K*(u j-v j).natAbs):=by
    apply dvd_gcd_iff.mpr;intro j _
    obtain ⟨m,hm⟩:=hz j
    have hm':(K:ℝ)*((u j:ℝ)-(v j:ℝ))=(q:ℝ)*(m:ℝ):=by
      field_simp at hm;linarith
    have hint:(K:ℤ)*(u j-v j)=(q:ℤ)*m:=by exact_mod_cast hm'
    have hdiv:(q:ℤ) ∣ (K:ℤ)*(u j-v j):=⟨m,hint⟩
    have ha:=Int.dvd_natAbs.mpr hdiv
    apply Int.natCast_dvd_natCast.mp
    simpa [Int.natAbs_mul] using ha
  rw [Finset.gcd_mul_left] at hg
  have hdiv:q∣K*latticeLength u v:=by simpa [latticeLength] using hg
  exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hK (length_pos hne)) hdiv
theorem greedy_balance_tail {d:ℕ}(k:ℕ)(b:ℕ→ℝ)(u:ℕ→Fin d→ℤ)
    (ht:pref b (k+2)=1)(hb:∀j,pref (fun i=>b i*(u i j:ℝ)) (k+2)=0)
    (hp:∀ i < k,b i=term i):
    ∀j,∃m:ℤ,(den k:ℝ)*b k*((u k j:ℝ)-(u (k+1) j:ℝ))=m := by
  intro j
  let Z:ℤ:=∑i∈range k,(coef k i:ℤ)*u i j
  have hZ:(Z:ℝ)=(den k:ℝ)*pref (fun i=>b i*(u i j:ℝ)) k:=by
    dsimp [Z,pref];push_cast;rw [mul_sum]
    apply sum_congr rfl;intro i hi
    rw [coef_eq k i (mem_range.mp hi),hp i (mem_range.mp hi)];ring
  have hmass:pref b k=1-1/(den k:ℝ):=by
    rw [←term_pref]; exact sum_congr rfl fun i hi=>hp i (mem_range.mp hi)
  have bal:=hb j
  rw [pref_succ,pref_succ] at ht bal
  rw [hmass] at ht
  have hK:(den k:ℝ)≠0:=by exact_mod_cast (den_pos k).ne'
  have ht':(den k:ℝ)*b k+(den k:ℝ)*b (k+1)=1:=by field_simp at ht;linarith
  refine ⟨-Z-u (k+1) j,?_⟩
  push_cast;rw [hZ]
  linarith only [congrArg (fun x:ℝ=>(den k:ℝ)*x) bal,
    congrArg (fun x:ℝ=>x*(u (k+1) j:ℝ)) ht']
#print axioms scaled_tail_length
#print axioms greedy_balance_tail
end DouaiSharp
