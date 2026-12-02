module
public import UnitSimplexActual
@[expose] public section
namespace DouaiSharp
open DouaiBarycentric DouaiStellar DouaiStar Finset Matrix
abbrev parityClass {n:ℕ}(u:Fin n→ℤ):Fin n→ZMod 2:=fun j=>(u j:ZMod 2)
noncomputable def excessKernel {n:ℕ}(u v:Fin n→ℤ):ℝ:=
 (latticeLength u v:ℝ)^2-(if parityClass u=parityClass v then 2 else 1)
noncomputable def edgeSurplus {n:ℕ}(A:Finset (Fin n→ℤ))(M:(Fin n→ℤ)→(Fin n→ℤ)→ℝ):ℝ:=
 ∑u∈A,∑v∈A,if u=v then 0 else M u v*excessKernel u v
theorem excessKernel_nonneg {n:ℕ}{u v:Fin n→ℤ}(hne:u≠v):0≤excessKernel u v:=by
  unfold excessKernel
  have hp:=length_pos hne
  by_cases h:parityClass u=parityClass v
  · have hd:=even_length (fun k=>congrFun h k)
    have h2:2≤(latticeLength u v:ℝ):=by exact_mod_cast Nat.le_of_dvd hp hd
    simp [h];nlinarith [sq_nonneg ((latticeLength u v:ℝ)-1)]
  · have h1:1≤(latticeLength u v:ℝ):=by exact_mod_cast hp
    simp [h];nlinarith [sq_nonneg ((latticeLength u v:ℝ)-1)]
theorem excessKernel_lb {n:ℕ}(u v:Fin n→ℤ):(latticeLength u v:ℝ)^2-2≤excessKernel u v:=by
  unfold excessKernel;split <;> linarith
theorem edgeSurplus_nonneg {n:ℕ}(A:Finset (Fin n→ℤ))(M:(Fin n→ℤ)→(Fin n→ℤ)→ℝ)
   (hm:∀u∈A,∀v∈A,u≠v→0≤M u v):0≤edgeSurplus A M:=by
  apply sum_nonneg;intro u hu;apply sum_nonneg;intro v hv;split
  · exact le_rfl
  · next h=>exact mul_nonneg (hm u hu v hv h) (excessKernel_nonneg h)
theorem penalty_add_surplus {n:ℕ}(A:Finset (Fin n→ℤ))(a:(Fin n→ℤ)→ℝ)(M:(Fin n→ℤ)→(Fin n→ℤ)→ℝ)
   (ha:∀u∈A,0≤a u)(hm:∀u∈A,∀v∈A,u≠v→0≤M u v)(mass:(∑i∈A,∑j∈A,M i j)=1)
   (psd:∀x:(Fin n→ℤ)→ℝ,(∑ i∈A,∑ j∈A,M i j*(x i*x j))≤(∑i∈A,a i*x i)^2):
    1-penalty A parityClass a+edgeSurplus A M≤
      ∑i∈A,∑j∈A,if i=j then 0 else M i j*(latticeLength i j:ℝ)^2:=by
  classical
  let c:=(parityClass (n:=n))
  let C:=fun (i j:Fin n→ℤ)=>if c i=c j then (2:ℝ) else 1
  have nn i j:0≤C i j:=by dsimp [C];split <;> norm_num
  have test:=variance_ge_one_sub_penalty A c a M (fun i j=>Real.sqrt (C i j)) ha hm mass psd (by
    intro i hi j hj hne hpos;rw [Real.sq_sqrt (nn i j)])
  simp only [Real.sq_sqrt (nn _ _)] at test
  apply le_trans (add_le_add test (le_rfl (a:=edgeSurplus A M)))
  apply le_of_eq
  unfold edgeSurplus
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro i hi
  rw [←sum_add_distrib]
  apply sum_congr rfl;intro j hj
  by_cases ij:i=j
  · simp [ij]
  · simp only [ij,ite_false,excessKernel]
    change M i j*C i j+M i j*((latticeLength i j:ℝ)^2-C i j)=_
    ring
#print axioms penalty_add_surplus
end DouaiSharp
