module
public import MomentOptimizer

@[expose] public section
namespace WangMomentSharp
open Finset
noncomputable section

def MomentSourceFeasible (n N:ℕ)(a b:Fin N)(x:Fin N→ℝ):Prop :=
  (∀ i,x b≤x i) ∧ (∀ i,x i≤x a) ∧
  (∀ j<n,∑ i,(x i)^(2*j+1)=0) ∧ momentSquareSum x≤(N:ℝ)*x a

def momentValues (n:ℕ):Set ℝ :=
  {r | ∃ (N:ℕ) (a b:Fin N) (x:Fin N→ℝ),MomentSourceFeasible n N a b x ∧ r=(x a+x b)/(N:ℝ)}

def momentGamma (n:ℕ):ℝ := sSup (momentValues n)

theorem source_zero (n:ℕ):0∈momentValues n:=by
  refine ⟨1,0,0,fun _=>0,?_,by simp⟩
  exact ⟨fun _=>le_rfl,fun _=>le_rfl,fun j _=>by simp,by simp [momentSquareSum]⟩

theorem source_min_top {n N:ℕ}{a b:Fin N}{x:Fin N→ℝ}(hn:0<n)
    (hmin:∀ i,x b≤x i)(hmax:∀ i,x i≤x a)(hm:∀ j<n,∑ i,(x i)^(2*j+1)=0) :
    x b≤0 ∧ 0≤x a:=by
  have hfirst : ∑ i,x i=0:=by simpa using hm 0 hn
  have h1 := sum_le_sum fun i (_:i∈(Finset.univ:Finset (Fin N)))=>(hmin i)
  have h2 := sum_le_sum fun i (_:i∈(Finset.univ:Finset (Fin N)))=>(hmax i)
  simp [hfirst] at h1 h2
  have hp:(0:ℝ)<N:=by exact_mod_cast (show 0<N by have := a.isLt; omega)
  exact ⟨nonpos_of_mul_nonpos_right h1 hp,nonneg_of_mul_nonneg_right h2 hp⟩

theorem source_value_le_one {n N:ℕ}{a b:Fin N}{x:Fin N→ℝ}(hn:0<n)
    (h:MomentSourceFeasible n N a b x):(x a+x b)/(N:ℝ)≤1:=by
  obtain ⟨hmin,hmax,hm,hQ⟩:=h
  obtain ⟨hb,ha⟩:=source_min_top hn hmin hmax hm
  have hN:(0:ℝ)<N:=by exact_mod_cast (show 0<N by have := a.isLt; omega)
  have hxQ:x a^2≤momentSquareSum x:=single_le_sum (f:=fun i=>x i^2) (fun _ _=>sq_nonneg _) (mem_univ a)
  have haN:x a≤N:=by
    by_contra! hh
    have hapos:0<x a:=hN.trans hh
    nlinarith [mul_pos hapos (sub_pos.mpr hh)]
  exact (div_le_iff₀ hN).2 (by linarith)

theorem source_bddAbove {n:ℕ}(hn:0<n):BddAbove (momentValues n):=by
  refine ⟨1,?_⟩
  rintro r ⟨N,a,b,x,h,rfl⟩
  exact source_value_le_one hn h

theorem momentGamma_nonneg {n:ℕ}(hn:0<n) :0≤momentGamma n:=le_csSup (source_bddAbove hn) (source_zero n)

theorem source_exact_scaling {n N:ℕ}(a b:Fin N)(x:Fin N→ℝ)
    (hmin:∀ i,x b≤x i)(hmax:∀ i,x i≤x a)(hm:∀ j<n,∑ i,(x i)^(2*j+1)=0)
    (ha:0<x a):x a*(x a+x b)/momentSquareSum x∈momentValues n:=by
  have hQpos:0<momentSquareSum x:=lt_of_lt_of_le (sq_pos_of_pos ha)
    (single_le_sum (f:=fun i=>x i^2) (fun _ _=>sq_nonneg _) (mem_univ a))
  have hN:(0:ℝ)<N:=by exact_mod_cast (show 0<N by have := a.isLt; omega)
  let t:ℝ := N*x a/momentSquareSum x
  have ht:0<t:=by dsimp[t];positivity
  let y : Fin N→ℝ := fun i=>t*x i
  refine ⟨N,a,b,y,⟨fun i=>mul_le_mul_of_nonneg_left (hmin i) ht.le,fun i=>mul_le_mul_of_nonneg_left (hmax i) ht.le,?_,?_⟩,?_⟩
  · intro j hj
    dsimp[y]
    simp_rw [mul_pow,←mul_sum,hm j hj,mul_zero]
  · have hYQ : momentSquareSum y=t^2*momentSquareSum x:=by
      simp [momentSquareSum,y,mul_pow,mul_sum]
    rw [hYQ]
    dsimp [y,t]
    apply le_of_eq
    field_simp
  · dsimp [y,t]
    field_simp

theorem source_gamma_lower {n N:ℕ}(hn:0<n)(a b:Fin N)(x:Fin N→ℝ)
    (hmin:∀ i,x b≤x i)(hmax:∀ i,x i≤x a)(hm:∀ j<n,∑ i,(x i)^(2*j+1)=0)
    (ha:0<x a):x a*(x a+x b)/momentSquareSum x≤momentGamma n :=
  le_csSup (source_bddAbove hn) (source_exact_scaling a b x hmin hmax hm ha)

#print axioms source_exact_scaling
end
end WangMomentSharp
