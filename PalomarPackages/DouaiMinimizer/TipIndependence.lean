module
public import TipCoordinates
@[expose] public section
namespace DouaiSharp
open Finset DouaiVariance

def realVec {n:ℕ}(v:Fin n→ℤ):Fin n→ℝ:=fun j=>(v j:ℝ)

theorem realVec_inj {n:ℕ}:Function.Injective (@realVec n):=by
  intro v w h
  funext j
  have e:=congrFun h j
  change (v j:ℝ)=(w j:ℝ) at e
  exact_mod_cast e

theorem dotZ_real {n:ℕ}(u v:Fin n→ℤ):
    (dotZ u v:ℝ)=∑j:Fin n,(u j:ℝ)*(v j:ℝ):=by simp [dotZ]

theorem weighted_dot_zero {I:Type*}[Fintype I]{n:ℕ}(L:Fin n→ℤ)(v:I→Fin n→ℤ)
    (g:I→ℝ)(h:∑i,g i • realVec (v i)=0):
    ∑i,g i*(dotZ L (v i):ℝ)=0:=by
  simp only [dotZ_real,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j hj
  have H:=congrFun h j
  rw [Finset.sum_apply] at H
  change (∑i,g i*(v i j:ℝ))=0 at H
  calc
    _ = (L j:ℝ)*(∑i,g i*(v i j:ℝ)):=by
      rw [mul_sum]
      apply sum_congr rfl;intro i hi;ring
    _=0:=by rw [H,mul_zero]

theorem tips_linIndependent {k n:ℕ}(u:ℕ→Fin n→ℤ)(v:Fin k→Fin n→ℤ)
    (h:∀i j:Fin k,dotZ (tipCoord k u i) (v j)=if i=j then 1 else 0):
    LinearIndependent ℝ (fun i=>realVec (v i)):=by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have z:=weighted_dot_zero (tipCoord k u i) v g hg
  simpa only [h,Int.cast_ite,Int.cast_one,Int.cast_zero,mul_ite,mul_one,mul_zero,
    sum_ite_eq,mem_univ,ite_true] using z

theorem tips_double_linIndependent {k n:ℕ}(u:ℕ→Fin n→ℤ)(v:Fin k→Fin n→ℤ)
    (p:Fin k)(w:Fin n→ℤ)(hne:w≠v p)
    (h:∀i j:Fin k,dotZ (tipCoord k u i) (v j)=if i=j then 1 else 0)
    (hw:∀i:Fin k,dotZ (tipCoord k u i) w=if i=p then 1 else 0):
    LinearIndependent ℝ (fun i:Fin k⊕Unit=>realVec (Sum.elim v (fun _=>w) i)):=by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have eq(i:Fin k):g (Sum.inl i)+g (Sum.inr ())*(if i=p then 1 else 0)=0:=by
    have h0:=weighted_dot_zero (tipCoord k u i) (Sum.elim v (fun _ : Unit=>w)) g hg
    rw [Fintype.sum_sum_type] at h0
    simpa only [Sum.elim_inl,Sum.elim_inr,h,hw,Int.cast_ite,Int.cast_one,Int.cast_zero,
      mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true,Fintype.sum_unique] using h0
  have gz(i:Fin k)(hi:i≠p):g (Sum.inl i)=0:=by simpa [hi] using eq i
  have gp:g (Sum.inl p)+g (Sum.inr ())=0:=by simpa using eq p
  have hgne:g (Sum.inr ())=0:=by
    by_contra ne
    have hvec:g (Sum.inl p) • realVec (v p)+g (Sum.inr ()) • realVec w=0:=by
      rw [Fintype.sum_sum_type] at hg
      simp only [Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique] at hg
      have H:(∑i:Fin k,g (Sum.inl i) • realVec (v i))=
        g (Sum.inl p) • realVec (v p):=by
        rw [sum_eq_single p]
        · intro i hi hne;rw [gz i hne,zero_smul]
        · simp
      rw [H] at hg
      exact hg
    apply hne
    apply realVec_inj
    funext j
    have e:=congrFun hvec j
    change g (Sum.inl p)*(v p j:ℝ)+g (Sum.inr ())*(w j:ℝ)=0 at e
    have p':g (Sum.inl p)= -g (Sum.inr ()):=by linarith
    rw [p'] at e
    have E:g (Sum.inr ()) * ((w j:ℝ)-(v p j:ℝ))=0:=by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left ne)
  intro i
  cases i with
  | inl i =>
    by_cases hi:i=p
    · subst i;linarith
    · exact gz i hi
  | inr i => cases i;exact hgne

#print axioms tips_linIndependent
#print axioms tips_double_linIndependent
end DouaiSharp
