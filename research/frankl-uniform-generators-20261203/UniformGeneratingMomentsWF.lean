import FranklEquivalenceWF
open scoped BigOperators
noncomputable section
namespace FranklWeighted
variable {α : Type*} [Fintype α]

/-- Elementary fourth moment bound for a bounded centered product sum. -/
theorem fourth_moment_le (w f:α→ℝ) (hw:∀ a,0≤w a) (hn:∑ a,w a=1)
    (hz:∑ a,w a*f a=0) (hf:∀ a, -1≤f a ∧ f a≤1) (m:ℕ) :
    EV w (fun a:Fin m→α=>(total f a)^4)≤3*(m:ℝ)^2 := by
  classical
  let b := ∑ a,w a*(f a)^2
  have hb0:0≤b := Finset.sum_nonneg (fun a _=>mul_nonneg (hw a) (sq_nonneg _))
  have hb1:b≤1 := by
    dsimp [b]
    rw [←hn]
    exact Finset.sum_le_sum (fun a _=>by
      have h:=mul_nonneg (show 0≤1-f a by linarith [(hf a).2]) (show 0≤1+f a by linarith [(hf a).1])
      nlinarith [mul_le_mul_of_nonneg_left (show (f a)^2≤1 by nlinarith) (hw a)])
  have h4:∑ a,w a*(f a)^4≤1 := by
    rw [←hn]
    apply Finset.sum_le_sum
    intro a _
    have h:=mul_nonneg (show 0≤1-f a by linarith [(hf a).2]) (show 0≤1+f a by linarith [(hf a).1])
    have h2 : (f a)^2≤1 := by nlinarith
    have h' := mul_le_mul h2 h2 (sq_nonneg _) zero_le_one
    exact (mul_le_mul_of_nonneg_left (show (f a)^4≤1 by nlinarith) (hw a)).trans_eq (mul_one _)
  induction m with
  | zero => simp [EV,total]
  | succ m ih =>
    let h (a:Fin m→α):ℝ := total f a
    have he (a:Fin (m+1)→α): total f a=f (a 0)+h (fun j=>a j.succ) := Fin.sum_univ_succ _
    have hfirst : EV w h=0 := (centred_moments w f hn hz m).1
    have hsecond : EV w (fun a:Fin m→α=>(h a)^2)=(m:ℝ)*b := (centred_moments w f hn hz m).2
    have hA:=product_factor w (fun x=>(f x)^4) (fun _:Fin m→α=>1)
    have hB:=product_factor w (fun x=>(f x)^3) h
    have hC:=product_factor w (fun x=>(f x)^2) (fun a:Fin m→α=>(h a)^2)
    have hD:=product_factor w f (fun a:Fin m→α=>(h a)^3)
    have hE:=product_factor w (fun _=>1) (fun a:Fin m→α=>(h a)^4)
    simp only [mul_one,one_mul,hz,zero_mul,mul_zero,hn,hfirst,hsecond,expect_const_one w hn] at hA hB hC hD hE
    have hexp : EV w (fun a:Fin (m+1)→α=>(total f a)^4)=
        (∑ a,w a*(f a)^4)+6*b*((m:ℝ)*b)+EV w (fun a:Fin m→α=>(h a)^4) := by
      calc
        _ = EV w (fun a:Fin (m+1)→α=>(f (a 0))^4)+
          4*EV w (fun a:Fin (m+1)→α=>(f (a 0))^3*h (fun j=>a j.succ))+
          6*EV w (fun a:Fin (m+1)→α=>(f (a 0))^2*(h (fun j=>a j.succ))^2)+
          4*EV w (fun a:Fin (m+1)→α=>f (a 0)*(h (fun j=>a j.succ))^3)+
          EV w (fun a:Fin (m+1)→α=>(h (fun j=>a j.succ))^4) := by
          simp only [EV,Finset.mul_sum,←Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro a _
          rw [he]
          ring
        _ = _ := by rw [hA,hB,hC,hD,hE]; dsimp [b]; ring
    rw [hexp]
    have hm:0≤(m:ℝ) := by positivity
    have hb2:b^2≤1 := by nlinarith [mul_le_mul hb1 hb1 hb0 zero_le_one]
    have hmul:=mul_le_mul_of_nonneg_left hb2 hm
    change EV w (fun a:Fin m→α=>(h a)^4)≤3*(m:ℝ)^2 at ih
    push_cast
    nlinarith

#print axioms fourth_moment_le
end FranklWeighted
