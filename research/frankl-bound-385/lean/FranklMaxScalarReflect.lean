import FranklMaxBoxExpr
namespace FranklMaxCert
open BoxExpr
set_option maxHeartbeats 1200000
set_option maxRecDepth 100000

def consElt {T:Type*} (x:T) (xs:ℕ→T):ℕ→T
  | 0=>x | n+1=>xs n

theorem cons_mem {A:QBox}{B:ℕ→QBox} {x:ℝ}{p:ℕ→ℝ}
    (hx:A.Mem x) (hp:∀i,(B i).Mem (p i)):∀i,(consElt A B i).Mem (consElt x p i):=by
  rintro (_|i)
  · exact hx
  · exact hp i

/-- A checked closed interval for the full value of an expression on a rational box. -/
def guardBox (D n:ℕ) (expr:BoxExpr) (B:ℕ→QBox) (a b:ℚ):Bool:=
  match expr.run D n B with | none=>false | some v=>decide (a≤v.lo ∧ v.hi≤b)

theorem guardBox_sound {D n:ℕ}(hD:0<D){expr:BoxExpr}{B:ℕ→QBox}{p:ℕ→ℝ}{a b:ℚ}
    (hp:∀i,(B i).Mem (p i)) (h:guardBox D n expr B a b=true):
    (a:ℝ)≤expr.val p ∧ expr.val p≤(b:ℝ):=by
  cases hv:expr.run D n B with
  | none=>simp [guardBox,hv] at h
  | some v=>simp only [guardBox,hv,decide_eq_true_eq] at h
            have hs:=run_sound hD n hp expr v hv
            exact ⟨le_trans (by exact_mod_cast h.1) hs.1,le_trans hs.2 (by exact_mod_cast h.2)⟩

/-- Cell verification on one varying coordinate with additional abstract bounded parameters. -/
def mvCell (D n:ℕ) (expr der:BoxExpr) (B:ℕ→QBox)(l u:ℚ):Bool:=
 match expr.run D n (consElt (QBox.exactQ ((l+u)/2)) B), der.run D n (consElt ⟨l,u⟩ B) with
 | some v,some w=>decide (l≤u ∧ max (-w.lo) w.hi*((u-l)/2)≤v.lo)
 | _,_=>false

theorem mv_nonneg {l u c M v:ℝ}{f g:ℝ→ℝ}
    (hlu:l≤u)(hc:c=(l+u)/2)(hf:∀y∈Set.Icc l u,HasDerivAt f (g y) y)
    (hb:∀y∈Set.Icc l u, |g y|≤M)
    (hv:v≤f c)(hpass:M*((u-l)/2)≤v)
    {x:ℝ}(hx:x∈Set.Icc l u):0≤f x:=by
  have hcIn:c∈Set.Icc l u:=by rw [hc];constructor <;> linarith
  have lips:=Convex.norm_image_sub_le_of_norm_deriv_le
        (fun y (hy:y∈Set.Icc l u)=>(hf y hy).differentiableAt)
        (fun y hy=>by rw [(hf y hy).deriv,Real.norm_eq_abs];exact hb y hy) (convex_Icc l u) hcIn hx
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at lips
  have hrad:|x-c|≤(u-l)/2:=by rw [hc];exact abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hMn:0≤M:=(abs_nonneg _).trans (hb c hcIn)
  linarith [(abs_le.mp (lips.trans (mul_le_mul_of_nonneg_left hrad hMn))).1]

theorem mvCell_sound {D n:ℕ}(hD:0<D){expr der:BoxExpr}{B:ℕ→QBox}{p:ℕ→ℝ}{l u:ℚ}
    (hp:∀i,(B i).Mem (p i))
    (hf:∀y∈Set.Icc (l:ℝ) (u:ℝ),HasDerivAt (fun x=>expr.val (consElt x p)) (der.val (consElt y p)) y)
    (h:mvCell D n expr der B l u=true):
    ∀x∈Set.Icc (l:ℝ) (u:ℝ),0≤expr.val (consElt x p):=by
  intro x hx
  cases hv:expr.run D n (consElt (QBox.exactQ ((l+u)/2)) B) with
  | none=>simp [mvCell,hv] at h
  | some v=>
    cases hw:der.run D n (consElt ⟨l,u⟩ B) with
    | none=>simp [mvCell,hv,hw] at h
    | some w=>
      simp only [mvCell,hv,hw,decide_eq_true_eq] at h
      apply mv_nonneg (M:=↑(max (-w.lo) w.hi)) (v:=(v.lo:ℝ)) (c:=(((l+u)/2:ℚ):ℝ))
        (by exact_mod_cast h.1) (by push_cast;rfl) hf _ _ (by exact_mod_cast h.2) hx
      · intro y hy
        have ws:=run_sound hD n (cons_mem (A:=⟨l,u⟩) hy hp) der w hw
        push_cast
        exact abs_le.mpr ⟨by linarith [ws.1,le_max_left (-(w.lo:ℝ)) (w.hi:ℝ)],ws.2.trans (le_max_right _ _)⟩
      · exact (run_sound hD n (cons_mem (QBox.mem_exactQ ((l+u)/2)) hp) expr v hv).1
#print axioms guardBox_sound
#print axioms mvCell_sound
end FranklMaxCert
