import RecoveredAnalyticTails
open scoped BigOperators
open Real Set FranklMaxCert
noncomputable section
namespace FranklRecovery.IBox
open QBox Bounds Scalar
abbrev OB:=Option QBox
def Sound (A:OB)(x:ℝ):Prop:=∀Y,A=some Y→Y.Mem x
def D:ℕ:=10^16
theorem dpos:0<D:=by decide
def k(a:ℚ):OB:=some (exactQ a)
def v(A:QBox):OB:=some A
def unary (g:QBox→QBox)(A:OB):OB:=A.map g
def binary (g:QBox→QBox→QBox)(A B:OB):OB:=do
  let a←A; let b←B; pure (g a b)
def part(g:QBox→OB)(A:OB):OB:=A.bind g
theorem sk (a:ℚ):Sound (k a) (a:ℝ):=by intro Y h;cases h;exact mem_exactQ _
theorem sv {A:QBox}{x:ℝ}(h:A.Mem x):Sound (v A) x:=by intro Y e;cases e;exact h

theorem s_unary {A:OB}{x y:ℝ}(ha:Sound A x)(g:QBox→QBox)
    (hg:∀X,X.Mem x→(g X).Mem y):Sound (unary g A) y:=by
  intro Y h
  cases e:A with
  | none=>simp [unary,e] at h
  | some X=>simp [unary,e] at h;subst Y;exact hg X (ha _ e)

theorem s_bin {A B:OB}{x y z:ℝ}(ha:Sound A x)(hb:Sound B y)(g:QBox→QBox→QBox)
    (hg:∀X Y,X.Mem x→Y.Mem y→(g X Y).Mem z):Sound (binary g A B) z:=by
  intro Y h
  cases e:A with
  | none=>simp [binary,e] at h
  | some U=>
    cases f:B with
    | none=>simp [binary,e,f] at h
    | some V=>simp [binary,e,f] at h;subst Y;exact hg U V (ha _ e) (hb _ f)
theorem s_part {A:OB}{x y:ℝ}(ha:Sound A x)(g:QBox→OB)
    (hg:∀X,X.Mem x→Sound (g X) y):Sound (part g A) y:=by
  intro Y h
  cases e:A with
  | none=>simp [part,e] at h
  | some X=>exact hg X (ha X e) Y (by simpa [part,e] using h)

def add:=binary (fun a b=>snap D (plus a b))
def sub:=binary (fun a b=>snap D (plus a (negQ b)))
def mul:=binary (fun a b=>snap D (times a b))
def sq:=unary (fun a=>snap D (sqQ a))
def inv:=part (fun a=> if 0<a.lo ∨ a.hi<0 then some (snap D (invQ a)) else none)
def root:=part (sqrtQ D)
def logB:=part (fun a=>if 0<a.lo then lr a else none)
def ent:=part (fun a=>if 0≤a.lo ∧ a.hi≤1 then hr a else none)
def meet:=binary (fun a b=>⟨max a.lo b.lo,min a.hi b.hi⟩)
def nn:=unary (fun a=>⟨max 0 a.lo,max 0 a.hi⟩)
def unit:=unary (fun a=>⟨min 1 (max 0 a.lo),min 1 (max 0 a.hi)⟩)
def scale (q:ℚ)(A:OB):OB:=mul (k q) A

theorem sadd {A B:OB}{x y:ℝ}(a:Sound A x)(b:Sound B y):Sound (add A B) (x+y):=
  s_bin a b _ (fun _ _ h j=>mem_snap (mem_plus h j) dpos)
theorem ssub {A B:OB}{x y:ℝ}(a:Sound A x)(b:Sound B y):Sound (sub A B) (x-y):=
  s_bin a b _ (fun _ _ h j=>by simpa [sub_eq_add_neg] using mem_snap (mem_plus h (mem_negQ j)) dpos)
theorem smul {A B:OB}{x y:ℝ}(a:Sound A x)(b:Sound B y):Sound (mul A B) (x*y):=
  s_bin a b _ (fun _ _ h j=>mem_snap (mem_times h j) dpos)
theorem sscale (a:ℚ){A:OB}{x:ℝ}(ha:Sound A x):Sound (scale a A) ((a:ℝ)*x):=
  smul (sk a) ha
theorem ssq {A:OB}{x:ℝ}(a:Sound A x):Sound (sq A) (x^2):=
  s_unary a _ (fun _ h=>mem_snap (mem_sqQ h) dpos)
theorem sroot {A:OB}{x:ℝ}(a:Sound A x):Sound (root A) (sqrt x):=
  s_part a _ (fun _ h _ j=>sqrtQ_sound h j)
theorem sinv {A:OB}{x:ℝ}(a:Sound A x):Sound (inv A) x⁻¹:=by
  apply s_part a
  intro X h Y j
  split at j
  next hp=>cases j;exact mem_snap (mem_invQ h hp) dpos
  next=>contradiction
theorem slog {A:OB}{x:ℝ}(a:Sound A x):Sound (logB A) (log x):=by
  apply s_part a
  intro X h Y j
  split at j
  next hp=>exact lr_sound hp h j
  next=>contradiction
theorem sent {A:OB}{x:ℝ}(a:Sound A x):Sound (ent A) (binEntropy x):=by
  apply s_part a
  intro X h Y j
  split at j
  next hp=>exact hr_sound hp.1 hp.2 h j
  next=>contradiction
theorem smeet {A B:OB}{x:ℝ}(a:Sound A x)(b:Sound B x):Sound (meet A B) x:=
  s_bin a b _ (fun _ _ h j=>by simpa [Mem] using And.intro (max_le h.1 j.1) (le_min h.2 j.2))
theorem snn {A:OB}{x:ℝ}(a:Sound A x):Sound (nn A) (max 0 x):=
  s_unary a _ (fun _ h=>by simpa [Mem] using And.intro (max_le_max_left 0 h.1) (max_le_max_left 0 h.2))
theorem spos {A:OB}{x:ℝ}(a:Sound A x)(x0:0≤x):Sound (nn A) x:=by
  simpa [max_eq_right x0] using snn a
theorem sunit {A:OB}{x:ℝ}(a:Sound A x)(x0:0≤x)(x1:x≤1):Sound (unit A) x:=by
  apply s_unary a
  intro X h
  have m: min (1:ℝ) (max 0 x)=x:=by simp [max_eq_right x0,min_eq_right x1]
  simpa [Mem,m] using And.intro (min_le_min_left 1 (max_le_max_left 0 h.1)) (min_le_min_left 1 (max_le_max_left 0 h.2))
def L2:OB:=some ⟨69314718055994530941/10^20,69314718055994530942/10^20⟩
theorem sL2:Sound L2 (log 2):=by
  intro Y h;cases h
  simpa [Mem] using FranklMaxCert.log_two_20digits
def qr(x:ℚ):ℚ:=x^2*(1+(198629907/400000000)*(1-x)^2)
theorem qr_cast (a:ℚ):(qr a:ℝ)=u a:=by norm_num [qr,u_poly,tau]
def ur(X:QBox):QBox:=⟨qr X.lo,qr X.hi⟩
theorem sur {X:QBox}{x:ℝ}(hx:X.Mem x)(h0:0≤X.lo)(h1:X.hi≤1):Sound (v (ur X)) (u x):=by
  apply sv
  change (qr X.lo:ℝ)≤u x ∧ u x≤(qr X.hi:ℝ)
  rw [qr_cast,qr_cast]
  have zero:(0:ℝ)≤X.lo:=by exact_mod_cast h0
  have one:(X.hi:ℝ)≤1:=by exact_mod_cast h1
  exact ⟨u_mono ⟨zero,hx.1.trans (hx.2.trans one)⟩ ⟨zero.trans hx.1,hx.2.trans one⟩ hx.1,
    u_mono ⟨zero.trans hx.1,hx.2.trans one⟩ ⟨(zero.trans hx.1).trans hx.2,one⟩ hx.2⟩
def phi(X:QBox):OB:=unit (root (mul (ent (v (ur X))) (inv L2)))
theorem sphi {X:QBox}{x:ℝ}(hx:X.Mem x)(h0:0≤X.lo)(h1:X.hi≤1):Sound (phi X) (ph x):=by
  have a:=sroot (smul (sent (sur hx h0 h1)) (sinv sL2))
  have x0:0≤x:=le_trans (by exact_mod_cast h0) hx.1
  have x1:x≤1:=le_trans hx.2 (by exact_mod_cast h1)
  have pp:=ph_unit x0 x1
  have e:Real.sqrt (binEntropy (u x)*(Real.log 2)⁻¹)=ph x:=by
    rw [←div_eq_mul_inv,←ph_sq x0 x1,Real.sqrt_sq pp.1]
  rw [e] at a
  exact sunit a pp.1 pp.2
#print axioms sphi
end FranklRecovery.IBox
