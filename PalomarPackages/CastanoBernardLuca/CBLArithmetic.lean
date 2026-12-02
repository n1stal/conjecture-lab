module
public import CBLCount
@[expose] public section
open Finset
namespace CBL

lemma second_step_nonneg (a b:ℕ) (R:List ℕ) (n:ℤ) (ha:0<a) (hb:0<b) :
    0 ≤ (part (a::b::R) n-part (a::b::R) (n-(a:ℤ)*b))-
      (part (a::b::R) (n-(a:ℤ)*b)-part (a::b::R) (n-(a:ℤ)*b-(a:ℤ)*b)) := by
  rw [part_step_mult a b (b::R) n ha,part_step_mult a b (b::R) (n-(a:ℤ)*b) ha,←sum_sub_distrib]
  apply sum_nonneg
  intro j hj
  have he:n-(a:ℤ)*b-(a:ℤ)*j=n-(a:ℤ)*j-(b:ℤ)*a:=by ring
  rw [he]
  exact step_nonneg b a R _ hb

lemma cumulative_curvature (a b:ℕ) (R:List ℕ) (x:ℤ) (ha:0<a) (hb:0<b) :
    part (b::R) (x+(a:ℤ)*b) ≤
      (part (1::a::b::R) (x+(a:ℤ)*b)-part (1::a::b::R) x)-
      (part (1::a::b::R) x-part (1::a::b::R) (x-(a:ℤ)*b)) := by
  let L : ℕ:=a*b
  have hL:0<L:=Nat.mul_pos ha hb
  have hcast:(L:ℤ)=(a:ℤ)*b:=by simp [L]
  have h1:=part_step_mult 1 L (a::b::R) (x+(a:ℤ)*b) (by decide)
  have h2:=part_step_mult 1 L (a::b::R) x (by decide)
  simp only [Nat.cast_one,one_mul,hcast,add_sub_cancel_right] at h1 h2
  rw [h1,h2,←sum_sub_distrib]
  have hnon (j:ℕ) : 0≤part (a::b::R) (x+(a:ℤ)*b-j)-part (a::b::R) (x-j) := by
    have he:x+(a:ℤ)*b-(j:ℤ)-(a:ℤ)*b=x-j:=by ring
    simpa only [he] using step_nonneg a b (b::R) (x+(a:ℤ)*b-j) ha
  calc
    _ ≤ part (a::b::R) (x+(a:ℤ)*b)-part (a::b::R) x := by
      have he:x+(a:ℤ)*b-(a:ℤ)*b=x:=by ring
      simpa only [he] using step_lower a b (b::R) (x+(a:ℤ)*b) ha hb
    _ ≤ _ := by
      have hh:=single_le_sum (s:=range L)
        (f:=fun j:ℕ=>part (a::b::R) (x+(a:ℤ)*b-j)-part (a::b::R) (x-j))
        (fun j _=>hnon j) (show 0∈range L by simp [hL])
      simpa using hh

/-- The finite boundary layer after adding one new contiguous block. -/
def transition (W:List ℕ) (M:ℕ) (n:ℤ) : ℤ :=
    part W n + part (1::W) (n-M)

lemma transition_step_upper (a b:ℕ) (R:List ℕ) (M:ℕ) (n:ℤ)
    (ha:0<a) (hb:0<b) (hR:positiveWeights R) (hn: (M:ℤ)≤n) :
    transition (a::b::R) M n-transition (a::b::R) M (n-(a:ℤ)*b) ≤
      (b:ℤ)*(n+1)^(R.length+1)+((a:ℤ)*b)*(n-(M:ℤ)+1)^(R.length+2) := by
  have hW:positiveWeights (a::b::R):=by
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl|rfl|hc
    · exact ha
    · exact hb
    · exact hR c hc
  have hW' := positive_tail hW
  have h1:=step_upper a b (b::R) hW' n (by omega) ha
  have h2:=step_upper 1 (a*b) (a::b::R) hW (n-(M:ℤ)) (by omega) (by decide)
  simp only [List.length_cons] at h1 h2
  push_cast at h2
  simp only [one_mul] at h2
  unfold transition
  have he:n-(a:ℤ)*b-(M:ℤ)=n-(M:ℤ)-(a:ℤ)*b:=by ring
  rw [he]
  linarith

lemma transition_step_nonneg (a b:ℕ) (R:List ℕ) (M:ℕ) (n:ℤ)
    (ha:0<a) (_hb:0<b) :
    0≤transition (a::b::R) M n-transition (a::b::R) M (n-(a:ℤ)*b) := by
  have h1:=step_nonneg a b (b::R) n ha
  have h2:=step_nonneg 1 (a*b) (a::b::R) (n-(M:ℤ)) (by decide)
  push_cast at h2
  simp only [one_mul] at h2
  unfold transition
  have he:n-(a:ℤ)*b-(M:ℤ)=n-(M:ℤ)-(a:ℤ)*b:=by ring
  rw [he]
  linarith

lemma transition_curvature (a b:ℕ) (R:List ℕ) (M:ℕ) (n:ℤ)
    (ha:0<a) (hb:0<b) :
    part (b::R) (n-M+(a:ℤ)*b) ≤
      (transition (a::b::R) M (n+(a:ℤ)*b)-transition (a::b::R) M n)-
      (transition (a::b::R) M n-transition (a::b::R) M (n-(a:ℤ)*b)) := by
  have h1:=second_step_nonneg a b R (n+(a:ℤ)*b) ha hb
  have he:n+(a:ℤ)*b-(a:ℤ)*b=n:=by ring
  simp only [he] at h1
  have h2:=cumulative_curvature a b R (n-M) ha hb
  unfold transition
  have e1:n+(a:ℤ)*b-(M:ℤ)=n-M+(a:ℤ)*b:=by ring
  have e2:n-(a:ℤ)*b-(M:ℤ)=n-M-(a:ℤ)*b:=by ring
  rw [e1,e2]
  linarith

set_option maxHeartbeats 1500000 in
lemma transition_core (a b:ℕ) (R:List ℕ) (D C t u v N:ℕ)
    (hW:∀ a'∈a::b::R,2≤a')
    (hDsum:(a::b::R).sum<D) (hDL:a*b≤D)
    (hC:C=(a*b)*((3*D+1)^(R.length+1)+(2*D+1)^(R.length+2)))
    (ht:3≤t) (htC:C^2<t) (htN:N+a*b+3≤t)
    (huPow:u=t^(R.length+2)) (hvPow:v=t^(R.length+1)) :
    ∃ M n L:ℕ, (a::b::R).sum<M ∧ N≤n-L ∧ 0<L ∧ 2≤M ∧ M≤n-L ∧ n+L<2*M ∧
    transition (a::b::R) M (n-L:ℕ)*transition (a::b::R) M (n+L:ℕ) > (transition (a::b::R) M n)^2 := by
  let W := a::b::R
  let d : ℕ:=R.length+2
  let L : ℕ:=a*b
  let M : ℕ:=D*u
  let x : ℕ:=D*v
  let n : ℕ:=M+x
  have ha:0<a:=by have hh:=hW a (by simp); omega
  have hb:0<b:=by have hh:=hW b (by simp); omega
  have hR:positiveWeights R:=by intro c hc; have hh:=hW c (by simp [hc]); omega
  have hWp:positiveWeights W:=by intro c hc; have hh:=hW c hc; omega
  have hWtail:positiveWeights (b::R):=positive_tail hWp
  have hd:2≤d:=by simp [d]
  have hL:0<L:=Nat.mul_pos ha hb
  have hD:0<D:=by omega
  have hu:0<u:=by rw [huPow]; positivity
  have hv:0<v:=by rw [hvPow]; positivity
  have huv:u=t*v:=by
    rw [huPow,hvPow,←pow_succ']
  have hvt:t≤v:=by
    rw [hvPow]
    calc
      _ = t^1 := by simp
      _ ≤ _ := pow_le_pow_right₀ (by omega) (by omega)
  have hMx:M=t*x:=by change D*u=t*(D*v); rw [huv]; ring
  have hvu:v≤u:=by
    rw [huv]; simpa using Nat.mul_le_mul_right v (show 1≤t by omega)
  have hDx:D≤x:=by
    change D≤D*v
    simpa using Nat.mul_le_mul_left D (show 1≤v by omega)
  have hDM:D≤M:=by
    change D≤D*u
    simpa using Nat.mul_le_mul_left D (show 1≤u by omega)
  have hvx0:v≤x:=by
    change v≤D*v
    simpa using Nat.mul_le_mul_right v (show 1≤D by omega)
  have huM:u≤M:=by
    change u≤D*u
    simpa using Nat.mul_le_mul_right u (show 1≤D by omega)
  have hxL:L≤x:=hDL.trans hDx
  have hx:0<x:=by omega
  have hM:2≤M:=by omega
  have hMsum:W.sum<M:=hDsum.trans_le hDM
  have hML:L≤M:=hDL.trans hDM
  have hnL:M≤n-L:=by change M≤M+x-L; omega
  have hnN:N≤n-L:=by omega
  have hn2:n+L<2*M:=by
    have hh:=Nat.mul_le_mul_right x ht
    rw [←hMx] at hh
    change M+x+L<2*M
    omega
  have hcastL:(L:ℤ)=(a:ℤ)*b:=by simp [L]
  let F:=transition W M n
  let e:=transition W M (n+L:ℕ)-F
  let f:=F-transition W M (n-L:ℕ)
  have hNR:((n-L:ℕ):ℤ)=(n:ℤ)-L:=by rw [Nat.cast_sub (by omega)]
  have hF:F≥(u:ℤ)^d:=by
    unfold F transition
    have hsum: (W.sum:ℤ)*(u:ℤ)≤(n:ℤ):=by
      have hh:W.sum*u≤M:=Nat.mul_le_mul_right u hDsum.le
      have hnM:M≤n:=by change M≤M+x; omega
      exact_mod_cast hh.trans hnM
    have hp:=part_lower W hWp (n:ℤ) u hsum
    have hpow:(u:ℤ)^d≤((u:ℤ)+1)^W.length:=by
      have hlen:W.length=d:=by simp [W,d]
      rw [hlen]
      gcongr; omega
    exact le_trans hpow (le_trans hp (le_add_of_nonneg_right (part_nonneg _ _)))
  have hcurve:e-f≥(v:ℤ)^(d-1):=by
    have h1:=transition_curvature a b R M (n:ℤ) ha hb
    have heq:(n:ℤ)-M+(a:ℤ)*b=(x:ℤ)+L:=by dsimp [n]; rw [hcastL]; ring
    rw [heq,←hcastL,←hNR,←Nat.cast_add] at h1
    have hcount:((b::R).sum:ℤ)*(v:ℤ)≤(x:ℤ)+L:=by
      have hsum:(b::R).sum≤D:=by dsimp [W] at hDsum; simp only [List.sum_cons] at *; omega
      have hh:(b::R).sum*v≤x:=Nat.mul_le_mul_right v hsum
      exact_mod_cast (le_trans hh (Nat.le_add_right _ _))
    have hp:=part_lower (b::R) hWtail ((x:ℤ)+L) v hcount
    have hpow:(v:ℤ)^(d-1)≤((v:ℤ)+1)^(b::R).length:=by
      have he:(b::R).length=d-1:=by simp [d]
      rw [he]
      gcongr; omega
    exact (hpow.trans hp).trans h1
  have hf0:0≤f:=by
    have h:=transition_step_nonneg a b R M (n:ℤ) ha hb
    rw [←hcastL,←hNR] at h
    exact h
  have he0:0≤e:=by
    have h:=transition_step_nonneg a b R M ((n+L:ℕ):ℤ) ha hb
    rw [←hcastL,Nat.cast_add,add_sub_cancel_right] at h
    exact h
  have hun: n+L+1≤(3*D+1)*u:=by
    have hxu:x≤M:=Nat.mul_le_mul_left D hvu
    have hh: L≤M:=hML
    have heq:(3*D+1)*u=3*M+u:=by change (3*D+1)*u=3*(D*u)+u; ring
    rw [heq]
    change M+x+L+1≤3*M+u
    omega
  have hvx:x+L+1≤(2*D+1)*v:=by
    have heq:(2*D+1)*v=2*x+v:=by change (2*D+1)*v=2*(D*v)+v; ring
    rw [heq]
    omega
  have hpowuv:(v:ℤ)^d=(u:ℤ)^(d-1):=by
    rw [huPow,hvPow]
    push_cast
    rw [←pow_mul,←pow_mul]
    have hd1:d-1=R.length+1:=by simp [d]
    rw [hd1,show d=R.length+2 by rfl,mul_comm]
  have hbound (z:ℕ) (hz1:M≤z) (hz2:z≤n+L) :
      transition W M z-transition W M ((z:ℤ)-L)≤(C:ℤ)*(u:ℤ)^(d-1) := by
    have h:=transition_step_upper a b R M (z:ℤ) ha hb hR (by exact_mod_cast hz1)
    rw [←hcastL] at h
    have hzB:(z:ℤ)+1≤(3*(D:ℤ)+1)*(u:ℤ):=by
      exact_mod_cast (show z+1≤(3*D+1)*u by omega)
    have hzC:(z:ℤ)-M+1≤(2*(D:ℤ)+1)*(v:ℤ):=by
      have hh:(z:ℤ)-M+1≤(x:ℤ)+L+1:=by
        have hhz:(z:ℤ)≤(n:ℤ)+L:=by exact_mod_cast hz2
        dsimp [n] at hhz; linarith
      exact hh.trans (by exact_mod_cast hvx)
    have hpowB:(z:ℤ)+1≥0:=by positivity
    have hpowC:(z:ℤ)-M+1≥0:=by
      have hh:(M:ℤ)≤z:=by exact_mod_cast hz1
      omega
    have hlen1:R.length+1=d-1:=by simp [d]
    have hlen2:R.length+2=d:=rfl
    rw [hlen1,hlen2] at h
    apply h.trans
    calc
      _ ≤ (L:ℤ)*((3*(D:ℤ)+1)*(u:ℤ))^(d-1)+(L:ℤ)*((2*(D:ℤ)+1)*(v:ℤ))^d := by
        have hBL:b≤L:=by dsimp [L]; nlinarith
        gcongr
      _ = _ := by
        rw [mul_pow,mul_pow,hpowuv]
        rw [hC]
        push_cast
        rw [←hcastL]
        have hd1:d-1=R.length+1:=by simp [d]
        rw [hd1,show d=R.length+2 by rfl]
        ring
  have hf:f≤(C:ℤ)*(u:ℤ)^(d-1):=by
    have hh:=hbound n (by dsimp [n]; omega) (by omega)
    rw [←hNR] at hh
    exact hh
  have he:e≤(C:ℤ)*(u:ℤ)^(d-1):=by
    have hh:=hbound (n+L) (by dsimp [n]; omega) (by omega)
    rw [Nat.cast_add,add_sub_cancel_right] at hh
    exact hh
  have hF0:0≤F:=le_trans (by positivity) hF
  have hmul' : (u:ℤ)^d*(v:ℤ)^(d-1)≤F*(e-f):=by
    exact mul_le_mul hF hcurve (by positivity) hF0
  have hpair:e*f≤((C:ℤ)*(u:ℤ)^(d-1))^2:=by
    rw [pow_two]
    exact mul_le_mul he hf hf0 (by positivity)
  have hpowident:(u:ℤ)^d*(v:ℤ)^(d-1)=(t:ℤ)*((u:ℤ)^(d-1))^2:=by
    have hd1:d=(d-1)+1:=by omega
    have hpu:(u:ℤ)^d=(u:ℤ)^(d-1)*(u:ℤ):=by rw [←pow_succ,←hd1]
    have hpv:(v:ℤ)^d=(v:ℤ)^(d-1)*(v:ℤ):=by rw [←pow_succ,←hd1]
    have huvI:(u:ℤ)=(t:ℤ)*(v:ℤ):=by exact_mod_cast huv
    calc
      _ = (u:ℤ)^(d-1)*(u:ℤ)*(v:ℤ)^(d-1):=by rw [hpu]
      _ = (t:ℤ)*(u:ℤ)^(d-1)*(v:ℤ)^d:=by rw [hpv,huvI]; ring
      _ = _ := by rw [hpowuv]; ring
  have hstrict : ((C:ℤ)*(u:ℤ)^(d-1))^2 < (u:ℤ)^d*(v:ℤ)^(d-1):=by
    rw [hpowident,mul_pow]
    have htc:(C:ℤ)^2<(t:ℤ):=by exact_mod_cast htC
    exact mul_lt_mul_of_pos_right htc (by positivity)
  have hlog:F*(e-f)>e*f:=(hpair.trans_lt hstrict).trans_le hmul'
  have hresult:transition W M (n-L:ℕ)*transition W M (n+L:ℕ)>F^2:=by
    have hident:transition W M (n-L:ℕ)*transition W M (n+L:ℕ)-F^2 =
      F*(e-f)-e*f:=by dsimp [e,f]; ring
    have hpos:0<transition W M (n-L:ℕ)*transition W M (n+L:ℕ)-F^2:=by rw [hident]; omega
    omega
  exact ⟨M,n,L,hMsum,hnN,hL,hM,hnL,hn2,hresult⟩

theorem transition_logconvex (W:List ℕ) (hW:∀ a∈W,2≤a) (hlen:2≤W.length) (N:ℕ) :
    ∃ M n L:ℕ, W.sum<M ∧ N≤n-L ∧ 0<L ∧ 2≤M ∧ M≤n-L ∧ n+L<2*M ∧
    transition W M (n-L:ℕ)*transition W M (n+L:ℕ) > (transition W M n)^2 := by
  obtain ⟨a,b,R,rfl⟩ : ∃ a b R, W=a::b::R := by
    cases W with
    | nil => simp at hlen
    | cons a W =>
      cases W with
      | nil => simp at hlen
      | cons b R => exact ⟨a,b,R,rfl⟩
  let D := (a*b)*((a::b::R).sum+1)
  let C := (a*b)*((3*D+1)^(R.length+1)+(2*D+1)^(R.length+2))
  let t := C^2+N+a*b+3
  have ha:2≤a:=hW a (by simp)
  have hb:2≤b:=hW b (by simp)
  have hab:0<a*b:=Nat.mul_pos (by omega) (by omega)
  have hDsum:(a::b::R).sum<D:=by
    have hh: (a::b::R).sum+1≤D:=by
      change (a::b::R).sum+1≤(a*b)*((a::b::R).sum+1)
      simpa using Nat.mul_le_mul_right ((a::b::R).sum+1) (show 1≤a*b by omega)
    omega
  have hDL:a*b≤D:=by
    change a*b≤a*b*((a::b::R).sum+1)
    simpa using Nat.mul_le_mul_left (a*b) (show 1≤(a::b::R).sum+1 by omega)
  exact transition_core a b R D C t (t^(R.length+2)) (t^(R.length+1)) N
    hW hDsum hDL rfl (by dsimp [t]; omega) (by dsimp [t]; omega)
    (by dsimp [t]; omega) rfl rfl

end CBL
