module
public import FanData

@[expose] public section
namespace DouaiRankTwo

theorem circular_arcs {s t z : ℝ}
    (hs : 0≤s ∧ s<4) (ht : 0≤t ∧ t<4) (hz : 0≤z ∧ z<4)
    (h : Arc s t) : CircularBetween s t z ↔ Arc s z ∧ Arc z t := by
  unfold Arc CircularBetween at *
  constructor
  · intro h'
    rcases h with h|h <;> rcases h' with h'|⟨h'₁,h'₂|h'₂⟩ <;>
      constructor <;> first | left; constructor <;> linarith | right; linarith
  · rintro ⟨ha,hb⟩
    rcases h with h|h <;> rcases ha with ha|ha <;> rcases hb with hb|hb <;>
      first
      | left; exact ⟨by linarith,by linarith,by linarith⟩
      | right; exact ⟨by linarith,Or.inl (by linarith)⟩
      | right; exact ⟨by linarith,Or.inr (by linarith)⟩

abbrev RRay := ℝ × ℝ

def castRay (u : Ray) : RRay := (u.1,u.2)
def detR (u v : RRay) : ℝ := u.1*v.2-u.2*v.1
def addR (u v : RRay) : RRay := (u.1+v.1,u.2+v.2)
def scaleR (a : ℝ) (u : RRay) : RRay := (a*u.1,a*u.2)

theorem cast_det (u v : Ray) : detR (castRay u) (castRay v)=(det u v:ℝ) := by
  simp [det,detR,castRay]

def rotateQR (q : Fin 4) (a b : ℝ) : RRay :=
  match q.val with
  | 0 => (a,b)
  | 1 => (-b,a)
  | 2 => (-a,-b)
  | _ => (b,-a)

structure RealPhase where
  q : Fin 4
  a : ℝ
  b : ℝ
  apos : 0<a
  bnonneg : 0≤b

def RealPhase.ray (p : RealPhase) : RRay := rotateQR p.q p.a p.b

noncomputable def RealPhase.frac (p : RealPhase) : ℝ := p.b/(p.a+p.b)
noncomputable def RealPhase.key (p : RealPhase) : ℝ := p.q.val+p.frac

theorem RealPhase.frac_bounds (p : RealPhase) : 0≤p.frac ∧ p.frac<1 := by
  have hden : 0<p.a+p.b := by linarith [p.apos,p.bnonneg]
  exact ⟨div_nonneg p.bnonneg hden.le,(div_lt_iff₀ hden).2 (by linarith [p.apos])⟩

theorem RealPhase.key_bounds (p : RealPhase) : 0≤p.key ∧ p.key<4 := by
  have hq : (p.q.val:ℝ)≤3 := by exact_mod_cast (show p.q.val≤3 by omega)
  have hz : (0:ℝ)≤p.q.val := Nat.cast_nonneg _
  have h := p.frac_bounds
  unfold RealPhase.key
  constructor <;> linarith

theorem RealPhase.ne_zero (p : RealPhase) : p.ray≠(0,0) := by
  rcases p with ⟨q,a,b,ha,hb⟩
  intro h
  fin_cases q <;>
    have h1 := congrArg Prod.fst h <;> have h2 := congrArg Prod.snd h <;>
    norm_num [RealPhase.ray,rotateQR] at h1 h2 <;> linarith

theorem real_phase_det_sign (p r : RealPhase) :
    0<detR p.ray r.ray ↔ Arc p.key r.key := by
  rcases p with ⟨i,a,b,ha,hb⟩
  rcases r with ⟨j,c,d,hc,hd⟩
  let s : ℝ := b/(a+b)
  let t : ℝ := d/(c+d)
  have hden1 : 0<a+b := by linarith
  have hden2 : 0<c+d := by linarith
  have hs0 : 0≤s := div_nonneg hb hden1.le
  have hs1 : s<1 := (div_lt_iff₀ hden1).2 (by linarith)
  have ht0 : 0≤t := div_nonneg hd hden2.le
  have ht1 : t<1 := (div_lt_iff₀ hden2).2 (by linarith)
  have hst : 0<a*d-b*c ↔ s<t := by
    change 0<a*d-b*c ↔ b/(a+b)<d/(c+d)
    rw [div_lt_div_iff₀ hden1 hden2]
    constructor <;> intro h <;> linarith
  have hts : 0<b*c-a*d ↔ t<s := by
    change 0<b*c-a*d ↔ d/(c+d)<b/(a+b)
    rw [div_lt_div_iff₀ hden2 hden1]
    constructor <;> intro h <;> linarith
  have hp : 0<a*c+b*d := add_pos_of_pos_of_nonneg (mul_pos ha hc) (mul_nonneg hb hd)
  fin_cases i <;> fin_cases j <;>
    norm_num [RealPhase.ray,RealPhase.key,RealPhase.frac,rotateQR,detR,Arc] <;>
    change _ ↔ (_ ∨ _) <;> rw [show b/(a+b)=s by rfl,show d/(c+d)=t by rfl]
  all_goals
    constructor <;> intro h <;>
    first
    | have hh := hst.mp (by linarith : 0<a*d-b*c)
      left; constructor <;> linarith
    | have hh := hts.mp (by linarith : 0<b*c-a*d)
      right; linarith
    | have hh := hts.mp (by linarith : 0<b*c-a*d)
      left; constructor <;> linarith
    | left; constructor <;> linarith
    | right; linarith
    | have hh : s<t := by rcases h with h|h <;> linarith
      have hh' := hst.mpr hh
      linarith
    | have hh : t<s := by rcases h with h|h <;> linarith
      have hh' := hts.mpr hh
      linarith
    | linarith
    | rcases h with h|h <;> exfalso <;> linarith

def Phase.toReal (p : Phase) : RealPhase := ⟨p.q,p.a,p.b,
  by exact_mod_cast p.apos,by exact_mod_cast p.bnonneg⟩

theorem Phase.real_ray (p : Phase) : p.toReal.ray=castRay p.ray := by
  rcases p with ⟨q,a,b,ha,hb⟩
  fin_cases q <;> simp [Phase.toReal,RealPhase.ray,Phase.ray,rotateQR,rotateQ,castRay]

theorem Phase.real_key (p : Phase) : p.toReal.key=p.key := rfl

theorem RealPhase.key_of_positive_multiple (p r : RealPhase) (h : ℝ) (hh : 0<h)
    (he : r.ray=scaleR h p.ray) : r.key=p.key := by
  rcases p with ⟨i,a,b,ha,hb⟩
  rcases r with ⟨j,c,d,hc,hd⟩
  have hpa := mul_pos hh ha
  have hpb := mul_nonneg hh.le hb
  fin_cases i <;> fin_cases j <;>
    have h1 := congrArg Prod.fst he <;> have h2 := congrArg Prod.snd he <;>
    norm_num [RealPhase.ray,rotateQR,scaleR,RealPhase.key,RealPhase.frac] at h1 h2 ⊢
  all_goals
    first
    | exfalso; linarith
    | have hca : c=h*a := by linarith
      have hdb : d=h*b := by linarith
      have hf : d/(c+d)=b/(a+b) := by
        apply (div_eq_div_iff (by linarith : c+d≠0) (by linarith : a+b≠0)).2
        rw [hca,hdb]
        ring
      rw [hf]

theorem phase_at_theta (t : ℝ) (h0 : 0≤t) (h4 : t<4) :
    ∃ p : RealPhase,p.key=t := by
  by_cases h1 : t<1
  · let p : RealPhase := ⟨0,1-t,t,by linarith,h0⟩
    exact ⟨p,by simp [p,RealPhase.key,RealPhase.frac]⟩
  by_cases h2 : t<2
  · let p : RealPhase := ⟨1,2-t,t-1,by linarith,by linarith⟩
    refine ⟨p,?_⟩
    have he : 2-t+(t-1)=1 := by ring
    simp [p,RealPhase.key,RealPhase.frac,he]
  by_cases h3 : t<3
  · let p : RealPhase := ⟨2,3-t,t-2,by linarith,by linarith⟩
    refine ⟨p,?_⟩
    have he : 3-t+(t-2)=1 := by ring
    norm_num [p,RealPhase.key,RealPhase.frac,he]
  · let p : RealPhase := ⟨3,4-t,t-3,by linarith,by linarith⟩
    refine ⟨p,?_⟩
    have he : 4-t+(t-3)=1 := by ring
    norm_num [p,RealPhase.key,RealPhase.frac,he]

#print axioms real_phase_det_sign
#print axioms RealPhase.key_of_positive_multiple
#print axioms phase_at_theta
end DouaiRankTwo


