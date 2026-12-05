module
public import SSPhaseExactScalar

@[expose] public section
namespace SimonovitsSos
open Finset
open scoped Classical

/-- The exact parity correction before completing the final square. -/
def phaseExactC (X s:ℕ) : ℤ :=
  match X%4,s%4 with
  | 0,0 => 16
  | 0,1 => 1
  | 0,2 => -4
  | 0,3 => -3
  | 1,0 => 9
  | 1,1 => -4
  | 1,2 => 5
  | 1,3 => -8
  | 2,0 => -4
  | 2,1 => -3
  | 2,2 => 16
  | 2,3 => 1
  | 3,0 => 5
  | 3,1 => -8
  | 3,2 => 9
  | _,_ => -4

def phaseExactP (X s:ℕ) : ℕ := X%2+s%2

def phaseExactD (X s:ℕ) : ℤ :=
  phaseExactC X s+8-(4-(phaseExactP X s:ℤ))^2

def phaseExactR (X s:ℕ) : ℤ :=
  ((X:ℤ)-3*(s:ℤ)+4-(phaseExactP X s:ℤ))^2-8*((s:ℤ)+1)^2+phaseExactD X s

def phaseExactI (X s:ℕ) : ℕ := ((X-s+2)/2)*((X-s+3)/2)

def phaseExactInterval16 (X s:ℕ) : ℤ :=
  4*(((X:ℤ)-(s:ℤ)+2)^2-(((X-s)%2:ℕ):ℤ))

def phaseExactT (X s lam rho:ℕ) : ℕ := (X-lam-rho)/2-s

def phaseExactZ (X s lam rho e h:ℕ) : ℕ := (X-s-lam-rho+e+h)/2

def phaseExactCandidate16 (X s lam rho e h:ℕ) : ℤ :=
  phaseExactScore16 (phaseExactT X s lam rho) (phaseExactZ X s lam rho e h)
    (lam+1-e) (rho+1-h) e h

lemma phaseExact_interval_cast {X s:ℕ} (hs:s≤X) :
    phaseExactInterval16 X s=16*(phaseExactI X s:ℤ) := by
  let U:=X-s
  let a:=(U+2)/2
  let b:=(U+3)/2
  have hU:(U:ℤ)=(X:ℤ)-(s:ℤ) := by dsimp [U];omega
  have he : U%2=0 ∨ U%2=1 := by omega
  unfold phaseExactInterval16 phaseExactI
  rw [←hU]
  change 4*(((U:ℤ)+2)^2-((U%2:ℕ):ℤ))=16*((a*b:ℕ):ℤ)
  push_cast
  rcases he with hp|hp
  · have hp' : (U:ℤ)%2=0 := by omega
    rw [hp']
    have ha : 2*(a:ℤ)=(U:ℤ)+2 := by dsimp [a];omega
    have hb : 2*(b:ℤ)=(U:ℤ)+2 := by dsimp [b];omega
    have h1 : (a:ℤ)=(b:ℤ) := by omega
    rw [←h1]
    norm_num
    linear_combination (-4*((U:ℤ)+2+2*(a:ℤ)))*ha
  · have hp' : (U:ℤ)%2=1 := by omega
    rw [hp']
    have ha : 2*(a:ℤ)=(U:ℤ)+1 := by dsimp [a];omega
    have hb : 2*(b:ℤ)=(U:ℤ)+3 := by dsimp [b];omega
    have hA : (b:ℤ)=(a:ℤ)+1 := by omega
    rw [hA]
    linear_combination (-4*((U:ℤ)+3+2*(a:ℤ)))*ha

lemma phaseExactR_expand (X s:ℕ) :
    phaseExactR X s=(X:ℤ)^2-6*(X:ℤ)*(s:ℤ)+(s:ℤ)^2+
      (8-2*(phaseExactP X s:ℤ))*((X:ℤ)-3*(s:ℤ))-16*(s:ℤ)+phaseExactC X s := by
  unfold phaseExactR phaseExactD
  ring

/-- The constant portion of an arbitrary parity-arm candidate. The
linear coefficient is governed solely by the parity penalties A,E,r. -/
def phaseExactConst (X s lam rho e h:ℕ) : ℤ :=
  let A:ℤ:=(lam:ℤ)+(rho:ℤ)
  let E:ℤ:=(e:ℤ)+(h:ℤ)
  let r:ℤ:=(((s+e+h)%2:ℕ):ℤ)
  let z:=phaseExactZ X s lam rho e h
  let p:ℤ:=((z%2:ℕ):ℤ)
  let c:ℤ:=((lam+1-e:ℕ):ℤ)
  let d:ℤ:=((rho+1-h:ℕ):ℤ)
  (-3 * A^2 + 10 * A * E - 2 * A * r - 24 * A + 5 * E^2 - 2 * E * r - 8 * E +
    16 * |c - d| * p + 16 * c * d - 16 * (e:ℤ) * (h:ℤ) +
    4 * (((X-s)%2:ℕ):ℤ) - 20 * p - 3 * r^2 + 8 * r)

lemma phaseExact_candidate_expand {X s lam rho e h:ℕ}
    (hx:3*s+8≤X) (hl:lam≤1) (hr:rho≤1) (he:e≤1) (hh:h≤1)
    (hpar:(lam+rho)%2=X%2) :
    phaseExactCandidate16 X s lam rho e h=
      phaseExactInterval16 X s+(X:ℤ)^2-6*(X:ℤ)*(s:ℤ)+(s:ℤ)^2+
      (8-2*((lam:ℤ)+(rho:ℤ)+(e:ℤ)+(h:ℤ)+
        3*(((s+e+h)%2:ℕ):ℤ)))*((X:ℤ)-3*(s:ℤ))-16*(s:ℤ)+
      phaseExactConst X s lam rho e h := by
  let T:=phaseExactT X s lam rho
  let z:=phaseExactZ X s lam rho e h
  let A:ℤ:=(lam:ℤ)+(rho:ℤ)
  let E:ℤ:=(e:ℤ)+(h:ℤ)
  let r:ℤ:=(((s+e+h)%2:ℕ):ℤ)
  let p:ℤ:=((z%2:ℕ):ℤ)
  let c:ℤ:=((lam+1-e:ℕ):ℤ)
  let d:ℤ:=((rho+1-h:ℕ):ℤ)
  have hT : 2*(T:ℤ)=(X:ℤ)-A-2*(s:ℤ) := by
    dsimp [T,phaseExactT,A]
    omega
  have hz : 2*(z:ℤ)=(X:ℤ)-(s:ℤ)-A+E-r := by
    dsimp [z,phaseExactZ,A,E,r]
    omega
  have hcd:c+d=A+2-E := by dsimp [c,d,A,E];omega
  unfold phaseExactCandidate16 phaseExactInterval16 phaseExactConst phaseExactScore16
  change 20*((z:ℤ)^2-p)+
      16*((c+d)*(z:ℤ)+ |c-d| * p+c*d+((T:ℤ)+1)^2-((T:ℤ)+1)*z-
        2*((z:ℤ)-T)*((z:ℤ)-T+1)+2*((z:ℤ)-T)*E-(e:ℤ)*(h:ℤ))=
    4*(((X:ℤ)-(s:ℤ)+2)^2-(((X-s)%2:ℕ):ℤ))+
      (X:ℤ)^2-6*(X:ℤ)*(s:ℤ)+(s:ℤ)^2+
      (8-2*(A+(e:ℤ)+(h:ℤ)+3*r))*((X:ℤ)-3*(s:ℤ))-16*(s:ℤ)+
      (-3*A^2+10*A*E-2*A*r-24*A+5*E^2-2*E*r-8*E+
      16* |c-d| * p+16*c*d-16*(e:ℤ)*(h:ℤ)+4*(((X-s)%2:ℕ):ℤ)-20*p-3*r^2+8*r)
  linear_combination (16*(z:ℤ))*hcd+
    (4*A-16*E-8*(T:ℤ)-4*(X:ℤ)+8*(s:ℤ)+24*(z:ℤ)+32)*hT+
    (-A+5*E+9*(X:ℤ)+3*r-21*(s:ℤ)-6*(z:ℤ)-8)*hz

/-- All candidate constants are absolutely bounded independently of
the ground size. This lets the leading parity penalty settle every
non-minimal choice without a case scan. -/
lemma phaseExactConst_upper {X s lam rho e h:ℕ}
    (hl:lam≤1) (hr:rho≤1) (he:e≤1) (hh:h≤1) :
    phaseExactConst X s lam rho e h≤200 := by
  let A:ℤ:=(lam:ℤ)+(rho:ℤ)
  let E:ℤ:=(e:ℤ)+(h:ℤ)
  let r:ℤ:=(((s+e+h)%2:ℕ):ℤ)
  let p:ℤ:=((phaseExactZ X s lam rho e h%2:ℕ):ℤ)
  let c:ℤ:=((lam+1-e:ℕ):ℤ)
  let d:ℤ:=((rho+1-h:ℕ):ℤ)
  have hA:0≤A ∧ A≤2 := by dsimp [A];omega
  have hE:0≤E ∧ E≤2 := by dsimp [E];omega
  have hR:0≤r ∧ r≤1 := by dsimp [r];omega
  have hP:0≤p ∧ p≤1 := by dsimp [p];omega
  have hC':0≤c ∧ c≤2 := by dsimp [c];omega
  have hD':0≤d ∧ d≤2 := by dsimp [d];omega
  have hAbs:|(c-d)|≤2 := by apply abs_le.mpr;omega
  have hAbs0:0≤|c-d| := abs_nonneg _
  have hIP : (((X-s)%2:ℕ):ℤ)≤1 := by omega
  have hProd1:A*E≤4 := (mul_le_mul_of_nonneg_right hA.2 hE.1).trans
      (by nlinarith only [hE.2])
  have hProd2:E*E≤4 := (mul_le_mul_of_nonneg_right hE.2 hE.1).trans
      (by nlinarith only [hE.2])
  have hProd3:|c-d| *p≤2 := (mul_le_mul_of_nonneg_right hAbs hP.1).trans
      (by nlinarith only [hP.2])
  have hProd4:c*d≤4 := (mul_le_mul_of_nonneg_right hC'.2 hD'.1).trans
      (by nlinarith only [hD'.2])
  have hnon1:=mul_nonneg hA.1 hR.1
  have hnon2:=mul_nonneg hE.1 hR.1
  have hnon3:0≤(e:ℤ)*(h:ℤ) := by positivity
  unfold phaseExactConst
  change -3*A^2+10*A*E-2*A*r-24*A+5*E^2-2*E*r-8*E+
    16* |c-d| * p+16*c*d-16*(e:ℤ)*(h:ℤ)+4*(((X-s)%2:ℕ):ℤ)-20*p-3*r^2+8*r≤200
  nlinarith only [hA.1,hE.1,hR.1,hR.2,hP.1,hIP,hProd1,hProd2,hProd3,hProd4,
    hnon1,hnon2,hnon3,sq_nonneg A,sq_nonneg r]

lemma phaseExactC_bounds (X s:ℕ) : -8≤phaseExactC X s ∧ phaseExactC X s≤16 := by
  unfold phaseExactC
  split <;> decide

lemma phaseExact_penalty {X s lam rho e h:ℕ} (hpar:(lam+rho)%2=X%2)
    (hl:lam≤1) (hr:rho≤1) (he:e≤1) (hh:h≤1) :
    let W:=lam+rho+e+h+3*((s+e+h)%2)
    phaseExactP X s+2≤W ∨
      (lam+rho=X%2 ∧ e+h=s%2 ∧ (s+e+h)%2=0) := by
  unfold phaseExactP
  dsimp only
  omega

/-- Non-minimal parity choices lose in the first-order arm coefficient.
Only the minimum-length-lattice and exact unit-sum parity remain. -/
lemma phaseExact_nonminimal_loses {X s lam rho e h:ℕ} (hx:3*s+100≤X)
    (hpar:(lam+rho)%2=X%2) (hl:lam≤1) (hr:rho≤1) (he:e≤1) (hh:h≤1)
    (hpen:phaseExactP X s+2≤lam+rho+e+h+3*((s+e+h)%2)) :
    phaseExactCandidate16 X s lam rho e h < phaseExactInterval16 X s+phaseExactR X s := by
  rw [phaseExact_candidate_expand (by omega) hl hr he hh hpar,phaseExactR_expand]
  have hC:=phaseExactC_bounds X s
  have hConst:=phaseExactConst_upper (X:=X) (s:=s) hl hr he hh
  have hx' : 100≤(X:ℤ)-3*(s:ℤ) := by omega
  have hp:(phaseExactP X s:ℤ)+2≤(lam:ℤ)+rho+e+h+3*(((s+e+h)%2:ℕ):ℤ) := by exact_mod_cast hpen
  have hmul := mul_le_mul_of_nonneg_right
    (show 2*((phaseExactP X s:ℤ)+2)≤2*((lam:ℤ)+rho+e+h+
      3*(((s+e+h)%2:ℕ):ℤ)) by omega) (show 0≤(X:ℤ)-3*(s:ℤ) by omega)
  nlinarith only [hC.1,hConst,hx',hmul]

end SimonovitsSos
#print axioms SimonovitsSos.phaseExact_candidate_expand
#print axioms SimonovitsSos.phaseExact_nonminimal_loses
