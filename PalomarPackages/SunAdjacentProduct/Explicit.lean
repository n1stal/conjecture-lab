module
public import Final
@[expose] public section
namespace SunAdjacent

structure Closed (n:ℤ)(b:Bounds):Prop where
  cLo_eq : 6*b.cLo=n^3+2*n-3*(n%2)
  cHi_eq : 6*b.cHi=2*n^3-3*n^2-5*n+18
  aLo_eq : 6*b.aLo=n^3+3*n^2-n-3-3*((n+1)%2)
  aHi_eq : 3*b.aHi=n*(n^2-1)-30

theorem closed_base:Closed 9 base := by constructor <;> norm_num [base]

theorem Closed.next {n:ℤ}{b:Bounds}(h:Closed n b):Closed (n+1) (next n b) := by
  have hmod':(n+1+1)%2=n%2:=by omega
  constructor <;> simp only [SunAdjacent.next,hmod']
  · nlinarith [h.aLo_eq]
  · nlinarith [h.cHi_eq]
  · nlinarith [h.cLo_eq]
  · nlinarith [h.aHi_eq]

theorem all_closed (n:ℕ)(hn:9≤n):∃b:Bounds,Good (n:ℤ) b ∧ Covers n b ∧ Closed (n:ℤ) b := by
  have haux (k:ℕ):∃ b:Bounds,Good ((k+9:ℕ):ℤ) b∧Covers (k+9) b∧Closed ((k+9:ℕ):ℤ) b := by
    induction k with
    | zero=>exact ⟨base,good_base,covers_base,closed_base⟩
    | succ k ih=>
      obtain ⟨b,hg,hc,hd⟩:=ih
      refine ⟨next ((k+9:ℕ):ℤ) b,?_,?_,?_⟩
      · convert hg.next using 1; push_cast; ring
      · convert covers_next hg hc using 1
      · convert hd.next using 1; push_cast; ring
  obtain ⟨b,hg,hc,hd⟩:=haux (n-9)
  rw [Nat.sub_add_cancel hn] at hg hc hd
  exact ⟨b,hg,hc,hd⟩

def minimumScore (n:ℕ):ℤ := ((n:ℤ)^3+2*n)/6
def maximumScore (n:ℕ):ℤ := (2*(n:ℤ)^3+3*(n:ℤ)^2-11*n+6)/6

theorem closed_interval {n:ℕ}{b:Bounds}(h:Closed (n:ℤ) b):
    b.cLo=minimumScore n ∧ b.cHi+shift n=maximumScore n := by
  have hpar : 0≤(n:ℤ)%2 ∧ (n:ℤ)%2<2 := by omega
  unfold minimumScore maximumScore shift
  constructor
  · have hh:=h.cLo_eq; omega
  · have hh:6*(b.cHi+((n:ℤ)+1)*((n:ℤ)-2))=2*(n:ℤ)^3+3*(n:ℤ)^2-11*n+6:=by nlinarith [h.cHi_eq]
    omega

theorem explicit_interval_large (n:ℕ)(hn:9≤n)(s:ℤ)(hlo:minimumScore n≤s)(hhi:s≤maximumScore n):
    ∃ l:List ℕ,l.Perm (List.range' 1 n)∧score l=s := by
  obtain ⟨b,hg,hc,hd⟩:=all_closed n hn
  have he:=closed_interval hd
  exact every_between hg hc s (by rwa [he.1]) (by rwa [he.2])

#print axioms explicit_interval_large
end SunAdjacent
