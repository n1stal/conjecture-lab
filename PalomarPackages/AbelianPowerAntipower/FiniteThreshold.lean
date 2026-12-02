module
public import RamseyGrid
public import BoundedRamsey
public import Progression
@[expose] public section
namespace AbelianDichotomy

variable {A:Type*} [hA:AddCommGroup A]

def BoundedNoAnti (f:ℕ→A)(k L:ℕ):Prop :=
  ∀t n:ℕ,0<n→t+k*n≤L→¬Function.Injective (fun i:Fin k=>blockDelta f t n i.val)

theorem local_repeated (f:ℕ→A)(k t n:ℕ)
    (h:¬Function.Injective (fun i:Fin k=>blockDelta f t n i.val)):
    ∃ i j:Fin k,i<j ∧ blockDelta f t n i.val=blockDelta f t n j.val := by
  classical
  rw [Function.not_injective_iff] at h
  obtain ⟨i,j,hEq,hne⟩:=h
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact ⟨i,j,hlt,hEq⟩
  · exact ⟨j,i,hgt,hEq.symm⟩

theorem bounded_point_span (B k t n:ℕ)(ht:t≤B)(hn:n≤B):
    t+k*(n+1)≤(k+1)*(B+1) := by
  calc
    _≤(B+1)+k*(B+1) := Nat.add_le_add (by omega) (Nat.mul_le_mul_left k (by omega))
    _=_ := by ring

theorem bounded_long_progression (f:ℕ→A)(k R B:ℕ)(hk:2≤k)
    (h:BoundedNoAnti f k ((k+1)*(B+1)))
    (hRamsey:∀ C:(ℕ×ℕ)→(Fin k×Fin k),∃ q>0,∃ p:(ℕ×ℕ),∃ c:Fin k×Fin k,
      ∀x∈cubeSet k R,C (q • x+p)=c ∧ (q • x+p).1≤B ∧ (q • x+p).2≤B):
    ∃ t n:ℕ,0<n ∧ t+(R+3)*n≤(k+1)*(B+1) ∧ ∀r<R,
       blockDelta f t n (r+2)-blockDelta f t n (r+1)=
       blockDelta f t n (r+1)-blockDelta f t n r := by
  classical
  have hc : ∀ p:ℕ×ℕ, ∃ pair:Fin k×Fin k,pair.1<pair.2 ∧
      (p.1≤B→p.2≤B→
       blockDelta f p.1 (p.2+1) pair.1.val=blockDelta f p.1 (p.2+1) pair.2.val) := by
    intro p
    by_cases hb:p.1≤B∧p.2≤B
    · have hNo:=h p.1 (p.2+1) (by omega) (bounded_point_span B k p.1 p.2 hb.1 hb.2)
      obtain ⟨i,j,hij,hEq⟩:=local_repeated f k p.1 (p.2+1) hNo
      exact ⟨(i,j),hij,fun _ _=>hEq⟩
    · refine ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by change (0:ℕ)<1; omega,?_⟩
      intro h1 h2
      exact (hb ⟨h1,h2⟩).elim
  choose C hC using hc
  obtain ⟨q,hq,p,pair,hmono⟩:=hRamsey C
  let i:=pair.1
  let j:=pair.2
  let hgap:=j.val-i.val
  have Hgrid : ∀(r:Fin (R+1))(a b c:Bool),
       C (p.1+q*cubeA i.val hgap r.val a b c,p.2+q*cubeB hgap a b c)=pair ∧
       p.1+q*cubeA i.val hgap r.val a b c≤B ∧ p.2+q*cubeB hgap a b c≤B := by
    intro r a b c
    have H:=hmono _ (cubeSet_mem i j r a b c)
    rw [nsmul_cubePoint_add] at H
    exact H
  have hPair : i<j := by
    have HM:=Hgrid 0 false false false
    rw [Fin.val_zero] at HM
    have H:=hC (p.1+q*cubeA i.val hgap 0 false false false,p.2+q*cubeB hgap false false false)
    rw [HM.1] at H
    exact H.1
  have hgpos:0<hgap := Nat.sub_pos_of_lt hPair
  have hShift:i.val+hgap=j.val := by dsimp [hgap]; omega
  have hSpan : origin p.1 (p.2+1) q i.val hgap+(R+3)*(q*stride hgap)≤(k+1)*(B+1) := by
    have HM:=Hgrid (Fin.last R) true true true
    have ht:p.1+q*cubeA i.val hgap R true true true≤B := HM.2.1
    have hn:p.2+q*cubeB hgap true true true≤B := HM.2.2
    have hE:endpoint p.1 (p.2+1) q i.val hgap R true true true i.val≤(k+1)*(B+1) := by
      unfold endpoint
      have hN:(p.2+1+q*cubeB hgap true true true)≤B+1 := by omega
      calc
        _≤(B+1)+k*(B+1) := Nat.add_le_add (by omega) (Nat.mul_le_mul i.isLt.le hN)
        _=_ := by ring
    rw [target_endpoint] at hE
    simpa [Nat.add_assoc] using hE
  refine ⟨origin p.1 (p.2+1) q i.val hgap,q*stride hgap,
    Nat.mul_pos hq (Nat.mul_pos hgpos (by omega)),hSpan,?_⟩
  intro r hr
  apply cube_block_recurrence
  intro a b c
  have HM:=Hgrid ⟨r,by omega⟩ a b c
  have H:=hC (p.1+q*cubeA i.val hgap r a b c,p.2+q*cubeB hgap a b c)
  rw [HM.1] at H
  have H':=H.2 HM.2.1 HM.2.2
  change blockDelta f (p.1+q*cubeA i.val hgap r a b c)
      ((p.2+q*cubeB hgap a b c)+1) i.val =
    blockDelta f (p.1+q*cubeA i.val hgap r a b c)
      ((p.2+q*cubeB hgap a b c)+1) j.val at H'
  rw [hShift]
  convert H' using 2 <;> omega

def BoundedAddPower (f:ℕ→A)(m L:ℕ):Prop :=
  ∃ t n:ℕ,0<n ∧ t+m*n≤L ∧ ∀ i j:Fin m,blockDelta f t n i.val=blockDelta f t n j.val

def BoundedAddAnti (f:ℕ→A)(k L:ℕ):Prop :=
  ∃ t n:ℕ,0<n ∧ t+k*n≤L ∧ Function.Injective (fun i:Fin k=>blockDelta f t n i.val)

universe u
/-- A finite threshold independent of both the alphabet and the additive group. -/
theorem additive_finite_threshold (m k:ℕ):
    ∃ L:ℕ,0<L ∧ ∀ (G:Type u)[_hG:AddCommGroup G](f:ℕ→G),
      BoundedAddPower f m L ∨ BoundedAddAnti f k L := by
  classical
  by_cases hk:k≤1
  · refine ⟨k+1,by omega,?_⟩
    intro G _ f
    right
    refine ⟨0,1,by omega,by omega,?_⟩
    intro i j _
    apply Fin.ext
    omega
  · let R:=k*m+k
    obtain ⟨B,hB⟩:=bounded_mono_copy (cubeSet k R) (Fin k×Fin k)
    let L:=(k+1)*(B+1)
    refine ⟨L,Nat.mul_pos (by omega) (by omega),?_⟩
    intro G _ f
    by_cases hAnti:BoundedAddAnti f k L
    · exact Or.inr hAnti
    · left
      have hNo:BoundedNoAnti f k L := by
        intro t n hn hspan hinj
        exact hAnti ⟨t,n,hn,hspan,hinj⟩
      obtain ⟨t,n,hn,hspan,hprog⟩:=bounded_long_progression f k R B (by omega) hNo hB
      have hkspan:t+k*n≤L := by
        apply le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right n (by dsimp [R]; omega)) t) hspan
      obtain ⟨p,hp,hpk,hpow⟩:=progression_power_local f k m t n hn (hNo t n hn hkspan) hprog
      refine ⟨t,p*n,Nat.mul_pos hp hn,?_,hpow⟩
      calc
        t+m*(p*n)=t+(m*p)*n := by ring
        _≤t+(R+3)*n := by
          apply Nat.add_le_add_left
          apply Nat.mul_le_mul_right
          have H:m*p≤m*k := Nat.mul_le_mul_left m hpk.le
          dsimp [R]
          rw [Nat.mul_comm m k] at H
          omega
        _≤L := hspan

end AbelianDichotomy
#print axioms AbelianDichotomy.additive_finite_threshold
