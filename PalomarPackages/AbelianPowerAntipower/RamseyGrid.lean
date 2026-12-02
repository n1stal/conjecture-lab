module
public import CubeAlgebra
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Data.Fintype.Prod
@[expose] public section
namespace AbelianDichotomy

variable {A:Type*} [AddCommGroup A]

def NoAnti (f:ℕ→A)(k:ℕ):Prop :=
  ∀t n:ℕ,0<n→¬Function.Injective (fun i:Fin k=>blockDelta f t n i.val)

theorem repeated_pair (f:ℕ→A)(k:ℕ)(h:NoAnti f k)(t n:ℕ)(hn:0<n):
    ∃ i j:Fin k,i<j ∧ blockDelta f t n i.val=blockDelta f t n j.val := by
  classical
  by_contra! H
  apply h t n hn
  intro i j heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact H i j hlt heq
  · exact H j i hgt heq.symm

/-- A finite set containing all eight corners of all required difference cubes,
 for all potential repeated index pairs, and enough consecutive progression steps.
 This avoids bounding an arbitrary rectangle explicitly. -/
def cubeSet (k R:ℕ):Finset (ℕ×ℕ) :=
  (Finset.univ:Finset (Fin k×Fin k×Fin (R+1)×Bool×Bool×Bool)).image
    (fun p=>cubePoint p.1.val (p.2.1.val-p.1.val) p.2.2.1.val
      p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)

theorem cubeSet_mem {k R:ℕ}(i j:Fin k)(r:Fin (R+1))(a b c:Bool):
    cubePoint i.val (j.val-i.val) r.val a b c∈cubeSet k R := by
  apply Finset.mem_image.mpr
  exact ⟨(i,j,r,a,b,c),Finset.mem_univ _,rfl⟩

theorem nsmul_cubePoint_add (q:ℕ)(p:ℕ×ℕ)(i h r:ℕ)(a b c:Bool):
    q • cubePoint i h r a b c+p =
    (p.1+q*cubeA i h r a b c,p.2+q*cubeB h a b c) := by
  ext <;> simp [cubePoint,nsmul_eq_mul,Nat.add_comm]

/-- In the absence of k-antipowers, there exists an arbitrarily long
 progression of prefix indices on which the block increment second difference
 is constant. -/
theorem long_progression (f:ℕ→A)(k R:ℕ)(h:NoAnti f k):
    ∃t n:ℕ,0<n ∧ ∀r<R,
      blockDelta f t n (r+2)-blockDelta f t n (r+1)=
      blockDelta f t n (r+1)-blockDelta f t n r := by
  classical
  have hc : ∀ p:ℕ×ℕ, ∃ pair:Fin k×Fin k,pair.1<pair.2 ∧
      blockDelta f p.1 (p.2+1) pair.1.val=blockDelta f p.1 (p.2+1) pair.2.val := by
    intro p
    obtain ⟨i,j,hij,hEq⟩:=repeated_pair f k h p.1 (p.2+1) (by omega)
    exact ⟨(i,j),hij,hEq⟩
  choose C hC using hc
  obtain ⟨q,hq,p,pair,hmono⟩:=Combinatorics.exists_mono_homothetic_copy (cubeSet k R) C
  let i:=pair.1
  let j:=pair.2
  let hgap:=j.val-i.val
  have hPair : i<j := by
    let pt := cubePoint i.val hgap 0 false false false
    have hmem:pt∈cubeSet k R := cubeSet_mem i j (0:Fin (R+1)) false false false
    have H:=hC (q • pt+p)
    rw [hmono _ hmem] at H
    exact H.1
  have hgpos:0<hgap := by
    dsimp [hgap]
    exact Nat.sub_pos_of_lt hPair
  have hShift:i.val+hgap=j.val := by dsimp [hgap]; omega
  refine ⟨origin p.1 (p.2+1) q i.val hgap,q*stride hgap,Nat.mul_pos hq (Nat.mul_pos hgpos (by omega)),?_⟩
  intro r hr
  apply cube_block_recurrence
  intro a b c
  let pt:=cubePoint i.val hgap r a b c
  have hmem:pt∈cubeSet k R := cubeSet_mem i j ⟨r,by omega⟩ a b c
  have HM:=hmono _ hmem
  rw [nsmul_cubePoint_add] at HM
  have H:=hC (p.1+q*cubeA i.val hgap r a b c,p.2+q*cubeB hgap a b c)
  change C (p.1+q*cubeA i.val hgap r a b c,p.2+q*cubeB hgap a b c)=pair at HM
  rw [HM] at H
  have H' := H.2
  change blockDelta f (p.1+q*cubeA i.val hgap r a b c)
      ((p.2+q*cubeB hgap a b c)+1) i.val =
    blockDelta f (p.1+q*cubeA i.val hgap r a b c)
      ((p.2+q*cubeB hgap a b c)+1) j.val at H'
  rw [hShift]
  convert H' using 2 <;> omega

end AbelianDichotomy
