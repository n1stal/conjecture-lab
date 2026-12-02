module
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Ring
@[expose] public section
namespace AbelianDichotomy

variable {A:Type*} [hA:AddCommGroup A]

/-- Alternating sum on a three-dimensional cube: a sum of functions each
 omitting one coordinate has zero third mixed difference. -/
theorem cube_cancel (F:ℕ→A) (B C D:Bool→Bool→A)
    (h:∀ a b c:Bool,F (a.toNat+b.toNat+c.toNat)=B b c+C a c-D a b) :
    (F 3-F 2)-(F 2-F 1)=(F 2-F 1)-(F 1-F 0) := by
  have h000:=h false false false
  have h001:=h false false true
  have h010:=h false true false
  have h011:=h false true true
  have h100:=h true false false
  have h101:=h true false true
  have h110:=h true true false
  have h111:=h true true true
  change F 0=B false false+C false false-D false false at h000
  change F 1=B false true+C false true-D false false at h001
  change F 1=B true false+C false false-D false true at h010
  change F 2=B true true+C false true-D false true at h011
  change F 1=B false false+C true false-D true false at h100
  change F 2=B false true+C true true-D true false at h101
  change F 2=B true false+C true false-D true true at h110
  change F 3=B true true+C true true-D true true at h111
  have H:F 3+F 1+F 1+F 1=F 2+F 2+F 2+F 0 := by
    calc
      _ = (B true true+C true true-D true true) +
          (B false true+C false true-D false false) +
          (B true false+C false false-D false true) +
          (B false false+C true false-D true false) :=
        congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) h111 h001) h010) h100
      _ = (B true true+C false true-D false true) +
          (B false true+C true true-D true false) +
          (B true false+C true false-D true true) +
          (B false false+C false false-D false false) := by abel
      _ = _ := (congrArg₂ (·+·) (congrArg₂ (·+·) (congrArg₂ (·+·) h011 h101) h110) h000).symm
  calc
    _ = (F 3+F 1+F 1+F 1)-(F 2+F 2+F 2+F 0)+((F 2-F 1)-(F 1-F 0)) := by abel
    _ = _ := by rw [H]; simp

/-- Common target displacement from each of the three killing directions. -/
def stride (h:ℕ):ℕ := h*(h+1)

def cubeA (i h r:ℕ)(a b c:Bool):ℕ :=
  r*stride h + (if a then (i+1)*stride h else 0) +
  (if b then (i+h)*(h+1) else 0) + (if c then (i+h+1)*h else 0)

def cubeB (h:ℕ)(a b c:Bool):ℕ :=
  (if a then 0 else stride h)+(if b then 0 else h+1)+(if c then 0 else h)

def cubePoint (i h r:ℕ)(a b c:Bool):ℕ×ℕ :=
  (cubeA i h r a b c,cubeB h a b c)

/-- Endpoint of a block in the dilated grid's (start,length) coordinates. -/
def endpoint (T N q i h r:ℕ)(a b c:Bool)(u:ℕ):ℕ :=
  T+q*cubeA i h r a b c+u*(N+q*cubeB h a b c)

def origin (T N q i h:ℕ):ℕ := T+i*N+q*i*(stride h+(h+1)+h)

theorem target_endpoint (T N q i h r:ℕ)(a b c:Bool):
    endpoint T N q i h r a b c i =
      origin T N q i h+(r+a.toNat+b.toNat+c.toNat)*(q*stride h) := by
  cases a <;> cases b <;> cases c <;>
    simp [endpoint,cubeA,cubeB,origin,stride] <;> ring

theorem first_endpoint_irrel (T N q i h r:ℕ)(b c:Bool):
    endpoint T N q i h r true b c (i+1)=endpoint T N q i h r false b c (i+1) := by
  cases b <;> cases c <;> simp [endpoint,cubeA,cubeB,stride] <;> ring

theorem second_endpoint_irrel (T N q i h r:ℕ)(a c:Bool):
    endpoint T N q i h r a true c (i+h)=endpoint T N q i h r a false c (i+h) := by
  cases a <;> cases c <;> simp [endpoint,cubeA,cubeB,stride] <;> ring

theorem third_endpoint_irrel (T N q i h r:ℕ)(a b:Bool):
    endpoint T N q i h r a b true (i+h+1)=endpoint T N q i h r a b false (i+h+1) := by
  cases a <;> cases b <;> simp [endpoint,cubeA,cubeB,stride] <;> ring

def blockDelta (f:ℕ→A)(t n i:ℕ):A := f (t+(i+1)*n)-f (t+i*n)

theorem cube_block_recurrence (f:ℕ→A)(T N q i h r:ℕ)
    (H:∀ a b c:Bool,
      blockDelta f (T+q*cubeA i h r a b c) (N+q*cubeB h a b c) i =
      blockDelta f (T+q*cubeA i h r a b c) (N+q*cubeB h a b c) (i+h)) :
    blockDelta f (origin T N q i h) (q*stride h) (r+2) -
      blockDelta f (origin T N q i h) (q*stride h) (r+1) =
    blockDelta f (origin T N q i h) (q*stride h) (r+1) -
      blockDelta f (origin T N q i h) (q*stride h) r := by
  let F : ℕ→A := fun v=>f (origin T N q i h+(r+v)*(q*stride h))
  let B : Bool→Bool→A := fun b c=>f (endpoint T N q i h r false b c (i+1))
  let C : Bool→Bool→A := fun a c=>f (endpoint T N q i h r a false c (i+h))
  let D : Bool→Bool→A := fun a b=>f (endpoint T N q i h r a b false (i+h+1))
  have hEq : ∀ a b c:Bool,F (a.toNat+b.toNat+c.toNat)=B b c+C a c-D a b := by
    intro a b c
    have HE:=H a b c
    change f (endpoint T N q i h r a b c (i+1))-f (endpoint T N q i h r a b c i)=
      f (endpoint T N q i h r a b c (i+h+1))-f (endpoint T N q i h r a b c (i+h)) at HE
    have hTarget : F (a.toNat+b.toNat+c.toNat)=f (endpoint T N q i h r a b c i) := by
      dsimp [F]
      rw [target_endpoint]
      congr 1
      simp [Nat.add_assoc]
    have hB : f (endpoint T N q i h r a b c (i+1))=B b c := by
      cases a
      · rfl
      · rw [first_endpoint_irrel]
    have hC : f (endpoint T N q i h r a b c (i+h))=C a c := by
      cases b
      · rfl
      · rw [second_endpoint_irrel]
    have hD : f (endpoint T N q i h r a b c (i+h+1))=D a b := by
      cases c
      · rfl
      · rw [third_endpoint_irrel]
    rw [←hTarget,hB,hC,hD] at HE
    calc
      _ = B b c+C a c-D a b - (B b c - F (a.toNat+b.toNat+c.toNat) - (D a b-C a c)) := by abel
      _ = _ := by rw [HE]; simp
  have hC:=cube_cancel F B C D hEq
  change (F 3-F 2)-(F 2-F 1)=(F 2-F 1)-(F 1-F 0) at hC
  simpa [F,blockDelta,Nat.add_assoc] using hC

end AbelianDichotomy
