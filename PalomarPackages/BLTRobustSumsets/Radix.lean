module
public import Coupling
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace RobustSumset
open Finset

def radixNat {q:ℕ} : (d:ℕ)→Word q d→ℕ
  | 0,_ => 0
  | d+1,w => (w 0).val+3*radixNat d (Fin.tail w)

def radix {q d:ℕ}(w:Word q d) : ℤ := radixNat d w

theorem radixNat_injective {q d:ℕ} (hq:q≤3) : Function.Injective (radixNat (q:=q) d) := by
  induction d with
  | zero =>
    intro x y _
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    intro x y h
    change (x 0).val+3*radixNat d (Fin.tail x) =
      (y 0).val+3*radixNat d (Fin.tail y) at h
    have hx: (x 0).val<3 := lt_of_lt_of_le (x 0).isLt hq
    have hy: (y 0).val<3 := lt_of_lt_of_le (y 0).isLt hq
    have h0:x 0=y 0 := Fin.ext (by omega)
    have ht:Fin.tail x=Fin.tail y := ih (by omega)
    funext i
    exact Fin.cases h0 (fun i=>congrFun ht i) i

theorem radix_injective {q d:ℕ}(hq:q≤3) : Function.Injective (@radix q d) := by
  intro w v h
  apply radixNat_injective hq
  unfold radix at h
  exact_mod_cast h

theorem radixNat_add {d:ℕ}(x y:Word 2 d) :
    radixNat d (bitSum x y)=radixNat d x+radixNat d y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [radixNat,bitSum,sumBit]
    have h : Fin.tail (bitSum x y) = bitSum (Fin.tail x) (Fin.tail y) := rfl
    change (x 0).val+(y 0).val+3*radixNat d (Fin.tail (bitSum x y)) =
      (x 0).val+3*radixNat d (Fin.tail x)+((y 0).val+3*radixNat d (Fin.tail y))
    rw [h,ih]
    omega

theorem radix_add {d:ℕ}(x y:Word 2 d) : radix (bitSum x y)=radix x+radix y := by
  unfold radix
  exact_mod_cast radixNat_add x y

def sumset (A B:Finset ℤ) : Finset ℤ := (A.product B).image (fun p=>p.1+p.2)

def wordSum {d:ℕ}(A B:Finset (Word 2 d)) : Finset (Word 3 d) :=
  (A.product B).image (fun p=>bitSum p.1 p.2)

def cube (d:ℕ) : Finset ℤ := (univ : Finset (Word 2 d)).image radix

theorem cube_card (d:ℕ) : (cube d).card=2^d := by
  rw [cube,card_image_of_injective _ (radix_injective (by decide)),card_univ,word_card]

theorem wordSum_embed {d:ℕ}(A B:Finset (Word 2 d)) :
    sumset (A.image radix) (B.image radix)=(wordSum A B).image radix := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    apply mem_image.mpr
    refine ⟨bitSum a b,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩,radix_add _ _⟩
  · intro hz
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact mem_image.mpr ⟨(radix x,radix y),mem_product.mpr
      ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩,(radix_add _ _).symm⟩

theorem wordSum_card {d:ℕ}(A B:Finset (Word 2 d)) :
    (sumset (A.image radix) (B.image radix)).card=(wordSum A B).card := by
  rw [wordSum_embed,card_image_of_injective _ (radix_injective le_rfl)]

def wordPreimage {d:ℕ}(X:Finset ℤ) : Finset (Word 2 d) := univ.filter (fun w=>radix w∈X)

theorem wordPreimage_image {d:ℕ}(X:Finset ℤ)(hX:X⊆cube d) :
    (wordPreimage (d:=d) X).image radix=X := by
  ext z
  simp only [wordPreimage,mem_image,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact hw
  · intro hz
    obtain ⟨w,_,rfl⟩ := mem_image.mp (hX hz)
    exact ⟨w,hz,rfl⟩

theorem wordPreimage_card {d:ℕ}(X:Finset ℤ)(hX:X⊆cube d) :
    (wordPreimage (d:=d) X).card=X.card := by
  calc
    (wordPreimage (d:=d) X).card = ((wordPreimage (d:=d) X).image radix).card :=
      (card_image_of_injective _ (radix_injective (by decide))).symm
    _ = X.card := congrArg Finset.card (wordPreimage_image X hX)

end RobustSumset
