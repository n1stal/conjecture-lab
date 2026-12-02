module
public import FaceCode
@[expose] public section
namespace LWWFree
open Finset

def profileBlock (chain:Bool)(start len:ℕ):Finset ℕ :=
  (range len).image (fun i=>encode 3 7 (labelProfile chain (decode 5 (by decide) 5 (start+i))))

theorem profileBlock_split (chain:Bool)(s a b:ℕ):
    profileBlock chain s (a+b)=profileBlock chain s a ∪ profileBlock chain (s+a) b := by
  ext x
  simp only [profileBlock,mem_image,mem_range,mem_union]
  constructor
  · rintro ⟨i,hi,he⟩
    by_cases h:i<a
    · exact Or.inl ⟨i,h,he⟩
    · refine Or.inr ⟨i-a,by omega,?_⟩
      rw [show s+a+(i-a)=s+i by omega]
      exact he
  · rintro (⟨i,hi,he⟩|⟨i,hi,he⟩)
    · exact ⟨i,by omega,he⟩
    · exact ⟨a+i,by omega,by rw [←Nat.add_assoc]; exact he⟩

theorem profileCodeSet_block (chain:Bool):profileCodeSet chain=profileBlock chain 0 3125 := by
  ext x
  simp [profileCodeSet,profileBlock]

end LWWFree
