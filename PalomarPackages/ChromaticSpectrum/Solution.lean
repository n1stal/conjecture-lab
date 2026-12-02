module
public import Growth
@[expose] public section
namespace ChromaticSpectrum

theorem miyazaki_pohoata_zheng_conjecture_6_1 (A : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → A^n≤spectrumCard n 1 :=
  negative_integer_superexponential 1 (by decide) A

theorem fixed_negative_integer_superexponential (d : ℕ) (hd : 1≤d) (A : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → A^n≤spectrumCard n d :=
  negative_integer_superexponential d hd A

theorem fixed_negative_integer_quantitative (d : ℕ) (hd : 1≤d) :
    ∃ N : ℕ, ∀ n : ℕ, N≤n → n^n≤(spectrumCard n d)^240 :=
  negative_integer_quantitative d hd

#print axioms miyazaki_pohoata_zheng_conjecture_6_1
#print axioms fixed_negative_integer_superexponential
#print axioms fixed_negative_integer_quantitative

end ChromaticSpectrum
