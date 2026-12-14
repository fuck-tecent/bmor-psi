import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Coverage
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Direct
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.LargeDegree
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture.Slab22

/-! Combining the direct constructions, the finite certificates, and the large-degree sieve. -/

noncomputable section
namespace PosSplit
open Polynomial Finset

theorem split_of_covered (tables : ∀ n : ℕ, 23 ≤ n → n ≤ 127 → Middle.Covered n)
    {n : ℕ} {f : Polynomial ℤ} (hn : 1 ≤ n) (hf : Good f n) : Split f n := by
  by_cases h₂ : n ≤ 2
  · exact small_degree hn h₂ hf
  by_cases h₃ : n = 3
  · subst n
    exact degree_three hf
  by_cases hu : ∀ k ≤ n, 7 ≤ f.coeff k
  · exact large_coeff (by omega) hf hu
  have hs : ∃ k ≤ n, f.coeff k ≤ 6 := by
    push Not at hu
    obtain ⟨k,hk,hk'⟩ := hu
    exact ⟨k,hk,by omega⟩
  by_cases h₆ : n ≤ 6
  · exact tiny_degree (by omega) h₆ hf hs
  by_cases h₂₂ : n ≤ 22
  · exact slab_degree (by omega) h₂₂ hf hs
  by_cases h₁₂₈ : 128 ≤ n
  · exact large_degree128 h₁₂₈ hf hs
  obtain ⟨G,J,hG,hJ,hne⟩ := Middle.covered_two (tables n (by omega) (by omega)) hf
  exact split_two (by omega) hf hs hG hJ hne

end PosSplit

end
