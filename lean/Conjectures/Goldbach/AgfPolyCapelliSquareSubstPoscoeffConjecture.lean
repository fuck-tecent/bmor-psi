import Mathlib
import Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Quadratic
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Quartic
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Small
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Sieve
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Ranges
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Large
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Seven

/-! A reducible quadratic substitution of an irreducible polynomial
forces a norm. Odd degrees are therefore covered by the positive
splitting theorem of AlgfPolyPoscoeffEqualDegreeConjecture. For even
degrees we use the endpoint and square congruences of a norm. -/

open Polynomial PosSplit CapelliSplit

theorem Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture : (by
  classical
  exact ∀ (n : ℕ), 1 ≤ n → ∀ f : Polynomial ℤ,
    f.natDegree = n →
    (∀ k : ℕ, k ≤ n → 3 ≤ f.coeff k) →
    ∃ g h : Polynomial ℤ,
      g.natDegree = n ∧ h.natDegree = n ∧
      (∀ k : ℕ, k ≤ n → 1 ≤ g.coeff k ∧ 1 ≤ h.coeff k) ∧
      Irreducible g ∧ Irreducible h ∧
      Irreducible (g.comp (Polynomial.X ^ 2)) ∧ Irreducible (h.comp (Polynomial.X ^ 2)) ∧
      g + h = f) := by
  intro n hn f hd hc
  have hf : Good f n := ⟨hd,hc⟩
  have hs : Solved f n := by
    rcases Nat.even_or_odd n with he|ho
    · have hn' : 2 ≤ n := by obtain ⟨k,hk⟩ := he; omega
      by_cases h : ∃ k ≤ n, f.coeff k ≤ 6
      · by_cases h₂ : n = 2
        · subst h₂; exact CapelliSplit.Quadratic.degreeTwo hf
        by_cases h₄ : n = 4
        · subst h₄; exact CapelliSplit.Four.degreeFour hf h
        by_cases hl : n < 24
        · exact Low.smallEven (by obtain ⟨k,hk⟩ := he; omega) hl he hf h
        by_cases hu : n < 128
        · exact Mid.middle (Mid.ready_all (by omega) hu he) hf h
        exact largeStrong (by omega) hf h
      · apply CapelliSplit.large_coeff hn' hf
        intro i hi
        exact lt_of_not_ge (fun ht => h ⟨i,hi,ht⟩)
    · apply solvedOdd ho
      subst n
      exact Conjectures.Goldbach.AlgfPolyPoscoeffEqualDegreeConjecture f hn hc
  obtain ⟨g,h,dg,dh,hp,⟨ig,sg⟩,⟨ih,sh⟩,he⟩ := hs
  exact ⟨g,h,dg,dh,hp,ig,ih,sg,sh,he⟩
