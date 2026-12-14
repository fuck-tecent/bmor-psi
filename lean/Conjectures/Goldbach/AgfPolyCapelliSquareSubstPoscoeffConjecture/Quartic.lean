import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.QuarticSides
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Tight

/-! Odd complementary endpoints permit a binary irreducibility
certificate. The freedom to shift an endpoint by two prevents
the complementary polynomial from being a norm. -/

namespace CapelliSplit.Four
open Polynomial PosSplit

private theorem minusTwo {s : ℤ} (h : ¬ NS s) : NS (s-2) := by
  have hr (x : ℤ) : x^2 % 4 = 0 ∨ x^2 % 4 = 1 := by
    rw [sq,Int.mul_emod]
    have h' : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases h' with h|h|h|h <;> rw [h] <;> decide
  unfold NS at h ⊢
  push Not at h
  obtain ⟨a,ha⟩ := h
  intro b hb
  have := hr a
  have := hr b
  omega

variable {f : ℤ[X]}

private theorem flipSmall (hf : Good f 4) (hs : ∃ i ≤ 4, f.coeff i ≤ 6) :
    ∃ i ≤ 4, f.reverse.coeff i ≤ 6 := by
  obtain ⟨i,hi,h⟩ := hs
  refine ⟨4-i,by omega,?_⟩
  rwa [coeff_reverse,hf.1,revAt_le (by omega),Nat.sub_sub_self hi]

private theorem mixed (hf : Good f 4) (hs : ∃ i ≤ 4, f.coeff i ≤ 6)
    (ha : (f.coeff 0 : F) = 0) (hb : (f.coeff 4 : F) = 1) : Solved f 4 := by
  have h₀ := hf.2 0 (by decide)
  have h₄ := hf.2 4 le_rfl
  have he := Int.even_iff.mp ((even_cast _).mpr ha)
  by_cases h : NS (f.coeff 0-1)
  · refine byMargins hf hs ?_ ok12
    exact ⟨by decide,by omega,by omega,by rw [ha]; decide,by rw [hb]; decide,
      Or.inl (by simpa using h)⟩
  · refine byMargins hf hs ?_ ok32
    exact ⟨by decide,by omega,by omega,by rw [ha]; decide,by rw [hb]; decide,
      Or.inl (by convert minusTwo h using 1; norm_num; omega)⟩

private theorem bothOdd (hf : Good f 4) (hs : ∃ i ≤ 4, f.coeff i ≤ 6)
    (ha : (f.coeff 0 : F) = 1) (hb : (f.coeff 4 : F) = 1)
    (hl : 5 ≤ f.coeff 4) : Solved f 4 := by
  have h₀ := hf.2 0 (by decide)
  by_cases h : NS (f.coeff 4-2)
  · refine byMargins hf hs ?_ ok22
    exact ⟨by decide,by omega,by omega,by rw [ha]; decide,by rw [hb]; decide,
      Or.inr (by simpa using h)⟩
  · refine byMargins hf hs ?_ ok24
    exact ⟨by decide,by omega,by omega,by rw [ha]; decide,by rw [hb]; decide,
      Or.inr (by convert minusTwo h using 1; norm_num; omega)⟩

theorem degreeFour (hf : Good f 4) (hs : ∃ i ≤ 4, f.coeff i ≤ 6) : Solved f 4 := by
  have h₀ := hf.2 0 (by decide)
  have h₄ := hf.2 4 le_rfl
  have hr₀ : f.reverse.coeff 0 = f.coeff 4 := by
    rw [coeff_reverse,hf.1,revAt_le (by decide),Nat.sub_zero]
  have hr₄ : f.reverse.coeff 4 = f.coeff 0 := by
    rw [coeff_reverse,hf.1,revAt_le (by decide),Nat.sub_self]
  have hr := goodReverse hf
  have hs' := flipSmall hf hs
  rcases binary_cases (f.coeff 0 : F) with ha|ha <;>
    rcases binary_cases (f.coeff 4 : F) with hb|hb
  · have he₀ := Int.even_iff.mp ((even_cast _).mpr ha)
    have he₄ := Int.even_iff.mp ((even_cast _).mpr hb)
    by_cases h : NS (f.coeff 0-1)
    · refine byMargins hf hs ?_ ok13
      exact ⟨by decide,by omega,by omega,by rw [ha]; decide,by rw [hb]; decide,
        Or.inl (by simpa using h)⟩
    · refine back hf (byMargins hr hs' ?_ ok13)
      refine ⟨by decide,by omega,by omega,by rw [hr₀,hb]; decide,by rw [hr₄,ha]; decide,
        Or.inr ?_⟩
      convert minusTwo h using 1
      omega
  · exact mixed hf hs ha hb
  · exact back hf (mixed hr hs' (hr₀.symm ▸ hb) (hr₄.symm ▸ ha))
  · by_cases hl : 5 ≤ f.coeff 4
    · exact bothOdd hf hs ha hb hl
    by_cases hl' : 5 ≤ f.coeff 0
    · exact back hf (bothOdd hr hs' (hr₀.symm ▸ hb) (hr₄.symm ▸ ha) (by omega))
    have hne (x : ℤ) (hx : (x : F) = 1) : x ≠ 4 := by rintro rfl; revert hx; decide
    have := hne _ ha
    have := hne _ hb
    exact tight hf (by omega) (by omega)

end CapelliSplit.Four
