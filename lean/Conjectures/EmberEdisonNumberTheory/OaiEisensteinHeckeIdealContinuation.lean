import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealResidueCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiEisensteinLatticeIdealIndex
import Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeThetaContinuation
import Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealSeriesEulerProduct

/- Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Original modules DirichletL/Hecke/IdealBridge and DirichletL/Hecke/Euler.
SPDX-License-Identifier: Apache-2.0. -/

theorem Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeIdealContinuation :
    let K := CyclotomicField 3 ℚ
    let O := NumberField.RingOfIntegers K
    ∀ (M : Ideal O) (hM : M ≠ ⊥) (χ : MulChar (O ⧸ M) ℂ),
      (∀ u : Oˣ, χ (Ideal.Quotient.mk M (u : O)) = 1) →
      ∃ (a : Ideal O →*₀ ℂ) (L : ℂ → ℂ),
        (∀ z : O, z ≠ 0 → a (Ideal.span {z}) = χ (Ideal.Quotient.mk M z)) ∧
        (∀ s : ℂ, s ≠ 0 → s ≠ 1 → DifferentiableAt ℂ L s) ∧
        (χ ≠ 1 → Differentiable ℂ L) ∧
        ∀ s : ℂ, 1 < s.re →
          (L s = ∑' I : Ideal O, a I * (I.absNorm : ℂ) ^ (-s)) ∧ L s ≠ 0 ∧
          HasProd (fun v : IsDedekindDomain.HeightOneSpectrum O =>
            (1 - a v.asIdeal * (v.asIdeal.absNorm : ℂ) ^ (-s))⁻¹) (L s) := by
  classical
  intro K O M hM χ hχ
  letI : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid K
  letI : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient hM
  obtain ⟨a, haSpan, haNorm, _⟩ :=
    Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealResidueCoefficients M χ hχ
  obtain ⟨T, hSeries, hDifferentiableAt, hEntire⟩ :=
    Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeThetaContinuation M hM χ hχ
  obtain ⟨hCoordinates, hNorm, hIndex⟩ :=
    Conjectures.EmberEdisonNumberTheory.OaiEisensteinLatticeIdealIndex
  refine ⟨a, fun s => T s / 6, haSpan,
    fun s hs₀ hs₁ => (hDifferentiableAt s hs₀ hs₁).div_const _,
    fun h => (hEntire h).div_const _, ?_⟩
  intro s hs
  have hs₀ : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  let w := fun I : Ideal O => a I * (I.absNorm : ℂ) ^ (-s)
  let f := fun z : O => w (Ideal.span {z})
  let e : (ℤ × ℤ) ≃ O := Equiv.ofBijective _ hCoordinates
  have hz : f 0 = 0 := by
    change a (Ideal.span {(0 : O)}) * _ = 0
    rw [Ideal.span_singleton_zero, ← Ideal.zero_eq_bot, map_zero, zero_mul]
  have he (n : ℤ × ℤ) :
      (f (e n)) = χ (Ideal.Quotient.mk M (e n)) /
        (((n.1 : ℝ) ^ 2 - (n.1 : ℝ) * (n.2 : ℝ) + (n.2 : ℝ) ^ 2 : ℝ) : ℂ) ^ s := by
    have hNorm' : ((Ideal.span {e n}).absNorm : ℝ) =
        (n.1 : ℝ) ^ 2 - (n.1 : ℝ) * (n.2 : ℝ) + (n.2 : ℝ) ^ 2 := hNorm n.1 n.2
    rw [← hNorm', Complex.ofReal_natCast]
    by_cases hn : e n = 0
    · rw [hn, hz]
      simp [Ideal.span_singleton_zero, Ideal.absNorm_bot, Complex.zero_cpow hs₀]
    · change w (Ideal.span {e n}) = _
      dsimp only [w]
      rw [haSpan _ hn, Complex.cpow_neg, div_eq_mul_inv]
  have hT : HasSum f (T s) := by
    apply e.hasSum_iff.mp
    change HasSum (fun n : ℤ × ℤ => f (e n)) _
    simp_rw [he]
    exact hSeries s hs
  have hL : T s / 6 = ∑' I : Ideal O, w I := by
    apply (div_eq_iff (by norm_num : (6 : ℂ) ≠ 0)).2
    calc
      T s = ∑' z : O, f z := hT.tsum_eq.symm
      _ = 6 * ∑' I : Ideal O, w I := hIndex f w hT.summable hz fun _ => rfl
      _ = _ := mul_comm _ _
  have hEuler := Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealSeriesEulerProduct K a haNorm s hs
  refine ⟨hL, ?_, ?_⟩
  · change T s / 6 ≠ 0
    rw [hL]
    exact hEuler.1
  · change HasProd _ (T s / 6)
    rw [hL]
    exact hEuler.2.1
