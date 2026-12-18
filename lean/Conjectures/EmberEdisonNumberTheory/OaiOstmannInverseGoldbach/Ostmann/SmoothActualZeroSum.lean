import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseProductCharacter
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseBandMass
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensitySquareTerms
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityWeightedCauchy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityKernelLineBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterHorizontalGrowth
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothTruncatedContour
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PrimitiveLiftReduction
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WeightedRieszRectangle

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/ExceptionalPrimeDeletion.lean
Apache License 2.0.
-/

namespace OAI

namespace Ostmann
open scoped Classical BigOperators

theorem PrimitiveComplexCharacter.modulus_one_lt (χ : PrimitiveComplexCharacter) :
    1 < χ.modulus := by
  have : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hc : χ.character.conductor ≠ 1 := by
    intro h
    exact χ.nontrivial (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
  have hh := χ.primitive
  change χ.character.conductor = χ.modulus at hh
  have hp := χ.positive
  omega

theorem prime_mem_of_dvd_prime_product (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (q : ℕ) (hq : q.Prime) (hd : q ∣ ∏ p ∈ P, p) : q ∈ P := by
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty] at hd
    exact (hq.ne_one (Nat.dvd_one.mp hd)).elim
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp] at hd
    rcases hq.dvd_mul.mp hd with hd | hd
    · have he : q = p := ((Nat.dvd_prime (hP p (Finset.mem_insert_self _ _))).mp hd).resolve_left hq.ne_one
      simp [he]
    · exact Finset.mem_insert_of_mem (ih (fun r hr => hP r (Finset.mem_insert_of_mem hr)) hd)

theorem exists_prime_deletion_avoiding (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (d : ℕ) (hd : 1 < d) :
    ∃ Q : Finset ℕ, Q ⊆ P ∧ P.card ≤ Q.card + 1 ∧ ¬ d ∣ ∏ p ∈ Q, p := by
  by_cases hdiv : d ∣ ∏ p ∈ P, p
  · obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have hqP := prime_mem_of_dvd_prime_product P hP q hq (hqd.trans hdiv)
    refine ⟨P.erase q, Finset.erase_subset _ _, ?_, ?_⟩
    · have hh := Finset.card_erase_add_one hqP
      omega
    · intro hh
      have hmem := prime_mem_of_dvd_prime_product (P.erase q)
        (fun p hp => hP p (Finset.mem_erase.mp hp).2) q hq (hqd.trans hh)
      exact (Finset.mem_erase.mp hmem).1 rfl
  · exact ⟨P, Finset.Subset.refl _, by omega, hdiv⟩

theorem exists_exceptional_prime_deletion (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (exception : Option PrimitiveComplexCharacter) :
    ∃ Q : Finset ℕ, Q ⊆ P ∧ P.card ≤ Q.card + 1 ∧
      ∀ ρ, exception = some ρ → ¬ ρ.modulus ∣ ∏ p ∈ Q, p := by
  cases exception with
  | none => exact ⟨P, Finset.Subset.refl _, by omega, by intro ρ h; contradiction⟩
  | some ρ =>
    obtain ⟨Q, hQP, hcard, hd⟩ := exists_prime_deletion_avoiding P hP ρ.modulus ρ.modulus_one_lt
    exact ⟨Q, hQP, hcard, by intro σ h; cases Option.some.inj h; exact hd⟩

theorem prime_deletion_harmonic_loss (P Q : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hQP : Q ⊆ P) (hcard : P.card ≤ Q.card + 1) :
    (∑ p ∈ P, (p : ℝ)⁻¹) ≤ (∑ p ∈ Q, (p : ℝ)⁻¹) + 1 / 2 := by
  have hc : (P \ Q).card ≤ 1 := by
    have hh := Finset.card_sdiff_of_subset hQP
    have hle := Finset.card_le_card hQP
    omega
  have hs : (∑ p ∈ P \ Q, (p : ℝ)⁻¹) ≤ 1 / 2 := by
    calc
      _ ≤ ∑ _p ∈ P \ Q, (1 / 2 : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p (Finset.mem_sdiff.mp hp).1).two_le
        simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2
      _ ≤ 1 / 2 := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have hc' : ((P \ Q).card : ℝ) ≤ 1 := by exact_mod_cast hc
        linarith
  have hsum : (∑ p ∈ P \ Q, (p : ℝ)⁻¹) + (∑ p ∈ Q, (p : ℝ)⁻¹) =
      (∑ p ∈ P, (p : ℝ)⁻¹) := Finset.sum_sdiff hQP
  linarith

theorem exists_exceptional_prime_deletion_mass (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (exception : Option PrimitiveComplexCharacter) (L : ℝ) (hL : 50 ≤ L)
    (hmass : (69 / 100 : ℝ) * L ≤ ∑ p ∈ P, (p : ℝ)⁻¹) :
    ∃ Q : Finset ℕ, Q ⊆ P ∧
      (17 / 25 : ℝ) * L ≤ (∑ p ∈ Q, (p : ℝ)⁻¹) ∧
      ∀ ρ, exception = some ρ → ¬ ρ.modulus ∣ ∏ p ∈ Q, p := by
  obtain ⟨Q, hQP, hcard, havoid⟩ := exists_exceptional_prime_deletion P hP exception
  refine ⟨Q, hQP, ?_, havoid⟩
  have hh := prime_deletion_harmonic_loss P Q hP hQP hcard
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensitySquareSeriesIntegral.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory

 theorem densitySquareSeriesTerm_integral_summable (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) :
    Summable (fun n : ℕ => ∫ u : ℝ, ‖densitySquareSeriesTerm χ s n u‖) := by
  let K := Real.exp (2 * (59 + |Real.eulerMascheroniConstant|) + 4 +
    2 * (59 + |Real.eulerMascheroniConstant|) ^ 2) * ((χ.modulus : ℝ) * (|s.im| + 2))
  let g : ℝ → ℝ := fun u => Real.exp (-(u ^ 2) / 2)
  have hg : Integrable g := by
    convert integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) using 1
    funext u
    dsimp [g]
    congr 1
    ring
  have hb (n : ℕ) : (∫ u : ℝ, ‖densitySquareSeriesTerm χ s n u‖) ≤
      (K * ‖LSeries.term (densitySquareCoefficient χ) (3 / 2 : ℂ) n‖) * ∫ u : ℝ, g u := by
    rw [← integral_const_mul]
    apply integral_mono_ae (densitySquareSeriesTerm_integrable χ s hs n).norm
      (hg.const_mul _)
    filter_upwards with u
    exact densitySquareSeriesTerm_bound χ s hs n u
  have hsum := ((densitySquareCoefficient_summable χ).norm.mul_left K).mul_right (∫ u : ℝ, g u)
  exact hsum.of_nonneg_of_le (fun n => integral_nonneg (fun u => norm_nonneg _)) hb

noncomputable def densitySquareIntegralTerm (χ : PrimitiveComplexCharacter) (s : ℂ) (n : ℕ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ u : ℝ, densitySquareSeriesTerm χ s n u

 theorem densitySmoothedSquare_series (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) : densitySmoothedSquare χ s = ∑' n : ℕ, densitySquareIntegralTerm χ s n := by
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have he (u : ℝ) : densitySquareKernel χ s (1 + u * I) * χ.L (s + (1 + u * I)) ^ 2 =
      ∑' n : ℕ, densitySquareSeriesTerm χ s n u := by
    have hp : 1 < (s + (1 + (u : ℂ) * I)).re := by norm_num [hs]
    have hL : χ.L (s + (1 + u * I)) ^ 2 =
        LSeries (densitySquareCoefficient χ) (s + (1 + u * I)) :=
      (density_square_LSeries χ.character _ hp).symm
    rw [hL, LSeries, ← tsum_mul_left]
    rfl
  rw [densitySmoothedSquare_integral χ s hs]
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm (fun n => densitySquareSeriesTerm_integrable χ s hs n)
    (densitySquareSeriesTerm_integral_summable χ s hs)]
  exact tsum_mul_left.symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityFiniteSeriesBridge.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory
open scoped BigOperators

 theorem density_LSeries_term_add (a : ℕ → ℂ) (s w : ℂ) (n : ℕ) :
    LSeries.term a (s + w) n = LSeries.term a s n / (n : ℂ) ^ w := by
  by_cases hn : n = 0
  · subst n
    simp
  · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ hnC]
    ring

 theorem densityFiniteKernel_original_terms (χ : PrimitiveComplexCharacter) (s w : ℂ)
    (S : Finset ℕ) :
    densityFiniteKernel χ s S (fun n => LSeries.term (densitySquareCoefficient χ) s n) w =
      ∑ n ∈ S, densitySquareKernel χ s w * LSeries.term (densitySquareCoefficient χ) (s + w) n := by
  unfold densityFiniteKernel densityFiniteMellin
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [density_LSeries_term_add]

 theorem densitySquareIntegralTerm_sum (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) (S : Finset ℕ) :
    (∑ n ∈ S, densitySquareIntegralTerm χ s n) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ u : ℝ,
        densityFiniteKernel χ s S (fun n => LSeries.term (densitySquareCoefficient χ) s n) (1 + u * I) := by
  unfold densitySquareIntegralTerm
  rw [← Finset.mul_sum, ← integral_finsetSum S (fun n _ => densitySquareSeriesTerm_integrable χ s hs n)]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  exact (densityFiniteKernel_original_terms χ s (1 + u * I) S).symm

 theorem densitySquareIntegralTerm_sum_shift (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    (∑ n ∈ S, densitySquareIntegralTerm χ s n) =
      (2 * (Real.pi : ℂ))⁻¹ * ∫ u : ℝ,
        densityFiniteKernel χ s S (fun n => LSeries.term (densitySquareCoefficient χ) s n)
          ((c : ℂ) + u * I) := by
  rw [densitySquareIntegralTerm_sum χ s hs S,
    densityFiniteKernel_shift χ s hs S (fun n => LSeries.term (densitySquareCoefficient χ) s n) hS c hc hc1]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityFourierContour.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory
open scoped BigOperators

 theorem density_fourier_integral_scale (f : ℝ → ℂ) :
    (2 * (Real.pi : ℂ))⁻¹ * (∫ u : ℝ, f u) = ∫ u : ℝ, f (2 * Real.pi * u) := by
  rw [Measure.integral_comp_mul_left f (2 * Real.pi),
    abs_of_pos (inv_pos.mpr (mul_pos (by norm_num) Real.pi_pos))]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]

 theorem densitySquareIntegralTerm_sum_fourier (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n)
    (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    (∑ n ∈ S, densitySquareIntegralTerm χ s n) =
      ∫ u : ℝ, densityFiniteKernel χ s S (fun n => LSeries.term (densitySquareCoefficient χ) s n)
        ((c : ℂ) + (2 * Real.pi * u : ℝ) * I) := by
  rw [densitySquareIntegralTerm_sum_shift χ s hs S hS c hc hc1,
    density_fourier_integral_scale]

 theorem densityFiniteMellin_original_polynomial (χ : PrimitiveComplexCharacter)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) (c t u : ℝ) :
    densityFiniteMellin S (fun n => LSeries.term (densitySquareCoefficient χ)
      (densityVerticalPoint (1 / 2) t) n) ((c : ℂ) + (2 * Real.pi * u : ℝ) * I) =
      densityCharacterPolynomial S
        (densityVerticalCoeff (fun n : ℕ => (n.divisors.card : ℂ)) (1 / 2 + c))
        χ.character (t + u) := by
  unfold densityFiniteMellin densityCharacterPolynomial
  apply Finset.sum_congr rfl
  intro n hn
  rw [← density_LSeries_term_add]
  have hp : 0 < n := lt_of_lt_of_le Nat.zero_lt_one (hS n hn)
  have he : densityVerticalPoint (1 / 2) t + ((c : ℂ) + (2 * Real.pi * u : ℝ) * I) =
      densityVerticalPoint (1 / 2 + c) (t + u) := by
    unfold densityVerticalPoint
    push_cast
    ring
  rw [he, LSeries.term_of_ne_zero hp.ne', density_vertical_term _ _ _ n hp]
  unfold densitySquareCoefficient densityVerticalCoeff
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityFiniteSquareEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory
open scoped BigOperators

 theorem densityHalfGaussian_fourier_scale (u : ℝ) :
    densityHalfGaussian (2 * Real.pi * u) ≤ densityHalfGaussian u := by
  unfold densityHalfGaussian
  apply Real.exp_le_exp.mpr
  have hp : 1 ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have h := mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg u)
  nlinarith

 theorem densityFiniteSquare_energy (χ : PrimitiveComplexCharacter)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) (c t : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) :
    ‖∑ n ∈ S, densitySquareIntegralTerm χ (densityVerticalPoint (1 / 2) t) n‖ ^ 2 ≤
      (Real.exp (2 * (59 + |Real.eulerMascheroniConstant|) + 4 +
        2 * (59 + |Real.eulerMascheroniConstant|) ^ 2) *
        ((χ.modulus : ℝ) * (|(densityVerticalPoint (1 / 2) t).im| + 2)) ^ c / c) ^ 2 *
      (∫ u : ℝ, densityHalfGaussian u) * ∫ u : ℝ, densityHalfGaussian u *
        ‖densityCharacterPolynomial S
          (densityVerticalCoeff (fun n : ℕ => (n.divisors.card : ℂ)) (1 / 2 + c))
          χ.character (t + u)‖ ^ 2 := by
  let a := densityVerticalCoeff (fun n : ℕ => (n.divisors.card : ℂ)) (1 / 2 + c)
  let s := densityVerticalPoint (1 / 2) t
  have hs : s.re = 1 / 2 := by simp [s, densityVerticalPoint]
  let M := Real.exp (2 * (59 + |Real.eulerMascheroniConstant|) + 4 +
    2 * (59 + |Real.eulerMascheroniConstant|) ^ 2) *
    ((χ.modulus : ℝ) * (|s.im| + 2)) ^ c / c
  have hM : 0 ≤ M := by dsimp [M]; positivity
  rw [densitySquareIntegralTerm_sum_fourier χ s hs S hS c hc hc1]
  have hp : Continuous (fun u : ℝ => ‖densityCharacterPolynomial S a χ.character (t + u)‖) :=
    (((densityCharacterPolynomial_continuous S a χ.character).comp (continuous_const.add continuous_id)).norm)
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  apply density_gaussian_integral_cauchy _ _ M (∑ n ∈ S, ‖a n‖) hp (fun _ => norm_nonneg _)
    (fun u => densityCharacterPolynomial_norm S a χ.character (t + u))
  intro u
  rw [densityFiniteKernel, norm_mul, densityFiniteMellin_original_polynomial χ S hS c t u]
  have hk := densitySquareKernel_short_line χ s hs c (2 * Real.pi * u) hc hc1
  calc
    _ ≤ (M * densityHalfGaussian (2 * Real.pi * u)) * ‖densityCharacterPolynomial S a χ.character (t + u)‖ :=
      mul_le_mul_of_nonneg_right hk (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (densityHalfGaussian_fourier_scale u) hM) (norm_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityKernelCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex

noncomputable def densityKernelConstant : ℝ :=
  Real.exp (2 * (59 + |Real.eulerMascheroniConstant|) + 4 +
    2 * (59 + |Real.eulerMascheroniConstant|) ^ 2)

noncomputable def densityKernelCost (Q : ℕ) (T c : ℝ) : ℝ :=
  densityKernelConstant * (10 * Q * T) ^ c / c

 theorem densityKernelConstant_pos : 0 < densityKernelConstant := Real.exp_pos _

 theorem densityKernelCost_pos (Q : ℕ) (hQ : 1 ≤ Q) (T c : ℝ)
    (hT : 1 ≤ T) (hc : 0 < c) : 0 < densityKernelCost Q T c := by
  unfold densityKernelCost
  apply div_pos (mul_pos densityKernelConstant_pos _) hc
  apply Real.rpow_pos_of_pos
  have hq : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  positivity

 theorem density_vertical_height_bound (Q : ℕ) (_hQ : 1 ≤ Q) (T : ℝ) (hT : 1 ≤ T)
    (χ : PrimitiveComplexCharacter) (hχ : χ.modulus ≤ Q) (t : ℝ) (ht : |t| ≤ T) :
    (χ.modulus : ℝ) * (|(densityVerticalPoint (1 / 2) t).im| + 2) ≤ 10 * Q * T := by
  have hq : (χ.modulus : ℝ) ≤ Q := by exact_mod_cast hχ
  have him : (densityVerticalPoint (1 / 2) t).im = 2 * Real.pi * t := by
    simp [densityVerticalPoint]
  rw [him, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hb : 2 * Real.pi * |t| + 2 ≤ 10 * T := by
    nlinarith [Real.pi_lt_four, Real.pi_pos]
  calc
    _ ≤ (χ.modulus : ℝ) * (10 * T) := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ ≤ (Q : ℝ) * (10 * T) := mul_le_mul_of_nonneg_right hq (by positivity)
    _ = _ := by ring

 theorem density_kernel_cost_bound (Q : ℕ) (hQ : 1 ≤ Q) (T c : ℝ)
    (hT : 1 ≤ T) (hc : 0 < c) (χ : PrimitiveComplexCharacter) (hχ : χ.modulus ≤ Q)
    (t : ℝ) (ht : |t| ≤ T) :
    densityKernelConstant *
        ((χ.modulus : ℝ) * (|(densityVerticalPoint (1 / 2) t).im| + 2)) ^ c / c ≤
      densityKernelCost Q T c := by
  unfold densityKernelCost
  apply div_le_div_of_nonneg_right _ hc.le
  apply mul_le_mul_of_nonneg_left _ densityKernelConstant_pos.le
  exact Real.rpow_le_rpow (by positivity)
    (density_vertical_height_bound Q hQ T hT χ hχ t ht) hc.le

 theorem densitySquareKernel_common_bound (Q : ℕ) (hQ : 1 ≤ Q) (T c : ℝ)
    (hT : 1 ≤ T) (hc : 0 < c) (hc1 : c ≤ 1)
    (χ : PrimitiveComplexCharacter) (hχ : χ.modulus ≤ Q) (t u : ℝ) (ht : |t| ≤ T) :
    ‖densitySquareKernel χ (densityVerticalPoint (1 / 2) t)
      ((c : ℂ) + (2 * Real.pi * u : ℝ) * I)‖ ≤
        densityKernelCost Q T c * densityHalfGaussian u := by
  have hs : (densityVerticalPoint (1 / 2) t).re = 1 / 2 := by simp [densityVerticalPoint]
  apply (densitySquareKernel_short_line χ _ hs c (2 * Real.pi * u) hc hc1).trans
  calc
    _ ≤ densityKernelCost Q T c * densityHalfGaussian (2 * Real.pi * u) :=
      mul_le_mul_of_nonneg_right (density_kernel_cost_bound Q hQ T c hT hc χ hχ t ht)
        (densityHalfGaussian_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left (densityHalfGaussian_fourier_scale u)
      (densityKernelCost_pos Q hQ T c hT hc).le

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityFiniteContinuity.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped BigOperators

 theorem densitySquareKernel_vertical_continuous (χ : PrimitiveComplexCharacter)
    (c : ℝ) (hc : 0 < c) :
    Continuous (fun z : ℝ × ℝ => densitySquareKernel χ
      (densityVerticalPoint (1 / 2) z.1) ((c : ℂ) + (2 * Real.pi * z.2 : ℝ) * I)) := by
  have hs : Continuous (fun z : ℝ × ℝ => densityVerticalPoint (1 / 2) z.1) := by
    unfold densityVerticalPoint
    fun_prop
  have hw : Continuous (fun z : ℝ × ℝ => (c : ℂ) + (2 * Real.pi * z.2 : ℝ) * I) := by fun_prop
  have hg : Continuous (fun z : ℝ × ℝ => DirichletCharacter.gammaFactor χ.character
      (densityVerticalPoint (1 / 2) z.1 + ((c : ℂ) + (2 * Real.pi * z.2 : ℝ) * I))) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply (χ.gammaFactor_differentiableAt_pos _ (by simp [densityVerticalPoint]; linarith)).continuousAt.comp
    exact (hs.add hw).continuousAt
  have hg0 : Continuous (fun z : ℝ × ℝ =>
      DirichletCharacter.gammaFactor χ.character (densityVerticalPoint (1 / 2) z.1)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply (χ.gammaFactor_differentiableAt_pos _ (by norm_num [densityVerticalPoint])).continuousAt.comp
    exact hs.continuousAt
  have hgn (z : ℝ × ℝ) :
      DirichletCharacter.gammaFactor χ.character (densityVerticalPoint (1 / 2) z.1) ≠ 0 := by
    intro h
    exact χ.gammaInverse_ne_zero (densityVerticalPoint (1 / 2) z.1) (by norm_num [densityVerticalPoint])
      (by simp only [PrimitiveComplexCharacter.gammaInverse, h, inv_zero])
  have hq : (χ.modulus : ℂ) ≠ 0 := by exact_mod_cast χ.positive.ne'
  have hpow : Continuous (fun z : ℂ => (χ.modulus : ℂ) ^ z) :=
    (differentiable_id.const_cpow (Or.inl hq)).continuous
  have hpoww : Continuous (fun z : ℝ × ℝ =>
      (χ.modulus : ℂ) ^ ((c : ℂ) + (2 * Real.pi * z.2 : ℝ) * I)) :=
    hpow.comp hw
  have hratio : Continuous (fun z : ℝ × ℝ =>
      DirichletCharacter.gammaFactor χ.character
        (densityVerticalPoint (1 / 2) z.1 + ((c : ℂ) + (2 * Real.pi * z.2 : ℝ) * I)) /
      DirichletCharacter.gammaFactor χ.character (densityVerticalPoint (1 / 2) z.1)) :=
    hg.div hg0 hgn
  have hexp : Continuous (fun z : ℝ × ℝ =>
      Complex.exp (((c : ℂ) + (2 * Real.pi * z.2 : ℝ) * I) ^ 2)) :=
    (hw.pow 2).cexp
  have hnum : Continuous (fun z : ℝ × ℝ =>
      (χ.modulus : ℂ) ^ ((c : ℂ) + (2 * Real.pi * z.2 : ℝ) * I) *
      (DirichletCharacter.gammaFactor χ.character
        (densityVerticalPoint (1 / 2) z.1 + ((c : ℂ) + (2 * Real.pi * z.2 : ℝ) * I)) /
       DirichletCharacter.gammaFactor χ.character (densityVerticalPoint (1 / 2) z.1)) ^ 2 *
      Complex.exp (((c : ℂ) + (2 * Real.pi * z.2 : ℝ) * I) ^ 2)) :=
    (hpoww.mul (hratio.pow 2)).mul hexp
  have hwn (z : ℝ × ℝ) : (c : ℂ) + (2 * Real.pi * z.2 : ℝ) * I ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero,
      zero_mul, sub_self, add_zero, zero_re] at hr
    exact hc.ne' hr
  exact hnum.div hw hwn

 theorem densityFiniteSquare_continuousOn (χ : PrimitiveComplexCharacter)
    (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) (T : ℝ) (hT : 1 ≤ T) :
    ContinuousOn (fun t : ℝ => ∑ n ∈ S,
      densitySquareIntegralTerm χ (densityVerticalPoint (1 / 2) t) n) (Icc (-T) T) := by
  let a := densityVerticalCoeff (fun n : ℕ => (n.divisors.card : ℂ)) (1 / 2 + (1 : ℝ))
  let K : ℝ := densityKernelCost χ.modulus T 1 * ∑ n ∈ S, ‖a n‖
  let f : ℝ → ℝ → ℂ := fun t u => densitySquareKernel χ
    (densityVerticalPoint (1 / 2) t) ((1 : ℂ) + (2 * Real.pi * u : ℝ) * I) *
      densityCharacterPolynomial S a χ.character (t + u)
  let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
  have hf : Continuous (Function.uncurry f) := by
    exact (densitySquareKernel_vertical_continuous χ 1 (by norm_num)).mul
      ((densityCharacterPolynomial_continuous S a χ.character).comp
        (continuous_fst.add continuous_snd))
  have hI : ContinuousOn (fun t => ∫ u : ℝ, f t u) (Icc (-T) T) := by
    apply continuousOn_of_dominated (bound := fun u => K * densityHalfGaussian u)
    · intro t _
      exact (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro t ht
      filter_upwards with u
      have hk := densitySquareKernel_common_bound χ.modulus χ.positive T 1 hT
        (by norm_num) (by norm_num) χ le_rfl t u (abs_le.mpr ht)
      have hp := densityCharacterPolynomial_norm S a χ.character (t + u)
      dsimp [f, K]
      rw [norm_mul]
      calc
        _ ≤ (densityKernelCost χ.modulus T 1 * densityHalfGaussian u) *
            (∑ n ∈ S, ‖a n‖) := mul_le_mul hk hp (norm_nonneg _)
              (mul_nonneg (densityKernelCost_pos χ.modulus χ.positive T 1 hT (by norm_num)).le
                (densityHalfGaussian_pos u).le)
        _ = _ := by ring
    · exact densityHalfGaussian_integrable.const_mul K
    · filter_upwards with u
      exact (hf.comp (continuous_id.prodMk continuous_const)).continuousOn
  have he (t : ℝ) : (∑ n ∈ S,
      densitySquareIntegralTerm χ (densityVerticalPoint (1 / 2) t) n) = ∫ u : ℝ, f t u := by
    rw [densitySquareIntegralTerm_sum_fourier χ _ (by simp [densityVerticalPoint]) S hS 1
      (by norm_num) (by norm_num)]
    apply integral_congr_ae
    filter_upwards with u
    rw [densityFiniteKernel, densityFiniteMellin_original_polynomial χ S hS 1 t u]
    rfl
  simpa only [← he] using hI

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityFiniteSquareMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped BigOperators Classical

 theorem densityFiniteSquare_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T c : ℝ,
      1 ≤ T → 0 < c → c ≤ 1 → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ∫ t in Icc (-T) T,
        ‖∑ n ∈ S, densitySquareIntegralTerm χ (densityVerticalPoint (1 / 2) t) n‖ ^ 2) ≤
          C * (densityKernelCost Q T c) ^ 2 * ((N : ℝ) + (Q : ℝ) ^ 2 * T) *
            ∑ n ∈ S,
              ‖densityVerticalCoeff (fun n : ℕ => (n.divisors.card : ℂ)) (1 / 2 + c) n‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := gaussian_hybrid_primitive_subset
  refine ⟨(∫ u : ℝ, densityHalfGaussian u) * C,
    mul_pos densityHalfGaussian_integral_pos hC, ?_⟩
  intro N Q hQ T c hT hc hc1 S hS F hF
  let a := densityVerticalCoeff (fun n : ℕ => (n.divisors.card : ℂ)) (1 / 2 + c)
  let G := ∫ u : ℝ, densityHalfGaussian u
  let K := densityKernelCost Q T c
  have hG : 0 ≤ G := densityHalfGaussian_integral_pos.le
  have hp (χ : PrimitiveComplexCharacter) :
      Integrable (fun t => ∫ u : ℝ, densityHalfGaussian u *
        ‖densityCharacterPolynomial S a χ.character (t + u)‖ ^ 2)
        (volume.restrict (Icc (-T) T)) := by
    let : NeZero χ.modulus := ⟨χ.positive.ne'⟩
    exact (density_gaussian_character_integrable S a χ.character T).integral_prod_left
  have hspos : ∀ n ∈ S, 1 ≤ n := fun n hn => (Finset.mem_Icc.mp (hS hn)).1
  have hpoint (χ : PrimitiveComplexCharacter) (hχ : χ ∈ F) (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ‖∑ n ∈ S, densitySquareIntegralTerm χ (densityVerticalPoint (1 / 2) t) n‖ ^ 2 ≤
        K ^ 2 * G * ∫ u : ℝ, densityHalfGaussian u *
          ‖densityCharacterPolynomial S a χ.character (t + u)‖ ^ 2 := by
    apply (densityFiniteSquare_energy χ S hspos c t hc hc1).trans
    apply mul_le_mul_of_nonneg_right _ (integral_nonneg (fun u => mul_nonneg (densityHalfGaussian_pos u).le (sq_nonneg _)))
    apply mul_le_mul_of_nonneg_right _ hG
    apply pow_le_pow_left₀ (by positivity)
    exact density_kernel_cost_bound Q hQ T c hT hc χ (hF χ hχ) t (abs_le.mpr ht)
  have hm : (∑ χ ∈ F, ∫ t in Icc (-T) T,
      ‖∑ n ∈ S, densitySquareIntegralTerm χ (densityVerticalPoint (1 / 2) t) n‖ ^ 2) ≤
      K ^ 2 * G * (∑ χ ∈ F, ∫ t in Icc (-T) T, ∫ u : ℝ, densityHalfGaussian u *
        ‖densityCharacterPolynomial S a χ.character (t + u)‖ ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro χ hχ
    rw [← integral_const_mul]
    apply integral_mono_ae
    · exact (((densityFiniteSquare_continuousOn χ S hspos T hT).norm).pow 2).integrableOn_Icc
    · exact (hp χ).const_mul _
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hpoint χ hχ t ht
  apply hm.trans
  have h := mul_le_mul_of_nonneg_left (hb N Q hQ T hT S hS a F hF)
    (mul_nonneg (sq_nonneg K) hG)
  convert h using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityTailBlock.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped BigOperators Classical

 theorem densityFiniteSquare_tail_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ M N Q : ℕ, 1 ≤ M → 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc M N →
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ∫ t in Icc (-T) T,
        ‖∑ n ∈ S, densitySquareIntegralTerm χ (densityVerticalPoint (1 / 2) t) n‖ ^ 2) ≤
          C * (10 * (Q : ℝ) * T) ^ 2 * ((N : ℝ) + (Q : ℝ) ^ 2 * T) *
            ((N : ℝ) * (1 + Real.log N) ^ 3 / (M : ℝ) ^ 3) := by
  obtain ⟨C, hC, hb⟩ := densityFiniteSquare_mean
  refine ⟨C * densityKernelConstant ^ 2, mul_pos hC (sq_pos_of_pos densityKernelConstant_pos), ?_⟩
  intro M N Q hM hQ T hT S hS F hF
  have hSN : S ⊆ Finset.Icc 1 N := fun n hn =>
    Finset.mem_Icc.mpr ⟨hM.trans (Finset.mem_Icc.mp (hS hn)).1, (Finset.mem_Icc.mp (hS hn)).2⟩
  have h := hb N Q hQ T 1 hT (by norm_num) (by norm_num) S hSN F hF
  have he := density_divisor_shifted_tail S M N hM hS
  have hbound := h.trans (mul_le_mul_of_nonneg_left he (by positivity))
  convert hbound using 1
  simp only [densityKernelCost, Real.rpow_one, div_one]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDyadicArithmetic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

 theorem density_dyadic_fraction_bound (B V A r L : ℝ)
    (hB : 0 ≤ B) (hBV : B ≤ V) (hV : 0 < V) (hA : 0 ≤ A) (hr : 1 ≤ r) (hL : 0 ≤ L) :
    B ^ 2 * (2 * r * V + A) * ((2 * r * V) * L ^ 3 / (r * V) ^ 3) ≤
      4 * (V + A) * L ^ 3 / r := by
  have hrp : 0 < r := by linarith
  have hsq : B ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ hB hBV 2
  calc
    _ ≤ V ^ 2 * (2 * r * V + A) * ((2 * r * V) * L ^ 3 / (r * V) ^ 3) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hsq (by positivity)
    _ = (4 * V / r + 2 * A / r ^ 2) * L ^ 3 := by field_simp; ring
    _ ≤ (4 * (V + A) / r) * L ^ 3 := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg hL 3)
      apply (le_div_iff₀ hrp).mpr
      have hdiv : (2 * A / r ^ 2) * r = 2 * A / r := by field_simp
      rw [add_mul, div_mul_cancel₀ _ hrp.ne', hdiv]
      have hb : 2 * A / r ≤ 4 * A := by
        apply (div_le_iff₀ hrp).mpr
        nlinarith
      nlinarith
    _ = _ := by ring

 theorem density_dyadic_log_bound (N j : ℕ) (hN : 1 ≤ N) :
    1 + Real.log ((2 : ℝ) ^ (j + 1) * N) ≤
      (j + 2 : ℝ) * (1 + Real.log N) := by
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  rw [Real.log_mul (by positivity) hNp.ne', Real.log_pow]
  have htwo : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  push_cast
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDyadicMean.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped BigOperators Classical

 theorem densityFiniteSquare_dyadic_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ N → 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      10 * (Q : ℝ) * T ≤ N → ∀ j : ℕ,
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ∫ t in Icc (-T) T,
        ‖∑ n ∈ Finset.Ioc (2 ^ j * N) (2 ^ (j + 1) * N),
          densitySquareIntegralTerm χ (densityVerticalPoint (1 / 2) t) n‖ ^ 2) ≤
          C * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * (1 + Real.log N) ^ 3 *
            (j + 2 : ℝ) ^ 3 / (2 : ℝ) ^ j := by
  obtain ⟨C, hC, hb⟩ := densityFiniteSquare_tail_mean
  refine ⟨4 * C, by positivity, ?_⟩
  intro N Q hN hQ T hT hscale j F hF
  have hM : 1 ≤ 2 ^ j * N := one_le_mul (by exact_mod_cast (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ)) : 1 ≤ (2 : ℕ) ^ j)) hN
  have hS : Finset.Ioc (2 ^ j * N) (2 ^ (j + 1) * N) ⊆
      Finset.Icc (2 ^ j * N) (2 ^ (j + 1) * N) := by
    intro n hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ioc.mp hn).1.le, (Finset.mem_Ioc.mp hn).2⟩
  have h := hb (2 ^ j * N) (2 ^ (j + 1) * N) Q hM hQ T hT
    (Finset.Ioc (2 ^ j * N) (2 ^ (j + 1) * N)) hS F hF
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
  have hNl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hlog0 : 0 ≤ 1 + Real.log ((2 : ℝ) ^ (j + 1) * N) := by
    apply le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_add_of_nonneg_right _)
    apply Real.log_nonneg
    have hp : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ (by norm_num)
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have hlog := pow_le_pow_left₀ hlog0 (density_dyadic_log_bound N j hN) 3
  have hend : (2 : ℝ) ^ (j + 1) * N = 2 * (2 : ℝ) ^ j * N := by rw [pow_succ]; ring
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  calc
    _ ≤ C * ((10 * (Q : ℝ) * T) ^ 2 *
        ((2 : ℝ) ^ (j + 1) * N + (Q : ℝ) ^ 2 * T) *
          (((2 : ℝ) ^ (j + 1) * N) * (1 + Real.log ((2 : ℝ) ^ (j + 1) * N)) ^ 3 /
            ((2 : ℝ) ^ j * N) ^ 3)) := by
      convert h using 1
      ring
    _ ≤ C * (4 * ((N : ℝ) + (Q : ℝ) ^ 2 * T) *
        (1 + Real.log ((2 : ℝ) ^ (j + 1) * N)) ^ 3 / (2 : ℝ) ^ j) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      rw [hend]
      exact density_dyadic_fraction_bound _ _ _ _ _ (by positivity) hscale hNp
        (by positivity) hr (by simpa only [hend] using hlog0)
    _ ≤ C * (4 * ((N : ℝ) + (Q : ℝ) ^ 2 * T) *
        (((j + 2 : ℝ) * (1 + Real.log N)) ^ 3) / (2 : ℝ) ^ j) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by positivity)) (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothHorizontalBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Set MeasureTheory
open scoped Interval

noncomputable def smoothHorizontalIntegral (χ : PrimitiveComplexCharacter)
    (X y : ℝ) : ℂ :=
  ∫ σ in (-(1 / 2 : ℝ))..2,
    (-deriv χ.L ((σ : ℂ) + y * I) / χ.L ((σ : ℂ) + y * I)) *
      smoothContourWeight X ((σ : ℂ) + y * I)

theorem primeMeanMellin_decay_pow : ∃ C : ℝ, 0 < C ∧
    ∀ s : ℂ, -(1 / 2 : ℝ) ≤ s.re → s.re ≤ 2 →
      ‖primeMeanMellin s‖ ≤ C / (1 + |s.im|) ^ 8 := by
  obtain ⟨C, hC, hbound⟩ := primeMeanMellin_decay
  refine ⟨C, hC, ?_⟩
  intro s hs hs'
  have he : Real.exp (-8 * Real.log (1 + |s.im|)) = ((1 + |s.im|) ^ 8)⁻¹ := by
    rw [show -(8 : ℝ) * Real.log (1 + |s.im|) =
      -((8 : ℕ) * Real.log (1 + |s.im|)) by norm_num, Real.exp_neg,
      Real.exp_nat_mul, Real.exp_log (by positivity : 0 < 1 + |s.im|)]
  simpa only [he, div_eq_mul_inv] using hbound s hs hs'


theorem exists_smooth_horizontal_bound (χ : PrimitiveComplexCharacter) (X : ℝ) (hX : 2 ≤ X) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ℝ, 3 ≤ T → ∃ t : ℝ,
      T < t ∧ t < T + 1 ∧ (∀ z ∈ complexCharacterZeros χ, |z.im| ≠ t) ∧
      ∀ y : ℝ, y = t ∨ y = -t →
        ‖smoothHorizontalIntegral χ X y‖ ≤ D / (T + 1) ^ 5 := by
  obtain ⟨K, hK, hheight⟩ := exists_character_horizontal_bound χ
  obtain ⟨C, hC, hmellin⟩ := primeMeanMellin_decay_pow
  refine ⟨20 * K * X ^ 2 * C, by positivity, ?_⟩
  intro T hT
  obtain ⟨t, ht, ht', hzero, hlog⟩ := hheight T hT
  refine ⟨t, ht, ht', hzero, ?_⟩
  intro y hy
  have hTpos : 0 < T + 1 := by linarith
  have htpos : 0 < t := by linarith
  have hyabs : |y| = t := by rcases hy with rfl | rfl <;> simp [abs_of_pos htpos]
  have hpoint (σ : ℝ) (hσ : σ ∈ uIcc (-(1 / 2 : ℝ)) 2) :
      ‖(-deriv χ.L ((σ : ℂ) + y * I) / χ.L ((σ : ℂ) + y * I)) *
        smoothContourWeight X ((σ : ℂ) + y * I)‖ ≤
          8 * K * X ^ 2 * C / (T + 1) ^ 5 := by
    rw [uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2)] at hσ
    let s : ℂ := (σ : ℂ) + y * I
    have hsre : s.re = σ := by simp [s]
    have hsim : s.im = y := by simp [s]
    have hcp : ‖(X : ℂ) ^ s‖ ≤ X ^ 2 := by
      rw [norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < X), hsre]
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) hσ.2).trans_eq
        (Real.rpow_two X)
    have hm : ‖primeMeanMellin s‖ ≤ C / (T + 1) ^ 8 := by
      apply (hmellin s (by rw [hsre]; exact hσ.1) (by rw [hsre]; exact hσ.2)).trans
      rw [hsim, hyabs]
      exact div_le_div_of_nonneg_left hC.le (pow_pos hTpos 8)
        (pow_le_pow_left₀ hTpos.le (by linarith) 8)
    have hl : ‖logDeriv χ.L s‖ ≤ 8 * K * (T + 1) ^ 3 := by
      apply (hlog y hy σ hσ).trans
      have hp : (T + 5) ^ 3 ≤ 8 * (T + 1) ^ 3 := by
        calc
          _ ≤ (2 * (T + 1)) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
          _ = _ := by ring
      nlinarith
    change ‖(-deriv χ.L s / χ.L s) * smoothContourWeight X s‖ ≤ _
    rw [norm_mul, smoothContourWeight, norm_mul]
    have hn : ‖-deriv χ.L s / χ.L s‖ = ‖logDeriv χ.L s‖ := by
      simp [logDeriv_apply, neg_div]
    rw [hn]
    calc
      _ ≤ (8 * K * (T + 1) ^ 3) * (X ^ 2 * (C / (T + 1) ^ 8)) :=
        mul_le_mul hl (mul_le_mul hcp hm (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by field_simp
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -(1 / 2 : ℝ)) (b := 2)
    (C := 8 * K * X ^ 2 * C / (T + 1) ^ 5)
    (f := fun σ : ℝ => (-deriv χ.L ((σ : ℂ) + y * I) / χ.L ((σ : ℂ) + y * I)) *
      smoothContourWeight X ((σ : ℂ) + y * I))
    (fun σ hσ => hpoint σ (uIoc_subset_uIcc hσ))
  change ‖smoothHorizontalIntegral χ X y‖ ≤ _ at hi
  norm_num at hi
  convert hi using 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothHorizontalLimit.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Topology

theorem smooth_horizontal_integrals_tendsto (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 2 ≤ X) : ∃ t : ℕ → ℝ,
      (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧
      (∀ n, ∀ z ∈ complexCharacterZeros χ, |z.im| ≠ t n) ∧
      Tendsto (fun n => smoothHorizontalIntegral χ X (t n)) atTop (𝓝 0) ∧
      Tendsto (fun n => smoothHorizontalIntegral χ X (-t n)) atTop (𝓝 0) := by
  obtain ⟨D, hD, hheight⟩ := exists_smooth_horizontal_bound χ X hX
  choose t ht ht' hzero hbound using fun n : ℕ =>
    hheight ((n : ℝ) + 3) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hbase : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have htlim : Tendsto t atTop atTop := tendsto_atTop_mono (fun n => (ht n).le) hbase
  have hpower : Tendsto (fun n : ℕ => ((n : ℝ) + 3 + 1) ^ 5) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : (5 : ℕ) ≠ 0)).comp
      (tendsto_atTop_add_const_right _ _ hbase)
  have hdecay : Tendsto (fun n : ℕ => D / ((n : ℝ) + 3 + 1) ^ 5) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hpower
  refine ⟨t, fun n => by linarith [ht n, Nat.cast_nonneg (α := ℝ) n], htlim, hzero, ?_, ?_⟩
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hbound n (t n) (.inl rfl)) hdecay
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => hbound n (-t n) (.inr rfl)) hdecay

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszCharacterMainSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

theorem reducedRieszMain_no_exception (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (X : ℝ) (he : actualLocalZero q = none) :
    reducedRieszMain q (primitiveCharacterReduction χ) X =
      if χ = 1 then ((X / 2 : ℝ) : ℂ) else 0 := by
  classical
  cases hr : primitiveCharacterReduction χ with
  | none =>
    have hχ := (primitiveCharacterReduction_eq_none_iff q χ).mp hr
    simp only [reducedRieszMain, hχ, ↓reduceIte]
  | some ρ =>
    have hχ : χ ≠ 1 := by
      intro h
      have hn := (primitiveCharacterReduction_eq_none_iff q χ).mpr h
      rw [hr] at hn
      cases hn
    simp only [reducedRieszMain, canonicalCharacterRieszTerm, he, hχ, ↓reduceIte]

theorem reducedRieszMain_exception (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (X : ℝ) (e : PrimitiveRealZero) (he : actualLocalZero q = some e) :
    let hd := (actualLocalZero_spec q e he).1
    let τ := DirichletCharacter.changeLevel hd e.asRealCharacter.asComplex.character
    reducedRieszMain q (primitiveCharacterReduction χ) X =
      (if χ = 1 then ((X / 2 : ℝ) : ℂ) else 0) -
        (if χ = τ then rieszContourWeight X (e.beta : ℂ) else 0) := by
  classical
  dsimp only
  let R := e.asRealCharacter.asComplex
  let hd := (actualLocalZero_spec q e he).1
  let τ := DirichletCharacter.changeLevel hd R.character
  have hτ : τ ≠ 1 := mt (DirichletCharacter.changeLevel_eq_one_iff hd).mp R.nontrivial
  change reducedRieszMain q (primitiveCharacterReduction χ) X =
    (if χ = 1 then ((X / 2 : ℝ) : ℂ) else 0) -
      (if χ = τ then rieszContourWeight X (e.beta : ℂ) else 0)
  cases hr : primitiveCharacterReduction χ with
  | none =>
    have hχ := (primitiveCharacterReduction_eq_none_iff q χ).mp hr
    simp only [reducedRieszMain, hχ, ↓reduceIte, Ne.symm hτ, sub_zero]
  | some ρ =>
    have hχ : χ ≠ 1 := by
      intro h
      have hn := (primitiveCharacterReduction_eq_none_iff q χ).mpr h
      rw [hr] at hn
      cases hn
    by_cases hρ : ρ = R
    · have hχτ : χ = τ := by
        apply (primitiveCharacterReduction_eq_some_iff q χ R hd).mp
        simpa only [hρ] using hr
      simp only [reducedRieszMain, canonicalCharacterRieszTerm, he, hρ, R, hχτ, hτ,
        ↓reduceIte, zero_sub]
    · have hχτ : χ ≠ τ := by
        intro h
        have hh := primitiveCharacterReduction_lift q R hd
        change primitiveCharacterReduction τ = some R at hh
        rw [← h, hr] at hh
        exact hρ (Option.some.inj hh)
      simp only [reducedRieszMain, canonicalCharacterRieszTerm, he,
        show e.asRealCharacter.asComplex ≠ ρ from Ne.symm hρ, hχ, hχτ, ↓reduceIte, sub_zero]

theorem principal_character_inverse_value (q : ℕ) (a : ZMod q) (ha : IsUnit a) :
    (1 : DirichletCharacter ℂ q) a⁻¹ = 1 := by
  obtain ⟨u, rfl⟩ := ha
  rw [ZMod.inv_coe_unit]
  exact MulChar.one_apply_coe _

theorem rieszCharacterMainSum_no_exception (q : ℕ) [NeZero q] (a : ZMod q)
    (ha : IsUnit a) (X : ℝ) (he : actualLocalZero q = none) :
    (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * reducedRieszMain q (primitiveCharacterReduction χ) X) =
      (X / 2 : ℝ) := by
  classical
  simp_rw [reducedRieszMain_no_exception q _ X he]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    principal_character_inverse_value q a ha, one_mul]

theorem rieszCharacterMainSum_exception (q : ℕ) [NeZero q] (a : ZMod q)
    (ha : IsUnit a) (X : ℝ) (e : PrimitiveRealZero) (he : actualLocalZero q = some e) :
    let hd := (actualLocalZero_spec q e he).1
    let τ := DirichletCharacter.changeLevel hd e.asRealCharacter.asComplex.character
    (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * reducedRieszMain q (primitiveCharacterReduction χ) X) =
      (X / 2 : ℝ) - τ a⁻¹ * rieszContourWeight X (e.beta : ℂ) := by
  classical
  dsimp only
  simp_rw [reducedRieszMain_exception q _ X e he]
  simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, principal_character_inverse_value q a ha, one_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszCanonicalResidueMain.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter
open scoped BigOperators

theorem real_zero_lift_inverse_nat (e : PrimitiveRealZero) (q a : ℕ) [NeZero q]
    (hd : e.modulus ∣ q) (ha : a.Coprime q) :
    (DirichletCharacter.changeLevel hd e.asRealCharacter.asComplex.character) (a : ZMod q)⁻¹ =
      (e.character (a : ZMod e.modulus) : ℂ) := by
  let τ := DirichletCharacter.changeLevel hd e.asRealCharacter.asComplex.character
  have hself : τ⁻¹ = τ := e.asRealCharacter.lift_inverse_eq hd
  have hi : τ (a : ZMod q)⁻¹ = τ (a : ZMod q) := by
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a q).mpr ha
    have hh := congrArg (fun χ : DirichletCharacter ℂ q => χ (u : ZMod q)) hself
    rw [MulChar.inv_apply, Ring.inverse_unit] at hh
    rw [← hu, ZMod.inv_coe_unit]
    exact hh
  change τ (a : ZMod q)⁻¹ = _
  rw [hi]
  have hr := primitiveCharacterReduction_lift q e.asRealCharacter.asComplex hd
  exact primitiveReduction_agrees τ e.asRealCharacter.asComplex hr a ha

theorem rieszCharacterMainSum_canonical (q a : ℕ) [NeZero q] (ha : a.Coprime q) (X : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ *
      reducedRieszMain q (primitiveCharacterReduction χ) X) =
      (X / 2 : ℝ) - (pageCoefficient (actualLocalZero q) a : ℂ) *
        rieszContourWeight X (pageBeta (actualLocalZero q) : ℂ) := by
  have hua := (ZMod.isUnit_iff_coprime a q).mpr ha
  cases he : actualLocalZero q with
  | none =>
    rw [rieszCharacterMainSum_no_exception q _ hua X he]
    simp [pageCoefficient]
  | some e =>
    rw [rieszCharacterMainSum_exception q _ hua X e he]
    rw [real_zero_lift_inverse_nat e q a (actualLocalZero_spec q e he).1 ha]
    rfl

theorem canonical_riesz_residue_decay : ∃ d : ℝ, 0 < d ∧
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 1 ≤ q →
      (q : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∀ [NeZero q] (a : ℕ), a.Coprime q →
        ‖rieszResidueMean q (a : ZMod q) X - (q.totient : ℂ)⁻¹ *
            ((X / 2 : ℝ) - (pageCoefficient (actualLocalZero q) a : ℂ) *
              rieszContourWeight X (pageBeta (actualLocalZero q) : ℂ))‖ ≤
          4 * X * Real.exp (-d * Real.sqrt (Real.log X)) := by
  obtain ⟨d, hd, h⟩ := rieszResidueMean_reduced_error
  refine ⟨d, hd, ?_⟩
  filter_upwards [h] with X hX
  intro q hq hqX inst a ha
  have hh := hX q hq hqX (a : ZMod q) ((ZMod.isUnit_iff_coprime a q).mpr ha)
  rwa [rieszCharacterMainSum_canonical q a ha X] at hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothActualZeroSum.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter Finset
open scoped Topology BigOperators Classical

theorem smoothZeroTerm_summable_of_multiplicity {Z : ∀ χ, ComplexZeroEnumeration χ}
    (χ : PrimitiveComplexCharacter) (hZ : (Z χ).RespectsMultiplicity)
    (X : ℝ) (hX : 2 ≤ X) : Summable (fun i => ‖smoothZeroTerm Z χ X i‖) := by
  obtain ⟨C, hC, hM⟩ := primeMeanMellin_decay
  let D : ℝ := 32 / Real.log (14 / 13)
  have hD : 0 ≤ D := le_of_lt (div_pos (by norm_num) (Real.log_pos (by norm_num)))
  have hq : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
  have hcount (S : Finset ℕ) (T : ℝ) (hT : 0 ≤ T) :
      ((S.filter (fun i => |((Z χ).zeros i).im| ≤ T)).card : ℝ) ≤
        D * (T + 1) * Real.log ((χ.modulus : ℝ) * (T + 2)) := by
    have hsub : (S.filter fun i => |((Z χ).zeros i).im| ≤ T) ⊆ (Z χ).heightIndices T := by
      intro i hi
      exact ((Z χ).mem_heightIndices T i).mpr (mem_filter.mp hi).2
    calc
      _ ≤ ((Z χ).count 0 T : ℝ) := by
        rw [(Z χ).count_zero_eq_card]
        exact_mod_cast card_le_card hsub
      _ ≤ _ := (Z χ).count_bound_of_multiplicity hZ T hT
  apply summable_of_sum_le (fun i => norm_nonneg _)
    (c := (X * C) * (2 * (2 * D * (Real.log χ.modulus + 3)) ^ 2))
  intro S
  have hh := finite_high_zero_tail_bound S (fun i => |((Z χ).zeros i).im|)
    (χ.modulus : ℝ) D 0 hq hD le_rfl (fun _ _ => abs_nonneg _) (hcount S)
  simp only [add_zero, Real.log_one, mul_zero, Real.exp_zero, mul_one] at hh
  calc
    _ ≤ ∑ i ∈ S, (X * C) * Real.exp (-8 * Real.log (1 + |((Z χ).zeros i).im|)) :=
      sum_le_sum (fun i _ => smoothZeroTerm_bound_of_mellin C hM χ X (by linarith) i)
    _ = (X * C) * ∑ i ∈ S, Real.exp (-8 * Real.log (1 + |((Z χ).zeros i).im|)) :=
      (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

theorem smoothContourWeight_eq_zeroTerm (Z : ∀ χ, ComplexZeroEnumeration χ)
    (χ : PrimitiveComplexCharacter) (X : ℝ) (hX : 0 < X) (i : ℕ) :
    smoothContourWeight X ((Z χ).zeros i) = smoothZeroTerm Z χ X i := by
  rw [smoothContourWeight, smoothZeroTerm, Complex.cpow_def_of_ne_zero (by exact_mod_cast hX.ne')]
  rw [← Complex.ofReal_log hX.le]
  congr 2
  ring

theorem smoothActualZeroSum_tendsto (e : ∀ χ, ℕ ≃ CharacterZeroCopy χ)
    (χ : PrimitiveComplexCharacter) (X : ℝ) (hX : 2 ≤ X) :
    Tendsto (fun T : ℝ => ∑ z ∈ criticalZerosUpTo χ T,
      (analyticOrderNatAt χ.L z : ℂ) * smoothContourWeight X z) atTop
      (𝓝 (∑' i, smoothZeroTerm (fun ψ => characterZeroEnumeration ψ (e ψ)) χ X i)) := by
  let Z := fun ψ => characterZeroEnumeration ψ (e ψ)
  have hs := (smoothZeroTerm_summable_of_multiplicity (Z := Z) χ
    (characterZeroEnumeration_respectsMultiplicity χ (e χ)) X hX).of_norm
  have ht := (Z χ).tendsto_height_sum (fun i => smoothZeroTerm Z χ X i) hs
  convert ht using 1
  funext T
  rw [characterZeroEnumeration_height_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact smoothContourWeight_eq_zeroTerm Z χ X (by linarith) i

end Ostmann

end OAI

end
