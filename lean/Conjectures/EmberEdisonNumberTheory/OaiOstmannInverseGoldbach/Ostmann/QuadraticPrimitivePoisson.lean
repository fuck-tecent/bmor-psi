import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothTruncatedContour
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ReciprocalPolynomialFactor
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.OuterKernelFamily
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticFrequencyAggregation
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticLogFourierEnvelope
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticFrequencyCutoff
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveWeight
import Mathlib.Algebra.BigOperators.Intervals
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DivisorFrequencyExpansion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CosecantRowSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SelectedAnchorBudget
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticKernelCount
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSieveDuality
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.AveragedArithmeticTransfer

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticProgressionPhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

theorem quadratic_progression_weight_argument (q s v a j : ℕ) (R : ℝ)
    (hq : 0 < q) (hs : 0 < s) (hv : 0 < v) (hR : 0 < R) :
    (s : ℝ) * v * ((a + q * j : ℕ) : ℝ) ^ 2 / (R * q) =
      (((j : ℝ) + (a : ℝ) / q) / Real.sqrt (R / ((s : ℝ) * v * q))) ^ 2 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  rw [div_pow, Real.sq_sqrt (by positivity)]
  push_cast
  field_simp
  ring

theorem quadratic_progression_phase (q s v a j : ℕ) (θ : ℝ) (hq : 0 < q) :
    realAdditivePhase (θ * s * v * ((a + q * j : ℕ) : ℝ) ^ 2 / q) =
      realAdditivePhase (θ * s * v * (a : ℝ) ^ 2 / q) *
        realQuadraticPhase (((s * v * q : ℕ) : ℝ) * θ) (2 * θ * s * v * a) j := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [realQuadraticPhase, ← realAdditivePhase_add]
  congr 1
  push_cast
  field_simp
  ring

theorem quadraticResidueWave_progression (q s v a j : ℕ) (θ R : ℝ)
    (Φ : 𝓢(ℝ, ℂ)) (hq : 0 < q) (hs : 0 < s) (hv : 0 < v) (hR : 0 < R) :
    quadraticResidueWave (q := q) θ Φ R s v (a + q * j) =
      realAdditivePhase (θ * s * v * (a : ℝ) ^ 2 / q) *
        (Φ ((((j : ℝ) + (a : ℝ) / q) / Real.sqrt (R / ((s : ℝ) * v * q))) ^ 2) *
          realQuadraticPhase (((s * v * q : ℕ) : ℝ) * θ) (2 * θ * s * v * a) j) := by
  rw [quadraticResidueWave, quadratic_progression_weight_argument q s v a j R hq hs hv hR,
    quadratic_progression_phase q s v a j θ hq]
  ring

theorem quadratic_progression_sum_norm (q s v a N : ℕ) (θ R : ℝ)
    (Φ : 𝓢(ℝ, ℂ)) (hq : 0 < q) (hs : 0 < s) (hv : 0 < v) (hR : 0 < R) :
    ‖∑ j ∈ Finset.range N, quadraticResidueWave (q := q) θ Φ R s v (a + q * j)‖ =
      ‖∑ j ∈ Finset.range N,
        Φ ((((j : ℝ) + (a : ℝ) / q) / Real.sqrt (R / ((s : ℝ) * v * q))) ^ 2) *
          realQuadraticPhase (((s * v * q : ℕ) : ℝ) * θ) (2 * θ * s * v * a) j‖ := by
  simp_rw [quadraticResidueWave_progression q s v a _ θ R Φ hq hs hv hR]
  rw [← Finset.mul_sum, norm_mul, norm_realAdditivePhase, one_mul]

theorem quadratic_progression_weight_variation (q s v a N : ℕ) (R C : ℝ)
    (Φ : 𝓢(ℝ, ℂ)) (hq : 0 < q) (hs : 0 < s) (hv : 0 < v) (hR : 0 < R)
    (hN : (N : ℝ) ≤ C * Real.sqrt (R / ((s : ℝ) * v * q))) :
    discreteVariation (fun j : ℕ =>
      Φ ((((j : ℝ) + (a : ℝ) / q) / Real.sqrt (R / ((s : ℝ) * v * q))) ^ 2)) N ≤
      SchwartzMap.seminorm ℝ 0 0 (quadraticSchwartzWeight Φ) +
        SchwartzMap.seminorm ℝ 0 1 (quadraticSchwartzWeight Φ) * C := by
  apply quadratic_schwartz_rescaled_variation
  · have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    have hsR : (0 : ℝ) < s := by exact_mod_cast hs
    have hvR : (0 : ℝ) < v := by exact_mod_cast hv
    exact Real.sqrt_pos.mpr (by positivity)
  · exact hN

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticProgressionExtraction.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap

theorem quadratic_cutoff_scale (q s v : ℕ) (R B : ℝ)
    (hq : 0 < q) (hs : 0 < s) (hv : 0 < v) (hR : 0 < R) (hB : 0 ≤ B) :
    Real.sqrt (B ^ 2 * R * q / ((s : ℝ) * v)) =
      B * q * Real.sqrt (R / ((s : ℝ) * v * q)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem quadratic_normalizer_progression_scale (q s v : ℕ) (R : ℝ)
    (hq : 0 < q) (hs : 0 < s) (hv : 0 < v) (hR : 0 < R) :
    Real.sqrt (R * q / ((s : ℝ) * v)) =
      q * Real.sqrt (R / ((s : ℝ) * v * q)) := by
  simpa using quadratic_cutoff_scale q s v R 1 hq hs hv hR zero_le_one


theorem positiveQuadraticSum_large_progression {q : ℕ} [NeZero q]
    (g : ZMod q → ℂ) (hg : ∀ x, ¬IsUnit x → g x = 0)
    (henergy : (∑ x : ZMod q, ‖g x‖ ^ 2) ≤ q)
    (a : ZMod q) (h₀ s v : ℕ) (θ R B A : ℝ) (Φ : 𝓢(ℝ, ℂ))
    (hs : 0 < s) (hv : 0 < v) (hR : 0 < R) (hB : 3 ≤ B)
    (hY : 1 ≤ Real.sqrt (R / ((s : ℝ) * v * q))) (hA : 0 ≤ A)
    (hΦ : ∀ x : ℝ, B ^ 2 < x → Φ x = 0)
    (hlarge : (Real.sqrt ((2 : ℝ) ^ (q.primeFactors.card + 1)) * q) * A <
      Real.sqrt (R * q / ((s : ℝ) * v)) *
        ‖positiveQuadraticSum g a ((h₀ : ℝ) + θ) Φ R v s‖) :
    ∃ r : ℕ, 0 < r ∧ r ≤ q ∧
      let N := (⌊B * q * Real.sqrt (R / ((s : ℝ) * v * q))⌋₊ + q - r) / q
      Real.sqrt (R / ((s : ℝ) * v * q)) ≤ (N : ℝ) ∧
      (N : ℝ) ≤ (B + 1) * Real.sqrt (R / ((s : ℝ) * v * q)) ∧
      A < ‖∑ j ∈ Finset.range N,
        Φ ((((j : ℝ) + (r : ℝ) / q) / Real.sqrt (R / ((s : ℝ) * v * q))) ^ 2) *
          realQuadraticPhase (((s * v * q : ℕ) : ℝ) * θ) (2 * θ * s * v * r) j‖ := by
  have hq := NeZero.pos q
  rw [positiveQuadraticSum_eq_cutoff g a _ Φ R v (B ^ 2) s s hR
    (by exact_mod_cast hv) hs le_rfl hΦ] at hlarge
  rw [quadraticCompactCutoff, quadratic_cutoff_scale q s v R B hq hs hv hR (by linarith)] at hlarge
  obtain ⟨r, hr⟩ := quadraticDensitySum_large_residue g hg henergy _ a h₀ s v θ R A Φ
    hs hv hR hA hlarge
  obtain ⟨r₀, hr₀, hrq, hrval⟩ := exists_positive_residue_representative r
  refine ⟨r₀, hr₀, hrq, ?_⟩
  dsimp only
  obtain ⟨hNlo, hNhi⟩ := positive_progression_length_bounds q r₀ B _ hq hr₀ hrq hB hY
  refine ⟨hNlo, hNhi, ?_⟩
  rw [← hrval, sum_positive_zmod_progression r₀ _ hr₀ hrq,
    quadratic_progression_sum_norm q s v r₀ _ θ R Φ hq hs hv hR] at hr
  exact hr

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticHalfReflection.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped SchwartzMap FourierTransform

noncomputable def quadraticHalfReflection (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (-1 / 2 : ℝ) (by norm_num))) f

 theorem quadraticHalfReflection_apply (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    quadraticHalfReflection f x = f (-x / 2) := by
  have harg : x * (-1 / 2 : ℝ) = -x / 2 := by ring
  change f (x * (-1 / 2 : ℝ)) = f (-x / 2)
  rw [harg]

 theorem quadratic_half_reflection_fourier (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    𝓕 (quadraticHalfReflection f) u = 2 * 𝓕 f (-2 * u) := by
  let G := fun x : ℝ => realAdditivePhase (2 * x * u) * f x
  have hpoint1 : ∀ x : ℝ,
      realAdditivePhase (-(x * u)) * (quadraticHalfReflection f) x =
        G (x * (-1 / 2 : ℝ)) := by
    intro x
    rw [quadraticHalfReflection_apply]
    dsimp only [G]
    have hphase : -(x * u) = 2 * (x * (-1 / 2 : ℝ)) * u := by ring
    have harg : -x / 2 = x * (-1 / 2 : ℝ) := by ring
    rw [hphase, harg]
  have hfun1 : (fun x : ℝ => realAdditivePhase (-(x * u)) * (quadraticHalfReflection f) x) =
      (fun x : ℝ => G (x * (-1 / 2 : ℝ))) := funext hpoint1
  have hint1 : (∫ x : ℝ, realAdditivePhase (-(x * u)) * (quadraticHalfReflection f) x) =
      ∫ x : ℝ, G (x * (-1 / 2 : ℝ)) := by
    rw [hfun1]
  have hscale : |(-1 / 2 : ℝ)⁻¹| = 2 := by norm_num
  have ht0 := Measure.integral_comp_mul_right G (-1 / 2 : ℝ)
  rw [hscale] at ht0
  have ht : (∫ x : ℝ, G (x * (-1 / 2 : ℝ))) = (2 : ℝ) • ∫ x : ℝ, G x := ht0
  have hpoint2 : ∀ x : ℝ, G x = realAdditivePhase (-(x * (-2 * u))) * f x := by
    intro x
    dsimp only [G]
    have hphase : 2 * x * u = -(x * (-2 * u)) := by ring
    rw [hphase]
  have hfun2 : (fun x : ℝ => G x) =
      (fun x : ℝ => realAdditivePhase (-(x * (-2 * u))) * f x) := funext hpoint2
  have hint2 : (∫ x : ℝ, G x) =
      ∫ x : ℝ, realAdditivePhase (-(x * (-2 * u))) * f x := by
    rw [hfun2]
  have hsmul : ∀ z : ℂ, (2 : ℝ) • z = 2 * z := by
    intro z
    simpa only [Complex.real_smul, Complex.ofReal_ofNat]
  calc
    𝓕 (quadraticHalfReflection f) u
      = ∫ x : ℝ, realAdditivePhase (-(x * u)) * (quadraticHalfReflection f) x :=
        quadratic_fourier_phase_integral (quadraticHalfReflection f) u
    _ = ∫ x : ℝ, G (x * (-1 / 2 : ℝ)) := hint1
    _ = (2 : ℝ) • ∫ x : ℝ, G x := ht
    _ = 2 * ∫ x : ℝ, G x := hsmul (∫ x : ℝ, G x)
    _ = 2 * ∫ x : ℝ, realAdditivePhase (-(x * (-2 * u))) * f x := by rw [hint2]
    _ = 2 * 𝓕 f (-2 * u) := congrArg (fun z : ℂ => 2 * z) (quadratic_fourier_phase_integral f (-2 * u)).symm

 theorem quadratic_half_reflection_fourier_norm (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    ‖𝓕 (quadraticHalfReflection f) u‖ = 2 * ‖𝓕 f (-2 * u)‖ := by
  rw [quadratic_half_reflection_fourier, norm_mul]
  norm_num

 theorem quadraticFourierEnvelope_half_reflection (u : ℝ) :
    quadraticFourierEnvelope (-2 * u) ≤ quadraticFourierEnvelope u := by
  apply Real.rpow_le_rpow_of_nonpos (by positivity)
  · rw [norm_mul]
    norm_num [Real.norm_eq_abs]
    linarith [abs_nonneg u]
  · norm_num

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticHybridPoisson.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators FourierTransform SchwartzMap

noncomputable def quadraticLatticeTail (ψ : 𝓢(ℝ, ℂ)) (Y : ℝ) : ℂ :=
  ∑' n : ℤ, if n = 0 then 0 else ψ ((n : ℝ) * Y)

noncomputable def quadraticLatticeWindow (ψ : 𝓢(ℝ, ℂ)) (Y : ℝ) (L : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(L : ℤ)) L, if n = 0 then 0 else ψ ((n : ℝ) * Y)

noncomputable def quadraticLatticeOuter (ψ : 𝓢(ℝ, ℂ)) (Y : ℝ) (L : ℕ) : ℂ :=
  ∑' n : ℤ, if L < n.natAbs then ψ ((n : ℝ) * Y) else 0

 theorem quadraticLatticeTail_window (ψ : 𝓢(ℝ, ℂ)) {Y : ℝ} (hY : 0 < Y) (L : ℕ) :
    quadraticLatticeTail ψ Y = quadraticLatticeWindow ψ Y L + quadraticLatticeOuter ψ Y L :=
  quadratic_frequency_window ψ hY L

 theorem quadraticLatticeTail_poisson (ψ : 𝓢(ℝ, ℂ)) {X d : ℝ}
    (hX : 0 < X) (hd : 0 < d) :
    ((X / d : ℝ) : ℂ) * quadraticLatticeTail (𝓕 ψ) (X / d) =
      ψ 0 + quadraticLatticeTail ψ (d / X) - ((X / d : ℝ) : ℂ) * 𝓕 ψ 0 := by
  have hsplit (f : 𝓢(ℝ, ℂ)) (Y : ℝ) (hY : 0 < Y) :
      (∑' n : ℤ, f ((n : ℝ) * Y)) = f 0 + quadraticLatticeTail f Y := by
    have hs : Summable (fun n : ℤ => f ((n : ℝ) * Y)) := by
      apply Summable.of_norm
      simpa only [div_inv_eq_mul] using quadratic_scaled_summable f (inv_pos.mpr hY)
    simpa only [Int.cast_zero, zero_mul, quadraticLatticeTail] using hs.tsum_eq_add_tsum_ite 0
  have hp := quadratic_scaled_poisson ψ (div_pos hX hd)
  simp only [div_div_eq_mul_div, mul_div_assoc] at hp
  have hp' : (∑' n : ℤ, ψ ((n : ℝ) * (d / X))) =
      ((X / d : ℝ) : ℂ) * ∑' n : ℤ, 𝓕 ψ ((n : ℝ) * (X / d)) := by
    simpa only [mul_div_assoc] using hp
  rw [hsplit ψ (d / X) (div_pos hd hX), hsplit (𝓕 ψ) (X / d) (div_pos hX hd)] at hp'
  linear_combination -hp'

 theorem quadraticCoprimeRemainder_tail {q : ℕ} (ψ : 𝓢(ℝ, ℂ)) (X : ℝ) :
    quadraticCoprimeRemainder q ψ X =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ) *
        quadraticLatticeTail (𝓕 ψ) (X / d) := by
  unfold quadraticCoprimeRemainder quadraticLatticeTail
  simp only [mul_div_assoc]

 theorem quadraticCoprimeRemainder_hybrid {q : ℕ} (ψ : 𝓢(ℝ, ℂ))
    {X U V : ℝ} (hX : 0 < X) (_hUV : U ≤ V) (L : ℕ) :
    quadraticCoprimeRemainder q ψ X =
      ∑ d ∈ q.divisors,
        if (d : ℝ) ≤ U then
          (ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ) * quadraticLatticeTail (𝓕 ψ) (X / d)
        else if (d : ℝ) ≤ V then
          (ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ) *
            (quadraticLatticeWindow (𝓕 ψ) (X / d) L + quadraticLatticeOuter (𝓕 ψ) (X / d) L)
        else (ArithmeticFunction.moebius d : ℂ) *
          (ψ 0 + quadraticLatticeTail ψ (d / X) - ((X / d : ℝ) : ℂ) * 𝓕 ψ 0) := by
  rw [quadraticCoprimeRemainder_tail]
  apply Finset.sum_congr rfl
  intro d hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  by_cases hdu : (d : ℝ) ≤ U
  · rw [ite_eq_left hdu]
  · rw [ite_eq_right hdu]
    by_cases hdv : (d : ℝ) ≤ V
    · rw [ite_eq_left hdv, quadraticLatticeTail_window (𝓕 ψ) (div_pos hX hdR) L]
    · rw [ite_eq_right hdv, mul_assoc, quadraticLatticeTail_poisson ψ hX hdR]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmallDivisorTail.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators FourierTransform SchwartzMap

theorem quadratic_low_divisor_card (q : ℕ) {U : ℝ} (hU : 0 ≤ U) :
    (((q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ U)).card : ℝ)) ≤ U := by
  have hc : (q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ U)).card ≤ ⌊U⌋₊ := by
    calc
      _ ≤ (Finset.Icc 1 ⌊U⌋₊).card := by
        apply Finset.card_le_card
        intro d hd
        obtain ⟨hd, hbound⟩ := Finset.mem_filter.mp hd
        exact Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_floor hbound⟩
      _ = _ := by simp
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hU)

 theorem quadratic_small_divisor_tail (ψ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, ∀ X U : ℝ, 0 < X → 0 < U →
      ‖∑ d ∈ q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ U),
        (ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ) *
          quadraticLatticeTail (𝓕 ψ) (X / d)‖ ≤ C * U * (U / X) ^ (A + 1) := by
  obtain ⟨C, hC, hc⟩ := quadratic_schwartz_nonzero_lattice (𝓕 ψ) A
  refine ⟨C, hC, ?_⟩
  intro q X U hX hU
  have hterm (d : ℕ) (hd : d ∈ q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ U)) :
      ‖(ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ) *
        quadraticLatticeTail (𝓕 ψ) (X / d)‖ ≤ C * (U / X) ^ (A + 1) := by
    obtain ⟨hd, hdU⟩ := Finset.mem_filter.mp hd
    have hdR : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hxd : 0 < X / d := div_pos hX hdR
    have hs : Summable (fun n : ℤ => ‖(𝓕 ψ) ((n : ℝ) * (X / d))‖) := by
      simpa only [div_inv_eq_mul] using quadratic_scaled_summable (𝓕 ψ) (inv_pos.mpr hxd)
    have hs' : Summable (fun n : ℤ => ‖if n = 0 then 0 else (𝓕 ψ) ((n : ℝ) * (X / d))‖) := by
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
      intro n
      split_ifs <;> simp
    have ht : ‖quadraticLatticeTail (𝓕 ψ) (X / d)‖ ≤ C / (X / d) ^ (A + 2) := by
      apply (norm_tsum_le_tsum_norm hs').trans
      simpa only [apply_ite, norm_zero] using hc (X / d) hxd
    have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxd]
    calc
      _ ≤ 1 * (X / d) * (C / (X / d) ^ (A + 2)) := by gcongr
      _ = C * ((d : ℝ) / X) ^ (A + 1) := by
        rw [div_pow, div_pow]
        simp only [pow_add, pow_one, pow_two]
        field_simp
      _ ≤ C * (U / X) ^ (A + 1) := by gcongr
  calc
    _ ≤ ∑ d ∈ q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ U),
        ‖(ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ) *
          quadraticLatticeTail (𝓕 ψ) (X / d)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ U), C * (U / X) ^ (A + 1) :=
      Finset.sum_le_sum hterm
    _ = (((q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ U)).card : ℝ)) *
        (C * (U / X) ^ (A + 1)) := by simp
    _ ≤ U * (C * (U / X) ^ (A + 1)) :=
      mul_le_mul_of_nonneg_right (quadratic_low_divisor_card q hU.le) (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticInverseSquareTail.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators

 theorem quadratic_inverse_square_tail (S : Finset ℕ) {V : ℝ} (hV : 0 < V)
    (hS : ∀ d ∈ S, V < (d : ℝ)) :
    (∑ d ∈ S, 1 / (d : ℝ) ^ 2) ≤ 2 / V := by
  by_cases hs : S.Nonempty
  · let M : ℕ := ⌊V⌋₊ + 1
    let B : ℕ := S.sup id
    have hM : 0 < M := by dsimp [M]; omega
    have hMV : V < (M : ℝ) := by simpa only [M, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one V
    have hMd : ∀ d ∈ S, M ≤ d := by
      intro d hd
      by_contra hn
      have hdF : d ≤ ⌊V⌋₊ := by dsimp [M] at hn; omega
      have hle := (Nat.cast_le.mpr hdF).trans (Nat.floor_le hV.le)
      exact (not_lt_of_ge hle) (hS d hd)
    have hMB : M ≤ B + 1 := by
      obtain ⟨d, hd⟩ := hs
      have hdb : d ≤ B := Finset.le_sup (f := id) hd
      exact (hMd d hd).trans (by omega)
    have hsub : S ⊆ Finset.Ico M (B + 1) := by
      intro d hd
      exact Finset.mem_Ico.mpr ⟨hMd d hd, Nat.lt_succ_of_le (Finset.le_sup (f := id) hd)⟩
    have hpoint (d : ℕ) (hd : d ∈ Finset.Ico M (B + 1)) :
        1 / (d : ℝ) ^ 2 ≤ 2 / (d : ℝ) - 2 / ((d : ℝ) + 1) := by
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hM.trans_le (Finset.mem_Ico.mp hd).1
      have hd0 : (0 : ℝ) < d := by linarith
      have hid : 2 / (d : ℝ) - 2 / ((d : ℝ) + 1) = 2 / ((d : ℝ) * (d + 1)) := by
        field_simp
        ring
      rw [hid]
      apply (div_le_div_iff₀ (sq_pos_of_pos hd0) (mul_pos hd0 (by linarith))).mpr
      nlinarith
    calc
      _ ≤ ∑ d ∈ Finset.Ico M (B + 1), 1 / (d : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _ ≤ ∑ d ∈ Finset.Ico M (B + 1), (2 / (d : ℝ) - 2 / ((d : ℝ) + 1)) :=
        Finset.sum_le_sum hpoint
      _ = 2 / (M : ℝ) - 2 / ((B : ℝ) + 1) := by
        have hh := Finset.sum_Ico_sub (f := fun n : ℕ => -(2 / (n : ℝ))) hMB
        simpa only [Nat.cast_add, Nat.cast_one, sub_neg_eq_add, neg_add_eq_sub] using hh
      _ ≤ 2 / (M : ℝ) := sub_le_self _ (by positivity)
      _ ≤ 2 / V := div_le_div_of_nonneg_left (by norm_num) hV hMV.le
  · simp only [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
    positivity

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticLargeDivisorTail.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators SchwartzMap

 theorem quadratic_large_divisor_tail (ψ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, ∀ X V : ℝ, 0 < X → 0 < V →
      ‖∑ d ∈ q.divisors.filter (fun d : ℕ => V < (d : ℝ)),
        (ArithmeticFunction.moebius d : ℂ) * quadraticLatticeTail ψ (d / X)‖ ≤
        C * X * (X / V) ^ (A + 1) := by
  obtain ⟨C, hC, hc⟩ := quadratic_schwartz_nonzero_lattice ψ A
  refine ⟨2 * C, mul_nonneg (by norm_num) hC, ?_⟩
  intro q X V hX hV
  have hterm (d : ℕ) (hd : d ∈ q.divisors.filter (fun d : ℕ => V < (d : ℝ))) :
      ‖(ArithmeticFunction.moebius d : ℂ) * quadraticLatticeTail ψ (d / X)‖ ≤
        (C * X ^ (A + 2) / V ^ A) * (1 / (d : ℝ) ^ 2) := by
    obtain ⟨hd, hdV⟩ := Finset.mem_filter.mp hd
    have hdR : (0 : ℝ) < d := hV.trans hdV
    have hdx : 0 < (d : ℝ) / X := div_pos hdR hX
    have hs : Summable (fun n : ℤ => ‖ψ ((n : ℝ) * (d / X))‖) := by
      simpa only [div_inv_eq_mul] using quadratic_scaled_summable ψ (inv_pos.mpr hdx)
    have hs' : Summable (fun n : ℤ => ‖if n = 0 then 0 else ψ ((n : ℝ) * (d / X))‖) := by
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hs
      intro n
      split_ifs <;> simp
    have ht : ‖quadraticLatticeTail ψ (d / X)‖ ≤ C / ((d : ℝ) / X) ^ (A + 2) := by
      apply (norm_tsum_le_tsum_norm hs').trans
      simpa only [apply_ite, norm_zero] using hc (d / X) hdx
    have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    rw [norm_mul]
    calc
      _ ≤ 1 * (C / ((d : ℝ) / X) ^ (A + 2)) := by gcongr
      _ = (C * X ^ (A + 2) / (d : ℝ) ^ A) * (1 / (d : ℝ) ^ 2) := by
        rw [div_pow, pow_add]
        field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hV A)
          (pow_le_pow_left₀ hV.le hdV.le A)
  calc
    _ ≤ ∑ d ∈ q.divisors.filter (fun d : ℕ => V < (d : ℝ)),
        ‖(ArithmeticFunction.moebius d : ℂ) * quadraticLatticeTail ψ (d / X)‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ q.divisors.filter (fun d : ℕ => V < (d : ℝ)),
        (C * X ^ (A + 2) / V ^ A) * (1 / (d : ℝ) ^ 2) := Finset.sum_le_sum hterm
    _ = (C * X ^ (A + 2) / V ^ A) *
        ∑ d ∈ q.divisors.filter (fun d : ℕ => V < (d : ℝ)), 1 / (d : ℝ) ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ (C * X ^ (A + 2) / V ^ A) * (2 / V) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact quadratic_inverse_square_tail _ hV (fun d hd => (Finset.mem_filter.mp hd).2)
    _ = _ := by
      rw [div_pow]
      simp only [pow_add, pow_one, pow_two]
      field_simp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticArrayApproximation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

noncomputable def quadraticArrayStatistic (S : Finset ℕ) (M : ℕ) (F : ℕ → ℂ) : ℂ :=
  ∑ s : S, rootNormalizedCoefficient F s * (realJacobi s.val M : ℂ)

theorem rootNormalizedCoefficient_sub (F G : ℕ → ℂ) (s : ℕ) :
    rootNormalizedCoefficient F s - rootNormalizedCoefficient G s =
      rootNormalizedCoefficient (fun s => F s - G s) s := by
  simp only [rootNormalizedCoefficient, mul_sub]

theorem quadraticArrayStatistic_sub_bound (S : Finset ℕ) (M : ℕ) (F G : ℕ → ℂ)
    (δ : ℝ) (hS : ∀ s ∈ S, 0 < s)
    (hFG : ∀ s ∈ S, ‖F s - G s‖ ≤ δ) :
    ‖quadraticArrayStatistic S M F - quadraticArrayStatistic S M G‖ ≤ S.card * δ := by
  unfold quadraticArrayStatistic
  rw [← Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _s : S, δ := by
      apply Finset.sum_le_sum
      intro s _
      rw [← sub_mul, norm_mul, rootNormalizedCoefficient_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have hroot := (rootNormalizedCoefficient_norm_le (fun s => F s - G s)
        s.val (hS s.val s.property)).trans (hFG s.val s.property)
      exact (mul_le_of_le_one_right (norm_nonneg _) (realJacobi_abs_le s.val M)).trans hroot
    _ = _ := by simp

theorem quadraticArrayStatistic_grid_error (T : ℝ) (S : Finset ℕ) (M : ℕ)
    (F G : ℕ → ℂ) (hS : ∀ s ∈ S, 0 < s) (hcard : (S.card : ℝ) ≤ Real.exp (14 * T))
    (hFG : ∀ s ∈ S, ‖F s - G s‖ ≤ Real.exp (-127 * T)) :
    ‖quadraticArrayStatistic S M F - quadraticArrayStatistic S M G‖ ≤ Real.exp (-113 * T) := by
  apply (quadraticArrayStatistic_sub_bound S M F G _ hS hFG).trans
  calc
    _ ≤ Real.exp (14 * T) * Real.exp (-127 * T) :=
      mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

theorem quadraticArrayStatistic_mean_of_moment (P S : Finset ℕ) (k l : ℕ)
    {I : Type*} (F : I → ℕ → ℂ) (pick : ℕ → I) (B : ℝ)
    (hP : ∀ p ∈ P, p.Prime) (hl : 0 < l) (hB : 0 ≤ B)
    (hm : (P.card.choose k : ℝ)⁻¹ * (∑ m ∈ primeSubsetProducts P k,
      ‖quadraticArrayStatistic S m (F (pick m))‖ ^ (2 * l)) ≤ B ^ (2 * l)) :
    (P.card.choose k : ℝ)⁻¹ * (∑ m ∈ primeSubsetProducts P k,
      ‖quadraticArrayStatistic S m (F (pick m))‖) ≤ B :=
  prime_product_mean_le_of_moment P k (2 * l) _ B hP hB (by omega) hm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticMiddleFrequencyTail.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped Classical BigOperators FourierTransform SchwartzMap

 theorem quadratic_middle_frequency_tail (ψ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, ∀ X U V : ℝ, 0 < X → 0 < V → ∀ L : ℕ,
      ‖∑ d ∈ q.divisors.filter (fun d : ℕ => U < (d : ℝ) ∧ (d : ℝ) ≤ V),
        (ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ) *
          quadraticLatticeOuter (𝓕 ψ) (X / d) L‖ ≤
        C * V * (V / X) ^ (A + 1) / ((L : ℝ) + 1) ^ A := by
  obtain ⟨C, hC, hc⟩ := quadratic_schwartz_tail_norm (𝓕 ψ) A
  refine ⟨C, hC, ?_⟩
  intro q X U V hX hV L
  let S := q.divisors.filter (fun d : ℕ => U < (d : ℝ) ∧ (d : ℝ) ≤ V)
  have hcard : (S.card : ℝ) ≤ V := by
    apply le_trans _ (quadratic_low_divisor_card q hV.le)
    exact_mod_cast Finset.card_le_card (show S ⊆ q.divisors.filter (fun d : ℕ => (d : ℝ) ≤ V) from by
      intro d hd
      obtain ⟨hd, _, hbound⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨hd, hbound⟩)
  have hterm (d : ℕ) (hd : d ∈ S) :
      ‖(ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ) *
        quadraticLatticeOuter (𝓕 ψ) (X / d) L‖ ≤
        C * (V / X) ^ (A + 1) / ((L : ℝ) + 1) ^ A := by
    obtain ⟨hd, _, hdV⟩ := Finset.mem_filter.mp hd
    have hdR : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
    have hxd : 0 < X / d := div_pos hX hdR
    have ht := hc (X / d) hxd L
    have hmu : ‖(ArithmeticFunction.moebius d : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxd]
    calc
      _ ≤ 1 * (X / d) * (C / ((X / d) ^ (A + 2) * ((L : ℝ) + 1) ^ A)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hmu hxd.le) ht (norm_nonneg _) (by positivity)
      _ = C * ((d : ℝ) / X) ^ (A + 1) / ((L : ℝ) + 1) ^ A := by
        rw [div_pow, div_pow]
        simp only [pow_add, pow_one, pow_two]
        field_simp
      _ ≤ _ := by gcongr
  calc
    _ ≤ ∑ d ∈ S, ‖(ArithmeticFunction.moebius d : ℂ) * ((X / d : ℝ) : ℂ) *
        quadraticLatticeOuter (𝓕 ψ) (X / d) L‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ S, C * (V / X) ^ (A + 1) / ((L : ℝ) + 1) ^ A := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (C * (V / X) ^ (A + 1) / ((L : ℝ) + 1) ^ A) := by simp
    _ ≤ V * (C * (V / X) ^ (A + 1) / ((L : ℝ) + 1) ^ A) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticVaryingBilinear.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped Classical BigOperators SchwartzMap FourierTransform

 theorem quadratic_varying_weighted_bilinear_bound (f : ℕ → ℕ → 𝓢(ℝ, ℂ))
    (ω : ℝ → ℝ) (hω : Integrable ω) (hω₀ : ∀ u, 0 ≤ ω u) (M N₁ N₂ D : ℕ)
    (a b : ℕ → ℂ) (K₁ K₂ : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hK₁ : ∀ i ≤ Nat.log 2 N₁, 0 ≤ K₁ i)
    (hK₂ : ∀ j ≤ Nat.log 2 N₂, 0 ≤ K₂ j)
    (h₁ : ∀ i ≤ Nat.log 2 N₁, QuadraticSieveBound M (N₁ / 2 ^ i) (K₁ i))
    (h₂ : ∀ j ≤ Nat.log 2 N₂, QuadraticSieveBound M (N₂ / 2 ^ j) (K₂ j))
    (hf : ∀ d ∈ Finset.Ioc D (2 * D), ∀ m ∈ oddSquarefreeRange M,
      ∀ u : ℝ, ‖𝓕 (f d m) u‖ ≤ ω u)
    (hcost : ∀ i ≤ Nat.log 2 N₁, ∀ j ≤ Nat.log 2 N₂,
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment N₁ a) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment N₂ b) ≤ T) :
    (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticLogWeightedDivisor (f d m) N₁ N₂ d a b m‖) ≤
      (∫ u : ℝ, ω u) *
        (((Nat.log 2 N₁ + 1 : ℕ) : ℝ) * (Nat.log 2 N₂ + 1) * T) := by
  let G : ℕ → ℕ → ℝ → ℝ := fun d m u => ‖𝓕 (f d m) u‖ *
    ‖quadraticDivisorBilinear N₁ N₂ d
      (quadraticLogModulate u a) (quadraticLogModulate (-u) b) m‖
  let C : ℝ := ((Nat.log 2 N₁ + 1 : ℕ) : ℝ) * (Nat.log 2 N₂ + 1) * T
  have hI (d m : ℕ) : Integrable (G d m) := by
    simpa only [G, norm_mul] using (quadratic_log_integrand_integrable (f d m) N₁ N₂ d a b m).norm
  have hsum : Integrable (fun u : ℝ =>
      ∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M, G d m u) :=
    integrable_finsetSum _ (fun d _ => integrable_finsetSum _ (fun m _ => hI d m))
  have hbound (u : ℝ) : (∑ d ∈ Finset.Ioc D (2 * D),
      ∑ m ∈ oddSquarefreeRange M, G d m u) ≤ ω u * C := by
    calc
      _ ≤ ∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
          ω u * ‖quadraticDivisorBilinear N₁ N₂ d
            (quadraticLogModulate u a) (quadraticLogModulate (-u) b) m‖ := by
        apply Finset.sum_le_sum
        intro d hd
        apply Finset.sum_le_sum
        intro m hm
        exact mul_le_mul_of_nonneg_right (hf d hd m hm u) (norm_nonneg _)
      _ = ω u * (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
          ‖quadraticDivisorBilinear N₁ N₂ d
            (quadraticLogModulate u a) (quadraticLogModulate (-u) b) m‖) := by
        simp only [← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (quadratic_log_modulated_uniform_bound M N₁ N₂ D a b K₁ K₂ T hT
          hK₁ hK₂ h₁ h₂ hcost u) (hω₀ u)
  calc
    _ ≤ ∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M, ∫ u : ℝ, G d m u := by
      apply Finset.sum_le_sum
      intro d _
      apply Finset.sum_le_sum
      intro m _
      exact quadratic_log_weighted_norm (f d m) N₁ N₂ d a b m
    _ = ∑ d ∈ Finset.Ioc D (2 * D), ∫ u : ℝ,
        ∑ m ∈ oddSquarefreeRange M, G d m u := by
      apply Finset.sum_congr rfl
      intro d _
      exact (integral_finsetSum _ (fun m _ => hI d m)).symm
    _ = ∫ u : ℝ, ∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M, G d m u :=
      (integral_finsetSum _ (fun d _ =>
        integrable_finsetSum _ (fun m _ => hI d m))).symm
    _ ≤ ∫ u : ℝ, ω u * C :=
      integral_mono hsum (hω.mul_const C) hbound
    _ = _ := integral_mul_const C _

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticWeightedGaussBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped Classical BigOperators ComplexConjugate SchwartzMap FourierTransform

noncomputable def quadraticLogWeightedGaussDivisor (f : 𝓢(ℝ, ℂ)) (N₁ N₂ d : ℕ)
    (a b : ℕ → ℂ) (m : ℤ) : ℂ :=
  ∑ s ∈ oddSquarefreeRange N₁, ∑ t ∈ oddSquarefreeRange N₂,
    (if s.Coprime t ∧ d ∣ s * t then (1 : ℂ) else 0) *
      a s * conj (b t) * quadraticGaussMultiplier (s * t) *
      (jacobiSym m s : ℂ) * (jacobiSym m t : ℂ) * f (Real.log s + Real.log t)

 theorem quadratic_log_weighted_gauss_split (f : 𝓢(ℝ, ℂ)) (N₁ N₂ d : ℕ)
    (a b : ℕ → ℂ) (m : ℤ) :
    quadraticLogWeightedGaussDivisor f N₁ N₂ d a b m =
      quadraticLogWeightedDivisor f N₁ N₂ d (quadraticGaussLeft a) (quadraticGaussRight b) m -
      2 * quadraticLogWeightedDivisor f N₁ N₂ d
        (quadraticThreeClass (quadraticGaussLeft a))
        (quadraticThreeClass (quadraticGaussRight b)) m := by
  unfold quadraticLogWeightedGaussDivisor quadraticLogWeightedDivisor
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨_, hos, hss⟩ := Finset.mem_filter.mp hs
  obtain ⟨_, hot, hst⟩ := Finset.mem_filter.mp ht
  by_cases hc : s.Coprime t ∧ d ∣ s * t
  · rw [ite_eq_left hc, quadraticGaussMultiplier_mul hc.1 hss hst hos hot]
    simp only [quadraticGaussLeft, quadraticGaussRight, quadraticThreeClass,
      map_mul, starRingEnd_self_apply]
    by_cases hs3 : s % 4 = 3 <;> by_cases ht3 : t % 4 = 3 <;>
      simp only [hs3, ht3, and_self, and_false, false_and, ite_true, ite_false,
        map_zero, map_mul, starRingEnd_self_apply, mul_zero, zero_mul, sub_zero, one_mul] <;> ring
  · simp [hc]

 theorem quadratic_weighted_gauss_bound (f : 𝓢(ℝ, ℂ)) (M N₁ N₂ D : ℕ)
    (a b : ℕ → ℂ) (K₁ K₂ : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hK₁ : ∀ i ≤ Nat.log 2 N₁, 0 ≤ K₁ i)
    (hK₂ : ∀ j ≤ Nat.log 2 N₂, 0 ≤ K₂ j)
    (h₁ : ∀ i ≤ Nat.log 2 N₁, QuadraticSieveBound M (N₁ / 2 ^ i) (K₁ i))
    (h₂ : ∀ j ≤ Nat.log 2 N₂, QuadraticSieveBound M (N₂ / 2 ^ j) (K₂ j))
    (hcost : ∀ i ≤ Nat.log 2 N₁, ∀ j ≤ Nat.log 2 N₂,
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment N₁ a) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment N₂ b) ≤ T) :
    (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticLogWeightedGaussDivisor f N₁ N₂ d a b m‖) ≤
      3 * (∫ u : ℝ, ‖𝓕 f u‖) *
        (((Nat.log 2 N₁ + 1 : ℕ) : ℝ) * (Nat.log 2 N₂ + 1) * T) := by
  have hc₁ : ∀ i ≤ Nat.log 2 N₁, ∀ j ≤ Nat.log 2 N₂,
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment N₁ (quadraticGaussLeft a)) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment N₂ (quadraticGaussRight b)) ≤ T := by
    simpa only [quadraticDivisorMoment_gaussLeft, quadraticDivisorMoment_gaussRight] using hcost
  have hc₂ : ∀ i ≤ Nat.log 2 N₁, ∀ j ≤ Nat.log 2 N₂,
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment N₁
        (quadraticThreeClass (quadraticGaussLeft a))) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment N₂
          (quadraticThreeClass (quadraticGaussRight b))) ≤ T := by
    intro i hi j hj hlo hhi
    apply le_trans _ (hc₁ i hi j hj hlo hhi)
    gcongr
    · have := hK₁ i hi
      positivity
    · exact quadraticDivisorMoment_threeClass _ _
    · have := hK₂ j hj
      positivity
    · exact quadraticDivisorMoment_threeClass _ _
  have hb₁ := quadratic_weighted_bilinear_bound f M N₁ N₂ D
    (quadraticGaussLeft a) (quadraticGaussRight b) K₁ K₂ T hT hK₁ hK₂ h₁ h₂ hc₁
  have hb₂ := quadratic_weighted_bilinear_bound f M N₁ N₂ D
    (quadraticThreeClass (quadraticGaussLeft a))
    (quadraticThreeClass (quadraticGaussRight b)) K₁ K₂ T hT hK₁ hK₂ h₁ h₂ hc₂
  calc
    _ ≤ ∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
        (‖quadraticLogWeightedDivisor f N₁ N₂ d (quadraticGaussLeft a) (quadraticGaussRight b) m‖ +
        2 * ‖quadraticLogWeightedDivisor f N₁ N₂ d
          (quadraticThreeClass (quadraticGaussLeft a))
          (quadraticThreeClass (quadraticGaussRight b)) m‖) := by
      apply Finset.sum_le_sum
      intro d _
      apply Finset.sum_le_sum
      intro m _
      rw [quadratic_log_weighted_gauss_split]
      exact (norm_sub_le _ _).trans (by norm_num [norm_mul])
    _ = (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
        ‖quadraticLogWeightedDivisor f N₁ N₂ d (quadraticGaussLeft a) (quadraticGaussRight b) m‖) +
        2 * (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
          ‖quadraticLogWeightedDivisor f N₁ N₂ d
          (quadraticThreeClass (quadraticGaussLeft a))
          (quadraticThreeClass (quadraticGaussRight b)) m‖) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by nlinarith [hb₁, hb₂]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticVaryingGauss.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped Classical BigOperators ComplexConjugate SchwartzMap FourierTransform

 theorem quadratic_varying_weighted_gauss_bound (f : ℕ → ℕ → 𝓢(ℝ, ℂ))
    (ω : ℝ → ℝ) (hω : Integrable ω) (hω₀ : ∀ u, 0 ≤ ω u) (M N₁ N₂ D : ℕ)
    (a b : ℕ → ℂ) (K₁ K₂ : ℕ → ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hK₁ : ∀ i ≤ Nat.log 2 N₁, 0 ≤ K₁ i)
    (hK₂ : ∀ j ≤ Nat.log 2 N₂, 0 ≤ K₂ j)
    (h₁ : ∀ i ≤ Nat.log 2 N₁, QuadraticSieveBound M (N₁ / 2 ^ i) (K₁ i))
    (h₂ : ∀ j ≤ Nat.log 2 N₂, QuadraticSieveBound M (N₂ / 2 ^ j) (K₂ j))
    (hf : ∀ d ∈ Finset.Ioc D (2 * D), ∀ m ∈ oddSquarefreeRange M,
      ∀ u : ℝ, ‖𝓕 (f d m) u‖ ≤ ω u)
    (hcost : ∀ i ≤ Nat.log 2 N₁, ∀ j ≤ Nat.log 2 N₂,
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment N₁ a) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment N₂ b) ≤ T) :
    (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
      ‖quadraticLogWeightedGaussDivisor (f d m) N₁ N₂ d a b m‖) ≤
      3 * (∫ u : ℝ, ω u) *
        (((Nat.log 2 N₁ + 1 : ℕ) : ℝ) * (Nat.log 2 N₂ + 1) * T) := by
  have hc₁ : ∀ i ≤ Nat.log 2 N₁, ∀ j ≤ Nat.log 2 N₂,
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment N₁ (quadraticGaussLeft a)) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment N₂ (quadraticGaussRight b)) ≤ T := by
    simpa only [quadraticDivisorMoment_gaussLeft, quadraticDivisorMoment_gaussRight] using hcost
  have hc₂ : ∀ i ≤ Nat.log 2 N₁, ∀ j ≤ Nat.log 2 N₂,
      D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
      Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment N₁
        (quadraticThreeClass (quadraticGaussLeft a))) *
        Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment N₂
          (quadraticThreeClass (quadraticGaussRight b))) ≤ T := by
    intro i hi j hj hlo hhi
    apply le_trans _ (hc₁ i hi j hj hlo hhi)
    gcongr
    · have := hK₁ i hi
      positivity
    · exact quadraticDivisorMoment_threeClass _ _
    · have := hK₂ j hj
      positivity
    · exact quadraticDivisorMoment_threeClass _ _
  have hb₁ := quadratic_varying_weighted_bilinear_bound f ω hω hω₀ M N₁ N₂ D
    (quadraticGaussLeft a) (quadraticGaussRight b) K₁ K₂ T hT hK₁ hK₂ h₁ h₂ hf hc₁
  have hb₂ := quadratic_varying_weighted_bilinear_bound f ω hω hω₀ M N₁ N₂ D
    (quadraticThreeClass (quadraticGaussLeft a))
    (quadraticThreeClass (quadraticGaussRight b)) K₁ K₂ T hT hK₁ hK₂ h₁ h₂ hf hc₂
  calc
    _ ≤ ∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
        (‖quadraticLogWeightedDivisor (f d m) N₁ N₂ d (quadraticGaussLeft a) (quadraticGaussRight b) m‖ +
        2 * ‖quadraticLogWeightedDivisor (f d m) N₁ N₂ d
          (quadraticThreeClass (quadraticGaussLeft a))
          (quadraticThreeClass (quadraticGaussRight b)) m‖) := by
      apply Finset.sum_le_sum
      intro d _
      apply Finset.sum_le_sum
      intro m _
      rw [quadratic_log_weighted_gauss_split]
      exact (norm_sub_le _ _).trans (by norm_num [norm_mul])
    _ = (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
        ‖quadraticLogWeightedDivisor (f d m) N₁ N₂ d (quadraticGaussLeft a) (quadraticGaussRight b) m‖) +
        2 * (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
          ‖quadraticLogWeightedDivisor (f d m) N₁ N₂ d
          (quadraticThreeClass (quadraticGaussLeft a))
          (quadraticThreeClass (quadraticGaussRight b)) m‖) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := by nlinarith [hb₁, hb₂]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticSmoothDivisor.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped Classical BigOperators ComplexConjugate SchwartzMap FourierTransform

noncomputable def quadraticSmoothDivisor (ρ : 𝓢(ℝ, ℂ)) (X : ℝ)
    (N d : ℕ) (a b : ℕ → ℂ) (m : ℤ) : ℂ :=
  ∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
    (if s.Coprime t ∧ d ∣ s * t then (1 : ℂ) else 0) *
      a s * conj (b t) * (jacobiSym m s : ℂ) * (jacobiSym m t : ℂ) *
        ρ (X / ((s : ℝ) * t))

noncomputable def quadraticSmoothGaussDivisor (ρ : 𝓢(ℝ, ℂ)) (X : ℝ)
    (N d : ℕ) (a b : ℕ → ℂ) (m : ℤ) : ℂ :=
  ∑ s ∈ oddSquarefreeRange (2 * N), ∑ t ∈ oddSquarefreeRange (2 * N),
    (if s.Coprime t ∧ d ∣ s * t then (1 : ℂ) else 0) *
      a s * conj (b t) * quadraticGaussMultiplier (s * t) *
      (jacobiSym m s : ℂ) * (jacobiSym m t : ℂ) * ρ (X / ((s : ℝ) * t))

 theorem quadratic_smooth_divisor_eq (ρ : 𝓢(ℝ, ℂ)) (X : ℝ)
    {N : ℕ} (hN : 0 < N) (d : ℕ) (a b : ℕ → ℂ) (m : ℤ)
    (ha : ∀ n < N, a n = 0) (hb : ∀ n < N, b n = 0) :
    quadraticSmoothDivisor ρ X N d a b m =
      quadraticLogWeightedDivisor (quadraticLogKernel ρ X N) (2 * N) (2 * N) d a b m := by
  unfold quadraticSmoothDivisor quadraticLogWeightedDivisor
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hsa : a s = 0
  · simp [hsa]
  by_cases htb : b t = 0
  · simp [htb]
  have hslo : N ≤ s := by
    by_contra hh
    exact hsa (ha s (by omega))
  have htlo : N ≤ t := by
    by_contra hh
    exact htb (hb t (by omega))
  have hshi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
  have hthi := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
  rw [quadratic_log_kernel_identity ρ X hN hslo hshi htlo hthi]

 theorem quadratic_smooth_gauss_divisor_eq (ρ : 𝓢(ℝ, ℂ)) (X : ℝ)
    {N : ℕ} (hN : 0 < N) (d : ℕ) (a b : ℕ → ℂ) (m : ℤ)
    (ha : ∀ n < N, a n = 0) (hb : ∀ n < N, b n = 0) :
    quadraticSmoothGaussDivisor ρ X N d a b m =
      quadraticLogWeightedGaussDivisor (quadraticLogKernel ρ X N) (2 * N) (2 * N) d a b m := by
  unfold quadraticSmoothGaussDivisor quadraticLogWeightedGaussDivisor
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hsa : a s = 0
  · simp [hsa]
  by_cases htb : b t = 0
  · simp [htb]
  have hslo : N ≤ s := by
    by_contra hh
    exact hsa (ha s (by omega))
  have htlo : N ≤ t := by
    by_contra hh
    exact htb (hb t (by omega))
  have hshi := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).2
  have hthi := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
  rw [quadratic_log_kernel_identity ρ X hN hslo hshi htlo hthi]

 theorem quadratic_smooth_divisor_bound (ρ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M N D : ℕ) (X : ℝ), 0 < N → 0 < X →
      ∀ (a b : ℕ → ℂ) (K₁ K₂ : ℕ → ℝ) (T : ℝ), 0 ≤ T →
      (∀ n < N, a n = 0) → (∀ n < N, b n = 0) →
      (∀ i ≤ Nat.log 2 (2 * N), 0 ≤ K₁ i) →
      (∀ j ≤ Nat.log 2 (2 * N), 0 ≤ K₂ j) →
      (∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound M (2 * N / 2 ^ i) (K₁ i)) →
      (∀ j ≤ Nat.log 2 (2 * N), QuadraticSieveBound M (2 * N / 2 ^ j) (K₂ j)) →
      (∀ i ≤ Nat.log 2 (2 * N), ∀ j ≤ Nat.log 2 (2 * N),
        D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
        Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment (2 * N) a) *
          Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment (2 * N) b) ≤ T) →
      (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
        ‖quadraticSmoothDivisor ρ X N d a b m‖) ≤
          C * min 1 (((N : ℝ) ^ 2 / X) ^ A) *
            ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) := by
  obtain ⟨C, hC, hc⟩ := quadratic_log_kernel_fourier_bound ρ A
  refine ⟨C, hC, ?_⟩
  intro M N D X hN hX a b K₁ K₂ T hT ha hb hK₁ hK₂ h₁ h₂ hcost
  have hcomp := quadratic_weighted_bilinear_bound (quadraticLogKernel ρ X N)
    M (2 * N) (2 * N) D a b K₁ K₂ T hT hK₁ hK₂ h₁ h₂ hcost
  simp_rw [← quadratic_smooth_divisor_eq ρ X hN _ a b _ ha hb] at hcomp
  calc
    _ ≤ (∫ u : ℝ, ‖𝓕 (quadraticLogKernel ρ X N) u‖) *
        ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) := by
      simpa only [pow_two, Nat.cast_add, Nat.cast_one] using hcomp
    _ ≤ (C * min 1 (((N : ℝ) ^ 2 / X) ^ A)) *
        ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) := by
      gcongr
      exact hc X hX N hN
    _ = _ := by ring

 theorem quadratic_smooth_gauss_divisor_bound (ρ : 𝓢(ℝ, ℂ)) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M N D : ℕ) (X : ℝ), 0 < N → 0 < X →
      ∀ (a b : ℕ → ℂ) (K₁ K₂ : ℕ → ℝ) (T : ℝ), 0 ≤ T →
      (∀ n < N, a n = 0) → (∀ n < N, b n = 0) →
      (∀ i ≤ Nat.log 2 (2 * N), 0 ≤ K₁ i) →
      (∀ j ≤ Nat.log 2 (2 * N), 0 ≤ K₂ j) →
      (∀ i ≤ Nat.log 2 (2 * N), QuadraticSieveBound M (2 * N / 2 ^ i) (K₁ i)) →
      (∀ j ≤ Nat.log 2 (2 * N), QuadraticSieveBound M (2 * N / 2 ^ j) (K₂ j)) →
      (∀ i ≤ Nat.log 2 (2 * N), ∀ j ≤ Nat.log 2 (2 * N),
        D < 4 * (2 ^ i * 2 ^ j) → 2 ^ i * 2 ^ j ≤ 2 * D →
        Real.sqrt (2 * K₁ i * (2 ^ i : ℕ) * quadraticDivisorMoment (2 * N) a) *
          Real.sqrt (2 * K₂ j * (2 ^ j : ℕ) * quadraticDivisorMoment (2 * N) b) ≤ T) →
      (∑ d ∈ Finset.Ioc D (2 * D), ∑ m ∈ oddSquarefreeRange M,
        ‖quadraticSmoothGaussDivisor ρ X N d a b m‖) ≤
          C * min 1 (((N : ℝ) ^ 2 / X) ^ A) *
            ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) := by
  obtain ⟨C, hC, hc⟩ := quadratic_log_kernel_fourier_bound ρ A
  refine ⟨3 * C, by positivity, ?_⟩
  intro M N D X hN hX a b K₁ K₂ T hT ha hb hK₁ hK₂ h₁ h₂ hcost
  have hcomp := quadratic_weighted_gauss_bound (quadraticLogKernel ρ X N)
    M (2 * N) (2 * N) D a b K₁ K₂ T hT hK₁ hK₂ h₁ h₂ hcost
  simp_rw [← quadratic_smooth_gauss_divisor_eq ρ X hN _ a b _ ha hb] at hcomp
  calc
    _ ≤ 3 * (∫ u : ℝ, ‖𝓕 (quadraticLogKernel ρ X N) u‖) *
        ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) := by
      simpa only [pow_two, Nat.cast_add, Nat.cast_one] using hcomp
    _ ≤ 3 * (C * min 1 (((N : ℝ) ^ 2 / X) ^ A)) *
        ((((Nat.log 2 (2 * N) + 1 : ℕ) : ℝ)) ^ 2 * T) := by
      gcongr
      exact hc X hX N hN
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/CommonCenterCoefficientBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem eventual_commonCenter_coefficient_budget (Cpop : ℝ) (hCpop : 500 ≤ Cpop) :
    ∀ᶠ T : ℝ in atTop, ∀ (r : ℕ) (J J₀ Z : ℝ),
      2 ≤ r → (r : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      0 < J → 0 < J₀ → 0 ≤ Z →
      Real.exp T ≤ Cpop * T * J → J * Real.exp (-T / (r - 1 : ℕ)) ≤ J₀ →
      Z ≤ Real.exp (T + 1) →
      Z ^ r * (r.factorial : ℝ) / J₀ ^ r ≤ Real.exp (3 * T) := by
  let C := Cpop * Real.exp 1
  have hC : 1 ≤ C := by
    have he : 1 ≤ Real.exp (1 : ℝ) := Real.one_le_exp (by norm_num)
    have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ Cpop by linarith)
    dsimp [C]
    linarith
  filter_upwards [eventual_repeat_power_budget C 1 hC zero_lt_one,
    eventually_ge_atTop (1 : ℝ)] with T hbudget hT r J J₀ Z hr hrU hJ hJ₀ hZ hpop hcenter hZU
  have hTpos : 0 < T := by linarith
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hprev : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ r by omega)]; norm_num
  have hprevpos : (0 : ℝ) < (r - 1 : ℕ) := by exact_mod_cast (show 0 < r - 1 by omega)
  have hK : T ^ (9999999 / 10000000 : ℝ) / 1000 ≤ T := by
    have hp : T ^ (9999999 / 10000000 : ℝ) ≤ T := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT
        (show (9999999 / 10000000 : ℝ) ≤ 1 by norm_num)
    linarith [Real.rpow_nonneg hTpos.le (9999999 / 10000000 : ℝ)]
  have hrep := hbudget r T hrU hK
  have hbase : C * T * (r : ℝ) ≤ 16 * C * T * (r : ℝ) ^ 3 := by
    have hr3 : (r : ℝ) ≤ (r : ℝ) ^ 3 := by nlinarith [sq_nonneg ((r : ℝ) - 1)]
    calc
      _ ≤ C * T * (r : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hr3 (by positivity)
      _ ≤ 16 * (C * T * (r : ℝ) ^ 3) := le_mul_of_one_le_left (by positivity) (by norm_num)
      _ = _ := by ring
  have hsmall : (C * T * (r : ℝ)) ^ r ≤ Real.exp T := by
    have hp := pow_le_pow_left₀ (by positivity) hbase r
    have hc2 : 1 ≤ C ^ 2 := by nlinarith
    have hh := mul_le_mul_of_nonneg_left hc2 (pow_nonneg (show 0 ≤ 16 * C * T * (r : ℝ) ^ 3 by positivity) r)
    norm_num only [one_mul] at hrep
    nlinarith only [hp, hh, hrep]
  let u := T / (r - 1 : ℕ)
  have hZJ : Z ≤ (C * T * Real.exp u) * J₀ := by
    have he : Real.exp u * Real.exp (-u) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hcen : J * Real.exp (-u) ≤ J₀ := by simpa only [u, neg_div] using hcenter
    calc
      Z ≤ Real.exp (T + 1) := hZU
      _ = Real.exp 1 * Real.exp T := by rw [Real.exp_add]; ring
      _ ≤ Real.exp 1 * (Cpop * T * J) := mul_le_mul_of_nonneg_left hpop (Real.exp_nonneg _)
      _ = (Real.exp 1 * (Cpop * T * J)) * (Real.exp u * Real.exp (-u)) := by rw [he, mul_one]
      _ = (C * T * Real.exp u) * (J * Real.exp (-u)) := by dsimp [C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcen (by positivity)
  have hfac : (r.factorial : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have hu : (r : ℝ) * u ≤ 2 * T := by
    dsimp [u]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hprevpos).mpr
    rw [hprev]
    have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  calc
    Z ^ r * (r.factorial : ℝ) / J₀ ^ r ≤
        ((C * T * Real.exp u) * J₀) ^ r * (r : ℝ) ^ r / J₀ ^ r := by gcongr
    _ = (C * T * (r : ℝ)) ^ r * Real.exp ((r : ℝ) * u) := by
      rw [Real.exp_nat_mul, ← mul_pow]
      field_simp
      ring
    _ ≤ Real.exp T * Real.exp (2 * T) := by gcongr
    _ = Real.exp (3 * T) := by rw [← Real.exp_add]; congr 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/KernelCountFromCenter.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter

theorem quadratic_count_scalar_budget (C F E S M g T : ℝ)
    (hC : 0 ≤ C) (hF : 0 ≤ F) (hE : 0 ≤ E) (hM : M ≤ S)
    (henergy : S * E ≤ Real.exp (3 * T)) (hgap : g⁻¹ ^ 2 ≤ Real.exp T) :
    C * F * (M + S) * E / g ^ 2 ≤ 2 * C * F * Real.exp (4 * T) := by
  calc
    _ ≤ C * F * (2 * S) * E / g ^ 2 := by gcongr; linarith
    _ = 2 * C * F * (S * E) * (g⁻¹ ^ 2) := by rw [div_eq_mul_inv, inv_pow]; ring
    _ ≤ 2 * C * F * Real.exp (3 * T) * Real.exp T := by gcongr
    _ = 2 * C * F * (Real.exp (3 * T) * Real.exp T) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2; ring

theorem eventual_kernel_count_prefactor (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ L : ℝ, T ^ (3 / 2 : ℝ) ≤ L →
      2 * C * Real.exp (4 * T) ≤ Real.exp (ε * L) := by
  let D := |Real.log (2 * C)| + 4
  have hD : 0 < D := by dsimp [D]; positivity
  have hp := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).eventually_ge_atTop (D / ε)
  filter_upwards [hp, eventually_ge_atTop (1 : ℝ)] with T hpow hT L hL
  have hTpos : 0 < T := by linarith
  have hd : D * T ≤ ε * T ^ (3 / 2 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hpow) hTpos.le
    have he : T ^ (1 / 2 : ℝ) * T = T ^ (3 / 2 : ℝ) := by
      calc
        _ = T ^ (1 / 2 : ℝ) * T ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = T ^ (1 / 2 + 1 : ℝ) := (Real.rpow_add hTpos _ _).symm
        _ = _ := by norm_num
    rw [mul_right_comm, he] at hh
    nlinarith only [hh]
  have hl : Real.log (2 * C) + 4 * T ≤ ε * L := by
    have hh := mul_le_mul_of_nonneg_left hT (abs_nonneg (Real.log (2 * C)))
    have hll := mul_le_mul_of_nonneg_left hL hε.le
    dsimp [D] at hd
    nlinarith [le_abs_self (Real.log (2 * C))]
  calc
    _ = Real.exp (Real.log (2 * C) + 4 * T) := by rw [Real.exp_add, Real.exp_log (by positivity)]
    _ ≤ _ := Real.exp_le_exp.mpr hl


theorem eventual_kernel_count_from_commonCenter (sieve : PublishedQuadraticLargeSieve)
    (Cpop : ℝ) (hCpop : 500 ≤ Cpop)
    (ε c : ℝ) (hε : 0 < ε) (hc : 0 < c) :
    ∀ᶠ T : ℝ in atTop, ∀ (L J : ℝ) (P : Finset ℕ) (r Z M : ℕ)
      (e : ℕ → ℂ) (U : Finset ℤ),
      T ^ (3 / 2 : ℝ) ≤ L → 2 ≤ r → (r : ℝ) ≤ 2 * T ^ (3 / 5 : ℝ) →
      0 < J → Real.exp T ≤ Cpop * T * J →
      J * Real.exp (-T / (r - 1 : ℕ)) ≤ P.card →
      Real.exp (3 * T / 5) ≤ P.card → (Z : ℝ) ≤ Real.exp (T + 1) →
      1 ≤ Z → 1 ≤ M → M ≤ Z ^ r → ((Z : ℝ) ^ r) ≤ Real.exp (2 * L) →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, Odd p) → (∀ p ∈ P, p ≤ Z) →
      (∀ p ∈ P, ‖e p‖ ≤ 1) → U ⊆ signedSquarefreeRange M →
      (∀ u ∈ U, c ≤ ‖quadraticPrimeMean P e u‖) →
      (U.card : ℝ) ≤ Real.exp (3 * ε * L) := by
  obtain ⟨C, hC, hbound⟩ := quadratic_biased_kernel_count sieve (ε / 2) (by positivity)
  filter_upwards [eventual_commonCenter_coefficient_budget Cpop hCpop, eventual_kernel_amplification_margin c hc,
    eventual_kernel_count_prefactor C ε hC hε] with T hcoef hmargin hpref
  intro L J P r Z M e U hL hr hrU hJ hpop hcenter hsize hZupper hZ hM hMS hS
    hP hodd hPZ he hU hbias
  have hcard : (0 : ℝ) < P.card := (Real.exp_pos _).trans_le hsize
  have hcardN : 0 < P.card := by exact_mod_cast hcard
  obtain ⟨_, hgapPos, hgap⟩ := hmargin r P.card hrU hsize
  have henergy := hcoef r J P.card Z hr hrU hJ hcard (Nat.cast_nonneg _) hpop hcenter hZupper
  have hcount := hbound P r Z M e U c hP hodd hPZ he hcardN (by omega) hZ hM hc.le hgapPos hU hbias
  have hMSR : (M : ℝ) ≤ (Z : ℝ) ^ r := by exact_mod_cast hMS
  have heR : (Z : ℝ) ^ r * ((r.factorial : ℝ) / (P.card : ℝ) ^ r) ≤ Real.exp (3 * T) := by
    simpa only [mul_div_assoc] using henergy
  have hb := quadratic_count_scalar_budget C (((M : ℝ) * (Z : ℝ) ^ r) ^ (ε / 2))
    ((r.factorial : ℝ) / (P.card : ℝ) ^ r) ((Z : ℝ) ^ r) M
    (c ^ r - (r : ℝ) ^ 2 / P.card) T hC.le (by positivity) (by positivity) hMSR heR hgap
  have hh : (U.card : ℝ) ≤ 2 * C * (((M : ℝ) * (Z : ℝ) ^ r) ^ (ε / 2)) * Real.exp (4 * T) :=
    hcount.trans hb
  have hprod : (M : ℝ) * (Z : ℝ) ^ r ≤ Real.exp (4 * L) := by
    calc
      _ ≤ Real.exp (2 * L) * Real.exp (2 * L) := mul_le_mul (hMSR.trans hS) hS (by positivity) (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hpower : ((M : ℝ) * (Z : ℝ) ^ r) ^ (ε / 2) ≤ Real.exp (2 * ε * L) := by
    calc
      _ ≤ (Real.exp (4 * L)) ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hprod (by positivity)
      _ = _ := by rw [← Real.exp_mul]; congr 1; ring
  calc
    (U.card : ℝ) ≤ _ := hh
    _ = (2 * C * Real.exp (4 * T)) * (((M : ℝ) * (Z : ℝ) ^ r) ^ (ε / 2)) := by ring
    _ ≤ Real.exp (ε * L) * Real.exp (2 * ε * L) := mul_le_mul (hpref L hL) hpower (by positivity) (by positivity)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticPrimitivePoisson.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators SchwartzMap FourierTransform

theorem quadratic_primitive_poisson {q : ℕ} [NeZero q]
    (hq : Squarefree q) (ho : Odd q) (ψ : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) :
    (∑' n : ℤ, (jacobiSym n q : ℂ) * ψ ((n : ℝ) / X)) =
      (X : ℂ) / q * gaussSum (jacobiComplex q) ZMod.stdAddChar *
        ∑' h : ℤ, (jacobiSym h q : ℂ) * 𝓕 ψ ((h : ℝ) * X / q) := by
  have hp := scaled_periodic_poisson (jacobiComplex q) ψ X hX
  simp_rw [jacobiComplex_intCast] at hp
  rw [hp]
  simp_rw [primitive_character_fourier _ (jacobiComplex_squarefree_primitive q hq ho),
    (jacobiComplex_isQuadratic q).inv, neg_neg, jacobiComplex_intCast]
  rw [← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro h
  ring

theorem quadratic_primitive_poisson_normalized {q : ℕ} [NeZero q]
    (hq : Squarefree q) (ho : Odd q) (ψ : 𝓢(ℝ, ℂ)) {X : ℝ} (hX : 0 < X) :
    (∑' n : ℤ, (jacobiSym n q : ℂ) * ψ ((n : ℝ) / X)) =
      quadraticGaussMultiplier q * ((X / Real.sqrt q : ℝ) : ℂ) *
        ∑' h : ℤ, (jacobiSym h q : ℂ) * 𝓕 ψ ((h : ℝ) * X / q) := by
  rw [quadratic_primitive_poisson hq ho ψ hX]
  congr 1
  rw [quadraticGaussMultiplier, dite_eq_right (NeZero.ne q), jacobiGaussPhase,
    Complex.ofReal_div]
  have hs : (Real.sqrt (q : ℝ) : ℂ) ^ 2 = q := by
    exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg q)
  have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hsC : (Real.sqrt (q : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (show (0 : ℝ) < q by exact_mod_cast NeZero.pos q)).ne'
  field_simp
  linear_combination (X : ℂ) * gaussSum (jacobiComplex q) ZMod.stdAddChar * hs

end Ostmann

end OAI

end
