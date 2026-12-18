import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensitySquareTerms
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensitySmoothedMean
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityWeightedCauchy

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityAbscissaSample.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set

 set_option maxHeartbeats 5000000 in
 theorem density_forward_interval_sample (f g : ℝ → ℂ)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g) (t : ℝ) :
    ‖f t‖ ^ 2 ≤ 2 * (∫ x in t..t + 1, ‖f x‖ ^ 2) +
      ∫ x in t..t + 1, ‖g x‖ ^ 2 := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have hab : t ≤ t + 1 := by linarith
  have hpoint (u : ℝ) (hu : u ∈ Icc t (t + 1)) :=
    density_energy_oscillation f g hf hg t (t + 1) t u ⟨le_rfl, hab⟩ hu
  have hi := intervalIntegral.integral_mono_on (μ := volume) hab intervalIntegrable_const
    (((hcont.norm.pow 2).intervalIntegrable t (t + 1)).add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add,
    intervalIntegral.integral_const, intervalIntegral.integral_add] at hi
  · simp only [show t + 1 - t = (1 : ℝ) by ring, smul_eq_mul, one_mul] at hi
    change ‖f t‖ ^ 2 ≤ (∫ x in t..t + 1, ‖f x‖ ^ 2) +
      ((∫ x in t..t + 1, ‖f x‖ ^ 2) + ∫ x in t..t + 1, ‖g x‖ ^ 2) at hi
    linarith
  · exact (hcont.norm.pow 2).intervalIntegrable _ _
  · exact (hg.norm.pow 2).intervalIntegrable _ _
  · exact (hcont.norm.pow 2).intervalIntegrable _ _
  · exact intervalIntegrable_const

 set_option maxHeartbeats 5000000 in
 theorem density_abscissa_sample (f g : ℝ → ℂ)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (σ β : ℝ) (hσβ : σ ≤ β) (hβ : β ≤ 1) :
    ‖f β‖ ^ 2 ≤ 2 * (∫ x in σ..2, ‖f x‖ ^ 2) + ∫ x in σ..2, ‖g x‖ ^ 2 := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)
  have h := density_forward_interval_sample f g hf hg β
  have hF := intervalIntegral.integral_mono_interval (μ := volume) hσβ (by linarith : β ≤ β + 1)
    (by linarith : β + 1 ≤ 2)
    (Filter.Eventually.of_forall (fun x => sq_nonneg ‖f x‖))
    ((hcont.norm.pow 2).intervalIntegrable σ 2)
  have hG := intervalIntegral.integral_mono_interval (μ := volume) hσβ (by linarith : β ≤ β + 1)
    (by linarith : β + 1 ≤ 2)
    (Filter.Eventually.of_forall (fun x => sq_nonneg ‖g x‖))
    ((hg.norm.pow 2).intervalIntegrable σ 2)
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityAbscissaPolynomial.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

noncomputable def densityAbscissaDerivativeCoeff (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  -(Real.log n : ℂ) * a n

 theorem densityVerticalCoeff_exp (a : ℕ → ℂ) (σ : ℝ) (n : ℕ) (hn : 0 < n) :
    densityVerticalCoeff a σ n = a n * Complex.exp (-(Real.log n : ℂ) * (σ : ℂ)) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hl : Complex.log (n : ℂ) = (Real.log n : ℂ) := by
    simpa only [Complex.ofReal_natCast] using
      (Complex.ofReal_log (show (0 : ℝ) ≤ n by positivity)).symm
  rw [densityVerticalCoeff, Complex.cpow_def_of_ne_zero hnC, hl, div_eq_mul_inv, ← Complex.exp_neg]
  congr 2
  ring

 theorem densityVerticalCoeff_hasDerivAt (a : ℕ → ℂ) (n : ℕ) (hn : 0 < n) (σ : ℝ) :
    HasDerivAt (fun x : ℝ => densityVerticalCoeff a x n)
      (densityVerticalCoeff (densityAbscissaDerivativeCoeff a) σ n) σ := by
  have hd := ((((hasDerivAt_id σ).ofReal_comp).const_mul (-(Real.log n : ℂ))).cexp).const_mul (a n)
  simp only [id_eq, Complex.ofReal_one, mul_one] at hd
  convert hd using 1
  · funext x
    exact densityVerticalCoeff_exp a x n hn
  · rw [densityVerticalCoeff_exp _ σ n hn]
    unfold densityAbscissaDerivativeCoeff
    ring

 theorem density_abscissa_polynomial_hasDerivAt {q : ℕ} (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (t σ : ℝ) :
    HasDerivAt (fun x => densityCharacterPolynomial S (densityVerticalCoeff a x) χ t)
      (densityCharacterPolynomial S (densityVerticalCoeff (densityAbscissaDerivativeCoeff a) σ) χ t) σ := by
  unfold densityCharacterPolynomial
  exact HasDerivAt.fun_sum (fun n hn =>
    ((densityVerticalCoeff_hasDerivAt a n (hS n hn) σ).mul_const (χ (n : ZMod q))).mul_const
      (realAdditivePhase (-(Real.log n * t))))

 theorem density_abscissa_polynomial_continuous {q : ℕ} (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
    Continuous (fun x => densityCharacterPolynomial S (densityVerticalCoeff a x) χ t) :=
  continuous_iff_continuousAt.mpr (fun x =>
    (density_abscissa_polynomial_hasDerivAt S hS a χ t x).continuousAt)

 theorem density_abscissa_polynomial_sample {q : ℕ} (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n) (a : ℕ → ℂ) (χ : DirichletCharacter ℂ q) (t σ β : ℝ)
    (hσβ : σ ≤ β) (hβ : β ≤ 1) :
    ‖densityCharacterPolynomial S (densityVerticalCoeff a β) χ t‖ ^ 2 ≤
      2 * (∫ x in σ..2, ‖densityCharacterPolynomial S (densityVerticalCoeff a x) χ t‖ ^ 2) +
        ∫ x in σ..2, ‖densityCharacterPolynomial S
          (densityVerticalCoeff (densityAbscissaDerivativeCoeff a) x) χ t‖ ^ 2 := by
  exact density_abscissa_sample _ _
    (density_abscissa_polynomial_hasDerivAt S hS a χ t)
    (density_abscissa_polynomial_continuous S hS (densityAbscissaDerivativeCoeff a) χ t)
    σ β hσβ hβ

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityAbscissaEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators

 theorem densityVerticalCoeff_norm_mono (a : ℕ → ℂ) (σ x : ℝ) (hx : σ ≤ x)
    (n : ℕ) (hn : 1 ≤ n) :
    ‖densityVerticalCoeff a x n‖ ≤ ‖densityVerticalCoeff a σ n‖ := by
  have hp : 0 < n := lt_of_lt_of_le Nat.zero_lt_one hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [densityVerticalCoeff_norm a x n hp, densityVerticalCoeff_norm a σ n hp]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (Real.rpow_pos_of_pos (by positivity) σ)
    (Real.rpow_le_rpow_of_exponent_le hnR hx)

 theorem density_abscissa_energy_mono (N : ℕ) (a : ℕ → ℂ) (σ x : ℝ) (hx : σ ≤ x) :
    (∑ n ∈ Finset.Icc 1 N, ‖densityVerticalCoeff a x n‖ ^ 2) ≤
      ∑ n ∈ Finset.Icc 1 N, ‖densityVerticalCoeff a σ n‖ ^ 2 := by
  apply Finset.sum_le_sum
  intro n hn
  exact pow_le_pow_left₀ (norm_nonneg _) (densityVerticalCoeff_norm_mono a σ x hx n (Finset.mem_Icc.mp hn).1) 2

 theorem density_abscissa_derivative_energy (N : ℕ) (a : ℕ → ℂ) (σ : ℝ) :
    (∑ n ∈ Finset.Icc 1 N, ‖densityVerticalCoeff (densityAbscissaDerivativeCoeff a) σ n‖ ^ 2) ≤
      (Real.log (N + 1 : ℕ)) ^ 2 * ∑ n ∈ Finset.Icc 1 N, ‖densityVerticalCoeff a σ n‖ ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hlN : Real.log n ≤ Real.log (N + 1 : ℕ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).2; omega : n ≤ N + 1))
  have he : densityVerticalCoeff (densityAbscissaDerivativeCoeff a) σ n =
      -(Real.log n : ℂ) * densityVerticalCoeff a σ n := by
    unfold densityVerticalCoeff densityAbscissaDerivativeCoeff
    ring
  rw [he, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hl hlN 2) (sq_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityMomentCutoff.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

 theorem density_moment_cutoff (Q : ℕ) (hQ : 1 ≤ Q) (T : ℝ) (hT : 2 ≤ T) :
    ∃ N : ℕ, 1 ≤ N ∧ 1 ≤ Real.log N ∧ 10 * (Q : ℝ) * T ≤ N ∧
      (N : ℝ) + (Q : ℝ) ^ 2 * T ≤ 17 * (Q : ℝ) ^ 2 * T ∧
      Real.log N ≤ 5 * Real.log ((Q : ℝ) * T) := by
  let N := ⌈10 * (Q : ℝ) * T⌉₊
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hqt : 2 ≤ (Q : ℝ) * T := by nlinarith
  have hscale : 10 * (Q : ℝ) * T ≤ N := Nat.le_ceil _
  have hten : (10 : ℝ) ≤ N := by linarith
  have hN : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have hupper : (N : ℝ) ≤ 16 * ((Q : ℝ) * T) := by
    have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 10 * (Q : ℝ) * T)
    change (N : ℝ) < 10 * (Q : ℝ) * T + 1 at h
    linarith
  have hlogN : 1 ≤ Real.log N := by
    have hlog10 : (1 : ℝ) ≤ Real.log 10 := by
      have h := Real.le_log_one_add_of_nonneg (by norm_num : (0 : ℝ) ≤ 9)
      norm_num at h
      linarith
    exact hlog10.trans (Real.log_le_log (by norm_num) hten)
  refine ⟨N, hN, hlogN, hscale, ?_, ?_⟩
  · have hqtA : (Q : ℝ) * T ≤ (Q : ℝ) ^ 2 * T := by
      have h := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ (Q : ℝ) * T)
      nlinarith
    linarith
  · have hlqt : Real.log 2 ≤ Real.log ((Q : ℝ) * T) := Real.log_le_log (by norm_num) hqt
    have hlog := Real.log_le_log (show (0 : ℝ) < N by linarith) hupper
    rw [Real.log_mul (by norm_num) (by positivity)] at hlog
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      have h := Real.log_pow (2 : ℝ) 4
      norm_num at h
      exact h
    rw [h16] at hlog
    linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityBalanceParameters.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def densityTargetExponent (σ : ℝ) : ℝ := 3 * (1 - σ) / (2 - σ)
noncomputable def densityBalanceExponent (σ : ℝ) : ℝ := 3 / (2 * (2 - σ))

 theorem density_conductor_height_log (Q : ℕ) (hQ : 1 ≤ Q) (T : ℝ) (hT : 2 ≤ T) :
    Real.log ((Q : ℝ) ^ 2 * T) ≤ 2 * Real.log ((Q : ℝ) * T) := by
  have hq : (0 : ℝ) < Q := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hQ)
  have ht : 0 < T := by linarith
  rw [Real.log_mul (by positivity) ht.ne', Real.log_pow,
    Real.log_mul hq.ne' ht.ne']
  have hl : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  norm_num only [Nat.cast_ofNat]
  linarith

 theorem density_detector_cutoff (Q : ℕ) (hQ : 1 ≤ Q) (T : ℝ) (hT : 2 ≤ T) :
    ∃ X : ℕ, 1 ≤ X ∧ (Q : ℝ) ^ 2 * T ≤ X ∧
      (X : ℝ) + (Q : ℝ) ^ 2 * T ≤ 17 * ((Q : ℝ) ^ 2 * T) ∧
      1 + Real.log X ≤ 20 * Real.log ((Q : ℝ) * T) := by
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hB : 2 ≤ (Q : ℝ) ^ 2 * T := by nlinarith
  obtain ⟨X, hX, hlX, hscale, hsize, hlog⟩ := density_moment_cutoff 1 (by decide) ((Q : ℝ) ^ 2 * T) hB
  norm_num at hscale hsize hlog
  refine ⟨X, hX, by nlinarith, hsize, ?_⟩
  have hlB := density_conductor_height_log Q hQ T hT
  linarith

 theorem density_balance_at_least_one (σ : ℝ) (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
    1 ≤ densityBalanceExponent σ := by
  unfold densityBalanceExponent
  apply (le_div_iff₀ (by linarith : 0 < 2 * (2 - σ))).mpr
  linarith

 theorem density_balance_identity (B σ : ℝ) (hB : 0 < B) (hσ : σ < 2) :
    B ^ 3 * (B ^ densityBalanceExponent σ) ^ (2 - 4 * σ) =
      (B ^ densityTargetExponent σ) ^ (3 : ℕ) := by
  rw [← Real.rpow_natCast B 3, ← Real.rpow_natCast (B ^ densityTargetExponent σ) 3,
    ← Real.rpow_mul hB.le, ← Real.rpow_mul hB.le, ← Real.rpow_add hB]
  congr 1
  unfold densityTargetExponent densityBalanceExponent
  have hd : 2 - σ ≠ 0 := by linarith
  field_simp [hd]
  ring

 theorem density_away_inverse_gap (Q : ℕ) (hQ : 1 ≤ Q) (T σ : ℝ) (hT : 2 ≤ T)
    (hσ : 1 / 2 < σ) (hgap : 1 / Real.log ((Q : ℝ) ^ 2 * T) ≤ σ - 1 / 2) :
    1 / (σ - 1 / 2) ≤ 2 * Real.log ((Q : ℝ) * T) := by
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hB : 1 < (Q : ℝ) ^ 2 * T := by nlinarith
  have hl : 0 < Real.log ((Q : ℝ) ^ 2 * T) := Real.log_pos hB
  have hh := mul_le_mul_of_nonneg_right hgap hl.le
  rw [div_mul_cancel₀ _ hl.ne'] at hh
  apply (div_le_iff₀ (by linarith : 0 < σ - 1 / 2)).mpr
  have hlog := density_conductor_height_log Q hQ T hT
  nlinarith

 theorem density_balanced_count_from_cube (C R B σ L : ℝ) (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hB : 0 ≤ B)
    (h : R ^ 3 ≤ C * (B ^ densityTargetExponent σ) ^ 3 * L ^ 12) :
    R ≤ (C + 1) * B ^ densityTargetExponent σ * L ^ 4 := by
  have hc : C ≤ (C + 1) ^ 3 := by nlinarith [sq_nonneg C]
  have hh : R ^ 3 ≤ ((C + 1) * B ^ densityTargetExponent σ * L ^ 4) ^ 3 := by
    apply h.trans
    have hm := mul_le_mul_of_nonneg_right hc
      (show 0 ≤ (B ^ densityTargetExponent σ) ^ 3 * L ^ 12 by positivity)
    convert hm using 1 <;> ring
  exact (pow_le_pow_iff_left₀ hR (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityPolynomialBalance.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

 theorem density_balance_at_most (σ : ℝ) (hσ : σ ≤ 1) :
    densityBalanceExponent σ ≤ 3 / 2 := by
  unfold densityBalanceExponent
  apply (div_le_iff₀ (by linarith : 0 < 2 * (2 - σ))).mpr
  linarith

 theorem density_target_at_least (σ : ℝ) (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
    2 - 2 * σ ≤ densityTargetExponent σ := by
  unfold densityTargetExponent
  apply (le_div_iff₀ (by linarith : 0 < 2 - σ)).mpr
  nlinarith [mul_nonneg (show 0 ≤ σ - 1 / 2 by linarith) (show 0 ≤ 1 - σ by linarith)]

 theorem density_polynomial_balanced_powers (B X σ : ℝ) (hB : 1 ≤ B) (hBX : B ≤ X)
    (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
    (B ^ densityBalanceExponent σ) ^ (2 - 2 * σ) + B * X ^ (1 - 2 * σ) ≤
      2 * B ^ densityTargetExponent σ := by
  have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have he : (B ^ densityBalanceExponent σ) ^ (2 - 2 * σ) = B ^ densityTargetExponent σ := by
    rw [← Real.rpow_mul hBp.le]
    congr 1
    unfold densityBalanceExponent densityTargetExponent
    have hd : 2 - σ ≠ 0 := by linarith
    field_simp [hd]
  have hx := Real.rpow_le_rpow_of_nonpos hBp hBX (by linarith : 1 - 2 * σ ≤ 0)
  have hb : B * B ^ (1 - 2 * σ) = B ^ (2 - 2 * σ) := by
    rw [show 2 - 2 * σ = 1 + (1 - 2 * σ) by ring, Real.rpow_add hBp, Real.rpow_one]
  have ht := Real.rpow_le_rpow_of_exponent_le hB (density_target_at_least σ hσ hσ1)
  rw [he]
  have h := (mul_le_mul_of_nonneg_left hx hBp.le).trans (hb.le.trans ht)
  linarith

 theorem density_balanced_log_cost (Q : ℕ) (hQ : 1 ≤ Q) (T σ : ℝ) (hT : 2 ≤ T)
    (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
    1 + Real.log (2 * (((Q : ℝ) ^ 2 * T) ^ densityBalanceExponent σ) + 1) ≤
      8 * Real.log ((Q : ℝ) * T) := by
  let B := (Q : ℝ) ^ 2 * T
  let L := Real.log ((Q : ℝ) * T)
  let Y := B ^ densityBalanceExponent σ
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hB : 2 ≤ B := by dsimp [B]; nlinarith
  have hBp : 0 < B := by linarith
  have hY : 2 ≤ Y := by
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ B)
      (density_balance_at_least_one σ hσ hσ1)
    rw [Real.rpow_one] at h
    exact hB.trans h
  have hL : Real.log 2 ≤ L := Real.log_le_log (by norm_num) (by nlinarith)
  have hlogB := density_conductor_height_log Q hQ T hT
  have hlogY : Real.log Y ≤ 3 * L := by
    rw [show Real.log Y = densityBalanceExponent σ * Real.log B by exact Real.log_rpow hBp _]
    have ha := density_balance_at_most σ hσ1
    have hlB : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
    have hm := mul_le_mul_of_nonneg_right ha hlB
    dsimp [B, L] at *
    linarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    have h := Real.log_pow (2 : ℝ) 2
    norm_num at h
    exact h
  have hlog : Real.log (2 * Y + 1) ≤ Real.log 4 + Real.log Y := by
    rw [← Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by linarith : Y ≠ 0)]
    exact Real.log_le_log (by linarith) (by linarith)
  rw [hlog4] at hlog
  change 1 + Real.log (2 * Y + 1) ≤ 8 * L
  nlinarith [Real.log_two_gt_d9]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensitySquareConjugation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory
open scoped ComplexConjugate

 theorem density_nat_cpow_conj (q : ℕ) (s : ℂ) :
    (q : ℂ) ^ conj s = conj ((q : ℂ) ^ s) := by
  have ha : (q : ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg q)]
    exact Real.pi_pos.ne
  simpa only [map_natCast] using Complex.cpow_conj (q : ℂ) s ha

 theorem densityCompletedSquare_inverse_conj (χ : PrimitiveComplexCharacter) (s : ℂ) :
    densityCompletedSquare χ.inverse (conj s) = conj (densityCompletedSquare χ s) := by
  simp only [densityCompletedSquare, PrimitiveComplexCharacter.inverse_modulus,
    χ.inverse_completed_eq_conjugate, Function.comp_apply, Complex.conj_conj,
    density_nat_cpow_conj, map_mul, map_pow]

 theorem densitySquareNormalizer_inverse_conj (χ : PrimitiveComplexCharacter) (s : ℂ) :
    densitySquareNormalizer χ.inverse (conj s) = conj (densitySquareNormalizer χ s) := by
  unfold densitySquareNormalizer
  rw [χ.gammaFactor_inverse_conj, PrimitiveComplexCharacter.inverse_modulus,
    density_nat_cpow_conj, map_mul, map_pow]

 theorem densitySquareContour_inverse_conj (χ : PrimitiveComplexCharacter) (s w : ℂ) :
    densitySquareContour χ.inverse (conj s) (conj w) = conj (densitySquareContour χ s w) := by
  unfold densitySquareContour densitySquareGaussian
  rw [← map_add, densityCompletedSquare_inverse_conj]
  simp only [map_div₀, map_mul]
  rw [← map_pow, Complex.exp_conj]

 theorem densitySquareIntegral_inverse_conj (χ : PrimitiveComplexCharacter) (s : ℂ) :
    densitySquareIntegral χ.inverse (conj s) = conj (densitySquareIntegral χ s) := by
  have he (u : ℝ) : densitySquareContour χ.inverse (conj s) (1 + u * I) =
      conj (densitySquareContour χ s (1 + (-u : ℝ) * I)) := by
    simpa only [map_add, map_one, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_neg, neg_mul, mul_neg, neg_neg] using
      densitySquareContour_inverse_conj χ s (1 + (-u : ℝ) * I)
  unfold densitySquareIntegral
  simp_rw [he]
  rw [integral_conj]
  have hn := integral_neg_eq_self (fun u : ℝ => densitySquareContour χ s (1 + u * I)) volume
  rw [hn]
  simp only [map_mul, map_inv₀, map_ofNat, Complex.conj_ofReal]

 theorem densitySmoothedSquare_inverse_conj (χ : PrimitiveComplexCharacter) (s : ℂ) :
    densitySmoothedSquare χ.inverse (conj s) = conj (densitySmoothedSquare χ s) := by
  unfold densitySmoothedSquare
  rw [densitySquareIntegral_inverse_conj, densitySquareNormalizer_inverse_conj, map_div₀]

 theorem density_L_fourth_single_bound (χ : PrimitiveComplexCharacter) (s : ℂ)
    (hs : s.re = 1 / 2) :
    ‖χ.L s‖ ^ 4 ≤ 4 * ‖densitySmoothedSquare χ s‖ ^ 2 := by
  have h := density_L_fourth_bound χ s hs
  rw [density_critical_reflection s hs, densitySmoothedSquare_inverse_conj, norm_conj] at h
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityFourthMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped BigOperators Classical

 theorem density_L_fourth_integrable (χ : PrimitiveComplexCharacter) (T : ℝ) :
    Integrable (fun t => ‖χ.L (densityVerticalPoint (1 / 2) t)‖ ^ 4)
      (volume.restrict (Icc (-T) T)) := by
  have hL : Continuous χ.L := continuous_iff_continuousAt.mpr (fun z => (χ.L_analytic z).continuousAt)
  have hs : Continuous (fun t : ℝ => densityVerticalPoint (1 / 2) t) := by
    unfold densityVerticalPoint
    fun_prop
  exact (((hL.comp hs).norm.pow 4).continuousOn).integrableOn_Icc

 theorem density_fourth_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 2 ≤ T →
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ∫ t in Icc (-T) T,
        ‖χ.L (densityVerticalPoint (1 / 2) t)‖ ^ 4) ≤
          C * ((Q : ℝ) ^ 2 * T) * (Real.log ((Q : ℝ) * T)) ^ 6 := by
  obtain ⟨C, hC, hb⟩ := densitySmoothedSquare_mean
  refine ⟨4 * C * 17 * 5 ^ 6, by positivity, ?_⟩
  intro Q hQ T hT F hF
  obtain ⟨N, hN, hL, hscale, hsize, hlog⟩ := density_moment_cutoff Q hQ T hT
  obtain ⟨hi, hm⟩ := hb N Q hN hQ T (by linarith) hL hscale F hF
  have hfirst : (∑ χ ∈ F, ∫ t in Icc (-T) T,
      ‖χ.L (densityVerticalPoint (1 / 2) t)‖ ^ 4) ≤
      4 * (∑ χ ∈ F, ∫ t in Icc (-T) T,
        ‖densitySmoothedSquare χ (densityVerticalPoint (1 / 2) t)‖ ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro χ hχ
    rw [← integral_const_mul]
    apply integral_mono (density_L_fourth_integrable χ T) ((hi χ hχ).const_mul 4)
    intro t
    exact density_L_fourth_single_bound χ _ (by simp [densityVerticalPoint])
  have hlog0 : 0 ≤ Real.log ((Q : ℝ) * T) := by
    apply Real.log_nonneg
    have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith
  calc
    _ ≤ 4 * (C * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * (Real.log N) ^ 6) :=
      hfirst.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
    _ ≤ 4 * (C * (17 * ((Q : ℝ) ^ 2 * T)) *
        (5 * Real.log ((Q : ℝ) * T)) ^ 6) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul _ (pow_le_pow_left₀ (by linarith) hlog 6) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using hsize) hC.le
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityMomentDyadic.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped BigOperators

 theorem density_dyadic_height_log (Q : ℕ) (hQ : 1 ≤ Q) (T : ℝ) (hT : 2 ≤ T) (j : ℕ) :
    Real.log ((Q : ℝ) * ((2 : ℝ) ^ j * T)) ≤
      (j + 1 : ℝ) * Real.log ((Q : ℝ) * T) := by
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hqt : 0 < (Q : ℝ) * T := by positivity
  have hl : Real.log 2 ≤ Real.log ((Q : ℝ) * T) :=
    Real.log_le_log (by norm_num) (by nlinarith)
  calc
    _ = (j : ℝ) * Real.log 2 + Real.log ((Q : ℝ) * T) := by
      rw [show (Q : ℝ) * ((2 : ℝ) ^ j * T) = (2 : ℝ) ^ j * ((Q : ℝ) * T) by ring,
        Real.log_mul (by positivity) hqt.ne', Real.log_pow]
    _ ≤ (j : ℝ) * Real.log ((Q : ℝ) * T) + Real.log ((Q : ℝ) * T) :=
      (add_le_add) (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg j)) le_rfl
    _ = _ := by ring

 theorem density_L_fourth_family_continuous (F : Finset PrimitiveComplexCharacter) :
    Continuous (fun t => ∑ χ ∈ F, ‖χ.L (densityVerticalPoint (1 / 2) t)‖ ^ 4) := by
  apply continuous_finsetSum
  intro χ _
  have hL : Continuous χ.L := continuous_iff_continuousAt.mpr (fun z => (χ.L_analytic z).continuousAt)
  exact ((hL.comp (by unfold densityVerticalPoint; fun_prop)).norm.pow 4)

 theorem density_mollifier_family_continuous (F : Finset PrimitiveComplexCharacter) (X : ℕ) :
    Continuous (fun t => ∑ χ ∈ F,
      ‖densityMollifier X χ.character (densityVerticalPoint (1 / 2) t)‖ ^ 2) := by
  apply continuous_finsetSum
  intro χ _
  have hM : Continuous (densityMollifier X χ.character) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    simpa only [zero_add] using (densityMollifier_shift_analytic χ X 0 z).continuousAt
  exact ((hM.comp (by unfold densityVerticalPoint; fun_prop)).norm.pow 2)

 theorem density_mollifier_primitive_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ X Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ∫ t in Icc (-T) T,
        ‖densityMollifier X χ.character (densityVerticalPoint (1 / 2) t)‖ ^ 2) ≤
          C * ((X : ℝ) + (Q : ℝ) ^ 2 * T) * (1 + Real.log X) := by
  obtain ⟨C, hC, hb⟩ := critical_mollifier_mean
  refine ⟨C, hC, ?_⟩
  intro X Q hQ T hT F hF
  rw [densityCharacterFamily_sum F Q hF (fun q χ => ∫ t in Icc (-T) T,
    ‖densityMollifier X χ (densityVerticalPoint (1 / 2) t)‖ ^ 2)]
  exact hb X Q hQ T hT (densityCharacterFamily F)
    (fun q _ χ hχ => densityCharacterFamily_primitive F q χ hχ)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityWeightedFourth.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators

 theorem density_weighted_fourth_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 2 ≤ T →
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      Integrable (fun t => densityHeightWeight T t *
        ∑ χ ∈ F, ‖χ.L (densityVerticalPoint (1 / 2) t)‖ ^ 4) ∧
      (∫ t, densityHeightWeight T t *
        ∑ χ ∈ F, ‖χ.L (densityVerticalPoint (1 / 2) t)‖ ^ 4) ≤
          C * ((Q : ℝ) ^ 2 * T) * (Real.log ((Q : ℝ) * T)) ^ 6 := by
  obtain ⟨C, hC, hb⟩ := density_fourth_moment
  refine ⟨C * densityHeightEnergyConstant 6, mul_pos hC (densityHeightEnergyConstant_pos 6), ?_⟩
  intro Q hQ T hT F hF
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hl0 : 0 ≤ Real.log ((Q : ℝ) * T) := Real.log_nonneg (by nlinarith)
  let A := C * ((Q : ℝ) ^ 2 * T) * (Real.log ((Q : ℝ) * T)) ^ 6
  have hball (j : ℕ) :
      (∫ t in densityHeightBall T j, ∑ χ ∈ F, ‖χ.L (densityVerticalPoint (1 / 2) t)‖ ^ 4) ≤
        A * (2 : ℝ) ^ j * (j + 1 : ℝ) ^ 6 := by
    have hp : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hH : 2 ≤ (2 : ℝ) ^ j * T := by nlinarith
    have hh := hb Q hQ ((2 : ℝ) ^ j * T) hH F hF
    rw [densityHeightBall, integral_finsetSum F (fun χ _ =>
      density_L_fourth_integrable χ ((2 : ℝ) ^ j * T))]
    apply hh.trans
    have hlog := density_dyadic_height_log Q hQ T hT j
    have hlog0 : 0 ≤ Real.log ((Q : ℝ) * ((2 : ℝ) ^ j * T)) :=
      Real.log_nonneg (by nlinarith)
    calc
      _ ≤ C * ((Q : ℝ) ^ 2 * ((2 : ℝ) ^ j * T)) *
          ((j + 1 : ℝ) * Real.log ((Q : ℝ) * T)) ^ 6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog0 hlog 6) (by positivity)
      _ = _ := by dsimp [A]; ring
  obtain ⟨hi, hm⟩ := density_weighted_moment
    (fun t => ∑ χ ∈ F, ‖χ.L (densityVerticalPoint (1 / 2) t)‖ ^ 4)
    (density_L_fourth_family_continuous F) (fun _ => Finset.sum_nonneg (fun _ _ => by positivity))
    T (by linarith) A (by dsimp [A]; positivity) 6 hball
  refine ⟨hi, hm.trans_eq ?_⟩
  dsimp [A]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityKernelHeightPacking.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators

 theorem density_separated_card (S : Finset ℝ) (T : ℝ) (hT : 0 ≤ T)
    (hS : ∀ x ∈ S, |x| ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) :
    (S.card : ℝ) ≤ 2 * (T + 1) := by
  have h := density_sample_window_integrals S id T hS hsep (fun _ => (1 : ℝ))
    continuous_const (fun _ => by norm_num)
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one,
    show ∀ x : ℝ, x + 1 / 2 - (x - 1 / 2) = 1 by intro x; ring,
    Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have he : (∫ _x in Icc (-T - 1) (T + 1), (1 : ℝ)) = 2 * (T + 1) := by
    rw [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ,
      Real.volume_Icc]
    simp only [ENNReal.toReal_ofReal (by linarith : 0 ≤ T + 1 - (-T - 1))]
    ring
  rwa [he] at h

 theorem densityHeightWeight_eq (T x : ℝ) (hT : 0 < T) :
    densityHeightWeight T x = T ^ 3 / (T + |x|) ^ 3 := by
  unfold densityHeightWeight densityCubicWeight
  rw [abs_div, abs_of_pos hT]
  field_simp

 theorem density_kernel_far_bound (T v x : ℝ) (hT : 0 < T)
    (hx : |x| ≤ T) (hv : 2 * T < |v|) :
    densityCubicWeight (v - x) ≤ 64 / (T + |v|) ^ 3 := by
  have ht : |v| ≤ |v - x| + |x| := by
    simpa only [sub_add_cancel] using abs_add_le (v - x) x
  have hd : T + |v| ≤ 4 * (1 + |v - x|) := by linarith [abs_nonneg (v - x)]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ T + |v|) hd 3
  unfold densityCubicWeight
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

 theorem density_kernel_height_packing (S : Finset ℝ) (T : ℝ) (hT : 1 ≤ T)
    (hS : ∀ x ∈ S, |x| ≤ T)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |x - y|) (v : ℝ) :
    (∑ x ∈ S, densityCubicWeight (v - x)) ≤
      (256 + 27 * (1 + 4 * Real.pi ^ 2 / 3)) * densityHeightWeight T v := by
  have hTp : 0 < T := by linarith
  have hw : 0 ≤ densityHeightWeight T v := densityHeightWeight_nonneg T v
  have hK : 0 ≤ 1 + 4 * Real.pi ^ 2 / 3 := by positivity
  by_cases hv : |v| ≤ 2 * T
  · have hh : |v / T| ≤ 2 := by
      rw [abs_div, abs_of_pos hTp]
      exact (div_le_iff₀ hTp).mpr hv
    have hweight : 1 ≤ 27 * densityHeightWeight T v := by
      unfold densityHeightWeight densityCubicWeight
      have hd : (1 + |v / T|) ^ 3 ≤ 27 := by
        have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + |v / T|)
          (by linarith : 1 + |v / T| ≤ 3) 3
        norm_num at h ⊢
        exact h
      rw [mul_one_div]
      apply (le_div_iff₀ (by positivity : 0 < (1 + |v / T|) ^ 3)).mpr
      nlinarith
    calc
      _ ≤ 1 + 4 * Real.pi ^ 2 / 3 := densityCubicWeight_separated_sum S hsep v
      _ ≤ (1 + 4 * Real.pi ^ 2 / 3) * (27 * densityHeightWeight T v) :=
        le_mul_of_one_le_right hK hweight
      _ ≤ _ := by nlinarith
  · have hv' : 2 * T < |v| := lt_of_not_ge hv
    have hc : (S.card : ℝ) ≤ 4 * T := (density_separated_card S T hTp.le hS hsep).trans (by linarith)
    have hTc : T ≤ T ^ 3 := by nlinarith [sq_nonneg (T - 1)]
    calc
      _ ≤ ∑ _x ∈ S, 64 / (T + |v|) ^ 3 :=
        Finset.sum_le_sum (fun x hx => density_kernel_far_bound T v x hTp (hS x hx) hv')
      _ = (S.card : ℝ) * (64 / (T + |v|) ^ 3) := by simp
      _ ≤ (4 * T) * (64 / (T + |v|) ^ 3) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 256 * T / (T + |v|) ^ 3 := by ring
      _ ≤ 256 * T ^ 3 / (T + |v|) ^ 3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hTc (by norm_num)) (by positivity)
      _ = 256 * densityHeightWeight T v := by rw [densityHeightWeight_eq T v hTp]; ring
      _ ≤ _ := by nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityPackedMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped BigOperators Classical

noncomputable def densityKernelPackingConstant : ℝ := 256 + 27 * (1 + 4 * Real.pi ^ 2 / 3)

 theorem densityKernelPackingConstant_pos : 0 < densityKernelPackingConstant := by
  unfold densityKernelPackingConstant
  positivity

 theorem density_indexed_kernel_packing {ι : Type*} (S : Finset ι) (t : ι → ℝ)
    (T : ℝ) (hT : 1 ≤ T) (ht : ∀ i ∈ S, |t i| ≤ T)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 ≤ |t i - t j|) (v : ℝ) :
    (∑ i ∈ S, densityCubicWeight (v - t i)) ≤ densityKernelPackingConstant * densityHeightWeight T v := by
  classical
  have hinj : Set.InjOn t S := by
    intro i hi j hj he
    by_contra hij
    have h := hsep i hi j hj hij
    rw [he, sub_self, abs_zero] at h
    norm_num at h
  have hb := density_kernel_height_packing (S.image t) T hT
    (by intro x hx; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; exact ht i hi)
    (by
      intro x hx y hy hxy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      exact hsep i hi j hj (fun he => hxy (congrArg t he))) v
  rwa [Finset.sum_image (fun _ hi _ hj he => hinj hi hj he)] at hb

 theorem density_packed_pointwise {ι κ : Type*} (S : Finset ι) (c : ι → κ) (t : ι → ℝ)
    (T : ℝ) (hT : 1 ≤ T) (ht : ∀ i ∈ S, |t i| ≤ T)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, c i = c j → i ≠ j → 1 ≤ |t i - t j|)
    (f : κ → ℝ → ℝ) (hf0 : ∀ a v, 0 ≤ f a v) (v : ℝ) :
    (∑ i ∈ S, densityCubicWeight (v - t i) * f (c i) v) ≤
      densityKernelPackingConstant * (densityHeightWeight T v * ∑ a ∈ S.image c, f a v) := by
  classical
  have hmap : ∀ i ∈ S, c i ∈ S.image c := fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  calc
    _ = ∑ a ∈ S.image c, (∑ i ∈ S.filter (fun i => c i = a), densityCubicWeight (v - t i)) * f a v := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ ≤ ∑ a ∈ S.image c, (densityKernelPackingConstant * densityHeightWeight T v) * f a v := by
      apply Finset.sum_le_sum
      intro a _
      apply mul_le_mul_of_nonneg_right _ (hf0 a v)
      apply density_indexed_kernel_packing _ t T hT
      · intro i hi
        exact ht i (Finset.mem_filter.mp hi).1
      · intro i hi j hj hij
        have hi' := Finset.mem_filter.mp hi
        have hj' := Finset.mem_filter.mp hj
        exact hsep i hi'.1 j hj'.1 (hi'.2.trans hj'.2.symm) hij
    _ = _ := by rw [← Finset.mul_sum]; ring

 set_option maxHeartbeats 5000000 in
 theorem density_packed_moment {ι κ : Type*} (S : Finset ι) (c : ι → κ) (t : ι → ℝ)
    (T : ℝ) (hT : 1 ≤ T) (ht : ∀ i ∈ S, |t i| ≤ T)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, c i = c j → i ≠ j → 1 ≤ |t i - t j|)
    (f : κ → ℝ → ℝ) (hf : ∀ a, Continuous (f a)) (hf0 : ∀ a v, 0 ≤ f a v)
    (hint : Integrable (fun v => densityHeightWeight T v * ∑ a ∈ S.image c, f a v)) :
    (∀ i ∈ S, Integrable (fun v => densityCubicWeight (v - t i) * f (c i) v)) ∧
    (∑ i ∈ S, ∫ v, densityCubicWeight (v - t i) * f (c i) v) ≤
      densityKernelPackingConstant * ∫ v, densityHeightWeight T v * ∑ a ∈ S.image c, f a v := by
  classical
  have hc : Continuous densityCubicWeight := by
    unfold densityCubicWeight
    exact continuous_const.div ((continuous_const.add continuous_abs).pow 3) (fun x =>
      pow_ne_zero 3 (ne_of_gt (by positivity : (0 : ℝ) < 1 + |x|)))
  have hi (i : ι) (hi : i ∈ S) : Integrable (fun v => densityCubicWeight (v - t i) * f (c i) v) := by
    apply (hint.const_mul densityKernelPackingConstant).mono'
      (((hc.comp (continuous_id.sub continuous_const)).mul (hf (c i))).aestronglyMeasurable)
    filter_upwards with v
    change ‖densityCubicWeight (v - t i) * f (c i) v‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (densityCubicWeight_nonneg _) (hf0 _ _))]
    exact (Finset.single_le_sum
      (f := fun j => densityCubicWeight (v - t j) * f (c j) v)
      (fun j _ => mul_nonneg (densityCubicWeight_nonneg _) (hf0 _ _)) hi).trans
      (density_packed_pointwise S c t T hT ht hsep f hf0 v)
  refine ⟨hi, ?_⟩
  rw [← integral_finsetSum S hi, ← integral_const_mul]
  apply integral_mono (integrable_finsetSum S hi) (hint.const_mul _)
  intro v
  exact density_packed_pointwise S c t T hT ht hsep f hf0 v

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityPrimitiveHybrid.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators Classical

 theorem density_primitive_hybrid_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ a : ℕ → ℂ, ∀ F : Finset PrimitiveComplexCharacter,
      (∀ χ ∈ F, χ.modulus ≤ Q) →
      (∑ χ ∈ F, ∫ t in Icc (-T) T,
        ‖densityCharacterPolynomial (Finset.Icc 1 N) a χ.character t‖ ^ 2) ≤
          C * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := hybrid_multiplicative_large_sieve
  refine ⟨C, hC, ?_⟩
  intro N Q hQ T hT a F hF
  rw [densityCharacterFamily_sum F Q hF (fun q χ => ∫ t in Icc (-T) T,
    ‖densityCharacterPolynomial (Finset.Icc 1 N) a χ t‖ ^ 2)]
  exact hb N Q hQ T hT a (densityCharacterFamily F)
    (fun q _ χ hχ => densityCharacterFamily_primitive F q χ hχ)

 theorem density_primitive_discrete_hybrid :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ a : ℕ → ℂ, ∀ {ι : Type} (R : Finset ι) (c : ι → PrimitiveComplexCharacter) (t : ι → ℝ),
      (∀ i ∈ R, (c i).modulus ≤ Q) → (∀ i ∈ R, |t i| ≤ T) →
      (∀ i ∈ R, ∀ j ∈ R, c i = c j → i ≠ j → 1 ≤ |t i - t j|) →
      (∑ i ∈ R, ‖densityCharacterPolynomial (Finset.Icc 1 N) a (c i).character (t i)‖ ^ 2) ≤
        C * ((N : ℝ) + (Q : ℝ) ^ 2 * (T + 1)) *
          (2 + 64 * (Real.log (N + 1 : ℕ)) ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := density_primitive_hybrid_mean
  refine ⟨C, hC, ?_⟩
  intro N Q hQ T hT a ι R c t hc ht hsep
  let F := R.image c
  have hF : ∀ χ ∈ F, χ.modulus ≤ Q := by
    intro χ hχ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hχ
    exact hc i hi
  have hpoint (χ : PrimitiveComplexCharacter) :
      (∑ i ∈ R.filter (fun i => c i = χ),
        ‖densityCharacterPolynomial (Finset.Icc 1 N) a χ.character (t i)‖ ^ 2) ≤
      2 * (∫ u in Icc (-(T + 1)) (T + 1),
        ‖densityCharacterPolynomial (Finset.Icc 1 N) a χ.character u‖ ^ 2) +
        ∫ u in Icc (-(T + 1)) (T + 1),
          ‖densityCharacterPolynomial (Finset.Icc 1 N) (densityDerivativeCoeff a) χ.character u‖ ^ 2 := by
    have hder (n : ℕ) : densityDerivativeCoeff (fun m => a m * χ.character (m : ZMod χ.modulus)) n =
        densityDerivativeCoeff a n * χ.character (n : ZMod χ.modulus) := by
      unfold densityDerivativeCoeff
      ring
    have h := density_separated_samples (R.filter (fun i => c i = χ)) t T
      (fun i hi => ht i (Finset.mem_filter.mp hi).1)
      (fun i hi j hj hij => hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
        ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm) hij)
      (fun u => ∑ n ∈ Finset.Icc 1 N, (a n * χ.character (n : ZMod χ.modulus)) *
        realAdditivePhase (-(Real.log n * u)))
      (fun u => ∑ n ∈ Finset.Icc 1 N,
        densityDerivativeCoeff (fun m => a m * χ.character (m : ZMod χ.modulus)) n *
          realAdditivePhase (-(Real.log n * u)))
      (density_polynomial_hasDerivAt _ _) (density_polynomial_continuous _ _)
    simpa only [hder, densityCharacterPolynomial, show -T - 1 = -(T + 1) by ring] using h
  have he : (∑ i ∈ R, ‖densityCharacterPolynomial (Finset.Icc 1 N) a (c i).character (t i)‖ ^ 2) =
      ∑ χ ∈ F, ∑ i ∈ R.filter (fun i => c i = χ),
        ‖densityCharacterPolynomial (Finset.Icc 1 N) a χ.character (t i)‖ ^ 2 := by
    have hmap : ∀ i ∈ R, c i ∈ F := fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    apply Finset.sum_congr rfl
    intro χ _
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  rw [he]
  have hs := Finset.sum_le_sum (s := F) (fun χ _ => hpoint χ)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have ha := hb N Q hQ (T + 1) (by linarith) a F hF
  have hd := hb N Q hQ (T + 1) (by linarith) (densityDerivativeCoeff a) F hF
  have hd' := hd.trans (mul_le_mul_of_nonneg_left (density_derivative_coefficient_bound N a) (by positivity))
  apply hs.trans
  have h := add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 2)) hd'
  convert h using 1
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityVariableAbscissaSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators Classical

 theorem density_variable_abscissa_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T σ : ℝ, 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      ∀ a : ℕ → ℂ, ∀ {ι : Type} (R : Finset ι) (c : ι → PrimitiveComplexCharacter) (t β : ι → ℝ),
      (∀ i ∈ R, (c i).modulus ≤ Q) → (∀ i ∈ R, |t i| ≤ T) →
      (∀ i ∈ R, ∀ j ∈ R, c i = c j → i ≠ j → 1 ≤ |t i - t j|) →
      (∀ i ∈ R, σ ≤ β i ∧ β i ≤ 1) →
      (∑ i ∈ R, ‖densityCharacterPolynomial (Finset.Icc 1 N)
        (densityVerticalCoeff a (β i)) (c i).character (t i)‖ ^ 2) ≤
      C * ((N : ℝ) + (Q : ℝ) ^ 2 * (T + 1)) *
        (2 + 64 * (Real.log (N + 1 : ℕ)) ^ 2) * (2 + (Real.log (N + 1 : ℕ)) ^ 2) *
          ∑ n ∈ Finset.Icc 1 N, ‖densityVerticalCoeff a σ n‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := density_primitive_discrete_hybrid
  refine ⟨2 * C, by positivity, ?_⟩
  intro N Q hQ T σ hT hσ0 hσ1 a ι R c t β hc ht hs hβ
  let E := ∑ n ∈ Finset.Icc 1 N, ‖densityVerticalCoeff a σ n‖ ^ 2
  let K := C * ((N : ℝ) + (Q : ℝ) ^ 2 * (T + 1)) * (2 + 64 * (Real.log (N + 1 : ℕ)) ^ 2)
  let F := fun x : ℝ => ∑ i ∈ R, ‖densityCharacterPolynomial (Finset.Icc 1 N)
    (densityVerticalCoeff a x) (c i).character (t i)‖ ^ 2
  let G := fun x : ℝ => ∑ i ∈ R, ‖densityCharacterPolynomial (Finset.Icc 1 N)
    (densityVerticalCoeff (densityAbscissaDerivativeCoeff a) x) (c i).character (t i)‖ ^ 2
  have hpos (n : ℕ) (hn : n ∈ Finset.Icc 1 N) : 0 < n := (Finset.mem_Icc.mp hn).1
  have hFc : Continuous F := continuous_finsetSum R (fun i _ =>
    ((density_abscissa_polynomial_continuous _ hpos a (c i).character (t i)).norm.pow 2))
  have hGc : Continuous G := continuous_finsetSum R (fun i _ =>
    ((density_abscissa_polynomial_continuous _ hpos (densityAbscissaDerivativeCoeff a) (c i).character (t i)).norm.pow 2))
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hFb (x : ℝ) (hx : x ∈ Icc σ 2) : F x ≤ K * E := by
    have h := hb N Q hQ T hT (densityVerticalCoeff a x) R c t hc ht hs
    exact h.trans (mul_le_mul_of_nonneg_left (density_abscissa_energy_mono N a σ x hx.1) hK)
  have hGb (x : ℝ) (hx : x ∈ Icc σ 2) : G x ≤ K * ((Real.log (N + 1 : ℕ)) ^ 2 * E) := by
    have h := hb N Q hQ T hT (densityVerticalCoeff (densityAbscissaDerivativeCoeff a) x) R c t hc ht hs
    have he := (density_abscissa_energy_mono N (densityAbscissaDerivativeCoeff a) σ x hx.1).trans
      (density_abscissa_derivative_energy N a σ)
    exact h.trans (mul_le_mul_of_nonneg_left he hK)
  have hσ2 : σ ≤ 2 := by linarith
  have hIF : (∫ x in σ..2, F x) ≤ 2 * (K * E) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hσ2 (hFc.intervalIntegrable σ 2)
      intervalIntegrable_const hFb
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith : 2 - σ ≤ 2) (mul_nonneg hK hE))
  have hIG : (∫ x in σ..2, G x) ≤ 2 * (K * ((Real.log (N + 1 : ℕ)) ^ 2 * E)) := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hσ2 (hGc.intervalIntegrable σ 2)
      intervalIntegrable_const hGb
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith : 2 - σ ≤ 2) (by positivity))
  have hsample := Finset.sum_le_sum (s := R) (fun i hi =>
    density_abscissa_polynomial_sample (Finset.Icc 1 N) hpos a (c i).character (t i) σ (β i)
      (hβ i hi).1 (hβ i hi).2)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsample
  have heF : (∫ x in σ..2, F x) = ∑ i ∈ R, ∫ x in σ..2,
      ‖densityCharacterPolynomial (Finset.Icc 1 N) (densityVerticalCoeff a x) (c i).character (t i)‖ ^ 2 := by
    simpa only [F, Pi.pow_apply] using intervalIntegral.integral_finsetSum
      (μ := volume) (fun i (_hi : i ∈ R) =>
        ((density_abscissa_polynomial_continuous _ hpos a (c i).character (t i)).norm.pow 2).intervalIntegrable σ 2)
  have heG : (∫ x in σ..2, G x) = ∑ i ∈ R, ∫ x in σ..2,
      ‖densityCharacterPolynomial (Finset.Icc 1 N)
        (densityVerticalCoeff (densityAbscissaDerivativeCoeff a) x) (c i).character (t i)‖ ^ 2 := by
    simpa only [G, Pi.pow_apply] using intervalIntegral.integral_finsetSum
      (μ := volume) (fun i (_hi : i ∈ R) =>
        ((density_abscissa_polynomial_continuous _ hpos (densityAbscissaDerivativeCoeff a)
          (c i).character (t i)).norm.pow 2).intervalIntegrable σ 2)
  rw [← heF, ← heG] at hsample
  apply hsample.trans
  have h := add_le_add (mul_le_mul_of_nonneg_left hIF (by norm_num : (0 : ℝ) ≤ 2)) hIG
  convert h using 1
  dsimp [K, E]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensitySubsetAbscissaSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

 theorem density_subset_abscissa_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T σ : ℝ, 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      ∀ U : Finset ℕ, U ⊆ Finset.Icc 1 N → ∀ a : ℕ → ℂ,
      ∀ {ι : Type} (R : Finset ι) (c : ι → PrimitiveComplexCharacter) (t β : ι → ℝ),
      (∀ i ∈ R, (c i).modulus ≤ Q) → (∀ i ∈ R, |t i| ≤ T) →
      (∀ i ∈ R, ∀ j ∈ R, c i = c j → i ≠ j → 1 ≤ |t i - t j|) →
      (∀ i ∈ R, σ ≤ β i ∧ β i ≤ 1) →
      (∑ i ∈ R, ‖densityCharacterPolynomial U
        (densityVerticalCoeff a (β i)) (c i).character (t i)‖ ^ 2) ≤
      C * ((N : ℝ) + (Q : ℝ) ^ 2 * (T + 1)) *
        (2 + 64 * (Real.log (N + 1 : ℕ)) ^ 2) * (2 + (Real.log (N + 1 : ℕ)) ^ 2) *
          ∑ n ∈ U, ‖densityVerticalCoeff a σ n‖ ^ 2 := by
  obtain ⟨C, hC, hb⟩ := density_variable_abscissa_sieve
  refine ⟨C, hC, ?_⟩
  intro N Q hQ T σ hT hσ0 hσ1 U hU a ι R c t β hc ht hs hβ
  let b : ℕ → ℂ := fun n => if n ∈ U then a n else 0
  have hp (χ : PrimitiveComplexCharacter) (x u : ℝ) :
      densityCharacterPolynomial (Finset.Icc 1 N) (densityVerticalCoeff b x) χ.character u =
        densityCharacterPolynomial U (densityVerticalCoeff a x) χ.character u := by
    unfold densityCharacterPolynomial
    convert density_sum_truncate U (Finset.Icc 1 N) hU
      (fun n => densityVerticalCoeff a x n * χ.character (n : ZMod χ.modulus) *
        realAdditivePhase (-(Real.log n * u))) using 1
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n ∈ U <;> simp [b, densityVerticalCoeff, hn]
  have he : (∑ n ∈ Finset.Icc 1 N, ‖densityVerticalCoeff b σ n‖ ^ 2) =
      ∑ n ∈ U, ‖densityVerticalCoeff a σ n‖ ^ 2 := by
    convert density_sum_truncate U (Finset.Icc 1 N) hU
      (fun n => ‖densityVerticalCoeff a σ n‖ ^ 2) using 1
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : n ∈ U <;> simp [b, densityVerticalCoeff, hn]
  simpa only [hp, he] using hb N Q hQ T σ hT hσ0 hσ1 b R c t β hc ht hs hβ

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDivisorBlockSieve.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

 theorem density_divisor_block_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ M N Q : ℕ, 1 ≤ M → 1 ≤ Q →
      ∀ T σ : ℝ, 1 ≤ T → 0 ≤ σ → σ ≤ 1 →
      ∀ U : Finset ℕ, U ⊆ Finset.Icc M N → ∀ a : ℕ → ℂ,
      (∀ n ∈ U, ‖a n‖ ≤ n.divisors.card) →
      ∀ {ι : Type} (R : Finset ι) (c : ι → PrimitiveComplexCharacter) (t β : ι → ℝ),
      (∀ i ∈ R, (c i).modulus ≤ Q) → (∀ i ∈ R, |t i| ≤ T) →
      (∀ i ∈ R, ∀ j ∈ R, c i = c j → i ≠ j → 1 ≤ |t i - t j|) →
      (∀ i ∈ R, σ ≤ β i ∧ β i ≤ 1) →
      (∑ i ∈ R, ‖densityCharacterPolynomial U
        (densityVerticalCoeff a (β i)) (c i).character (t i)‖ ^ 2) ≤
      C * ((N : ℝ) + (Q : ℝ) ^ 2 * (T + 1)) *
        (2 + 64 * (Real.log (N + 1 : ℕ)) ^ 2) * (2 + (Real.log (N + 1 : ℕ)) ^ 2) *
          ((N : ℝ) * (1 + Real.log N) ^ 3 / (M : ℝ) ^ (2 * σ)) := by
  obtain ⟨C, hC, hb⟩ := density_subset_abscissa_sieve
  refine ⟨C, hC, ?_⟩
  intro M N Q hM hQ T σ hT hσ0 hσ1 U hU a ha ι R c t β hc ht hs hβ
  have hU1 : U ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨hMn, hnN⟩ := Finset.mem_Icc.mp (hU hn)
    exact Finset.mem_Icc.mpr ⟨hM.trans hMn, hnN⟩
  have h := hb N Q hQ T σ hT hσ0 hσ1 U hU1 a R c t β hc ht hs hβ
  exact h.trans (mul_le_mul_of_nonneg_left
    (density_divisor_block_energy U M N hM hU a ha σ hσ0) (by positivity))

end Ostmann

end OAI

end
