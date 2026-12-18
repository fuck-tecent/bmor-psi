import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticGcdExpansion
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DivisorCorrelationEuler
import Mathlib.Analysis.SpecialFunctions.Pow.Real

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/WeightedCorrelationEnergy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

theorem weighted_sum_energy_gram {ι κ : Type*}
    (S : Finset ι) (D : Finset κ) (μ : ι → ℝ) (c : κ → ℂ) (G : κ → ι → ℂ) :
    (∑ s ∈ S, μ s * ‖∑ d ∈ D, c d * G d s‖ ^ 2) =
      (∑ d ∈ D, ∑ e ∈ D, (c d * conj (c e)) *
        ∑ s ∈ S, (μ s : ℂ) * (G d s * conj (G e s))).re := by
  have hpoint (s : ι) : μ s * ‖∑ d ∈ D, c d * G d s‖ ^ 2 =
      ((μ s : ℂ) * ((∑ d ∈ D, c d * G d s) * conj (∑ e ∈ D, c e * G e s))).re := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hpoint]
  rw [← Complex.re_sum]
  congr 1
  have hmul (s : ι) : (μ s : ℂ) * ((∑ d ∈ D, c d * G d s) * conj (∑ e ∈ D, c e * G e s)) =
      (∑ d ∈ D, (μ s : ℂ) * (c d * G d s)) * conj (∑ e ∈ D, c e * G e s) := by
    rw [← Finset.mul_sum]
    ring
  simp_rw [hmul]
  rw [finite_correlation_expansion]
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [map_mul]
  ring

theorem weighted_sum_energy_le_correlations {ι κ : Type*}
    (S : Finset ι) (D : Finset κ) (μ : ι → ℝ) (c : κ → ℂ) (G : κ → ι → ℂ) :
    (∑ s ∈ S, μ s * ‖∑ d ∈ D, c d * G d s‖ ^ 2) ≤
      ∑ d ∈ D, ∑ e ∈ D, (‖c d‖ * ‖c e‖) *
        ‖∑ s ∈ S, (μ s : ℂ) * (G d s * conj (G e s))‖ := by
  rw [weighted_sum_energy_gram, Complex.re_sum]
  apply Finset.sum_le_sum
  intro d hd
  rw [Complex.re_sum]
  apply Finset.sum_le_sum
  intro e he
  simpa only [norm_mul, Complex.norm_conj] using Complex.re_le_norm
    ((c d * conj (c e)) * ∑ s ∈ S, (μ s : ℂ) * (G d s * conj (G e s)))

theorem divisor_combination_energy_bound {ι : Type*}
    (S : Finset ι) (P : Finset ℕ) (μ : ι → ℝ)
    (c : Finset ℕ → ℂ) (G : Finset ℕ → ι → ℂ) (lam C : ℝ)
    (hlam : 0 ≤ lam) (hC : 0 ≤ C)
    (hc : ∀ U ∈ P.powerset, ‖c U‖ ≤ lam ^ U.card)
    (hpair : ∀ U ∈ P.powerset, ∀ V ∈ P.powerset,
      ‖∑ s ∈ S, (μ s : ℂ) * (G U s * conj (G V s))‖ ≤
        C * ∏ p ∈ P, if (p ∈ U ↔ p ∈ V) then 1 else (Real.sqrt (p : ℝ))⁻¹) :
    (∑ s ∈ S, μ s * ‖∑ U ∈ P.powerset, c U * G U s‖ ^ 2) ≤
      C * ∏ p ∈ P, (1 + lam ^ 2 + 2 * lam * (Real.sqrt (p : ℝ))⁻¹) := by
  classical
  apply (weighted_sum_energy_le_correlations S P.powerset μ c G).trans
  calc
    _ ≤ ∑ U ∈ P.powerset, ∑ V ∈ P.powerset,
        C * (lam ^ (U.card + V.card) *
          ∏ p ∈ P, if (p ∈ U ↔ p ∈ V) then 1 else (Real.sqrt (p : ℝ))⁻¹) := by
      apply Finset.sum_le_sum
      intro U hU
      apply Finset.sum_le_sum
      intro V hV
      have hprod : 0 ≤ C * ∏ p ∈ P, if (p ∈ U ↔ p ∈ V) then 1 else (Real.sqrt (p : ℝ))⁻¹ := by
        positivity
      calc
        _ ≤ (lam ^ U.card * lam ^ V.card) *
            (C * ∏ p ∈ P, if (p ∈ U ↔ p ∈ V) then 1 else (Real.sqrt (p : ℝ))⁻¹) :=
          mul_le_mul (mul_le_mul (hc U hU) (hc V hV) (norm_nonneg _) (by positivity))
            (hpair U hU V hV) (norm_nonneg _) (by positivity)
        _ = _ := by rw [pow_add]; ring
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      rw [divisor_correlation_euler_product]

theorem uniform_divisor_combination_energy_bound {ι : Type*}
    (S : Finset ι) (P : Finset ℕ) (μ : ι → ℝ)
    (c : Finset ℕ → ℂ) (G : Finset ℕ → ι → ℂ) (lam C : ℝ)
    (hlam : 0 ≤ lam) (_hC : 0 ≤ C)
    (hc : ∀ U ∈ P.powerset, ‖c U‖ ≤ lam ^ U.card)
    (hpair : ∀ U ∈ P.powerset, ∀ V ∈ P.powerset,
      ‖∑ s ∈ S, (μ s : ℂ) * (G U s * conj (G V s))‖ ≤ C) :
    (∑ s ∈ S, μ s * ‖∑ U ∈ P.powerset, c U * G U s‖ ^ 2) ≤
      C * (1 + lam) ^ (2 * P.card) := by
  apply (weighted_sum_energy_le_correlations S P.powerset μ c G).trans
  calc
    _ ≤ ∑ U ∈ P.powerset, ∑ V ∈ P.powerset, C * lam ^ (U.card + V.card) := by
      apply Finset.sum_le_sum
      intro U hU
      apply Finset.sum_le_sum
      intro V hV
      have hh := mul_le_mul
        (mul_le_mul (hc U hU) (hc V hV) (norm_nonneg _) (by positivity))
        (hpair U hU V hV) (norm_nonneg _) (by positivity)
      convert hh using 1
      rw [pow_add]
      ring
    _ = C * (∑ U ∈ P.powerset, ∑ V ∈ P.powerset, lam ^ (U.card + V.card)) := by
      simp_rw [← Finset.mul_sum]
    _ = C * ∏ _p ∈ P, (1 + lam ^ 2 + 2 * lam) := by
      congr 1
      simpa using divisor_correlation_euler_product P lam (fun _ => 1)
    _ = C * (1 + lam) ^ (2 * P.card) := by
      have he : 1 + lam ^ 2 + 2 * lam = (1 + lam) ^ 2 := by ring
      rw [he, Finset.prod_const, pow_mul]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/LowWeightEulerBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators


theorem low_weight_euler_bound (P : Finset ℕ) (hP : ∀ p ∈ P, 10000 ≤ p) :
    Real.exp ((P.card : ℝ) / 200) *
      (∏ p ∈ P, (1 + (1 / 16 : ℝ) ^ 2 + 2 * (1 / 16 : ℝ) * (Real.sqrt (p : ℝ))⁻¹)) ≤
        Real.exp (3 * (P.card : ℝ) / 250) := by
  have hlocal (p : ℕ) (hp : p ∈ P) :
      (1 + (1 / 16 : ℝ) ^ 2 + 2 * (1 / 16 : ℝ) * (Real.sqrt (p : ℝ))⁻¹) ≤
        Real.exp (7 / 1000 : ℝ) := by
    have hpR : (10000 : ℝ) ≤ p := by exact_mod_cast hP p hp
    have hs : (100 : ℝ) ≤ Real.sqrt (p : ℝ) := by
      nlinarith [Real.sq_sqrt (Nat.cast_nonneg p), Real.sqrt_nonneg (p : ℝ)]
    have hi : (Real.sqrt (p : ℝ))⁻¹ ≤ (100 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hs
    have hb : (1 / 16 : ℝ) ^ 2 + 2 * (1 / 16 : ℝ) * (Real.sqrt (p : ℝ))⁻¹ ≤ 7 / 1000 := by
      norm_num at hi ⊢
      linarith
    have hex := Real.add_one_le_exp (7 / 1000 : ℝ)
    linarith
  calc
    _ ≤ Real.exp ((P.card : ℝ) / 200) * ∏ _p ∈ P, Real.exp (7 / 1000 : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact Finset.prod_le_prod₀ (fun p hp => by positivity) hlocal
    _ = Real.exp (3 * (P.card : ℝ) / 250) := by
      rw [← Real.exp_sum, Finset.sum_const, nsmul_eq_mul, ← Real.exp_add]
      congr 1
      ring

theorem low_weight_euler_norm_bound (P : Finset ℕ) (hP : ∀ p ∈ P, 10000 ≤ p) :
    Real.sqrt (Real.exp ((P.card : ℝ) / 200) *
      (∏ p ∈ P, (1 + (1 / 16 : ℝ) ^ 2 + 2 * (1 / 16 : ℝ) * (Real.sqrt (p : ℝ))⁻¹))) ≤
        Real.exp (3 * (P.card : ℝ) / 500) := by
  apply (Real.sqrt_le_sqrt (low_weight_euler_bound P hP)).trans_eq
  rw [← Real.exp_half]
  congr 1
  ring

theorem low_weight_euler_bound_scale (P : Finset ℕ) (hP : ∀ p ∈ P, 10000 ≤ p)
    (K : ℝ) (hK : (P.card : ℝ) ≤ K) :
    Real.exp (K / 200) *
      (∏ p ∈ P, (1 + (1 / 16 : ℝ) ^ 2 + 2 * (1 / 16 : ℝ) * (Real.sqrt (p : ℝ))⁻¹)) ≤
        Real.exp (3 * K / 250) := by
  calc
    _ = Real.exp ((K - P.card) / 200) * (Real.exp ((P.card : ℝ) / 200) *
        ∏ p ∈ P, (1 + (1 / 16 : ℝ) ^ 2 + 2 * (1 / 16 : ℝ) * (Real.sqrt (p : ℝ))⁻¹)) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    _ ≤ Real.exp ((K - P.card) / 200) * Real.exp (3 * (P.card : ℝ) / 250) :=
      mul_le_mul_of_nonneg_left (low_weight_euler_bound P hP) (Real.exp_nonneg _)
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith


theorem small_kernel_divisor_product_bound (K : ℕ) :
    (1 + Real.sqrt 2 / 16) ^ K ≤ Real.exp ((K : ℝ) / 10) := by
  have hs : Real.sqrt 2 ≤ (3 / 2 : ℝ) := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hlocal : 1 + Real.sqrt 2 / 16 ≤ Real.exp (1 / 10 : ℝ) := by
    apply le_trans _ (Real.add_one_le_exp (1 / 10 : ℝ))
    linarith
  calc
    _ ≤ (Real.exp (1 / 10 : ℝ)) ^ K := pow_le_pow_left₀ (by positivity) hlocal K
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/QuadraticCenter/WeightedQuadraticCorrelation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

theorem weighted_normalized_quadratic_pair_bound {ι κ υ : Type*}
    (S : Finset ι) (W : Finset κ) (V : Finset υ) (σ : ι → ℝ) (ρ : ι → ℂ)
    (F : κ → ι → ℂ) (G : υ → ι → ℂ) (R d e v B : ℝ)
    (hR : 0 < R) (hd : 0 < d) (he : 0 < e) (hv : 0 < v)
    (hσ : ∀ s ∈ S, 0 < σ s)
    (hB : ∀ w ∈ W, ∀ z ∈ V, ‖∑ s ∈ S, ρ s * (F w s * conj (G z s))‖ ≤ B) :
    ‖∑ s ∈ S, ρ s *
      ((((Real.sqrt (R * d / (σ s * v)) : ℝ) : ℂ)⁻¹ * ∑ w ∈ W, F w s) *
        conj (((Real.sqrt (R * e / (σ s * v)) : ℝ) : ℂ)⁻¹ * ∑ z ∈ V, G z s) / (σ s : ℂ))‖ ≤
      v / (R * Real.sqrt (d * e)) * ((W.card : ℝ) * V.card * B) := by
  have hb := normalized_quadratic_pair_bound S W V σ (fun w s => ρ s * F w s) G
    R d e v B hR hd he hv hσ (by
      intro w hw z hz
      convert hB w hw z hz using 1
      congr 1
      apply Finset.sum_congr rfl
      intro s hs
      ring)
  convert hb using 1
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  rw [← Finset.mul_sum]
  ring

end Ostmann

end OAI

end
