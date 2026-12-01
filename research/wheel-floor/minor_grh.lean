import Mathlib
import Main
import Conjectures.Goldbach.GrhWindowsClassEnergy
import Conjectures.Goldbach.AnalyticLargeSieve

/-! Scratch: foundational GRH L² estimates toward the minor-arc floor. -/

namespace MinorGRH

open Finset MeasureTheory

noncomputable def Λw (k : ℕ) : ℝ := ArithmeticFunction.vonMangoldt k

noncomputable def E (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

noncomputable def Ssum (X : ℕ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (X + 1), (Λw k : ℂ) * E ((k : ℝ) * t)

theorem E_add (x y : ℝ) : E (x + y) = E x * E y := by
  simp only [E]; rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem conj_ofReal_mul_I (r : ℝ) : star ((r : ℂ) * Complex.I) = -((r : ℂ) * Complex.I) := by
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

theorem E_neg (x : ℝ) : star (E x) = E (-x) := by
  have hE : E (-x) = Complex.exp (-(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) := by
    simp only [E]; congr 1; push_cast; ring
  rw [hE]
  have hstar : star (Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    exact conj_ofReal_mul_I (2 * Real.pi * x)
  simpa only [E] using hstar

theorem E_zero : E 0 = 1 := by simp [E]

/-- Orthogonality of integer Fourier modes on the unit interval. -/
theorem integral_E_int (k : ℤ) :
    (∫ t in (0 : ℝ)..1, E ((k : ℝ) * t)) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk; simp [E_zero]
  · have hc : ((2 * Real.pi * Complex.I) * (k : ℂ)) ≠ 0 := by
      apply mul_ne_zero
      · exact mul_ne_zero (by norm_num) Complex.I_ne_zero
      · exact_mod_cast hk
    rw [if_neg hk]
    have hcongr : ∀ t : ℝ, E ((k : ℝ) * t) =
        Complex.exp (((2 * Real.pi * Complex.I) * (k : ℂ)) * (t : ℂ)) := by
      intro t; simp only [E]; congr 1; push_cast; ring
    simp_rw [hcongr]
    rw [integral_exp_mul_complex hc]
    have htop : Complex.exp (((2 * Real.pi * Complex.I) * (k : ℂ)) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show ((2 * Real.pi * Complex.I) * (k : ℂ)) * ((1 : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hbot : Complex.exp (((2 * Real.pi * Complex.I) * (k : ℂ)) * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [htop, hbot, sub_self, zero_div]

set_option maxHeartbeats 2000000 in
/-- Parseval for the prime exponential sum: the full-circle L² mass is the Λ² sum. -/
theorem parseval_Ssum (X : ℕ) :
    ∫ t in (0 : ℝ)..1, ‖Ssum X t‖ ^ 2 = ∑ k ∈ range (X + 1), (Λw k) ^ 2 := by
  have hcx (t : ℝ) : Ssum X t * star (Ssum X t) =
      ∑ j ∈ range (X + 1), ∑ k ∈ range (X + 1),
        (Λw j * Λw k : ℂ) * E (((j : ℝ) - (k : ℝ)) * t) := by
    simp only [Ssum, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal, E_neg]
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro k _
    calc ((Λw j : ℂ) * E ((j : ℝ) * t)) * (E (-((k : ℝ) * t)) * (Λw k : ℂ))
      _ = (Λw j * Λw k : ℂ) * (E ((j : ℝ) * t) * E (-((k : ℝ) * t))) := by ring
      _ = (Λw j * Λw k : ℂ) * E (((j : ℝ) - (k : ℝ)) * t) := by
        rw [show E ((j : ℝ) * t) * E (-((k : ℝ) * t)) = E (((j : ℝ) - (k : ℝ)) * t) by
          rw [← E_add]; congr 1; ring]
  have hint (j k : ℕ) :
      (∫ t in (0 : ℝ)..1, E (((j : ℝ) - (k : ℝ)) * t)) =
        if j = k then 1 else 0 := by
    have hcast : ((j : ℝ) - (k : ℝ)) = (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) := by push_cast; ring
    rw [hcast, integral_E_int]
    by_cases h : j = k
    · simp [h]
    · have hne : ((j : ℤ) - (k : ℤ) : ℤ) ≠ 0 := by
        intro hh; apply h; exact_mod_cast (sub_eq_zero.mp hh)
      simp [h, hne]
  have hcont (j k : ℕ) : Continuous (fun t : ℝ => E (((j : ℝ) - (k : ℝ)) * t)) := by
    have hE : Continuous E := by
      unfold E; continuity
    exact hE.comp (by continuity)
  have hInt : (∫ t in (0 : ℝ)..1, Ssum X t * star (Ssum X t)) =
      ∑ k ∈ range (X + 1), (Λw k : ℂ) * (Λw k : ℂ) := by
    calc (∫ t in (0 : ℝ)..1, Ssum X t * star (Ssum X t))
      _ = ∫ t in (0 : ℝ)..1, ∑ j ∈ range (X + 1), ∑ k ∈ range (X + 1),
          (Λw j * Λw k : ℂ) * E (((j : ℝ) - (k : ℝ)) * t) := by
        congr 1; funext t; exact hcx t
      _ = ∑ j ∈ range (X + 1), ∑ k ∈ range (X + 1),
          (Λw j * Λw k : ℂ) * (if j = k then (1 : ℂ) else 0) := by
        rw [intervalIntegral.integral_finsetSum]
        · apply Finset.sum_congr rfl; intro j _
          rw [intervalIntegral.integral_finsetSum]
          · apply Finset.sum_congr rfl; intro k _
            rw [intervalIntegral.integral_const_mul, hint]
          · intro k _
            exact (continuous_const.mul (hcont j k)).intervalIntegrable 0 1
        · intro j _
          exact (by continuity : Continuous (fun t : ℝ => ∑ k ∈ range (X + 1),
            (Λw j * Λw k : ℂ) * E (((j : ℝ) - (k : ℝ)) * t))).intervalIntegrable 0 1
      _ = ∑ k ∈ range (X + 1), (Λw k : ℂ) * (Λw k : ℂ) := by
        have hinner (j : ℕ) (hj : j ∈ range (X + 1)) :
            (∑ k ∈ range (X + 1), (Λw j * Λw k : ℂ) * (if j = k then 1 else 0)) =
              (Λw j : ℂ) * (Λw j : ℂ) := by
          have h1 : (∑ k ∈ range (X + 1), (Λw j * Λw k : ℂ) * (if j = k then 1 else 0)) =
              ∑ k ∈ (range (X + 1)).filter (fun k => j = k), (Λw j * Λw k : ℂ) := by
            simp_rw [mul_ite, mul_one, mul_zero]
            rw [← Finset.sum_filter]
          rw [h1]
          have h2 : (range (X + 1)).filter (fun k => j = k) = {j} := by
            ext k; simp only [mem_filter, mem_singleton]; aesop
          rw [h2, Finset.sum_singleton]
        calc (∑ j ∈ range (X + 1), ∑ k ∈ range (X + 1),
            (Λw j * Λw k : ℂ) * (if j = k then 1 else 0))
          _ = ∑ j ∈ range (X + 1), (Λw j : ℂ) * (Λw j : ℂ) := by
            apply Finset.sum_congr rfl; intro j hj; exact hinner j hj
          _ = ∑ k ∈ range (X + 1), (Λw k : ℂ) * (Λw k : ℂ) := by
            apply Finset.sum_congr rfl; intro j _; rfl
  have hcast : Complex.ofReal (∫ t in (0 : ℝ)..1, ‖Ssum X t‖ ^ 2) =
      ∫ t in (0 : ℝ)..1, Ssum X t * star (Ssum X t) := by
    rw [← intervalIntegral.integral_ofReal]
    congr 1; funext t
    have := Complex.mul_conj' (Ssum X t)
    simp [Complex.star_def] at this ⊢
    exact this.symm
  have hsum : (∑ k ∈ range (X + 1), (Λw k : ℂ) * (Λw k : ℂ)) =
      Complex.ofReal (∑ k ∈ range (X + 1), (Λw k) ^ 2) := by
    push_cast; apply Finset.sum_congr rfl; intro k _; ring
  rw [← Complex.ofReal_inj]
  rw [hcast, hInt, hsum]

end MinorGRH
