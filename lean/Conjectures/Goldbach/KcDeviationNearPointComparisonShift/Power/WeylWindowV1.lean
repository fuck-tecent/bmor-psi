import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylInverseInitialV1

open Finset
open scoped Classical

noncomputable section
namespace KcNpcShift

def powerPhase (d : ℕ) (α ξ : ℝ) : Polynomial ℝ :=
  Polynomial.C α * Polynomial.X ^ d + Polynomial.C ξ * Polynomial.X

theorem powerPhase_degree (d : ℕ) (α ξ : ℝ) (hd : 1 ≤ d) :
    (powerPhase d α ξ).natDegree ≤ d := by
  have hlin : (Polynomial.C ξ * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
    simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le ξ 1
  exact (Polynomial.natDegree_add_le _ _).trans
    (max_le (Polynomial.natDegree_C_mul_X_pow_le α d) (hlin.trans hd))

theorem powerPhase_coeff (d : ℕ) (α ξ : ℝ) (hd : 2 ≤ d) :
    (powerPhase d α ξ).coeff d = α := by
  simp only [powerPhase, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, ite_true, if_neg (by omega : d ≠ 1), add_zero]

theorem powerPhase_eval (d : ℕ) (α ξ x : ℝ) :
    (powerPhase d α ξ).eval x = α * x ^ d + ξ * x := by
  simp only [powerPhase, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

theorem inverse_weyl_translated (d : ℕ) (hd : 1 ≤ d) (P : Polynomial ℝ)
    (hP : P.natDegree ≤ d) (u : ℝ) (N ℓ : ℕ) (hN : 1 ≤ N) (hℓ : ℓ ≤ N)
    (T : ℝ) (hT : 2 ≤ T)
    (hlarge : (N : ℝ) / T ≤
      ‖∑ n ∈ Icc 1 ℓ, KcNpc.eK (P.eval ((n : ℝ) + u))‖) :
    ∃ r : ℕ, ∃ a : ℤ, 1 ≤ r ∧ (r : ℝ) ≤ T ^ (inverseExponent d) ∧
      |(r : ℝ) * P.coeff d - (a : ℝ)| ≤
        T ^ (inverseExponent d) / (N : ℝ) ^ d := by
  have hdeg : (Polynomial.taylor u P).natDegree ≤ d := by
    simpa only [Polynomial.natDegree_taylor] using hP
  have heval (n : ℕ) : (Polynomial.taylor u P).eval (n : ℝ) =
      P.eval ((n : ℝ) + u) := by
    simp only [Polynomial.taylor_apply, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C]
  have hlarge' : (N : ℝ) / T ≤ ‖polyNatWave (Polynomial.taylor u P) ℓ‖ := by
    simpa only [polyNatWave, heval] using hlarge
  obtain ⟨r, a, hr1, hrT, ha⟩ :=
    inverse_weyl_initial d hd (Polynomial.taylor u P) hdeg N ℓ hN hℓ T hT hlarge'
  rw [taylor_coeff_top P d hP u] at ha
  exact ⟨r, a, hr1, hrT, ha⟩

theorem inverse_power_interval (d : ℕ) (hd : 2 ≤ d) (α ξ u : ℝ)
    (N ℓ : ℕ) (hN : 1 ≤ N) (hℓ : ℓ ≤ N) (T : ℝ) (hT : 2 ≤ T)
    (hlarge : (N : ℝ) / T ≤ ‖∑ n ∈ Icc 1 ℓ,
      KcNpc.eK (α * ((n : ℝ) + u) ^ d + ξ * ((n : ℝ) + u))‖) :
    ∃ r : ℕ, ∃ a : ℤ, 1 ≤ r ∧ (r : ℝ) ≤ T ^ (inverseExponent d) ∧
      |(r : ℝ) * α - (a : ℝ)| ≤ T ^ (inverseExponent d) / (N : ℝ) ^ d := by
  have hlarge' : (N : ℝ) / T ≤ ‖∑ n ∈ Icc 1 ℓ,
      KcNpc.eK ((powerPhase d α ξ).eval ((n : ℝ) + u))‖ := by
    simpa only [powerPhase_eval] using hlarge
  obtain ⟨r, a, hr1, hrT, ha⟩ := inverse_weyl_translated d (by omega)
    (powerPhase d α ξ) (powerPhase_degree d α ξ (by omega)) u N ℓ hN hℓ T hT hlarge'
  rw [powerPhase_coeff d α ξ hd] at ha
  exact ⟨r, a, hr1, hrT, ha⟩

theorem minor_power_interval (d : ℕ) (hd : 2 ≤ d) (α ξ u : ℝ)
    (N ℓ : ℕ) (hN : 1 ≤ N) (hℓ : ℓ ≤ N) (T : ℝ) (hT : 2 ≤ T)
    (hminor : ∀ r : ℕ, ∀ a : ℤ, 1 ≤ r → (r : ℝ) ≤ T ^ (inverseExponent d) →
      T ^ (inverseExponent d) / (N : ℝ) ^ d < |(r : ℝ) * α - (a : ℝ)|) :
    ‖∑ n ∈ Icc 1 ℓ,
      KcNpc.eK (α * ((n : ℝ) + u) ^ d + ξ * ((n : ℝ) + u))‖ < (N : ℝ) / T := by
  by_contra hn
  obtain ⟨r, a, hr1, hrT, ha⟩ :=
    inverse_power_interval d hd α ξ u N ℓ hN hℓ T hT (le_of_not_gt hn)
  exact (hminor r a hr1 hrT).not_ge ha

end KcNpcShift
