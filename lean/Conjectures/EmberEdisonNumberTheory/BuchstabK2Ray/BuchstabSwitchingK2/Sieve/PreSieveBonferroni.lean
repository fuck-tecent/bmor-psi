import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitching.Sieve.BonferroniHybrid
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-
Proof by Zhengwang Luo, Xidan Song and contributors to Buchstab Switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/Sieve/PreSieveBonferroni.lean
Directory layout and source formatting adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2

section PreSieveBonferroni

theorem bonf_bilinear_lower_real
    {αm I₀ αp βm I₁ βp : ℝ}
    (hI₀_nn : 0 ≤ I₀) (hI₁_nn : 0 ≤ I₁)
    (hα_lo : αm ≤ I₀) (hα_hi : I₀ ≤ αp)
    (hβ_lo : βm ≤ I₁) (hβ_hi : I₁ ≤ βp) :
    αp * βm + αm * βp - αp * βp ≤ I₀ * I₁ := by
  have hαp_nn : 0 ≤ αp := le_trans hI₀_nn hα_hi
  have hβp_nn : 0 ≤ βp := le_trans hI₁_nn hβ_hi
  have hprod : 0 ≤ (αp - I₀) * (βp - I₁) :=
    mul_nonneg (sub_nonneg.mpr hα_hi) (sub_nonneg.mpr hβ_hi)
  have h1 : 0 ≤ αp * (I₁ - βm) := mul_nonneg hαp_nn (sub_nonneg.mpr hβ_lo)
  have h2 : 0 ≤ (I₀ - αm) * βp := mul_nonneg (sub_nonneg.mpr hα_lo) hβp_nn
  linarith

theorem bonf_bilinear_upper_real
    {I₀ αp I₁ βp : ℝ}
    (hI₀_nn : 0 ≤ I₀) (hI₁_nn : 0 ≤ I₁)
    (hα_hi : I₀ ≤ αp) (hβ_hi : I₁ ≤ βp) :
    I₀ * I₁ ≤ αp * βp := by
  exact mul_le_mul hα_hi hβ_hi hI₁_nn (le_trans hI₀_nn hα_hi)

theorem bilinear_presieve_sum_lower
    (I : Finset ℕ) (a αm I₀ αp βm I₁ βp : ℕ → ℝ)
    (ha : ∀ n ∈ I, 0 ≤ a n)
    (hI₀_nn : ∀ n ∈ I, 0 ≤ I₀ n) (hI₁_nn : ∀ n ∈ I, 0 ≤ I₁ n)
    (hα_lo : ∀ n ∈ I, αm n ≤ I₀ n) (hα_hi : ∀ n ∈ I, I₀ n ≤ αp n)
    (hβ_lo : ∀ n ∈ I, βm n ≤ I₁ n) (hβ_hi : ∀ n ∈ I, I₁ n ≤ βp n) :
    ∑ n ∈ I, a n * (αp n * βm n + αm n * βp n - αp n * βp n) ≤
      ∑ n ∈ I, a n * (I₀ n * I₁ n) := by
  refine Finset.sum_le_sum fun n hn => ?_
  exact mul_le_mul_of_nonneg_left
    (bonf_bilinear_lower_real (hI₀_nn n hn) (hI₁_nn n hn)
      (hα_lo n hn) (hα_hi n hn) (hβ_lo n hn) (hβ_hi n hn))
    (ha n hn)

theorem bilinear_presieve_sum_upper
    (I : Finset ℕ) (a I₀ αp I₁ βp : ℕ → ℝ)
    (ha : ∀ n ∈ I, 0 ≤ a n)
    (hI₀_nn : ∀ n ∈ I, 0 ≤ I₀ n) (hI₁_nn : ∀ n ∈ I, 0 ≤ I₁ n)
    (hα_hi : ∀ n ∈ I, I₀ n ≤ αp n) (hβ_hi : ∀ n ∈ I, I₁ n ≤ βp n) :
    ∑ n ∈ I, a n * (I₀ n * I₁ n) ≤ ∑ n ∈ I, a n * (αp n * βp n) := by
  refine Finset.sum_le_sum fun n hn => ?_
  exact mul_le_mul_of_nonneg_left
    (bonf_bilinear_upper_real (hI₀_nn n hn) (hI₁_nn n hn) (hα_hi n hn) (hβ_hi n hn))
    (ha n hn)

theorem presieve_level_mul_le {d₀ D₀ d₁ D₁ : ℕ} (h₀ : d₀ ≤ D₀) (h₁ : d₁ ≤ D₁) :
    d₀ * d₁ ≤ D₀ * D₁ :=
  Nat.mul_le_mul h₀ h₁

end PreSieveBonferroni

end BuchstabSwitchingK2
