import Conjectures.Goldbach.KcTargetThm12Existence.InteriorAFacts

/- Adapted from zicanc, KcTargetThm12Asymptotic/AFacts.lean, d0eb482f7 (Apache-2.0). -/

namespace KcSieveInterior

open Finset Filter Asymptotics
open scoped Topology

/-- The explicit estimate in the existing short Mertens module. -/
def MertensShortEstimate : Prop :=
    ∀ β₀ : ℝ, β₀ < 1 → (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ), β₀ < s.re → DirichletCharacter.LFunction χ s ≠ 0) →
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 3 ≤ y →
      |(∑ p ∈ (Finset.Icc 1 (Nat.floor (y ^ 2))).filter (fun p : ℕ => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)) - Real.log 2| ≤
        C * y ^ (max ((1 + β₀) / 2) (5 / 6) - 1) * (Real.log y) ^ 2

theorem mertensBand_of_short (hshort : MertensShortEstimate) (hZ : ZeroFree) : MertensBand := by
  intro τ hτ
  obtain ⟨β₀, hβ₀, hzf⟩ := hZ
  obtain ⟨C, hC, hM⟩ := hshort β₀ hβ₀ hzf
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 - max ((1 + β₀) / 2) (5 / 6) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by
    have h0 : max ((1 + β₀) / 2) (5 / 6) < 1 := max_lt (by linarith) (by norm_num)
    linarith
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log x ^ (2 : ℝ) / x ^ δ) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_rpow_atTop 2 hδpos).tendsto_div_nhds_zero
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ (2 : ℝ) / x ^ δ < τ / C :=
    h1.eventually_lt_const (div_pos hτ hC)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp h2
  refine ⟨max T₀ 3, le_max_right _ _, fun y hy => ?_⟩
  have hy3 : 3 ≤ y := le_trans (le_max_right _ _) hy
  have h3 := hT₀ y (le_trans (le_max_left _ _) hy)
  have h4 := hM y hy3
  have hypos : 0 < y := by linarith
  have h5 : y ^ (max ((1 + β₀) / 2) (5 / 6) - 1) = (y ^ δ)⁻¹ := by
    rw [← Real.rpow_neg hypos.le]
    congr 1
    rw [hδ]
    ring
  have h7 : C * y ^ (max ((1 + β₀) / 2) (5 / 6) - 1) * (Real.log y) ^ 2
      = C * (Real.log y ^ (2 : ℝ) / y ^ δ) := by
    rw [h5, Real.rpow_two]
    ring
  rw [h7] at h4
  refine le_trans h4 ?_
  calc C * (Real.log y ^ (2 : ℝ) / y ^ δ) ≤ C * (τ / C) :=
        mul_le_mul_of_nonneg_left h3.le hC.le
    _ = τ := by field_simp

end KcSieveInterior
