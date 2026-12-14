import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.MomentBase

namespace GBDiag.MF

open Finset
open scoped BigOperators

private theorem zAv_linear (N₁ N₂ H c : ℕ) (b d : ℝ)
    (F₀ F₁ F₂ : ℤ → ℤ → ℤ → ℤ → ℝ) :
    zAv N₁ N₂ H c (fun i j k x =>
      F₂ i j k x - b * F₁ i j k x + d * F₀ i j k x) =
      zAv N₁ N₂ H c F₂ - b * zAv N₁ N₂ H c F₁ + d * zAv N₁ N₂ H c F₀ := by
  simp only [zAv, expect_add_distrib, expect_sub_distrib, ← mul_expect]

/-- The three moment estimates control the centred quadratic mean. The
    identity for the second moment uses independent choices from the same set. -/
theorem zAv_variance (N₁ N₂ H c : ℕ) (S : Finset ℤ) (U : ℤ → ℤ → ℤ → ℤ → ℝ)
    (G : ℤ → ℤ → ℤ → ℤ → ℤ → ℝ) (e : ℝ)
    (h₀ : |zAv N₁ N₂ H c U - 2^8| ≤ e)
    (h₁ : |zAv N₁ N₂ H c (fun i j k x => U i j k x * (𝔼 t ∈ S, G i j k x t)) - 2^20| ≤ e)
    (h₂ : |zAv N₁ N₂ H c (fun i j k x => 𝔼 t ∈ S, 𝔼 t' ∈ S,
      U i j k x * G i j k x t * G i j k x t') - 2^32| ≤ e) :
    zAv N₁ N₂ H c (fun i j k x => U i j k x * ((𝔼 t ∈ S, G i j k x t) - 2^12)^2)
      ≤ 2^26 * e := by
  have h := zAv_linear N₁ N₂ H c (2^13) (2^24) U
    (fun i j k x => U i j k x * (𝔼 t ∈ S, G i j k x t))
    (fun i j k x => 𝔼 t ∈ S, 𝔼 t' ∈ S, U i j k x * G i j k x t * G i j k x t')
  refine le_trans (le_of_eq (Eq.trans ?_ h)) ?_
  · apply congrArg (zAv N₁ N₂ H c)
    funext i j k x
    have hprod : (𝔼 t ∈ S, 𝔼 t' ∈ S, U i j k x * G i j k x t * G i j k x t') =
        U i j k x * (𝔼 t ∈ S, G i j k x t) * (𝔼 t ∈ S, G i j k x t) := by
      rw [Finset.mul_expect S (G i j k x) (U i j k x), Finset.expect_mul_expect]
    rw [hprod]
    ring
  · have he : 0 ≤ e := (abs_nonneg _).trans h₀
    linarith only [he, (abs_le.mp h₀).2, (abs_le.mp h₁).1, (abs_le.mp h₂).2]

end GBDiag.MF
