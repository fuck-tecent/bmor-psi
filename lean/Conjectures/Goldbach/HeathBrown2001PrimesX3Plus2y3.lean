import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIISuperBox
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIBuchstabBridge

theorem Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3 : (letI := Classical.propDecidable;
(∃ σ₀ : ℝ, 0 < σ₀ ∧
  ∀ ε : ℝ, 0 < ε →
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N →
        |(∑ a ∈ Finset.Icc 1 N,
            (((Finset.Icc 1 N).filter
                (fun b : ℕ => (a ^ 3 + 2 * (b ^ 3)).Prime)).card : ℝ)) -
         σ₀ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))| ≤
          ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) ∧
(∀ P₀ : ℕ,
  ∃ (p c₁ c₂ c₃ : ℕ),
    P₀ ≤ p ∧ p.Prime ∧ 1 ≤ c₁ ∧ 1 ≤ c₂ ∧ 1 ≤ c₃ ∧
    p = c₁ ^ 3 + c₂ ^ 3 + c₃ ^ 3)) :=
  HeathBrown2001.final_closure_of_typeII_topSlice
    (HeathBrown2001.typeII_topSlice_of_dyadic HeathBrown2001.typeII_dyadic_conv_diff_bound)
