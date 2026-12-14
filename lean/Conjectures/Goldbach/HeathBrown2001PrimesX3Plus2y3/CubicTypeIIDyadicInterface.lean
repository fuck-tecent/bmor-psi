import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIRoughWindow

/-!
# Pinned Interface for Master Dyadic Type II Convolution Cancellation

Defines `TypeIIDyadicConvDiffHyp`, the exact shared contract between:
- `CubicTypeIISuperBox` (proving `typeII_dyadic_conv_diff_bound : TypeIIDyadicConvDiffHyp`
  by combining `typeII_aSide_replace_conv_by_zStarModel`, `typeII_bSide_replace_conv_by_zStarModel`,
  and `zStarModel_rough_main_term_diff_bound`), and
- `CubicTypeIIBuchstabBridge` (proving `typeII_topSlice_of_dyadic : TypeIIDyadicConvDiffHyp →
  TypeIITopSliceCancellationHyp` by assembling Band A and Band B via power-interval decoupling
  and `MultiBrun`).
-/

namespace HeathBrown2001

open scoped BigOperators Classical

noncomputable section

/-- **Master Dyadic Type II Convolution Difference Hypothesis**:
    For every `τ ∈ (0, 1/12)` and `r ≥ 1`, there exist `Y₀ ≥ 24` and a `Y`-independent
    constant `C_Y > 0` such that for every `Y ≥ Y₀`, there exist `C_N > 0` and `N₀ ≥ 16`
    such that for all `N ≥ N₀`, dyadic `D ∈ [X^(1/3 + τ), X^(1/2 - τ)]` (`X = 3 * N^3`),
    `U_lo ≥ X^(2*τ)`, `P_hi ≤ X` (with the `r = 1` boundary condition), and any `S_prev`
    with `u ≤ D / D^(2*τ)`, `zStar D`-rough, and `∀ q | u, 2*D / u < q`,
    the `a`-side minus `b`-side Type II convolution sum on `(D, 2*D]` is bounded by
    `C_Y * (1 / Y) * S_A0 * (N^2 / L^2) + C_N * (S_A0 + 1) * (N^2 * (log L + 1)^2 / L^3)`. -/
def TypeIIDyadicConvDiffHyp : Prop :=
  ∀ {τ : ℝ}, 0 < τ → τ < 1 / 12 → ∀ {r : ℕ}, 1 ≤ r →
  ∃ (Y₀ : ℕ) (C_Y : ℝ), 24 ≤ Y₀ ∧ 0 < C_Y ∧
    ∀ {Y : ℕ}, Y₀ ≤ Y →
      ∃ (C_N : ℝ) (N₀ : ℕ), 0 < C_N ∧ 16 ≤ N₀ ∧
        ∀ (N : ℕ), N₀ ≤ N →
          let X : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
          let L : ℝ := Real.log (N : ℝ)
          ∀ {D : ℝ} {U_lo P_hi : ℕ},
            X ^ ((1 : ℝ) / 3 + τ) ≤ D → D ≤ X ^ ((1 : ℝ) / 2 - τ) →
            X ^ (2 * τ) ≤ (U_lo : ℝ) → (P_hi : ℝ) ≤ X →
            (r = 1 → (U_lo : ℝ) ≤ (X / (Real.log X) ^ 4) / (2 * D) ∧ X / D ≤ (P_hi : ℝ)) →
            ∀ (S_prev : Finset ℕ),
              (∀ u ∈ S_prev, 1 ≤ u ∧ (u : ℝ) ≤ D / D ^ (2 * τ) ∧
                (∀ q : ℕ, q.Prime → q < zStar D → ¬ q ∣ u) ∧
                (∀ q : ℕ, q.Prime → q ∣ u → 2 * D / (u : ℝ) < (q : ℝ))) →
              let M_set := primeProdSet r U_lo P_hi
              let A0 := (fundDomainFinset (D / D ^ (2 * τ))).filter (fun α₀ => α₀.norm.natAbs ∈ S_prev)
              let S_A0 : ℝ := ∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ)
              |∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (3 * N ^ 3 / m) (zStar D)).filter
                    (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
                  idealDiffWeight N Y (m * d) *
                    (if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0)| ≤
                C_Y * (1 / (Y : ℝ)) * S_A0 * ((N : ℝ) ^ 2 / L ^ 2) +
                C_N * (S_A0 + 1) * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 3)

end

end HeathBrown2001
