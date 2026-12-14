import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.EulerProductAtOne
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicIdealComparison
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.HarmanSieveCubic
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicSieveApplications
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.LargeModuliTypeIDifference
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicRayClassLFunction

/-!
# Final Closure Bridge for Heath-Brown (2001) Primes of the Form `a^3 + 2*b^3`

Assembles the precompiled pure-Mathlib infrastructure (`EulerProductAtOne`,
`ComparisonMainTerm`, `CubicIdealComparison`, `HarmanSieveCubic`,
`CubicSieveApplications`, `LargeModuliTypeIDifference`,
`CubicRayClassLFunction`, `Part2FromPart1`) into plug-and-play conditional
master closure theorems yielding the exact frozen statement
(`HeathBrown2001FrozenStatement`, Part 1 + Part 2) from explicit analytic inputs
produced by Module 9D (`CubicDedekindMellin`) and the final Type I / Type II
sieve assembly:

1. Exact frozen statement definition (`HeathBrown2001FrozenStatement`) and direct
   reductions from Part 1 (`frozen_of_part1`) and from the von Mangoldt asymptotic
   (`frozen_of_vonMangoldt_asymptotic`).
2. Route A (Ideal-Side Comparison & Harman Sieve Closure):
   - `primePairCount_asymptotic_of_ideal_comparison_diff`
   - `final_closure_of_ideal_comparison_diff`
   - `final_closure_of_ideal_comparison_fixedY_tendsto`
   - `final_closure_of_ideal_harman_sandwich`
   - `final_closure_of_ideal_buchstab_sieve`
   - `final_closure_of_ideal_role_reversal_and_upper`
3. Route B (von Mangoldt & Heath-Brown K = 3 Closure):
   - `final_closure_of_vonMangoldt_diff`
   - `final_closure_of_heathBrown_three`
   - `final_closure_of_vonMangoldt_buchstab_sieve`
4. Route C (Module 9D Nonvanishing & Analytic Interface):
   - `sqShift_eq_zero_or_one`
   - `rayHeckeLExt_ne_zero_on_re_one_of_caseB`: reduces full `Re(s) = 1`
     nonvanishing for all `(M, χ, j, k, t)` to the single Case B real-quadratic
     input `rayHeckeLExt χ 0 0 1 ≠ 0` from Module 9D.
   - `AnalyticMellinClosureInterface` and `final_closure_of_analytic_interface`.
   (The linear-norm wrapper `typeII_prim_bilinear_norm_le_sqrt` around
    `CubicTypeIIBilinearMaster.typeII_prim_bilinear_master_le` lives in
    `CubicFinalClosureBridgeTypeII.lean` to avoid the duplicate
    `HeathBrown2001.sum_inv_sq_Icc_le` name between `PrimePairReduction` and
    `CubicTypeIIBandClosure`.)
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators
open scoped Classical

/-! ## Section 1: Exact Frozen Target Statement & Core Bridges -/

/-- Exact frozen statement of `L-goldbach-heath-brown-2001-primes-x3-plus-2y3`
    (Part 1: asymptotic count of prime pairs `(a, b) in [1, N]^2` with `a^3 + 2*b^3` prime;
     Part 2: infinitely many primes `p = c₁^3 + c₂^3 + c₃^3` with `c₁, c₂, c₃ >= 1`). -/
def HeathBrown2001FrozenStatement : Prop :=
  letI := Classical.propDecidable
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
      p = c₁ ^ 3 + c₂ ^ 3 + c₃ ^ 3)

/-- Part 1 (for `primePairCount`) directly implies the full frozen statement (Part 1 + Part 2). -/
theorem frozen_of_part1
    (h1 : ∃ σ₀ : ℝ, 0 < σ₀ ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, 3 ≤ N₀ ∧
          ∀ N : ℕ, N₀ ≤ N →
            |primePairCount N - σ₀ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))| ≤
              ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) :
    HeathBrown2001FrozenStatement :=
  ⟨h1, part2_of_part1 h1⟩

/-- The von Mangoldt asymptotic `vonMangoldtCubicSum N = (sigma0 + o(1)) * N^2` directly
    implies the full frozen statement (Part 1 + Part 2). -/
theorem frozen_of_vonMangoldt_asymptotic
    (hΛ : ∀ δ : ℝ, 0 < δ →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |vonMangoldtCubicSum N - sigma0 * (N : ℝ) ^ 2| ≤ δ * (N : ℝ) ^ 2) :
    HeathBrown2001FrozenStatement :=
  frozen_of_part1 ⟨sigma0, sigma0_pos, part1_of_vonMangoldt_asymptotic sigma0_pos hΛ⟩

/-! ## Section 2: Route A — Ideal-Side Comparison & Harman Sieve Closure -/

/-- **Ideal-Side Comparison Asymptotic (Part 1)**:
    Uses `CubicIdealComparison.tendsto_idealMainTermConst_sigma0` and
    `CubicIdealComparison.tendsto_scaled_siftedCubicPrimeCount` to deduce
    `primePairCount N = (sigma0 + o(1)) * N^2 / (3 * log N)` from the ideal-side
    comparison difference bound `o(N^2 / log N)`. -/
theorem primePairCount_asymptotic_of_ideal_comparison_diff
    (hdiff : ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |primePairCount N -
          idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ)| ≤
          δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧
        ∀ N : ℕ, N₀ ≤ N →
          |primePairCount N - sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))| ≤
            ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  have hmain := Metric.tendsto_atTop.mp tendsto_idealMainTermConst_sigma0
  obtain ⟨Y₀, hY₀⟩ := hmain ε hε
  obtain ⟨Y, hYY₀, N₁, hN₁3, hN₁⟩ := hdiff (ε / 3) hε3 Y₀
  have hY_close : |idealMainTermConst Y - sigma0| < ε := by
    simpa [Real.dist_eq] using hY₀ Y hYY₀
  have hlim := Metric.tendsto_atTop.mp (tendsto_scaled_siftedCubicPrimeCount Y)
  obtain ⟨N₂, hN₂⟩ := hlim ε hε
  refine ⟨max N₁ (max N₂ 3), le_trans (le_max_right _ _) (le_max_right _ _), fun N hN => ?_⟩
  have hN_ge_N₁ : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge_N₂ : N₂ ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_ge_3 : 3 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hscale_pos : 0 < (N : ℝ) ^ 2 / (3 * Real.log (N : ℝ)) := by positivity
  have h1 : |primePairCount N -
      idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ)| ≤
      (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := hN₁ N hN_ge_N₁
  have h2_div : |idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) /
      ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) - idealMainTermConst Y| < ε := by
    simpa [Real.dist_eq] using hN₂ N hN_ge_N₂
  have h2 : |idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) -
      idealMainTermConst Y * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))| ≤
      (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    have hrew : idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) -
        idealMainTermConst Y * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) =
        (idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) /
          ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) - idealMainTermConst Y) *
          ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) := by
      field_simp [hN_pos.ne', hlog_pos.ne']
    rw [hrew, abs_mul, abs_of_pos hscale_pos]
    have hmul : |idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) /
        ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) - idealMainTermConst Y| *
        ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) ≤
        ε * ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_right h2_div.le hscale_pos.le
    have hrhs : ε * ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) =
        (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
    linarith
  have h3 : |idealMainTermConst Y * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) -
      sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))| ≤
      (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    have hrew : idealMainTermConst Y * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) -
        sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) =
        (idealMainTermConst Y - sigma0) * ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) := by ring
    rw [hrew, abs_mul, abs_of_pos hscale_pos]
    have hmul : |idealMainTermConst Y - sigma0| * ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) ≤
        ε * ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_right hY_close.le hscale_pos.le
    have hrhs : ε * ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) =
        (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
    linarith
  have hsplit : primePairCount N - sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) =
      (primePairCount N -
        idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ)) +
      (idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) -
        idealMainTermConst Y * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))) +
      (idealMainTermConst Y * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) -
        sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))) := by ring
  rw [hsplit]
  have ht1 := abs_add_le
    ((primePairCount N -
      idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ)) +
     (idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) -
      idealMainTermConst Y * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))))
    (idealMainTermConst Y * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) -
      sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)))
  have ht2 := abs_add_le
    (primePairCount N -
      idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ))
    (idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) -
      idealMainTermConst Y * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)))
  have hsum_eps : (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
      (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
      (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) =
      ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
  linarith

/-- **Final Closure (Route A1 — Ideal-Side Comparison Difference)**:
    Directly produces `HeathBrown2001FrozenStatement` (Part 1 + Part 2) from
    `|primePairCount N - idealCompScale N Y * siftedCubicPrimeCount (3 * N^3) Y| = o(N^2 / log N)`. -/
theorem final_closure_of_ideal_comparison_diff
    (hdiff : ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |primePairCount N -
          idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ)| ≤
          δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) :
    HeathBrown2001FrozenStatement :=
  frozen_of_part1 ⟨sigma0, sigma0_pos, primePairCount_asymptotic_of_ideal_comparison_diff hdiff⟩

/-- **Final Closure (Route A2 — Fixed-Y Tendsto Ideal Comparison)**:
    If for every sufficiently large fixed `Y >= Y_min`,
    `(primePairCount N - idealCompScale N Y * siftedCubicPrimeCount (3 * N^3) Y) / (N^2 / log N) -> 0`
    as `N -> infinity`, then `HeathBrown2001FrozenStatement` holds. -/
theorem final_closure_of_ideal_comparison_fixedY_tendsto
    {Y_min : ℕ}
    (htend : ∀ Y : ℕ, Y_min ≤ Y →
      Tendsto (fun N : ℕ =>
        (primePairCount N -
          idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ)) /
          (((N : ℝ) ^ 2) / Real.log (N : ℝ)))
        atTop (nhds 0)) :
    HeathBrown2001FrozenStatement := by
  apply final_closure_of_ideal_comparison_diff
  intro δ hδ Y₀
  let Y : ℕ := max Y₀ Y_min
  have hY_ge : Y_min ≤ Y := le_max_right Y₀ Y_min
  have hlim := Metric.tendsto_atTop.mp (htend Y hY_ge)
  obtain ⟨N₁, hN₁⟩ := hlim δ hδ
  refine ⟨Y, le_max_left Y₀ Y_min, max N₁ 3, le_max_right N₁ 3, fun N hN => ?_⟩
  have hN_ge_N₁ : N₁ ≤ N := le_trans (le_max_left N₁ 3) hN
  have hN_ge_3 : 3 ≤ N := le_trans (le_max_right N₁ 3) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hscale_pos : 0 < ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by positivity
  have hlt : |primePairCount N -
      idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ)| /
      (((N : ℝ) ^ 2) / Real.log (N : ℝ)) < δ := by
    have h0 := hN₁ N hN_ge_N₁
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hscale_pos] at h0
    exact h0
  rw [div_lt_iff₀ hscale_pos] at hlt
  have hrhs : δ * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) =
      δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
  linarith

/-- **Final Closure (Route A3 — Upper/Lower Harman Sieve Sandwich)**:
    Closes `HeathBrown2001FrozenStatement` from separate asymptotic lower and upper
    sieve bounds comparing `primePairCount N` against `idealCompScale N Y * siftedCubicPrimeCount`. -/
theorem final_closure_of_ideal_harman_sandwich
    (hlower : ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) -
          δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ) ≤ primePairCount N)
    (hupper : ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        primePairCount N ≤
          idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) +
          δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) :
    HeathBrown2001FrozenStatement := by
  apply frozen_of_part1
  refine ⟨sigma0, sigma0_pos, fun ε hε => ?_⟩
  have hε3 : 0 < ε / 3 := by positivity
  have hmain := Metric.tendsto_atTop.mp tendsto_idealMainTermConst_sigma0
  obtain ⟨Y₀, hY₀⟩ := hmain ε hε
  obtain ⟨Y₁, hY₁_ge, N₁, hN₁3, hlo⟩ := hlower (ε / 3) hε3 Y₀
  obtain ⟨Y₂, hY₂_ge, N₂, hN₂3, hhi⟩ := hupper (ε / 3) hε3 Y₀
  have hlim₁ := Metric.tendsto_atTop.mp (tendsto_scaled_siftedCubicPrimeCount Y₁)
  obtain ⟨N₃, hN₃⟩ := hlim₁ ε hε
  have hlim₂ := Metric.tendsto_atTop.mp (tendsto_scaled_siftedCubicPrimeCount Y₂)
  obtain ⟨N₄, hN₄⟩ := hlim₂ ε hε
  let N₀ : ℕ := max (max N₁ N₂) (max (max N₃ N₄) 3)
  have hN₀3 : 3 ≤ N₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨N₀, hN₀3, fun N hN => ?_⟩
  have hN_ge_N₁ : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_ge_N₂ : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_ge_N₃ : N₃ ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hN)
  have hN_ge_N₄ : N₄ ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hN)
  have hN_ge_3 : 3 ≤ N := le_trans hN₀3 hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hscale_pos : 0 < (N : ℝ) ^ 2 / (3 * Real.log (N : ℝ)) := by positivity
  have hY₁_close : |idealMainTermConst Y₁ - sigma0| < ε := by
    simpa [Real.dist_eq] using hY₀ Y₁ hY₁_ge
  have hY₂_close : |idealMainTermConst Y₂ - sigma0| < ε := by
    simpa [Real.dist_eq] using hY₀ Y₂ hY₂_ge
  have hB₁_div : |idealCompScale N Y₁ * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y₁ : ℝ) /
      ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) - idealMainTermConst Y₁| < ε := by
    simpa [Real.dist_eq] using hN₃ N hN_ge_N₃
  have hB₂_div : |idealCompScale N Y₂ * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y₂ : ℝ) /
      ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) - idealMainTermConst Y₂| < ε := by
    simpa [Real.dist_eq] using hN₄ N hN_ge_N₄
  have hB₁_diff : |idealCompScale N Y₁ * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y₁ : ℝ) -
      sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))| ≤
      2 * (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    have hrew1 : idealCompScale N Y₁ * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y₁ : ℝ) -
        idealMainTermConst Y₁ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) =
        (idealCompScale N Y₁ * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y₁ : ℝ) /
          ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) - idealMainTermConst Y₁) *
          ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) := by
      field_simp [hN_pos.ne', hlog_pos.ne']
    have ha1 : |idealCompScale N Y₁ * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y₁ : ℝ) -
        idealMainTermConst Y₁ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))| ≤
        (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
      rw [hrew1, abs_mul, abs_of_pos hscale_pos]
      have hmul := mul_le_mul_of_nonneg_right hB₁_div.le hscale_pos.le
      have hrhs : ε * ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) =
          (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
      linarith
    have ha2 : |idealMainTermConst Y₁ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) -
        sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))| ≤
        (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
      have hrew2 : idealMainTermConst Y₁ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) -
          sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) =
          (idealMainTermConst Y₁ - sigma0) * ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) := by ring
      rw [hrew2, abs_mul, abs_of_pos hscale_pos]
      have hmul := mul_le_mul_of_nonneg_right hY₁_close.le hscale_pos.le
      have hrhs : ε * ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) =
          (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
      linarith
    have hsp : idealCompScale N Y₁ * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y₁ : ℝ) -
        sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) =
        (idealCompScale N Y₁ * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y₁ : ℝ) -
          idealMainTermConst Y₁ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))) +
        (idealMainTermConst Y₁ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) -
          sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))) := by ring
    rw [hsp]
    have ht := abs_add_le
      (idealCompScale N Y₁ * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y₁ : ℝ) -
        idealMainTermConst Y₁ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)))
      (idealMainTermConst Y₁ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) -
        sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)))
    have hsum2 : (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
        (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) =
        2 * (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
    linarith
  have hB₂_diff : |idealCompScale N Y₂ * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y₂ : ℝ) -
      sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))| ≤
      2 * (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
    have hrew1 : idealCompScale N Y₂ * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y₂ : ℝ) -
        idealMainTermConst Y₂ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) =
        (idealCompScale N Y₂ * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y₂ : ℝ) /
          ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) - idealMainTermConst Y₂) *
          ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) := by
      field_simp [hN_pos.ne', hlog_pos.ne']
    have ha1 : |idealCompScale N Y₂ * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y₂ : ℝ) -
        idealMainTermConst Y₂ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))| ≤
        (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
      rw [hrew1, abs_mul, abs_of_pos hscale_pos]
      have hmul := mul_le_mul_of_nonneg_right hB₂_div.le hscale_pos.le
      have hrhs : ε * ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) =
          (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
      linarith
    have ha2 : |idealMainTermConst Y₂ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) -
        sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))| ≤
        (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
      have hrew2 : idealMainTermConst Y₂ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) -
          sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) =
          (idealMainTermConst Y₂ - sigma0) * ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) := by ring
      rw [hrew2, abs_mul, abs_of_pos hscale_pos]
      have hmul := mul_le_mul_of_nonneg_right hY₂_close.le hscale_pos.le
      have hrhs : ε * ((N : ℝ) ^ 2 / (3 * Real.log (N : ℝ))) =
          (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
      linarith
    have hsp : idealCompScale N Y₂ * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y₂ : ℝ) -
        sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) =
        (idealCompScale N Y₂ * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y₂ : ℝ) -
          idealMainTermConst Y₂ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))) +
        (idealMainTermConst Y₂ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) -
          sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ))) := by ring
    rw [hsp]
    have ht := abs_add_le
      (idealCompScale N Y₂ * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y₂ : ℝ) -
        idealMainTermConst Y₂ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)))
      (idealMainTermConst Y₂ * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)) -
        sigma0 * ((N : ℝ) ^ 2) / (3 * Real.log (N : ℝ)))
    have hsum2 : (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
        (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) =
        2 * (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
    linarith
  have hloN := hlo N hN_ge_N₁
  have hhiN := hhi N hN_ge_N₂
  have hB₁_lo := (abs_le.mp hB₁_diff).1
  have hB₂_hi := (abs_le.mp hB₂_diff).2
  have hsum_eps : 2 * (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
      (ε / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) =
      ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
  rw [abs_le]
  constructor <;> linarith

/-- **Final Closure (Route A4 — Ideal-Side Buchstab Sieve Decomposition)**:
    Combines `HarmanSieveCubic.abs_harmanSiftSum_le_of_buchstab` with
    `final_closure_of_ideal_comparison_diff` to reduce `HeathBrown2001FrozenStatement`
    directly to:
    (1) Type I sifted difference at `z₁(N)`,
    (2) Type II bilinear prime-step difference over `p ∈ [z₁(N), z₂(N))`,
    (3) Prime-power / small-prime boundary remainder `R(Y, N)`. -/
theorem final_closure_of_ideal_buchstab_sieve
    {X z₁ z₂ : ℕ → ℕ} {Δ : ℕ → ℕ → ℕ → ℝ} {R : ℕ → ℕ → ℝ}
    (hz : ∀ N : ℕ, 3 ≤ N → z₁ N ≤ z₂ N)
    (hbridge : ∀ Y N : ℕ, 3 ≤ N →
      |primePairCount N -
        idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ)| ≤
        |harmanSiftSum (X N) (Δ Y N) (z₂ N)| + |R Y N|)
    (hErr : ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |harmanSiftSum (X N) (Δ Y N) (z₁ N)| ≤ δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ) ∧
        (∑ p ∈ (Finset.Ico (z₁ N) (z₂ N)).filter Nat.Prime,
          |harmanSiftSum (X N / p) (fun m => Δ Y N (p * m)) p|) ≤
          δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ) ∧
        |R Y N| ≤ δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) :
    HeathBrown2001FrozenStatement := by
  apply final_closure_of_ideal_comparison_diff
  intro δ hδ Y₀
  obtain ⟨Y, hYY₀, N₀, hN₀3, hN₀⟩ := hErr (δ / 3) (by positivity) Y₀
  refine ⟨Y, hYY₀, N₀, hN₀3, fun N hN => ?_⟩
  have hN3 : 3 ≤ N := le_trans hN₀3 hN
  have hbr := hbridge Y N hN3
  have hb := abs_harmanSiftSum_le_of_buchstab (hz N hN3)
    (E₀ := |harmanSiftSum (X N) (Δ Y N) (z₁ N)|)
    (Ep := fun p => |harmanSiftSum (X N / p) (fun m => Δ Y N (p * m)) p|)
    le_rfl (fun _ _ => le_rfl)
  obtain ⟨h1, h2, h3⟩ := hN₀ N hN
  have hsum_d : (δ / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
      (δ / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) +
      (δ / 3) * ((N : ℝ) ^ 2) / Real.log (N : ℝ) =
      δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
  linarith

/-- **Final Closure (Route A5 — Harman Two-Step Role-Reversal Lower Bound + Upper Sieve)**:
    Uses `HarmanSieveCubic.harman_role_reversal_lower` for the lower bound on
    `primePairCount N` against `idealCompScale N Y * siftedCubicPrimeCount (3 * N^3) Y`
    together with an asymptotic upper sieve bound to close `HeathBrown2001FrozenStatement`. -/
theorem final_closure_of_ideal_role_reversal_and_upper
    {X z₁ z₂ : ℕ → ℕ} {a b : ℕ → ℕ → ℕ → ℝ} {good : ℕ → ℕ → ℕ → Prop}
    {R_lo R_hi : ℕ → ℕ → ℝ}
    (hz : ∀ N : ℕ, 3 ≤ N → z₁ N ≤ z₂ N)
    (ha_nn : ∀ Y N : ℕ, 3 ≤ N → ∀ n : ℕ, 0 ≤ a Y N n)
    (hbridge_lo : ∀ Y N : ℕ, 3 ≤ N →
      harmanSiftSum (X N) (a Y N) (z₂ N) - harmanSiftSum (X N) (b Y N) (z₂ N) - |R_lo Y N| ≤
        primePairCount N -
          idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ))
    (hbridge_hi : ∀ Y N : ℕ, 3 ≤ N →
      primePairCount N -
        idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ) ≤ R_hi Y N)
    (hErr : ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |harmanSiftSum (X N) (fun n => a Y N n - b Y N n) (z₁ N)| ≤
          δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ) ∧
        |∑ p ∈ (Finset.Ico (z₁ N) (z₂ N)).filter Nat.Prime,
          harmanSiftSum (X N / p) (fun m => a Y N (p * m) - b Y N (p * m)) (z₁ N)| ≤
          δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ) ∧
        |∑ p ∈ (Finset.Ico (z₁ N) (z₂ N)).filter Nat.Prime,
          ∑ q ∈ ((Finset.Ico (z₁ N) p).filter Nat.Prime).filter (fun q => good N p q),
            harmanSiftSum (X N / (p * q)) (fun m => a Y N (p * q * m) - b Y N (p * q * m)) q| ≤
          δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ) ∧
        (∑ p ∈ (Finset.Ico (z₁ N) (z₂ N)).filter Nat.Prime,
          ∑ q ∈ ((Finset.Ico (z₁ N) p).filter Nat.Prime).filter (fun q => ¬ good N p q),
            harmanSiftSum (X N / (p * q)) (fun m => b Y N (p * q * m)) q) ≤
          δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ) ∧
        |R_lo Y N| ≤ δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ) ∧
        R_hi Y N ≤ δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) :
    HeathBrown2001FrozenStatement := by
  apply final_closure_of_ideal_harman_sandwich
  · intro δ hδ Y₀
    obtain ⟨Y, hYY₀, N₀, hN₀3, hN₀⟩ := hErr (δ / 5) (by positivity) Y₀
    refine ⟨Y, hYY₀, N₀, hN₀3, fun N hN => ?_⟩
    have hN3 : 3 ≤ N := le_trans hN₀3 hN
    have hrev := harman_role_reversal_lower (X := X N) (z₁ := z₁ N) (z₂ := z₂ N)
      (a := a Y N) (b := b Y N) (ha_nn Y N hN3) (hz N hN3) (good N)
    have hbr := hbridge_lo Y N hN3
    obtain ⟨h1, h2, h3, h4, h5, _⟩ := hN₀ N hN
    have h1lo := (abs_le.mp h1).1
    have h2hi := (abs_le.mp h2).2
    have h3lo := (abs_le.mp h3).1
    have hsum_d : 5 * ((δ / 5) * ((N : ℝ) ^ 2) / Real.log (N : ℝ)) =
        δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring
    linarith
  · intro δ hδ Y₀
    obtain ⟨Y, hYY₀, N₀, hN₀3, hN₀⟩ := hErr δ hδ Y₀
    refine ⟨Y, hYY₀, N₀, hN₀3, fun N hN => ?_⟩
    have hN3 : 3 ≤ N := le_trans hN₀3 hN
    have hbr := hbridge_hi Y N hN3
    obtain ⟨_, _, _, _, _, h6⟩ := hN₀ N hN
    linarith

/-! ## Section 3: Route B — von Mangoldt & Heath-Brown K = 3 Closure -/

/-- **Final Closure (Route B1 — Direct von Mangoldt Comparison Difference)**:
    Instantiates `ComparisonMainTerm.part1_and_part2_of_mainTerm_and_diff` with
    `EulerProductAtOne.tendsto_mainTermConst_sigma0` to conclude
    `HeathBrown2001FrozenStatement` directly from the comparison difference bound. -/
theorem final_closure_of_vonMangoldt_diff
    (hdiff : ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |weightedSum (3 * N ^ 3) (compDiffWeight N Y)
          (fun n => ArithmeticFunction.vonMangoldt n)| ≤ δ * (N : ℝ) ^ 2) :
    HeathBrown2001FrozenStatement :=
  part1_and_part2_of_mainTerm_and_diff tendsto_mainTermConst_sigma0 hdiff

/-- **Final Closure (Route B2 — Heath-Brown K = 3 Decomposition at `z = 2 * N`)**:
    Uses `ComparisonMainTerm.vonMangoldtCubicSum_sub_comp_eq_heathBrown_three` at `z = 2 * N`
    (where `3 * N^3 <= (2 * N)^3`), `EulerProductAtOne.tendsto_mainTermConst_sigma0`,
    and `HarmanSieveCubic.vonMangoldt_asymptotic_of_heathBrown_three` to reduce
    `HeathBrown2001FrozenStatement` directly to bounding the three Heath-Brown terms
    (`j = 1` Type I and `j = 2, 3` Type II) by `o(N^2)`. -/
theorem final_closure_of_heathBrown_three
    (hT : ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |weightedSum (3 * N ^ 3) (compDiffWeight N Y)
          (fun n => (logArith * truncMoebius (2 * N)) n)| ≤ δ * (N : ℝ) ^ 2 ∧
        |weightedSum (3 * N ^ 3) (compDiffWeight N Y)
          (fun n => (zetaR * logArith * truncMoebius (2 * N) ^ 2) n)| ≤ δ * (N : ℝ) ^ 2 ∧
        |weightedSum (3 * N ^ 3) (compDiffWeight N Y)
          (fun n => (zetaR ^ 2 * logArith * truncMoebius (2 * N) ^ 3) n)| ≤ δ * (N : ℝ) ^ 2) :
    HeathBrown2001FrozenStatement := by
  apply frozen_of_vonMangoldt_asymptotic
  have hres := vonMangoldt_asymptotic_of_heathBrown_three
    (SΛ := vonMangoldtCubicSum)
    (M := fun Y N => compScale N (3 * N ^ 3) (primorial Y) *
      smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y))
    (T₁ := fun Y N => weightedSum (3 * N ^ 3) (compDiffWeight N Y)
      (fun n => (logArith * truncMoebius (2 * N)) n))
    (T₂ := fun Y N => weightedSum (3 * N ^ 3) (compDiffWeight N Y)
      (fun n => (zetaR * logArith * truncMoebius (2 * N) ^ 2) n))
    (T₃ := fun Y N => weightedSum (3 * N ^ 3) (compDiffWeight N Y)
      (fun n => (zetaR ^ 2 * logArith * truncMoebius (2 * N) ^ 3) n))
    (c := mainTermConst)
    (σ₀ := sigma0)
    tendsto_mainTermConst_sigma0
    tendsto_compScale_mul_smoothCompVonMangoldtSum_div_sq
    (fun Y N _ => vonMangoldtCubicSum_sub_comp_eq_heathBrown_three
      (N := N) (Y := Y) (z := 2 * N) (by ring_nf; omega))
    hT
  exact hres.1

/-- **Final Closure (Route B3 — von Mangoldt Buchstab Sieve)**:
    Connects `HarmanSieveCubic.vonMangoldt_asymptotic_of_buchstab_sieve`,
    `EulerProductAtOne.tendsto_mainTermConst_sigma0`, and
    `ComparisonMainTerm.tendsto_compScale_mul_smoothCompVonMangoldtSum_div_sq`
    directly to `HeathBrown2001FrozenStatement`. -/
theorem final_closure_of_vonMangoldt_buchstab_sieve
    {X z₁ z₂ : ℕ → ℕ} {Δ : ℕ → ℕ → ℕ → ℝ} {R : ℕ → ℕ → ℝ}
    (hz : ∀ N : ℕ, 3 ≤ N → z₁ N ≤ z₂ N)
    (hbridge : ∀ Y N : ℕ, 3 ≤ N →
      |vonMangoldtCubicSum N -
        compScale N (3 * N ^ 3) (primorial Y) *
          smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y)| ≤
        |harmanSiftSum (X N) (Δ Y N) (z₂ N)| + |R Y N|)
    (hErr : ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |harmanSiftSum (X N) (Δ Y N) (z₁ N)| ≤ δ * (N : ℝ) ^ 2 ∧
        (∑ p ∈ (Finset.Ico (z₁ N) (z₂ N)).filter Nat.Prime,
          |harmanSiftSum (X N / p) (fun m => Δ Y N (p * m)) p|) ≤ δ * (N : ℝ) ^ 2 ∧
        |R Y N| ≤ δ * (N : ℝ) ^ 2) :
    HeathBrown2001FrozenStatement := by
  apply frozen_of_vonMangoldt_asymptotic
  exact (vonMangoldt_asymptotic_of_buchstab_sieve
    (SΛ := vonMangoldtCubicSum)
    (M := fun Y N => compScale N (3 * N ^ 3) (primorial Y) *
      smoothCompVonMangoldtSum (3 * N ^ 3) (primorial Y))
    (R := R) (X := X) (z₁ := z₁) (z₂ := z₂) (Δ := Δ)
    (c := mainTermConst) (σ₀ := sigma0)
    tendsto_mainTermConst_sigma0
    tendsto_compScale_mul_smoothCompVonMangoldtSum_div_sq
    hz hbridge hErr).1

/-! ## Section 4: Route C — Module 9D Nonvanishing & Analytic Interface -/

/-- The integer carry `sqShift χ` lies in `{0, 1}`. -/
lemma sqShift_eq_zero_or_one {M : ℕ} (χ : RayChar M) :
    sqShift χ = 0 ∨ sqShift χ = 1 := by
  have h0 : 0 ≤ thetaOf χ := thetaOf_nonneg χ
  have h1 : thetaOf χ < 1 := thetaOf_lt_one χ
  have h0s : 0 ≤ thetaOf χ.sq := thetaOf_nonneg χ.sq
  have h1s : thetaOf χ.sq < 1 := thetaOf_lt_one χ.sq
  have heq : 2 * thetaOf χ = (sqShift χ : ℝ) + thetaOf χ.sq := two_mul_thetaOf_eq χ
  have hge : (-1 : ℝ) < (sqShift χ : ℝ) := by linarith
  have hlt : (sqShift χ : ℝ) < 2 := by linarith
  have hgeZ : (-1 : ℤ) < sqShift χ := by exact_mod_cast hge
  have hltZ : sqShift χ < 2 := by exact_mod_cast hlt
  omega

/-- **Complete Nonvanishing on `Re(s) = 1` from Module 9D Case B**:
    Combines the precompiled Case A theorem
    `CubicRayClassLFunction.rayHeckeLExt_ne_zero_of_sq_nontrivial_or_t_ne_zero`
    with the single remaining Case B real-quadratic nonvanishing input at `s = 1`
    produced by Module 9D (`CubicDedekindMellin`) to yield `rayHeckeLExt χ j k (1 + it) ≠ 0`
    for ALL `(M ≥ 1, χ, j, k, t)` with `(χ.isNontrivial ∨ (j, k) ≠ (0, 0) ∨ t ≠ 0)`. -/
theorem rayHeckeLExt_ne_zero_on_re_one_of_caseB
    (hCaseB : ∀ (M : ℕ), 1 ≤ M → ∀ (χ : RayChar M),
      χ.isNontrivial → ¬ χ.sq.isNontrivial → sqShift χ = 0 →
      rayHeckeLExt χ 0 0 1 ≠ 0)
    {M : ℕ} (hM : 1 ≤ M) (χ : RayChar M) (j k : ℤ) (t : ℝ)
    (hnt : χ.isNontrivial ∨ (j, k) ≠ (0, 0) ∨ t ≠ 0) :
    rayHeckeLExt χ j k (1 + (t : ℂ) * I) ≠ 0 := by
  by_cases hA : χ.sq.isNontrivial ∨ (2 * j + sqShift χ, 2 * k) ≠ (0, 0) ∨ t ≠ 0
  · exact rayHeckeLExt_ne_zero_of_sq_nontrivial_or_t_ne_zero hM χ j k t hA
  · push Not at hA
    obtain ⟨hsq_triv, h2jk, ht0⟩ := hA
    have h2j : 2 * j + sqShift χ = 0 := congrArg Prod.fst h2jk
    have h2k : 2 * k = 0 := congrArg Prod.snd h2jk
    have hk0 : k = 0 := by omega
    have hsh0 : sqShift χ = 0 := by
      rcases sqShift_eq_zero_or_one χ with h0 | h1
      · exact h0
      · omega
    have hj0 : j = 0 := by omega
    have hχ_nt : χ.isNontrivial := by
      rcases hnt with h1 | h2 | h3
      · exact h1
      · exfalso; exact h2 (by simp [hj0, hk0])
      · exfalso; exact h3 ht0
    subst hj0; subst hk0; subst ht0
    simpa using hCaseB M hM χ hχ_nt hsq_triv hsh0

/-- Bundled analytic closure interface separating Module 9D (`CubicDedekindMellin`)
    and the downstream Type I / Type II comparison assembly.
    Once populated, `final_closure_of_analytic_interface` yields the exact frozen
    statement (`HeathBrown2001FrozenStatement`, Part 1 + Part 2) in one line. -/
structure AnalyticMellinClosureInterface : Prop where
  /-- Case B real-quadratic ray-class L-function nonvanishing at `s = 1` from Module 9D. -/
  caseB_nonvanishing :
    ∀ (M : ℕ), 1 ≤ M → ∀ (χ : RayChar M),
      χ.isNontrivial → ¬ χ.sq.isNontrivial → sqShift χ = 0 →
      rayHeckeLExt χ 0 0 1 ≠ 0
  /-- Comparison difference bound implied by full `Re(s) = 1` nonvanishing
      together with Type I equidistribution and `typeII_prim_bilinear_master_le`. -/
  ideal_diff_of_nonvanishing :
    (∀ (M : ℕ), 1 ≤ M → ∀ (χ : RayChar M) (j k : ℤ) (t : ℝ),
      (χ.isNontrivial ∨ (j, k) ≠ (0, 0) ∨ t ≠ 0) →
      rayHeckeLExt χ j k (1 + (t : ℂ) * I) ≠ 0) →
    ∀ δ : ℝ, 0 < δ → ∀ Y₀ : ℕ, ∃ Y : ℕ, Y₀ ≤ Y ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
        |primePairCount N -
          idealCompScale N Y * (siftedCubicPrimeCount (3 * (N : ℝ) ^ 3) Y : ℝ)| ≤
          δ * ((N : ℝ) ^ 2) / Real.log (N : ℝ)

/-- One-line master closure from `AnalyticMellinClosureInterface` to the exact frozen
    statement (`HeathBrown2001FrozenStatement`, Part 1 + Part 2). -/
theorem final_closure_of_analytic_interface (I : AnalyticMellinClosureInterface) :
    HeathBrown2001FrozenStatement :=
  final_closure_of_ideal_comparison_diff
    (I.ideal_diff_of_nonvanishing (fun _ hM χ j k t hnt =>
      rayHeckeLExt_ne_zero_on_re_one_of_caseB I.caseB_nonvanishing hM χ j k t hnt))

end HeathBrown2001
