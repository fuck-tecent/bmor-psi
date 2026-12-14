import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LowerAssembly
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LowerBrun
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LowerMass
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LowerSplit
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LowModulus

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/LowerBound.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

open Dyadic2k.P3star.ForBaseTwo
open Dyadic2k.RI.ForBaseTwo

/-!
# A lower linear sieve at exponent 0.2501

The margin between 0.658 and 0.657 is shared equally among the
low-modulus error, the high-modulus error, and the contribution of
proper prime powers. The separate input HighStatement allows this
sieve to use a dispersion estimate with the precise progression.
-/

noncomputable section
namespace HBFixedSieve
open Dyadic2k.RI Filter

private theorem lower_error_budget {H L M N C l r t : ℝ} (hH : 0 ≤ H) (hL : 0 < L)
    (hmain : 658 / 1000 * (30 / 8) * C ≤ L * M)
    (hsieve : H / 32 * M + (l + r) ≤ N * L + t)
    (hl : |l| ≤ 1 / 3000 * (30 / 8) * C / 32 * (H / L))
    (hr : |r| ≤ 1 / 3000 * (30 / 8) * C / 32 * (H / L))
    (ht : t ≤ 1 / 3000 * (30 / 8) * C / 32 * (H / L)) :
    657 / 1000 * (30 / 8) * C / 32 * (H / L ^ 2) ≤ N := by
  rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hL)]
  have h1 := mul_le_mul_of_nonneg_left hmain hH
  have h2 := mul_le_mul_of_nonneg_right hsieve hL.le
  have h3 := mul_le_mul_of_nonneg_right (abs_le.mp hl).1 hL.le
  have h4 := mul_le_mul_of_nonneg_right (abs_le.mp hr).1 hL.le
  have h5 := mul_le_mul_of_nonneg_right ht hL.le
  rw [neg_mul, mul_assoc _ (H / L), div_mul_cancel₀ _ hL.ne'] at h3 h4
  rw [mul_assoc _ (H / L), div_mul_cancel₀ _ hL.ne'] at h5
  linarith only [h1, h2, h3, h4, h5]

theorem lower_bound (hg : Goldbach.Dyadic2k.HighModulus.DirichletGRH) (hh : HighStatement) :
    ∀ᶠ k : ℕ in atTop, (657 / 1000 : ℝ) * (30 / 8) * Cstar / 32 * mass (2 ^ k) ≤
      ((lowerSet (2 ^ k)).card : ℝ) := by
  let ε : ℝ := 1 / 3000 * (30 / 8) * Cstar / 32
  have hε : 0 < ε := by
    have hp := Cstar_pos
    unfold ε
    positivity
  obtain ⟨η, hη, hη', hsmall⟩ := exists_lower_brun
  obtain ⟨K, _, hlow⟩ := grh_low_saving hg 2 hε
  filter_upwards [hsmall, eventually_ge_atTop K, lower_mass hη hη', lower_high_error hh hg hη hε,
    prime_power_tail hε, dyadicCast_tendsto_atTop.eventually_gt_atTop (1 : ℝ),
    (dyadicFloorPower_tendsto hη).eventually_ge_atTop 5,
    (dyadicFloorPower_tendsto (by norm_num : (0 : ℝ) < 5499 / 10000)).eventually_gt_atTop 1,
    eventually_power_floor_dominates (by norm_num : (0 : ℝ) ≤ 2501 / 10000)
      (by norm_num : (2501 : ℝ) / 10000 < 5499 / 10000)]
    with k hbrun hk hmass hhigh htail hH hz hD hlev
  obtain ⟨sL, sU, hs⟩ := hbrun
  exact lower_error_budget (zero_le_one.trans hH.le) (Real.log_pos hH)
    (hmass sL sU hs _ (lower_level k)) (lower_sieve_ineq hs hz hD hlev)
    (hlow k hk _ (fun r _ => lowerW_bound hs le_rfl r)) (hhigh sL sU hs) htail

end HBFixedSieve
