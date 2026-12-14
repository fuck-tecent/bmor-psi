import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SwitchGrid
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SelbergUpper
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.SwitchError

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/SwitchBounds.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

open Dyadic2k.P3star.ForBaseTwo

/-!
# Summing a switched upper sieve over the geometric grid

A power saving for a single cell absorbs the logarithmic number of cells
as well as the exceptional products with a repeated factor.
-/

noncomputable section
namespace HBFixedSieve
open Filter

private theorem switchSteps_le {H : ℕ} (hl : 1 ≤ Real.log H) :
    (switchSteps H : ℝ) ≤ (1 / Real.log switchRatio + 1) * Real.log H := by
  have hr := Real.log_pos switchRatio_gt_one
  have hlog := zero_le_one.trans hl
  refine (Nat.ceil_lt_add_one (div_nonneg hlog hr.le)).le.trans ?_
  rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
  exact add_le_add_right hl _

theorem switch_loss {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop,
      (switchSteps H : ℝ) ^ 3 * (H : ℝ) ^ ((9997 : ℝ) / 10000) / 6 +
        (H : ℝ) ^ ((7 : ℝ) / 8) ≤ ε * mass H := by
  let c := 1 / Real.log switchRatio + 1
  let d := c ^ 3 / 6 + 1
  have hc : 0 < c := by
    have := Real.log_pos switchRatio_gt_one
    unfold c
    positivity
  have hd : 0 < d := by unfold d; positivity
  have hlim := (isLittleO_log_rpow_rpow_atTop 5
    (show 0 < (3 : ℝ) / 10000 by norm_num)).bound (div_pos hε hd)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hlim,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    (eventually_ge_atTop 1 : ∀ᶠ H : ℕ in atTop, 1 ≤ H)] with H hlim hl hH
  change 1 ≤ Real.log H at hl
  have hl' := zero_lt_one.trans_le hl
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hp := zero_lt_one.trans_le hH'
  have h5 : Real.log H ^ 5 ≤ ε / d * (H : ℝ) ^ ((3 : ℝ) / 10000) := by
    change ‖Real.log H ^ (5 : ℝ)‖ ≤ ε / d * ‖(H : ℝ) ^ ((3 : ℝ) / 10000)‖ at hlim
    rwa [Real.rpow_ofNat, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (by positivity)] at hlim
  have h3 : (H : ℝ) ^ ((7 : ℝ) / 8) ≤
      Real.log H ^ 3 * (H : ℝ) ^ ((9997 : ℝ) / 10000) :=
    (Real.rpow_le_rpow_of_exponent_le hH' (by norm_num : (7 : ℝ) / 8 ≤ 9997 / 10000)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hl))
  rw [mass, ← mul_div_assoc, le_div_iff₀ (sq_pos_of_pos hl')]
  calc
    _ ≤ ((c * Real.log H) ^ 3 * (H : ℝ) ^ ((9997 : ℝ) / 10000) / 6 +
        Real.log H ^ 3 * (H : ℝ) ^ ((9997 : ℝ) / 10000)) * Real.log H ^ 2 := by
      gcongr
      exact switchSteps_le hl
    _ = d * Real.log H ^ 5 * (H : ℝ) ^ ((9997 : ℝ) / 10000) := by unfold d; ring
    _ ≤ d * (ε / d * (H : ℝ) ^ ((3 : ℝ) / 10000)) * (H : ℝ) ^ ((9997 : ℝ) / 10000) := by
      gcongr
    _ = ε * (H : ℝ) := by
      rw [← mul_assoc, mul_div_cancel₀ _ hd.ne', mul_assoc, ← Real.rpow_add hp]
      norm_num

private theorem switch_sum {H : ℕ} (hH : 1 < H) (htrip :
    ((tripleSet H).card : ℝ) ≤ 6 * (1485/10000 : ℝ) * ((H : ℝ)/4) / Real.log H)
    (hsieve : ∀ i ∈ switchGrid H, ((switchSifted H (switchCell H i)).card : ℝ) ≤
      (4.015 * (30/8) * Cstar / Real.log H) * (((switchCell H i).card : ℝ) / 8) +
        (H : ℝ) ^ ((9997 : ℝ) / 10000)) :
    ((switchSet H).card : ℝ) ≤ 4.015 * (1485/10000) * (30/8) * Cstar / 32 * mass H +
      ((switchSteps H : ℝ) ^ 3 * (H : ℝ) ^ ((9997 : ℝ) / 10000) / 6 +
        (H : ℝ) ^ ((7 : ℝ) / 8)) := by
  have hlog : 0 < Real.log H := Real.log_pos (by exact_mod_cast hH)
  have hc := Cstar_pos
  have ht := (switchCell_sum H).trans htrip
  have hu := (switchedTriples_le_sum H).trans (Finset.sum_le_sum hsieve)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_const,
    nsmul_eq_mul] at hu
  have hst := switchGrid_card H
  have htr : ((switchedTriples H).card : ℝ) ≤
      4.015 * (30/8) * Cstar / Real.log H * ((6 * (1485/10000) * ((H : ℝ)/4) / Real.log H) / 8) +
        (switchSteps H : ℝ) ^ 3 * (H : ℝ) ^ ((9997 : ℝ) / 10000) := by
    apply hu.trans
    gcongr
  refine (switchSet_le_ordered (zero_lt_one.trans hH)).trans
    ((add_le_add_left (div_le_div_of_nonneg_right htr (by norm_num : (0 : ℝ) ≤ 6)) _).trans_eq ?_)
  unfold mass
  ring

/-- A uniform estimate on each rectangular cell suffices. The constant
in front of the main term can approach the product of the Selberg
constant and the volume bound from above. -/
theorem switch_of_cells {c : ℝ} (hc : 4.015 * (1485/10000) < c) :
    ∀ᶠ H : ℕ in atTop,
      ((tripleSet H).card : ℝ) ≤ 6 * (1485/10000 : ℝ) * ((H : ℝ)/4) / Real.log H →
      (∀ i ∈ switchGrid H, ∀ d : ℕ, 1 ≤ d → Nat.Coprime d 30 →
        (d : ℝ) ≤ (H : ℝ) ^ ((499 : ℝ) / 1000) →
        |(((switchCell H i).filter (fun t =>
          switchProd t % 30 = 13 ∧ d ∣ 4 * switchProd t + 1)).card : ℝ) -
          ((switchCell H i).card : ℝ) / (8 * (d.totient : ℝ))| ≤
            (H : ℝ) ^ ((5005 : ℝ) / 10000)) →
      ((switchSet H).card : ℝ) ≤ c * (30/8) * Cstar / 32 * mass H := by
  let ε := (c - 4.015 * (1485/10000)) * (30/8) * Cstar / 32
  have hε : 0 < ε := by
    have := sub_pos.mpr hc
    have := Cstar_pos
    unfold ε
    positivity
  filter_upwards [eventually_gt_atTop 1, switch_loss hε, selberg_upper (α := ℕ × ℕ × ℕ)]
    with H hH hl hu
  intro ht he
  refine (switch_sum hH ht ?_).trans ((add_le_add_right hl _).trans_eq ?_)
  · intro i hi
    refine hu ((switchCell H i).filter fun t => switchProd t % 30 = 13)
      (fun t => 4 * switchProd t + 1) (((switchCell H i).card : ℝ) / 8) (by positivity) ?_
    intro d hd hD h30
    rw [Finset.filter_filter, div_div]
    exact he i hi d hd h30 hD
  · unfold ε
    ring

theorem switch_of_triple_bound (hg : Goldbach.Dyadic2k.HighModulus.DirichletGRH)
    {c : ℝ} (hc : 4.015 * (1485/10000) < c) :
    ∀ᶠ H : ℕ in atTop,
      ((tripleSet H).card : ℝ) ≤ 6 * (1485/10000 : ℝ) * ((H : ℝ)/4) / Real.log H →
      ((switchSet H).card : ℝ) ≤ c * (30/8) * Cstar / 32 * mass H := by
  filter_upwards [switch_of_cells hc, switchBox_error hg] with H hs hb
  intro ht
  apply hs ht
  intro i hi d hd h30 hD
  exact hb _ _ _ _ _ _ d (le_switchLeft H i.1) (le_switchLeft H i.2.1) (le_switchLeft H i.2.2)
    (switchGrid_prod hi) hd h30 hD

end HBFixedSieve
