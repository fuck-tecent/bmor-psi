import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.PrefixToIntervals

/- Integer and mesh parameters for the endpoint scale.
Original goldbach-frontier authors and contributors; Apache-2.0. -/
namespace KcNpcShift

open Filter
open scoped Topology

noncomputable section

def meshScaleLoss (d : ℕ) : ℝ := (2 : ℝ) ^ (d + 8)

theorem endpoint_scale_pow {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh : 0 < h) :
    Endpoints.scale d h ^ d = (2 : ℝ) ^ (-(d : ℝ) - 3) * h := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  unfold Endpoints.scale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
    one_div, inv_mul_cancel₀ hdR.ne', Real.rpow_one]

theorem endpoint_scale_tendsto (d : ℕ) (hd : 2 ≤ d) :
    Tendsto (Endpoints.scale d) atTop atTop := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hc : 0 < (2 : ℝ) ^ (-(d : ℝ) - 3) := Real.rpow_pos_of_pos (by norm_num) _
  have hm : Tendsto (fun h : ℝ => (2 : ℝ) ^ (-(d : ℝ) - 3) * h) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hc).mpr tendsto_id
  change Tendsto (fun h : ℝ => ((2 : ℝ) ^ (-(d : ℝ) - 3) * h) ^ (1 / (d : ℝ))) atTop atTop
  exact (tendsto_rpow_atTop (one_div_pos.mpr hdR)).comp hm

theorem meshScaleLoss_coefficient (d : ℕ) :
    meshScaleLoss d * (2 : ℝ) ^ (-(d : ℝ) - 3) = 32 := by
  unfold meshScaleLoss
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have he : ((d + 8 : ℕ) : ℝ) + (-(d : ℝ) - 3) = ((5 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [he, Real.rpow_natCast]
  norm_num

theorem endpoint_scale_large_mesh (d : ℕ) (hd : 2 ≤ d) (Y0 : ℝ) :
    ∃ h0 : ℝ, 2 ≤ h0 ∧ ∀ h : ℝ, h0 ≤ h →
      let Y := Endpoints.scale d h
      let J := 16 * (Nat.floor h + 1)
      Y0 ≤ Y ∧ 1 < Y ∧ 1 ≤ J ∧ h ≤ (J : ℝ) ∧ (J : ℝ) ≤ 32 * h ∧
        (J : ℝ) ≤ meshScaleLoss d * Y ^ d := by
  obtain ⟨h1, hh1⟩ := eventually_atTop.mp
    ((endpoint_scale_tendsto d hd).eventually_ge_atTop (max 2 Y0))
  refine ⟨max 2 h1, le_max_left _ _, ?_⟩
  intro h hh
  let Y := Endpoints.scale d h
  let J := 16 * (Nat.floor h + 1)
  change Y0 ≤ Y ∧ 1 < Y ∧ 1 ≤ J ∧ h ≤ (J : ℝ) ∧ (J : ℝ) ≤ 32 * h ∧
    (J : ℝ) ≤ meshScaleLoss d * Y ^ d
  have hh2 : 2 ≤ h := (le_max_left _ _).trans hh
  have hhp : 0 < h := by linarith
  have hlarge : max 2 Y0 ≤ Y := hh1 h ((le_max_right _ _).trans hh)
  have hY2 : 2 ≤ Y := (le_max_left _ _).trans hlarge
  have hY0 : Y0 ≤ Y := (le_max_right _ _).trans hlarge
  have hJ1 : 1 ≤ J := by dsimp [J]; omega
  have hJlo : h ≤ (J : ℝ) := by
    have hf : h < (Nat.floor h : ℝ) + 1 := Nat.lt_floor_add_one h
    have hf0 : 0 ≤ (Nat.floor h : ℝ) := Nat.cast_nonneg _
    dsimp [J]
    push_cast
    linarith
  have hJhi : (J : ℝ) ≤ 32 * h := by
    have hf : (Nat.floor h : ℝ) ≤ h := Nat.floor_le hhp.le
    dsimp [J]
    push_cast
    linarith
  have hscale : Y ^ d = (2 : ℝ) ^ (-(d : ℝ) - 3) * h := endpoint_scale_pow hd hhp
  have hJpow : (J : ℝ) ≤ meshScaleLoss d * Y ^ d := by
    calc
      _ ≤ 32 * h := hJhi
      _ = meshScaleLoss d * Y ^ d := by
        rw [hscale, ← mul_assoc, meshScaleLoss_coefficient]
  exact ⟨hY0, by linarith, hJ1, hJlo, hJhi, hJpow⟩

end
end KcNpcShift
