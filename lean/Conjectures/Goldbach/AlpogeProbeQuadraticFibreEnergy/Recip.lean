import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.Defs
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.RecipLower
import Conjectures.Goldbach.AlpogeProbeQuadraticFibreEnergy.RecipUpper

/-!
Combining the full prime sum and deletions. In the scale
y = log log N the cutoff retains 0.99 y and the deleted mass is
at most a constant times 1 + log y.
-/

noncomputable section
open Filter Real
namespace ProbeSieve

private theorem recip_room (y : ℝ) (hy : 100 * (10 + 100 * log 10000) ≤ y) :
    10 + 100 * (1 + log y) ≤ (2/100:ℝ) * y := by
  have hp : 0 < y := lt_of_lt_of_le (by positivity) hy
  have h := Real.log_le_sub_one_of_pos (show 0 < y / 10000 by positivity)
  rw [Real.log_div hp.ne' (by norm_num)] at h
  linarith

theorem recip :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ D : ℕ, 0 < D → D ≤ N^100 →
      (97/100:ℝ) * Real.log (Real.log (N:ℝ)) ≤ (∑ p ∈ ps N D, 1 / (p:ℝ)) ∧
      (∑ p ∈ ps N D, 1 / (p:ℝ)) ≤ 25 * Real.log (Real.log (N:ℝ)) := by
  have hL : Tendsto (fun N : ℕ => Real.log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hY : Tendsto (fun N : ℕ => Real.log (Real.log (N:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hL
  have hcut : Tendsto cut atTop atTop :=
    Real.tendsto_exp_atTop.comp
      ((tendsto_rpow_atTop (show 0 < (99/100:ℝ) by norm_num)).comp hL)
  filter_upwards [hL.eventually (eventually_gt_atTop 0), hcut.eventually (eventually_ge_atTop 2),
    hY.eventually (eventually_ge_atTop (100 * (10 + 100 * log 10000))),
    recip_del] with N hl hN hy hd
  intro D hp hb
  obtain ⟨h₁,h₂⟩ := hd D hp hb
  refine ⟨?_,h₂⟩
  have h₃ := recip_lower_real (cut N) hN
  have hid : Real.log (Real.log (cut N)) = 99/100 * Real.log (Real.log (N:ℝ)) := by
    rw [cut,Real.log_exp,Real.log_rpow hl]
  rw [hid] at h₃
  linarith only [h₁,h₃,recip_room _ hy]

end ProbeSieve
