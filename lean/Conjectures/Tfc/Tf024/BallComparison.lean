import Conjectures.Tfc.Tf039.AlphaZeroBall
import Conjectures.Tfc.Tf000.RestorationConsumer
import Conjectures.Tfc.Tf000.InteractionPositivity
namespace HardCap
open TfcTf000 AlphaZero Restoration
noncomputable def trialBound (N : ℕ) (a p : ℝ) := restoredEnergy N a p 1
  (interaction ⟨N,a,p,2⟩ (ballTrial N))
theorem trial_energy_bound {a : Parameters} {u : Profile a.N} (hu : IsGroundState a u)
    (hq : 2 ≤ a.q) : energy a u ≤ trialBound a.N a.alpha a.p := by
  have ha := hu.isAdmissible
  have hn : 0 < (a.N:ℝ) := by exact_mod_cast ha.N_pos
  have hα := ha.alpha_pos
  have hp := ha.p_pos
  have hq0 : 0 < a.q := by linarith
  let w := ballTrial a.N
  have hD : 0 < interaction a w := (ballTrial_admissible a).interaction_pos ha (ballTrial_nonzero ha.1)
  have hcost : localEnergy a w = 1/2+1/a.q := by
    simp [w,localEnergy,ballTrial_massL2 ha.1,ballTrial_localLq ha.1 hq0]
  have hC : 0 < localEnergy a w := by rw [hcost]; positivity
  have hC1 : localEnergy a w ≤ 1 := by
    rw [hcost]; have hh := (div_le_iff₀ hq0).2 (show 1 ≤ (1/2:ℝ)*a.q by linarith); linarith
  apply (ground_le_restored_energy hu w (ballTrial_admissible a) (ballTrial_nonzero ha.1) hC hD).trans
  change restoredEnergy _ _ _ _ (interaction a w) ≤ restoredEnergy _ _ _ 1 (interaction a w)
  have hbase := restoringRatio_pos hn hα hp hC hD
  have hscale : restoringRatio a.N a.alpha a.p (localEnergy a w) (interaction a w) ≤
      restoringRatio a.N a.alpha a.p 1 (interaction a w) := by
    unfold restoringRatio
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC1 (by positivity)) (by positivity)
  unfold restoredEnergy
  apply mul_le_mul _ (Real.rpow_le_rpow hbase.le hscale (by positivity)) (Real.rpow_nonneg hbase.le _) (by positivity)
  exact mul_le_mul_of_nonneg_left hC1 (by positivity)
end HardCap
