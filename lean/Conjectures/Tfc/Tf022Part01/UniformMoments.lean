import Conjectures.Tfc.Tf022Part01.GroundBalance
import Conjectures.Tfc.Tf022Part01.BallComparison
namespace HardCap
open TfcTf000
noncomputable def momentBound (N : ℕ) (α p : ℝ) := (2*p*N/α)*trialBound N α p
theorem ground_uniform_moments {a : Parameters} {u : Profile a.N} (hu : IsGroundState a u)
    (hp : 1<a.p) (hq : 2≤a.q) :
    massL2 u+localLq a.q u ≤ momentBound a.N a.alpha a.p := by
  have ha := hu.isAdmissible.alpha_pos
  have hp0 : 0<a.p := by linarith
  have pp := hu.2.2.1.2.2
  rw [pohozaev_eq_localEnergy] at pp
  have id : interaction a u = (2*a.p*a.N/a.alpha)*energy a u := by
    rw [energy_eq_localEnergy,div_mul_eq_mul_div,eq_div_iff ha.ne']
    field_simp [hp0.ne'] at pp ⊢
    linear_combination -pp
  rw [← ground_moment_eq hu hp (by linarith),id]
  exact mul_le_mul_of_nonneg_left (trial_energy_bound hu hq) (by positivity)
end HardCap
