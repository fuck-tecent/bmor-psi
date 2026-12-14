import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.SmallRaw

/- Removing the auxiliary primorial. The tolerance for the box correlation
can be chosen uniformly in every reduced class before fixing w. -/
namespace GBDiag
open Filter

theorem average_energy : EnergySmall := by
  intro ε hε
  have he : 0 < ε / (2 * 10 ^ 13) := by positivity
  obtain ⟨B,w₀,hB,h⟩ := Parameter.small_raw he
  filter_upwards [h] with w hw
  filter_upwards [hw, energy_raw hB w₀ w (half_pos hε)] with m hm he' b hb
  apply (he' b hb).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [hm b hb]

end GBDiag
