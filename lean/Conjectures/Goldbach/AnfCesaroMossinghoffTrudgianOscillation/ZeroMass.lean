import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ZeroMassSum
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.ZeroMassBounds

/-! Combine the elementary constant estimates with the zero mass formula. -/

namespace CesOsc

theorem zeroMass_bounds : 0.046191407 < zeroMass ∧ zeroMass < 0.046191426 := by
  unfold zeroMass
  obtain ⟨g₁, g₂⟩ := ZeroMassBounds.gamma_bounds
  obtain ⟨l₁, l₂⟩ := ZeroMassBounds.log_bounds
  constructor <;> linarith only [g₁, g₂, l₁, l₂]

theorem zeroMass_lower : 0.0460 < zeroMass :=
  lt_trans (by norm_num) zeroMass_bounds.1

theorem zeroMass_upper : zeroMass < 0.0462 :=
  lt_trans zeroMass_bounds.2 (by norm_num)

end CesOsc
