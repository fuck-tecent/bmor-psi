import Conjectures.Tfc.Tf000.Definitions
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
open TfcTf000 MeasureTheory Real
namespace CriticalScale
theorem unit_volume_real {N : ℕ} (hn : 1≤N) :
    volume.real (Metric.ball (0 : Space N) 1) =
    Real.pi^((N:ℝ)/2)/Real.Gamma ((N:ℝ)/2+1) := by
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : (Real.sqrt Real.pi)^N=Real.pi^((N:ℝ)/2) := by
    rw [←Real.rpow_natCast,Real.sqrt_eq_rpow,←Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  unfold Measure.real
  rw [EuclideanSpace.volume_ball (Fin N),Fintype.card_fin,ENNReal.ofReal_one,one_pow,one_mul,hp,
    ENNReal.toReal_ofReal (div_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.Gamma_pos_of_pos (by positivity)).le)]
end CriticalScale
