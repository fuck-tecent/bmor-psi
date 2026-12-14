import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.CorrelationBasic
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpPhysical

/-! Bounds for the unnormalized point sum, including its degenerate frequency. -/
noncomputable section
namespace Dwork.FKM
open Dwork.Tau

theorem K3_zero (p : ℕ) [Fact p.Prime] : K3 (0 : ZMod p) = 1 := by
  rw [K3, K_zero_last, sum_kl_phase one_ne_zero, neg_mul_neg, one_mul]

theorem norm_K3_le {p : ℕ} [Fact p.Prime] (z : ZMod p) : ‖K3 z‖ ≤ 3*(p:ℝ) := by
  by_cases hz : z = 0
  · have hp : (2:ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    rw [hz, K3_zero, norm_one]
    linarith
  exact point_prime z (isUnit_iff_ne_zero.mpr hz)

theorem norm_wave_le_one {T : ℝ} (hT : 0 < T) (α : ℝ) (x : ℤ) :
    ‖wave T α x‖ ≤ 1 := by
  rw [wave, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_expo, mul_one]
  exact chi_abs_le_one hT x

end Dwork.FKM
