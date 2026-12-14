import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.SignalDefs
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.ProjectiveRow

/-! Fourier expansion of the row correlations. The two auxiliary moduli can
coincide since no change of variables is made in either of those rings. -/

noncomputable section
namespace Dwork.FKM
open Finset Dwork.Tau
open scoped ComplexConjugate

variable {p c d : ℕ} [Fact p.Prime] [NeZero c] [NeZero d]

theorem signal_mul (u l j v k i : ZMod p) (x : ZMod c) (y : ZMod d) (w : ℕ) :
    signal u l j x w * conj (signal v k i y w) =
      ∑ t : ZMod p, tone t x y w *
        ∑ r : ZMod p, traceRow u l j r * conj (traceRow v k i (r+t)) := by
  rw [signal, signal, map_mul, map_sum, conj_phase_prime_aux, neg_neg]
  conv_rhs =>
    simp only [mul_sum]
    rw [sum_comm]
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum, mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.addLeft r) _ _ fun t => ?_
  simp only [Equiv.coe_addLeft, map_mul, conj_phase_prime_aux, neg_neg]
  have he : phase (t * (w:ZMod p)) =
      phase (-(r * (w:ZMod p))) * phase ((r+t) * (w:ZMod p)) := by
    rw [← phase_add, add_mul, neg_add_cancel_left]
  rw [tone, he]
  ring

theorem signal_correlation (u l j v k i : ZMod p) (x : ZMod c) (y : ZMod d) (A : ℕ) :
    (∑ w ∈ Icc 1 A, signal u l j x w * conj (signal v k i y w)) =
      ∑ t : ZMod p, (∑ w ∈ Icc 1 A, tone t x y w) *
        ∑ r : ZMod p, traceRow u l j r * conj (traceRow v k i (r+t)) := by
  simp_rw [signal_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (sum_mul _ _ _).symm

theorem norm_signal_zero {u l j : ZMod p} (hu : u ≠ 0) (hl : l ≠ 0) (x : ZMod c) :
    ‖signal u l j x 0‖ ≤ 8 * Real.sqrt (p : ℝ) := by
  simpa only [signal, Nat.cast_zero, mul_zero, neg_zero, phase_zero, one_mul] using
    norm_sum_traceRow hu hl j

end Dwork.FKM
