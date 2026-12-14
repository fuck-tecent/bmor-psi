import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.DirectTrace
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.DirectGrowth
import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.BirchZeta

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.BirchMomentBound.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-! Every twist is represented on a separate diagonal block. This yields
the growth estimate for each even moment over all finite extensions. -/

noncomputable section

namespace Dwork.Birch
open scoped BigOperators Matrix

open Direct

theorem moment_bound {p : ℕ} [Fact p.Prime] (a b : (ZMod p)ˣ) (k : ℕ) (hk : 1 ≤ k)
    (H : ∀ a b : (ZMod p)ˣ, Family p a b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ e : ℕ, ∀ r : ℕ, 1 ≤ r →
      (MM p a b k r : ℝ) ≤ C * ((r + 1 : ℝ) ^ (e + 1)) * ((p : ℝ) ^ (5 * k + 1)) ^ r := by
  let N := 6 ^ (2 * k)
  let e : (Fin (2 * k) → Fin 6) ≃ Fin N := Fintype.equivFinOfCardEq (by simp [N])
  let E := Fintype.equivFin (Fin N × (ZMod p)ˣ)
  let M := fun c : (ZMod p)ˣ => powerM e (H (c ^ 2 * a) (c ^ 2 * b))
  let G := fun c : (ZMod p)ˣ => powerG e (H (c ^ 2 * a) (c ^ 2 * b))
  have hp := (Fact.out : p.Prime).two_le
  have hc := compatible_blocks E (rc_gt p) p hp M G (fun c =>
    compatible_power e (H (c ^ 2 * a) (c ^ 2 * b)))
  have hpure := pure_blocks E (rc_gt p) p hp ((p:ℂ_[p]) ^ (5 * k)) M G
    (fun c => pure_power e hk (H (c ^ 2 * a) (c ^ 2 * b)))
  exact growth (5 * k) (rc_gt p) (blocks E M) (blocks E G) hc hpure (MM p a b k)
    (momentZetaCoeff p a b k) (momentZetaSeries p a b k)
    (fun _ hr _ hζ => trace_sum e a b H E hr hζ)
    (constantCoeff_momentZetaSeries p a b k) (X_mul_derivative_momentZetaSeries p a b k)
    (coeff_momentZetaSeries_eq_intCast p a b k) (abs_momentZetaCoeff_le p a b k)
    (fun _ hr => moment_div_le_momentZetaCoeff hr) (MM_nonneg p a b k)

end Dwork.Birch
