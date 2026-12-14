import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.APRect
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.APClosure
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.APCommon
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.APSparse
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.APType
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.UpperBound
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.MoveFinish
import Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9.MomentPay
import Main

/-!
# The binary Goldbach upper bound with constant 34/9

Use the two-term Heath-Brown identity at a dyadic scale containing the
even target. In the dispersion estimate take fourth or sixth moments for
shorter factors and use an incomplete Kloosterman sum for longer factors.
The upper linear sieve has level 0.5299, with a separate preliminary
sieve of level 0.00001. Both are below the distribution level 0.530.

The GRH input for small moduli and the variance estimate is supplied
by the theorem on Dirichlet L-functions in Main.
-/

namespace FIGold
open Goldbach.Dyadic2k.HighModulus

theorem high_estimate : HighStatement := by
  obtain ⟨hp,hq⟩ := ap_reduced_of_common (ap_common_of_move (move_of_good r6_good))
  exact high_of_tuples
    (ap_pair_long (ap_of_reduced (A := r3Pair) r3_pair_near hp))
    (ap_quad_long (ap_of_reduced (A := r3Quad) r3_quad_near hq))

theorem without_epsilon :
    ∀ᶠ N : ℕ in Filter.atTop, Even N →
      ((goldPairs N).card : ℝ) ≤ (34/9:ℝ) * sing N * N / (Real.log N)^2 :=
  upper_bound LFunction_eq_zero_re low_estimate high_estimate

end FIGold

theorem Conjectures.Goldbach.FouvryIwaniec1983GoldbachUpperBound34over9 : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (N₀ : ℕ), 16 ≤ N₀ ∧
    ∀ (N : ℕ), N₀ ≤ N → 2 ∣ N →
      let P : ℕ := max 3 (Nat.floor (Real.log (N : ℝ)));
      let sing : ℝ :=
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ N),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)));
      (((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ) ≤
        (((34 : ℝ) / 9) + ε) * sing * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) := by
  exact FIGold.upper_complete LFunction_eq_zero_re FIGold.low_estimate FIGold.high_estimate
