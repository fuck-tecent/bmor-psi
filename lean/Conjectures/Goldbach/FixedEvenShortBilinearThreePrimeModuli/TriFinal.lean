import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriCore
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriSharp
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriEdge
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriRectBound
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriTriples
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriLogScale
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriRaw
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriJoin
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriTileErr
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriLow
import Conjectures.Goldbach.FixedEvenShortBilinearThreePrimeModuli.TriDelta

/- TriFinal -/
section

/-! Combine dispersion, the sharp cutoffs and the smaller modulus estimate. -/
namespace Tri
open Filter

theorem final_at : ∀ᶠ x : ℕ in atTop, ∀ {D Q U y i j : ℕ},
    Scale x D Q U → Window x y → i+j ≤ 7 →
    ∀ (A B E F : ℕ) (a b : Fin i → ℕ) (c d : Fin j → ℕ) (wt : ℕ → ℝ),
    (∀ e, |wt e| ≤ 1) →
    ‖finalSum x D Q U y A B E F wt (coeff x i a b) (coeff x j c d)‖ ≤
      (x:ℝ)/(L x)^30 := by
  filter_upwards [core_at, sharp_at, low_of_count cells_card, diff_at, join_at, coeff_small]
    with x hcore hsharp hlow hdiff hjoin hcoeff
  intro D Q U y i j hs hy hij A B E F a b c d wt hw
  have hn := hcoeff (show i ≤ 7 by omega) a b
  have hm := hcoeff (show j ≤ 7 by omega) c d
  rw [finalSum, raw_eq_lower]
  exact lower_bound hs hw (hjoin hs (hsharp hs hy hn hm (hcore hs))
    (hdiff hs hy hn hm (hlow hs hy hij hn hm)))

theorem absorb (C : ℝ) : ∀ᶠ x : ℕ in atTop, (x:ℝ)/(L x)^30 ≤
    (x:ℝ)/(Real.log (x:ℝ))^C := by
  have ht := (isLittleO_log_rpow_rpow_atTop C (by norm_num : (0:ℝ) < 0.00003)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.bound (by norm_num : (0:ℝ) < 1), eventually_ge_atTop 2] with x h hx
  have hx1 : 1 < (x:ℝ) := by exact_mod_cast hx
  have hlog := Real.log_pos hx1
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [l_pow, show 0.000001 * ((30:ℕ):ℝ) = 0.00003 by norm_num]
  simpa [Function.comp_def, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlog C),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) (0.00003:ℝ))] using h

end Tri

end
