import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

theorem Conjectures.TwinPrimes.Edge168Sieve : (by
  classical
  exact
    let H : Finset ℕ := {0,6,10,12,16,22,28,30,36,40,48,52,58,66,70,72,78,82,90,96,100,106,112,118,120,126,132,136,138,142,148,150,156,160,162,166,168}
    ∀ (x W r : ℕ) (w : ℕ → ℝ) (D : ℝ), 0 < D →
    let S := (Finset.Ico x (2*x)).filter (fun n => n % W = r)
    0 < (∑ n ∈ S, (w n)^2 * ((((H.filter (fun h => Nat.Prime (n+h))).card) : ℝ)-1)) / D →
    ∃ n ∈ S, 2 ≤ ((H.filter (fun h => Nat.Prime (n+h))).card)) := by
  classical
  intro H x W r w D hD S h
  by_contra! hno
  refine (not_le_of_gt h) (div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos ?_) hD.le)
  intro n hn
  refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr ?_)
  exact_mod_cast Nat.le_of_lt_succ (hno n hn)
