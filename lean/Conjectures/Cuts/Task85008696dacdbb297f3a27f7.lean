import Mathlib
import Conjectures.Cuts.Cutf53198041cac31bedeaf08c4
import Conjectures.Cuts.Task6c99c5136de7ae465d774f36
import Conjectures.Cuts.Task847f14d53a396a2f89b41671
import Conjectures.Cuts.Task528a16117384bbabccd60285

/- Assembled from verified modules. The verified reduction
Conjectures.Cuts.Cutf53198041cac31bedeaf08c4 needs two premises: the coprime sieve loss
(Conjectures.Cuts.Task6c99c5136de7ae465d774f36, verified) and the bound
x / (8400 log x) - 3 log x for the full sum. The second follows from the verified bound with
constant 10080 (Conjectures.Cuts.Task847f14d53a396a2f89b41671) and the logarithm budget
(Conjectures.Cuts.Task528a16117384bbabccd60285). All analytic and computational input belongs
to those contributions. -/

theorem Conjectures.Cuts.Task85008696dacdbb297f3a27f7 : (∀ (x1 x2 : ℕ), (31 : ℕ) ≤ x1 → x1 ≤ (105 : ℕ) → (10 : ℕ) ^ (12 : ℕ) ≤ x2 → |∑ x6 ∈ Finset.range (x2 + (1 : ℕ)) with x6.Coprime x1, ArithmeticFunction.vonMangoldt x6 - ↑x2| ≤ ↑x1.totient * ↑x2 / ((100800 : ℝ) * Real.log ↑x2)) := by
  refine Conjectures.Cuts.Cutf53198041cac31bedeaf08c4
    Conjectures.Cuts.Task6c99c5136de7ae465d774f36 ?_
  intro x hx
  have h1 := Conjectures.Cuts.Task847f14d53a396a2f89b41671 x hx
  have hxr : (10 : ℝ) ^ 12 ≤ (x : ℝ) := by exact_mod_cast hx
  have h2 := Conjectures.Cuts.Task528a16117384bbabccd60285 (x : ℝ) hxr
  have hL : 0 < Real.log (x : ℝ) :=
    Real.log_pos (by linarith [show (1 : ℝ) < (10 : ℝ) ^ 12 by norm_num])
  have e : (x : ℝ) / ((8400 : ℝ) * Real.log (x : ℝ)) =
      (6 / 5) * ((x : ℝ) / (10080 * Real.log (x : ℝ))) := by
    rw [eq_comm, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [e]
  linarith
