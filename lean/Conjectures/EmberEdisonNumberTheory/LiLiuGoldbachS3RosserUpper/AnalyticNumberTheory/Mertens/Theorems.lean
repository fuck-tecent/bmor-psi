import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.AnalyticNumberTheory.Mertens.FinitePart

/-
SPDX-License-Identifier: Apache-2.0
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source AnalyticNumberTheory.Mertens.Theorems (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.Mertens

open Filter Real

theorem primeProduct_mertens_isBigO :
    (fun n : ℕ => primeProduct n -
      exp (-Real.eulerMascheroniConstant) / log (n : ℝ)) =O[atTop]
      fun n => 1 / (log (n : ℝ)) ^ 2 :=
  primeProduct_mertens_isBigO_of_constant_eq
    mertensConstant_eq_eulerMascheroni

theorem primeProduct_mertens_nat :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      |primeProduct n - exp (-Real.eulerMascheroniConstant) / log (n : ℝ)| ≤
        C / (log (n : ℝ)) ^ 2 := by
  obtain ⟨C, hC, hbound⟩ :=
    Asymptotics.bound_of_isBigO_nat_atTop primeProduct_mertens_isBigO
  refine ⟨C, hC, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) < n := by
    exact_mod_cast (show 1 < n by omega)
  have hlog : 0 < log (n : ℝ) := log_pos hn1
  have hne : 1 / (log (n : ℝ)) ^ 2 ≠ 0 := by positivity
  simpa [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hlog)),
    div_eq_mul_inv] using hbound hne

end AnalyticNumberTheory.Mertens
