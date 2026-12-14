import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.GeneralDefs
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.ModelCount

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.GeneralModel (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset
open scoped Classical

namespace GeneralTargets

private lemma singularTrunc_abs_le (R n : ℕ) : |singularTrunc R n| ≤ weightTotal R ^ 2 := by
  have h := ModelCount.quad_error (Icc 1 R) (modelWeight R) (fun _ _ => 0)
    (fun d₁ d₂ => ModelCount.gterm d₁ d₂ n) 1 1 (by
      intro d₁ hd₁ d₂ hd₂
      simpa only [one_mul, zero_sub, abs_neg, abs_of_nonneg (ModelCount.gterm_nonneg d₁ d₂ n)] using
        ModelCount.gterm_le_one d₁ d₂ n (mem_Icc.mp hd₁).1 (mem_Icc.mp hd₂).1)
  rw [← sing_eq_singularTrunc, ModelCount.sing, weightTotal]
  simpa only [mul_zero, sum_const_zero, one_mul, zero_sub, abs_neg] using h

theorem model_count_approx {R N n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    |(addCount (model R) (model R) N n).re - (n : ℝ) * singularTrunc R n| ≤
      2 * weightTotal R ^ 2 := by
  calc
    _ = |((addCount (model R) (model R) N n).re - ((n : ℝ) - 1) * singularTrunc R n) +
        (-singularTrunc R n)| := by congr 1; ring
    _ ≤ |(addCount (model R) (model R) N n).re - ((n : ℝ) - 1) * singularTrunc R n| +
        |singularTrunc R n| := by
      rw [← abs_neg (singularTrunc R n)]
      exact abs_add_le _ _
    _ ≤ _ := by linarith only [model_count_approx_sub_one (R := R) hn1 hnN, singularTrunc_abs_le R n]

end GeneralTargets

theorem singularTrunc_ge_one {R n : ℕ} (hR : 2 ≤ R) (hn : Even n) (hn0 : 0 < n) :
    1 ≤ singularTrunc R n := by
  rw [← GeneralTargets.sing_eq_singularTrunc, ModelCount.sing_eq]
  exact ModelCount.singSeries_ge_one R n hR hn0 (even_iff_two_dvd.mp hn)

end Goldbach
