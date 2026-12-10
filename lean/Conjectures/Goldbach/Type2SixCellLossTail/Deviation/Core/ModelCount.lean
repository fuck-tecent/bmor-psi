import Mathlib
import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.Defs
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.ModelCountAux1
import Conjectures.Goldbach.Type2SixCellLossTail.Deviation.Core.ModelCountAux4

/-
Isolated core candidate v2. Original goldbach-frontier b9a1090c996159da138958e0939535a836e49d63 authors/contributors; Apache-2.0.
Exact original declaration ranges and unchanged proof bodies are bound by candidate-v2-manifest.json. Not compiled.
-/

namespace Goldbach
open Finset
open scoped Classical

theorem modelSumLower : ModelSumLower := by
  intro Q0 N n Wm hQ hW hn1 hnN hev
  have happ := ModelCount.addCount_model_approx Q0 N n Wm hW hn1 hnN
  have hsing : (1 : ℝ) ≤ ModelCount.sing Q0 n := by
    rw [ModelCount.sing_eq]
    exact ModelCount.singSeries_ge_one Q0 n hQ hn1 (even_iff_two_dvd.mp hev)
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 := (abs_le.mp happ).1
  have h2 : (n : ℝ) * 1 ≤ (n : ℝ) * ModelCount.sing Q0 n :=
    mul_le_mul_of_nonneg_left hsing hn0
  linarith

theorem modelL2Bound : ModelL2Bound := by
  intro Q0 N Wm _ hW
  have happ := ModelCount.model_l2_approx Q0 N Wm hW
  rw [ModelCount.sing_zero] at happ
  have h1 := (abs_le.mp happ).2
  have h2 : (0 : ℝ) ≤ ((Q0 : ℝ) * Wm) ^ 2 := sq_nonneg _
  linarith

theorem selbergGLog : SelbergGLog :=
  ⟨3, by norm_num, fun Q0 hQ => ModelCount.selbergG_le Q0 hQ⟩

end Goldbach
