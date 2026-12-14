import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlowDropBase
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlowCap
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlowKernel

/-!
SPDX-License-Identifier: Apache-2.0

Comparison of every long even layer with its terminal integral.
-/
noncomputable section
namespace WuChen.Flow
open WuChen.Tree Mesh Pack Finset Filter
open scoped Classical

theorem debit_drop (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, debit n (2*k+4) ≤ Tail.dropLayer k + ε := by
  have hD : 0 < 4/D := by norm_num [D]
  have ht := layer_limsup (S := stops) (r := 0) (j := 2*k+4) (l := 2*k+5)
    (q := fun _ => allPaths) (by omega) (by decide) (by norm_num)
    (Tail.point_le 200 3 13) log_regular log_mono (Tail.frontLayer_regular 0 k)
    (fun _ _ hu => dist_front (by decide) hu)
    (fun _ _ _ _ _ hi => (mem_filter.mp hi).1) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ _ s _ hi => (stop_range s hi).1)
    (fun _ _ _ s _ hi => (stop_range s hi).2) (div_pos hε hD)
  filter_upwards [ht] with n hn
  refine (stop_layer k n).trans ((mul_le_mul_of_nonneg_left hn hD.le).trans_eq ?_)
  rw [mul_add,mul_div_cancel₀ _ hD.ne']
  simp only [Nat.cast_zero,add_zero]
  rfl

end WuChen.Flow
end
