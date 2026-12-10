import Mathlib
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.Staircase

/-! KUH2：Prop A.11 的 cell 掩码（论文 Lemma A.12 用两次）。行列下标有限，
掩码 = 1[f i * g j ∈ [lo j, hi j]]（区间随列）· 1[f' i * g' j ∈ [lo' i, hi' i]]（区间随行）。
逐元素乘以掩码后，算子范数至多放大 (2 (log₂ m + 2))² 倍，m 是行数。 -/

open Finset

namespace KcSec10.Cells

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem cell_mask_opBd {A : ι → κ → ℂ} {K : ℝ} (hK : 0 ≤ K) (hA : OpBd A K)
    (f : ι → ℝ) (g : κ → ℝ) (hg : ∀ j, 0 < g j) (lo hi : κ → ℝ) (hlh : ∀ j, lo j ≤ hi j)
    (f' : ι → ℝ) (g' : κ → ℝ) (hf' : ∀ i, 0 < f' i) (lo' hi' : ι → ℝ)
    (hlh' : ∀ i, lo' i ≤ hi' i) :
    OpBd (fun i j => if (lo j ≤ f i * g j ∧ f i * g j ≤ hi j) ∧
        (lo' i ≤ f' i * g' j ∧ f' i * g' j ≤ hi' i) then A i j else 0)
      ((2 * (Nat.log 2 (Fintype.card ι) + 2 : ℕ)) ^ 2 * K) := by
  have h1 := staircase_col_interval hK hA f g hg lo hi hlh
  have hK1 : (0 : ℝ) ≤ 2 * (Nat.log 2 (Fintype.card ι) + 2 : ℕ) * K := by positivity
  have h2 := staircase_row_interval hK1 h1 f' g' hf' lo' hi' hlh'
  refine (h2.congr fun i j => ?_).mono (le_of_eq (by ring))
  by_cases a1 : lo j ≤ f i * g j ∧ f i * g j ≤ hi j <;>
    by_cases a2 : lo' i ≤ f' i * g' j ∧ f' i * g' j ≤ hi' i <;> simp [a1, a2]

end KcSec10.Cells
