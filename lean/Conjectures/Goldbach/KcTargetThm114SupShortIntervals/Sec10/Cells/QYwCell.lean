import Mathlib
import Conjectures.Goldbach.KcTargetThm26BilinearV2.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Defs
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Cells.Step2
import Conjectures.Goldbach.KcTargetThm114SupShortIntervals.Sec10.Weighted.Defs

/-! Proposition 10.17, Step 2 in the terms of the weighted fork: the square of
`S^{1_U}_{Y,T}` over the cofactors `q ∈ [-4N, 4N]` is `QYw` with the weight `cellTW U T`.
Block (e), owner KTe. -/

namespace KcSec10.Cells

open Finset
open Classical

lemma termT_one_U (Y : ℕ) (ϕ : ℝ → ℝ) (α β : ℕ → ℂ) (U : Finset ℕ) (T : ℕ → ℝ × ℝ)
    (a m n : ℕ) :
    termT Y ϕ α β (fun a => if a ∈ U then 1 else 0) T (a, m, n) =
      ((KcSec10.W.setInd U a * KcSec10.W.cellInd T a (m * n) * ϕ ((a : ℝ) / (Y : ℝ)) : ℝ) : ℂ) *
        α m * β n := by
  unfold termT KcSec10.W.setInd KcSec10.W.cellInd
  simp only
  split_ifs <;> push_cast <;> ring

lemma reorder5 (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (A B C : Finset ℕ) :
    ∑ m ∈ A, ∑ n ∈ B, ∑ b ∈ C, ∑ r ∈ A, ∑ s ∈ B, f m n b r s =
      ∑ b ∈ C, ∑ m ∈ A, ∑ r ∈ A, ∑ n ∈ B, ∑ s ∈ B, f m n b r s := by
  calc _ = ∑ m ∈ A, ∑ b ∈ C, ∑ n ∈ B, ∑ r ∈ A, ∑ s ∈ B, f m n b r s :=
        Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ b ∈ C, ∑ m ∈ A, ∑ n ∈ B, ∑ r ∈ A, ∑ s ∈ B, f m n b r s := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ => Finset.sum_comm

/-- **Step 2, weighted form.**  `∑_{q ∈ [-4N,4N]} |S^{1_U}_{Y,T}(q)|² = QYw (cellTW U T)`. -/
theorem QYw_cell (N k : ℕ) (lam : ℕ → ℝ) (ϕ : ℝ → ℝ) (I₁ I₂ : Finset ℕ) (α β : ℕ → ℂ)
    (U : Finset ℕ) (T : ℕ → ℝ × ℝ) (Y : ℕ) :
    ((∑ q ∈ Finset.Icc (-(4 * (N : ℤ))) (4 * (N : ℤ)),
        ‖KcThm114.SYT N k lam ϕ I₁ I₂ α β (fun a => if a ∈ U then 1 else 0) T Y q‖ ^ 2 : ℝ) : ℂ) =
      KcSec10.W.QYw N k lam ϕ I₁ I₂ α β Y (KcSec10.W.cellTW U T) := by
  rw [step2_expand]
  unfold KcSec10.W.QYw
  simp only [Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [reorder5]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun n _ =>
    Finset.sum_congr rfl fun s _ => ?_
  have hiff : (∃ q ∈ Finset.Icc (-(4 * (N : ℤ))) (4 * (N : ℤ)),
      CofEq N (a, m, n) q ∧ CofEq N (b, r, s) q) ↔ KcSec10.W.CommonCof N a b m n r s := Iff.rfl
  simp only [hiff]
  split_ifs
  · rw [termT_one_U, termT_one_U]
    simp only [KcSec10.W.cellTW, map_mul, Complex.conj_ofReal, Complex.star_def]
    push_cast
    ring
  · rfl

end KcSec10.Cells
