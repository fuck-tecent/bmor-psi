import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# 赋值为一的因子消去律

原题来自 Levent Alpöge、匿名合作者与 Claude 的 Arithmetic 项目。
M01800.lean 中的 w623822 对应本文件的 AlpieceValuationUnitCancellation。
以下证明由赋值子环的成员判据独立推导。
-/

/-- 若乘积属于赋值子环，且左因子的赋值为一，则右因子也属于该子环。 -/

theorem Conjectures.Goldbach.AlpieceValuationUnitCancellation : (by
  classical
  exact
    ∀ {L : Type} [Field L] (O : ValuationSubring L) (a x : L) (h : O.valuation a = 1)
        (hx : a * x ∈ O), x ∈ O) := by
  intro L _ O a x h hx
  -- 把乘积的成员条件写成赋值不超过一。
  have bound := (O.valuation_le_one_iff (a * x)).mpr hx
  -- 乘法性与左因子的赋值条件给出右因子的同一上界。
  rw [map_mul, h, one_mul] at bound
  exact (O.valuation_le_one_iff x).mp bound
