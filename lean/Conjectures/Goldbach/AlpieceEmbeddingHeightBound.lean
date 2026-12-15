import Mathlib

/-!
# 数域嵌入的模与乘法高度

原作者为 Levent Alpöge、匿名合作者与 Claude。原稿第十包
Arithmetic/project-10/src/P/M89428.lean 中的 w267704 对应本文件的
Conjectures.Goldbach.AlpieceEmbeddingHeightBound。下文直接使用数学库的高度定义。
-/

/-- 任意复嵌入下，数域元素的模都不超过它在该数域上的乘法高度。 -/
theorem Conjectures.Goldbach.AlpieceEmbeddingHeightBound : (by
  classical
  exact
    ∀ {F : Type} [Field F] [NumberField F] (φ : F →+* ℂ) (x : F), ‖φ x‖ ≤ Height.mulHeight₁ x) := by
  intro F _ _ φ x
  -- 嵌入给出一个无穷位，其绝对值按重数出现在高度的无穷位多重集中。
  let v := NumberField.InfinitePlace.mk φ
  have hv : v.val ∈ NumberField.multisetInfinitePlace F :=
    NumberField.mem_multisetInfinitePlace.mpr v.isInfinitePlace
  -- 每个局部因子都至少为一，故无穷位乘积控制所选因子。
  rw [Height.mulHeight₁_eq]
  refine le_trans (le_max_left (v.val x) 1) ?_
  refine le_trans (Multiset.mem_le_prod_of_one_le
    (f := fun w : AbsoluteValue F ℝ => max (w x) 1) (fun _ => le_max_right ..) hv) ?_
  -- 再乘以有限位的乘积只会使这个非负上界增大或保持不变。
  exact le_mul_of_one_le_right
    (zero_le_one.trans (Multiset.one_le_prod_map fun _ _ => le_max_right ..))
    (one_le_finprod fun _ => le_max_right ..)
