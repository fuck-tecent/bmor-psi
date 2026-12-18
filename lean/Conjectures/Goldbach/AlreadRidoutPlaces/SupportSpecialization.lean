import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.ChartPolynomialIdeals

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 对单项式支集作归纳，控制多项式特化。 -/

/- P.M21827 → P.AbcPolynomialMethod.Specialization.InductionLinearSupportSum
   直接导入 Mathlib。-/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial
variable {σ τ : Type} {f : σ → τ} {e : σ → ℕ}
/-- 变量映射单射且各重数非零时，指数的推前也是单射。 原名 w357961.w560388.w846893.w846084.w581928。-/
theorem upInjective (hf : Function.Injective f) (he : ∀ v, e v ≠ 0) : Function.Injective (up f e) := by
  intro a b h
  ext v
  have := DFunLike.congr_fun h (f v)
  rw [mul229 hf, mul229 hf] at this
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (he v)) this
variable {K : Type} [CommRing K]
end APF.PPM.WCP.FinsuppWt
end
end
