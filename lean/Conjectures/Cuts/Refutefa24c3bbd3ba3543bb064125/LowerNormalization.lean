import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.LowerActualEnergy

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.LowerNormalization
open Matrix Filter Asymptotics LowerTangent
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem divide_order (l : Filter α) (t : α → ℝ) (ht : ∀ a, t a ≠ 0)
    (F : α → E) (p q : ℕ) (hf : F =O[l] (fun a => t a ^ (p + q))) :
    (fun a => (t a ^ p)⁻¹ • F a) =O[l] (fun a => t a ^ q) := by
  have he (a : α) : (t a ^ p)⁻¹ • (t a ^ (p + q)) = t a ^ q := by
    rw [smul_eq_mul,pow_add,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero p (ht a)),one_mul]
  simpa only [he] using (isBigO_refl (fun a => (t a ^ p)⁻¹) l).smul hf

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem divide_tendsto (l : Filter α) (t : α → ℝ) (ht : ∀ a, t a ≠ 0)
    (h0 : Tendsto t l (𝓝 0)) (F : α → E) (p q : ℕ) (hq : q ≠ 0)
    (hf : F =O[l] (fun a => t a ^ (p + q))) :
    Tendsto (fun a => (t a ^ p)⁻¹ • F a) l (𝓝 0) := by
  apply (divide_order l t ht F p q hf).trans_tendsto
  simpa only [zero_pow hq] using h0.pow q

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem divide_le (t : ℝ) (ht : 0 < t) (p : ℕ) (A B : Small 6)
    (h : (t ^ p) • A ≤ B) : A ≤ (t ^ p)⁻¹ • B := by
  have hh := smul_le_smul_of_nonneg_left h (inv_nonneg.mpr (pow_nonneg ht.le p))
  simpa only [smul_smul,inv_mul_cancel₀ (pow_ne_zero p (ne_of_gt ht)),one_smul] using hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nonneg_trace_zero (A : Small 6) (ha : 0 ≤ A) (ht : trace A = 0) : A = 0 := by
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  have hb : B = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ht
  rw [hb]
  simp

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem nonpos_trace_zero (A : Small 6) (ha : A ≤ 0) (ht : trace A = 0) : A = 0 := by
  have hh : -A = 0 := nonneg_trace_zero (-A) (neg_nonneg.mpr ha) (by simp [ht])
  exact neg_eq_zero.mp hh
end AimeOrbitProof.LowerNormalization
