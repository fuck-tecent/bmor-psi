import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.Defs
import Mathlib.LinearAlgebra.Matrix.Trace
import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.Matching

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof

open Matrix

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem trace_rot4 {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    trace (A * B * C * D) = trace (B * C * D * A) := by
  rw [show A * B * C * D = A * (B * C * D) by simp only [mul_assoc], trace_mul_comm]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem trace_obstruction_identity {n : ℕ} (Y₁ Y₂ : Matrix (Fin n) (Fin n) ℂ) :
    2 * (trace (Y₁ ^ 2 * Y₂ ^ 2) + trace (Y₁ ^ 2 * (-(Y₁ + Y₂)) ^ 2) +
        trace (Y₂ ^ 2 * (-(Y₁ + Y₂)) ^ 2)) -
      (trace (Y₁ ^ 4) + trace (Y₂ ^ 4) + trace ((-(Y₁ + Y₂)) ^ 4)) =
    2 * trace (Y₁ ^ 2 * Y₂ ^ 2) - 2 * trace (Y₁ * Y₂ * Y₁ * Y₂) := by
  have h2 : (-(Y₁ + Y₂)) ^ 2 = (Y₁ + Y₂) ^ 2 := neg_sq _
  have h4 : (-(Y₁ + Y₂)) ^ 4 = (Y₁ + Y₂) ^ 4 := Even.neg_pow (by decide) _
  rw [h2, h4]
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, ← mul_assoc, trace_add]
  have r := trace_rot4 (n := n)
  rw [← r Y₁ Y₁ Y₁ Y₂, ← (r Y₁ Y₁ Y₁ Y₂).trans (r Y₁ Y₁ Y₂ Y₁), r Y₂ Y₁ Y₁ Y₁,
    ← r Y₁ Y₁ Y₂ Y₂, ← (r Y₁ Y₁ Y₂ Y₂).trans (r Y₁ Y₂ Y₂ Y₁), r Y₂ Y₁ Y₁ Y₂,
    r Y₂ Y₁ Y₂ Y₁, r Y₂ Y₁ Y₂ Y₂, ← (r Y₁ Y₂ Y₂ Y₂).trans (r Y₂ Y₂ Y₂ Y₁),
    ← r Y₁ Y₂ Y₂ Y₂]
  ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem commutator_trace {n : ℕ} (Y₁ Y₂ : Matrix (Fin n) (Fin n) ℂ) (h₁ : Y₁ᴴ = Y₁)
    (h₂ : Y₂ᴴ = Y₂) :
    2 * trace (Y₁ ^ 2 * Y₂ ^ 2) - 2 * trace (Y₁ * Y₂ * Y₁ * Y₂) =
      trace ((Y₁ * Y₂ - Y₂ * Y₁)ᴴ * (Y₁ * Y₂ - Y₂ * Y₁)) := by
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, h₁, h₂]
  simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, ← mul_assoc, trace_sub]
  have r := trace_rot4 (n := n)
  rw [r Y₂ Y₁ Y₁ Y₂, r Y₂ Y₁ Y₂ Y₁, ← r Y₁ Y₁ Y₂ Y₂]
  ring

end AimeOrbitProof
