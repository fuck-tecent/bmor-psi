import Conjectures.EmberEdisonNumberTheory.FrontierLinnikSignedFiveThree.Goldbach.Linnik5Defs
import Conjectures.EmberEdisonNumberTheory.FrontierLinnikSignedFiveThree.Goldbach.LinnikAssemblyAuxSigned

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.Linnik5AssemblyAuxSigned (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset Filter Linnik Linnik5

namespace Lk5H

lemma coeff3_pos : (0 : ℝ) < coeff3 := by norm_num [coeff3]

lemma one_add_coeff3_le : 1 + coeff3 ≤ (2 : ℝ) := by norm_num [coeff3]

lemma abs_signed5_le {l : ℕ} {v : ℕ → ℝ} {B : ℝ}
    (h5 : |v 5| ≤ (l : ℝ) ^ 5 * B) (h3 : |v 3| ≤ (l : ℝ) ^ 3 * B) :
    |signed5 l v| ≤ (1 + coeff3) * ((l : ℝ) ^ 5 * B) := by
  unfold signed5
  have e3 : |coeff3 * (l : ℝ) ^ 2 * v 3| ≤ coeff3 * ((l : ℝ) ^ 5 * B) := by
    rw [abs_mul, abs_mul, abs_of_pos coeff3_pos, abs_of_nonneg (sq_nonneg _)]
    calc coeff3 * (l : ℝ) ^ 2 * |v 3| ≤ coeff3 * (l : ℝ) ^ 2 * ((l : ℝ) ^ 3 * B) := by
          gcongr
          exact mul_nonneg coeff3_pos.le (sq_nonneg _)
      _ = coeff3 * ((l : ℝ) ^ 5 * B) := by ring
  obtain ⟨a5, b5⟩ := abs_le.mp h5
  obtain ⟨a3, b3⟩ := abs_le.mp e3
  rw [abs_le]
  constructor <;> nlinarith

lemma abs_signed5_tuples_le {N : ℕ} {v : ℕ → ℝ} {B : ℝ}
    (h : ∀ k : ℕ, k ≤ 5 → ∀ t : Fin k → Fin (ell N), |v (N - powSum t)| ≤ B) :
    |signed5 (ell N) (fun k => tuples N k v)| ≤ (1 + coeff3) * ((ell N : ℝ) ^ 5 * B) :=
  abs_signed5_le (LinnikAssembly.abs_tuples_le (h 5 le_rfl))
    (LinnikAssembly.abs_tuples_le (h 3 (by norm_num)))

lemma signed5_sub_mul (l : ℕ) (N : ℕ) (u w : ℕ → ℝ) (c : ℝ) :
    signed5 l (fun k => tuples N k (fun n => u n - c * w n)) =
      signed5 l (fun k => tuples N k u) - c * signed5 l (fun k => tuples N k w) := by
  unfold signed5
  simp only [LinnikAssembly.tuples_sub_mul]
  ring

end Lk5H

end Goldbach
