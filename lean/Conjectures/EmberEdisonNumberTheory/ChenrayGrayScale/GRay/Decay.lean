import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/tree/ac3ddfb89ad29579bfb398e213a45e9999dfe493/k2/ChenRay
Adapted for Goldbach Proofs.
-/

namespace Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.GRay

open Real

theorem decay_le_one {a k l : ℝ} (hk : 0 ≤ k) (hka : k ≤ a) (hl : 1 ≤ l) :
    exp (-a * (l - 1)) * l ^ k ≤ 1 := by
  have hl0 : 0 < l := by linarith
  rw [rpow_def_of_pos hl0, ← exp_add]
  have hlog : log l ≤ l - 1 := log_le_sub_one_of_pos hl0
  have h1 : log l * k ≤ (l - 1) * k := mul_le_mul_of_nonneg_right hlog hk
  have h2 : (l - 1) * k ≤ (l - 1) * a := mul_le_mul_of_nonneg_left hka (by linarith)
  apply exp_le_one_iff.2
  nlinarith

theorem term_le {E a k l g : ℝ} (hE : 0 ≤ E) (hk : 0 ≤ k) (hka : k ≤ a) (hl : 1 ≤ l)
    (hg : g ≤ exp (-a * (l - 1)) * l ^ k) : E * g ≤ E := by
  have := (hg.trans (decay_le_one hk hka hl))
  nlinarith

theorem sum_terms_le {ι : Type*} (s : Finset ι) (E a k g : ι → ℝ) {l : ℝ} (hl : 1 ≤ l)
    (h : ∀ i ∈ s, 0 ≤ E i ∧ 0 ≤ k i ∧ k i ≤ a i ∧ g i ≤ exp (-a i * (l - 1)) * l ^ k i) :
    ∑ i ∈ s, E i * g i ≤ ∑ i ∈ s, E i :=
  Finset.sum_le_sum fun i hi =>
    term_le (h i hi).1 (h i hi).2.1 (h i hi).2.2.1 hl (h i hi).2.2.2

end Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.GRay
