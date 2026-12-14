import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificateCanonical.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateAssembly : (by
  exact
    let block := fun (saving : ℕ → ℕ) (start count : ℕ) =>
      ∑ j ∈ Finset.range count, saving (start + j)
    ∀ saving : ℕ → ℕ,
      block saving 0 192 = 154113574025565 →
      block saving 192 192 = 151615832402575 →
      block saving 384 192 = 117510700363272 →
      block saving 576 192 = 41925800002266 →
      block saving 768 432 = 0 →
      let S := block saving 0 1200
      S = 465165906793678 ∧ S / (12 * 1200) = 32303187971 ∧
      (4 / 125 : ℚ) < ((S / (12 * 1200) : ℕ) : ℚ) / 1000000000000) := by
  intro block saving h0 h1 h2 h3 h4 S
  have split (a b c : ℕ) : block saving a (b + c) =
      block saving a b + block saving (a + b) c := by
    dsimp [block]
    rw [Finset.sum_range_add]
    simp only [Nat.add_assoc]
  have hs : S = 465165906793678 := by
    change block saving 0 (768 + 432) = _
    rw [split 0 768 432, Nat.zero_add, h4, add_zero]
    change block saving 0 (576 + 192) = _
    rw [split 0 576 192, Nat.zero_add, h3]
    change block saving 0 (384 + 192) + _ = _
    rw [split 0 384 192, Nat.zero_add, h2]
    change block saving 0 (192 + 192) + _ + _ = _
    rw [split 0 192 192, Nat.zero_add, h1, h0]
  refine ⟨hs, ?_, ?_⟩
  · norm_num [hs]
  · norm_num [hs]
