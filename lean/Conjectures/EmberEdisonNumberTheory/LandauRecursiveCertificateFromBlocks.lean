import Mathlib
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRounding.RecursiveCertificate
import Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateRangeAdd

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanRecursiveCertificateCanonical.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveCertificateFromBlocks : (∀ (h₀ :
        (Landau.recursiveCertificateDataRange 1200 300 160 0 192).savingSum =
          154113574025565) (h₁ :
        (Landau.recursiveCertificateDataRange 1200 300 160 192 192).savingSum =
          151615832402575) (h₂ :
        (Landau.recursiveCertificateDataRange 1200 300 160 384 192).savingSum =
          117510700363272) (h₃ :
        (Landau.recursiveCertificateDataRange 1200 300 160 576 192).savingSum =
          41925800002266),
      (Landau.recursiveCertificateData 1200 300 160).savingSum = 465165906793678 ∧
      Landau.recursiveCertificateSaving 1200 300 160 = 32303187971 ∧
      (4 / 125 : ℚ) < (Landau.recursiveCertificateSaving 1200 300 160 : ℚ) / 10^12) := by
  intro h₀ h₁ h₂ h₃
  let s := fun start len => (Landau.recursiveCertificateDataRange 1200 300 160 start len).savingSum
  have splitAt (start len more : ℕ) : s start (len + more) = s start len + s (start + len) more := by
    dsimp only [s]
    rw [Landau.recursiveCertificateDataRange_add]
    rfl
  have e₀ : s 0 1200 = s 0 192 + s 192 1008 := splitAt 0 192 1008
  have e₁ : s 192 1008 = s 192 192 + s 384 816 := splitAt 192 192 816
  have e₂ : s 384 816 = s 384 192 + s 576 624 := splitAt 384 192 624
  have e₃ : s 576 624 = s 576 192 + s 768 432 := splitAt 576 192 432
  have tail : s 768 432 = 0 :=
    congrArg Landau.RecursiveCertificateData.savingSum Landau.recursive_certificate_zero_tail_block
  have total : (Landau.recursiveCertificateData 1200 300 160).savingSum = 465165906793678 := by
    rw [← Landau.recursiveCertificateDataRange_full]
    change s 0 1200 = _
    rw [e₀, e₁, e₂, e₃, tail]
    dsimp only [s]
    rw [h₀, h₁, h₂, h₃] <;> norm_num
  have saving : Landau.recursiveCertificateSaving 1200 300 160 = 32303187971 := by
    rw [Landau.recursiveCertificateSaving, total] <;> decide
  refine ⟨total, saving, ?_⟩
  rw [saving]
  norm_num
