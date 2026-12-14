import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.Vaughan.VaughanAllCharacterAnalyticLedger
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.Vaughan.VaughanTypeILongVariable

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.LargeSieve.StandardBVSquareMeanToL1Dyadic (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset
open scoped BigOperators

noncomputable section

def nonprincipalPrefixAmplitude
    (b : ℤ → ℂ) (N q : ℕ) (χ : DirichletCharacter ℂ q) : ℝ :=
  Real.sqrt (characterPrefixMaxSquare χ b 0 N)

lemma nonprincipalPrefixAmplitude_nonneg
    (b : ℤ → ℂ) (N q : ℕ) (χ : DirichletCharacter ℂ q) :
    0 ≤ nonprincipalPrefixAmplitude b N q χ := Real.sqrt_nonneg _

lemma nonprincipalPrefixAmplitude_sq
    (b : ℤ → ℂ) (N q : ℕ) (χ : DirichletCharacter ℂ q) :
    nonprincipalPrefixAmplitude b N q χ ^ 2 =
      characterPrefixMaxSquare χ b 0 N := by
  apply Real.sq_sqrt
  unfold characterPrefixMaxSquare
  let V := (Finset.range (N + 1)).image
    (fun y => characterPrefixSquare χ b 0 y)
  have hm : V.max' (Finset.image_nonempty.mpr ⟨0, by simp⟩) ∈ V :=
    Finset.max'_mem V _
  rcases Finset.mem_image.mp hm with ⟨y, hy, heq⟩
  rw [← heq]
  unfold characterPrefixSquare
  positivity

end

end AnalyticNumberTheory.LargeSieve
