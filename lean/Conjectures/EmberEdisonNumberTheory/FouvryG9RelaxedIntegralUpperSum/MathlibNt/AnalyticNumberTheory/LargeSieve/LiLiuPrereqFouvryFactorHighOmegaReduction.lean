import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryModulusHighOmegaError
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDelayedConvolution
import Conjectures.EmberEdisonNumberTheory.FouvryG9RelaxedIntegralUpperSum.MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWModulusSupportReduction

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryFactorHighOmegaReduction (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

noncomputable section
open Classical Finset Filter
open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem signedError_sub_modulus (S N Q : Finset ℕ) (α β c d : ℕ → ℝ) (a : ℤ) :
    signedError S N Q α β c a - signedError S N Q α β d a =
      signedError S N Q α β (fun q => c q - d q) a := by
  simp only [signedError, sub_mul, sum_sub_distrib]

theorem signedError_sub_factorLowOmega (S N Q : Finset ℕ)
    (α β γ ζ : ℕ → ℝ) (a : ℤ) (ξ : ℝ) :
    signedError S N Q α β (factorConvolution γ ζ) a -
      signedError S N Q α β (factorConvolution γ (betaLowOmega ζ ξ)) a =
        signedError S N Q α β (factorConvolution γ (betaHighOmega ζ ξ)) a := by
  rw [signedError_sub_modulus, factorConvolution_sub_low]

def c2FiveSmallMask (x η : ℝ) (t : WOriginalTuple) : Prop :=
  ((((t.2.1.gcd t.2.2 : ℝ) ≤ x ^ η ∧
    (t.2.1.primeFactors.card : ℝ) ≤ highOmegaCutoff x ∧
    (t.2.2.primeFactors.card : ℝ) ≤ highOmegaCutoff x) ∧
    (t.1.1.gcd t.1.2 : ℝ) ≤ x ^ η) ∧
    ((wGCDTuple t).d₁ : ℝ) ≤ x ^ η) ∧
    ((wGCDTuple t).δ₁ : ℝ) ≤ x ^ η ∧ ((wGCDTuple t).δ₂ : ℝ) ≤ x ^ η

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
