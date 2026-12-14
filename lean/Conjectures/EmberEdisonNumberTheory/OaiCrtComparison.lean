import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiCrtComparison.TwoPointCorrelations.CRTComparison

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math

-/

theorem Conjectures.EmberEdisonNumberTheory.OaiCrtComparison :
    (by
  classical
  exact
    ∀ (ι β : Type*) [Fintype ι] [DecidableEq ι] [Fintype β]
      (s : ι → ℕ) [∀ i, NeZero (s i)]
      (hc : Pairwise (fun i j => (s i).Coprime (s j)))
      (A : ZMod (Finset.prod Finset.univ s)) (N : ℕ), 0 < N →
      ∀ K : (∀ i, ZMod (s i)) → β → ℝ, (∀ r y, 0 ≤ K r y) →
        (∀ r, (∑ y, K r y) = 1) →
        let U : (∀ i, ZMod (s i)) → ℝ := fun _ => 1 / (Finset.prod Finset.univ s : ℕ)
        let P : (∀ i, ZMod (s i)) → ℝ := fun r =>
          (∑ j ∈ Finset.range N, if ZMod.prodEquivPi s hc (A + (j : ZMod (∏ i, s i))) = r
            then (1 : ℝ) else 0) / N
        ((∑ y, |(∑ r, P r * K r y) - (∑ r, U r * K r y)|) / 2) ≤
          (Finset.prod Finset.univ s : ℕ) / (2 * (N : ℝ))) := by
  intro ι β _ _ _ s _ hc A N hN K hK hsum
  simpa only [OAI.TwoPointCorrelations.finiteTotalVariation,
    OAI.TwoPointCorrelations.kernelTransport,
    OAI.TwoPointCorrelations.crtJointProbability_eq_count,
    OAI.TwoPointCorrelations.crtUniform] using
    OAI.TwoPointCorrelations.crt_kernel_totalVariation s hc A N hN K hK hsum
