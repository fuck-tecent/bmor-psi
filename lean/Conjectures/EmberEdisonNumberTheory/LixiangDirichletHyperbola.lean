import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangDirichletHyperbola.AnalyticNumberTheory.DivisorProblems.DirichletHyperbola

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
-/

theorem Conjectures.EmberEdisonNumberTheory.LixiangDirichletHyperbola :
    (∀ (R : Type) [CommRing R] (f g : ℕ → R) (u v N : ℕ),
      u * v ≤ N → N < (u + 1) * (v + 1) →
      (Finset.Icc 1 N).sum (LSeries.convolution f g) =
        (Finset.Icc 1 u).sum (fun d => f d * (Finset.Icc 1 (N / d)).sum g) +
        (Finset.Icc 1 v).sum (fun m => g m * (Finset.Icc 1 (N / m)).sum f) -
        (Finset.Icc 1 u).sum f * (Finset.Icc 1 v).sum g) := by
  intro R _ f g u v N huv hN
  exact LixiangAnalyticNumberTheory.DivisorProblems.sum_Icc_convolution_hyperbola f g huv hN
