import Conjectures.MathEncyclopedia.GyarfasSumnerTree.GSProof.Result

-- Adapted from RaphaelSteiner21/gyarfas-sumner at 403d60e417e1c7c0c7c25b18bb2e7962ab4c2104.
-- Proof authors: Jedrzej Hodor, Freddie Illingworth, Piotr Micek and Raphael Steiner.
-- SPDX-License-Identifier: Apache-2.0
-- Adaptation: expose the upstream registry proof at the exact frozen target.

theorem Conjectures.MathEncyclopedia.GyarfasSumnerTree : (by
  classical
  exact
    ∀ (W : Type) [Fintype W] [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj], T.IsTree →
     ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
     ¬ SimpleGraph.IsIndContained T G → G.chromaticNumber ≤ f G.cliqueNum) := by
  intro W _ _ T _ ht
  exact @GS.registryResult W _ _ T _ ht
