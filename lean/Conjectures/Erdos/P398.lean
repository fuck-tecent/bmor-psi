import Conjectures.Erdos.P398.FromSpectral
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01

-- Alex Berish, Azerite Labs
-- SPDX-License-Identifier: Apache-2.0

-- Port of the signed proof by Alex Berish, DOI 10.5281/zenodo.25234335.
-- The spectral and cyclic estimates are from OpenAI/math, via the
-- verified Oai14Beal port at f3aadf376e5f54751368eef9fa988f603712bcce.

open OAI.NumberTheory.Beal


namespace Brocard

/-- The indices at which a factorial plus one is square (Erdős 398). -/
theorem indices :
    {n : ℕ | ∃ m : ℕ, n.factorial + 1 = m ^ 2} = {4, 5, 7} :=
  Kernel.of_spectral Spectral.inequality

/-- The complete nonnegative solution set in both coordinates. -/
theorem pairs (n m : ℕ) : n.factorial + 1 = m ^ 2 ↔
    (n = 4 ∧ m = 5) ∨ (n = 5 ∧ m = 11) ∨ (n = 7 ∧ m = 71) :=
  Kernel.fiber_classification_of_comparison
    (FiberCalc.signed_of_global
      (Cyclic.global_of_spectral Spectral.inequality Cyclic.localBridge)) n m

end Brocard

theorem Conjectures.Erdos.P398 : (
letI := Classical.propDecidable;
open Nat in
{n | ∃ m, n ! + 1 = m ^ 2} = {4, 5, 7}) := by
  exact Brocard.indices
