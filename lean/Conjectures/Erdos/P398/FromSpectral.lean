import Conjectures.Erdos.P398.End
import Conjectures.Erdos.P398.FiberGlobal
import Conjectures.Erdos.Oai14Beal.CyclicPart02
import Conjectures.Erdos.Oai14Beal.CyclicPart03

-- Alex Berish, Azerite Labs
-- SPDX-License-Identifier: Apache-2.0

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

namespace Brocard.Kernel

theorem of_spectral (s : Spectral.SpectralInequality) :
    {n : ℕ | ∃ m : ℕ, n.factorial + 1 = m ^ 2} = {4, 5, 7} :=
  exact_of_signed (FiberCalc.signed_of_global (global_of_spectral s localBridge))

end Brocard.Kernel
