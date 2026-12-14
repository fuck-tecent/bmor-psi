import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldAssembly.Fold.Network
import Conjectures.JoshiAbc.OpenaiAbcSimultaneousTransport.Fold.NetworkConstruction
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldCongruenceBridge.Fold.CongruenceBridge
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldElementaryMove.Fold.ElementaryMove
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcFoldBoxExpansion.Fold.BoxExpansion
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcScaleParameters.Bounds

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Fold/SimultaneousTransport.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ABC.Effective.Fold

 
set_option maxRecDepth 8192 in
theorem simultaneous_transport : SimultaneousTransport := by
  intro p P y str hy small cong
  obtain ⟨r⟩ := plan p
  obtain ⟨b⟩ := exists_pad p P str (L := r.pad)
    r.bounds.2.2.2.2.2.1 r.pad_limit
  exact r.realize b (expand p (b.canMove str)) y hy small cong

end OAI.NumberTheory.ABC.Effective.Fold
