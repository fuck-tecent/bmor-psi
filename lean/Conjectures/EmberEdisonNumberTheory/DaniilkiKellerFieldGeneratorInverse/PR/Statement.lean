import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Bridge.Interface
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.PR.Rational

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/PR/Statement.lean
-/

namespace RationalFibre.PR

 
theorem lemmaPRStatement_holds {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] :
    LemmaPRStatement k := by
  intro F G hK _ V hV f hf
  obtain ⟨ψ, hψ, hv⟩ := lemmaPR hK V hV.1 hV.2 f hf
  exact ⟨ψ, hψ, V.mem_nonunits_iff.2 hv⟩

theorem lemmaPRWeak_holds {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] : LemmaPRWeak k :=
  lemmaPRStatement_holds.weak

end RationalFibre.PR
