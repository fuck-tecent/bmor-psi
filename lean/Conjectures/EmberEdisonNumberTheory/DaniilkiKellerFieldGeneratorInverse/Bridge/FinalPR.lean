import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Bridge.Final
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.PR.Statement

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Bridge/FinalPR.lean
-/

namespace RationalFibre

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

 
theorem GeometricInputsFinal.of_threeP (h3 : Theorem3PStatement k) : GeometricInputsFinal k :=
  ⟨PR.lemmaPRStatement_holds, h3⟩


 
theorem keller_fieldGenerator_isAut_of_threeP (h3 : Theorem3PStatement k) {F G : Poly2 k}
    (hK : IsKeller F G) (hF : IsFieldGenerator F) : IsAut F G :=
  keller_fieldGenerator_isAut_final (GeometricInputsFinal.of_threeP h3) hK hF

 
theorem three_le_poleCount_of_not_forms' {F G : Poly2 k} (hK : IsKeller F G) (hF : IsFieldGenerator F)
    (hP : ¬ HasPolyForm F G) (hL : ¬ HasLaurentForm F G) : 3 ≤ poleCount F G :=
  Bridge.three_le_poleCount_of_not_forms PR.lemmaPRWeak_holds hK hF hP hL

end RationalFibre
