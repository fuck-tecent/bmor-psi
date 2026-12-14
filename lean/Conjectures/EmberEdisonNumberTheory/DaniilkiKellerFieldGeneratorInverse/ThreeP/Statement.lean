import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Bridge.FinalPR
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.B.Generator
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.ThreeP.Shear

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/ThreeP/Statement.lean
-/

namespace RationalFibre.ThreeP

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

 
theorem theorem3P_holds : Theorem3PStatement k := by
  intro F G hK s htop h0 h1 h2
  refine threeP_gen ?_ hK htop h0 h1 h2
  intro F' G' hK' t ht
  exact transcendental_generator (adjoin_generator_eq_top ht)
    (transcendental_baseField_of_algebraicIndependent (algebraicIndependent_of_isKeller hK'))


 
theorem keller_fieldGenerator_isAut {F G : Poly2 k} (hK : IsKeller F G) (hF : IsFieldGenerator F) :
    IsAut F G :=
  keller_fieldGenerator_isAut_of_threeP theorem3P_holds hK hF

end RationalFibre.ThreeP
