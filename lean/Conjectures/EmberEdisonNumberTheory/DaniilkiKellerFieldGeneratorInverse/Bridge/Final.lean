import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.Bridge.Split

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/Bridge/Final.lean
-/

namespace RationalFibre

open Bridge

 
structure GeometricInputsFinal (k : Type*) [Field k] : Prop where
   
  pr : LemmaPRStatement k
   
  threeP : Theorem3PStatement k

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

 
theorem GeometricInputsSplit.of_pr_threeP (hPR : LemmaPRWeak k) (h3 : Theorem3PStatement k) :
    GeometricInputsSplit k where
  three_pole_divides F G hK hF _ hP hL := by
    rcases trichotomy hPR hK hF with h | h | ⟨s, hs, h0, h1, hinf⟩
    · exact absurd h hP
    · exact absurd h hL
    · exact h3 F G hK s hs h0 h1 hinf

theorem GeometricInputsFinal.toSplit (H : GeometricInputsFinal k) : GeometricInputsSplit k :=
  GeometricInputsSplit.of_pr_threeP H.pr.weak H.threeP


 
theorem keller_fieldGenerator_isAut_final (H : GeometricInputsFinal k) {F G : Poly2 k}
    (hK : IsKeller F G) (hF : IsFieldGenerator F) : IsAut F G :=
  keller_fieldGenerator_isAut_split H.toSplit hK hF


 
theorem GeometricInputsFinal.three_pole_divides (H : GeometricInputsFinal k) :
    ∀ F G : Poly2 k, IsKeller F G → IsFieldGenerator F → ¬ IsAut F G →
      3 ≤ poleCount F G → F.totalDegree ∣ G.totalDegree :=
  fun _ _ hK hF hna _ => absurd (keller_fieldGenerator_isAut_final H hK hF) hna

end RationalFibre
