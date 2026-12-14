import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.C.Global
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.C.CVLaurent
import Conjectures.EmberEdisonNumberTheory.DaniilkiKellerFieldGeneratorInverse.C.Vert2L

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Daniil Kiselev. Adapted module paths and instance declarations for Goldbach.
https://github.com/DaniilKi/keller-field-generator/blob/427932688b3a53c6de1d30b88ca4b795963d5dff/lean/RationalFibre/C/Main2L.lean
-/

open Polynomial

namespace RationalFibre

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]

 
theorem no_laurent_form {F G : Poly2 k} (hK : IsKeller F G) {t : FunField k} {n : ℕ}
    {p : (baseField F)[X]} (hn : 1 ≤ n) (hnd : n < p.natDegree) (hp0 : p.coeff 0 ≠ 0)
    (hG : algebraMap (Poly2 k) (FunField k) G * t ^ n = aeval t p) : False := by
  obtain ⟨H, Cp, c, hC, hCH, hCF, hJ⟩ := exists_vertical_prime hK hn hnd hp0 hG
  have htr := laurent_transcendental hK hn hp0 hG
  have ht0 := laurent_ne_zero hn hp0 hG
  exact false_of_vertical hK ht0 hn hnd hp0 hG hC hCH hCF hJ
    (fun 𝒪 hk hF θ hθ0 hθ => crit_value_mem_laurent hK htr hG hJ 𝒪 hk hF
      (Algebra.IsAlgebraic.isAlgebraic θ) hθ0 hθ)

end RationalFibre
