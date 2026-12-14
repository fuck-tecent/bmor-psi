import Mathlib
import Conjectures.EmberEdisonNumberTheory.OaiVojtaProjectiveHeightRadical.Unbounded_ProjectiveRadical

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaProjectiveHeightRadical :
    (∀ {ι E : Type} [Finite ι] [Field E] [NumberField E] (a : ι → E) {t : E},
      t ≠ 0 → Height.logHeight (t • a) = Height.logHeight a ∧
        ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers E),
          (∀ i j, v.valuation E ((t • a) i) = v.valuation E ((t • a) j)) ↔
          (∀ i j, v.valuation E (a i) = v.valuation E (a j))) := by
  intro ι E _ _ _ a t ht
  refine ⟨Height.logHeight_smul_eq_logHeight a ht, ?_⟩
  intro v
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
    mul_right_inj' ((v.valuation E).ne_zero_iff.mpr ht)]
