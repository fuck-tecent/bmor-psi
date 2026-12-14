import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.ValuationExtension

open ValuationSubring
variable {K L : Type*} [Field K] [Field L]
variable {A : ValuationSubring K} {B : ValuationSubring L}

theorem nonunits_comap (f : K →+* L) {x : K} :
    x ∈ (B.comap f).nonunits ↔ f x ∈ B.nonunits := by
  simp only [mem_nonunits_iff_or, ValuationSubring.mem_comap, map_eq_zero, map_inv₀]

 

theorem local_iff (f : K →+* L) (g : A →+* B) (h : ∀ x : A, (g x : L) = f x) :
    IsLocalHom g ↔ B.comap f = A := by
  have e : IsLocalHom g ↔ IsLocalRing.maximalIdeal A ≤
      (IsLocalRing.maximalIdeal B).comap g := (IsLocalRing.local_hom_TFAE g).out 1 4
  rw [e]
  constructor
  · intro hg
    refine le_antisymm (nonunits_le_nonunits.mp fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨hx, hx'⟩ := mem_nonunits_iff_exists_mem_maximalIdeal.mp hx
      rw [nonunits_comap]
      exact h ⟨x, hx⟩ ▸ coe_mem_nonunits_iff.mpr (hg hx')
    · exact ValuationSubring.mem_comap.mpr (h ⟨x, hx⟩ ▸ (g ⟨x, hx⟩).2)
  · intro he x hx
    rw [Ideal.mem_comap, ← coe_mem_nonunits_iff, h, ← nonunits_comap, he,
      coe_mem_nonunits_iff]
    exact hx

theorem exists_extension (f : K →+* L) (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, W.comap f = V := by
  obtain ⟨W, h, H⟩ := IsLocalRing.exists_factor_valuationRing (f.comp V.subtype)
  exact ⟨W, (local_iff f ((f.comp V.subtype).codRestrict W h) (fun _ => rfl)).mp H⟩

end OAI.NumberTheory.Vojta.Unbounded.Switch.ValuationExtension
