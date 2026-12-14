import Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeThetaIdealSeries
import Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeThetaIdelicAgreement
import Conjectures.EmberEdisonNumberTheory.OaiHeckeRightHalfFromOpenStrip
import Conjectures.EmberEdisonNumberTheory.OaiErhHeckeOpenStripNonvanishing
import Conjectures.EmberEdisonNumberTheory.OaiHeckeRayCharacterOrthogonality

/- Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Original module DirichletL/Hecke/Nonvanishing. SPDX-License-Identifier: Apache-2.0. -/

namespace OAI.SevenEighths.HeckeFamily

open OAI.NumberTheory.Transcendence.Arith

theorem LFunction_ne_zero_of_seven_eighths_lt_re (χ : Character) {s : ℂ}
    (hs : (7 / 8 : ℝ) < s.re) (hpole : ¬ (χ.residue = 1 ∧ s = 1)) : LFunction χ s ≠ 0 := by
  classical
  obtain ⟨ψ, S, hNonprincipal, heq⟩ := LFunction_eq_idelic χ
  have hs₀ : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  have hPole : s ≠ 1 ∨ χ.residue ≠ 1 := by
    by_cases hs₁ : s = 1
    · exact Or.inr (fun hχ => hpole ⟨hχ, hs₁⟩)
    · exact Or.inl hs₁
  rw [heq s hs₀ hPole]
  exact Conjectures.EmberEdisonNumberTheory.OaiHeckeRightHalfFromOpenStrip
    Conjectures.EmberEdisonNumberTheory.OaiErhHeckeOpenStripNonvanishing
    K ψ S s (by linarith) (hPole.imp id hNonprincipal)

theorem LFunction_ofResidue_ne_zero_of_seven_eighths_lt_re
    (M : Ideal O) (hM : M ≠ ⊥) (χ : MulChar (O ⧸ M) ℂ)
    (hu : ∀ u : Oˣ, χ (Ideal.Quotient.mk M (u : O)) = 1)
    {s : ℂ} (hs : (7 / 8 : ℝ) < s.re) (hpole : ¬ (χ = 1 ∧ s = 1)) :
    LFunction (Character.ofResidue M hM χ hu) s ≠ 0 :=
  LFunction_ne_zero_of_seven_eighths_lt_re _ hs hpole

end OAI.SevenEighths.HeckeFamily

namespace OAI.SevenEighths.HeckeRayFamily

noncomputable section

open HeckeFamily

variable (M : Ideal O) [NeZero M]

local instance : Finite (O ⧸ M) := Ring.HasFiniteQuotients.finiteQuotient (NeZero.ne M)

def character (χ : RayOrthogonality.rayCharacters M) : Character :=
  Character.ofResidue M (NeZero.ne M) χ.val
    ((RayOrthogonality.mem_rayCharacters_iff M χ.val).mp χ.property)

theorem principal_iff (χ : RayOrthogonality.rayCharacters M) :
    (character M χ).residue = 1 ↔ χ = 1 := by
  change χ.val = 1 ↔ χ = 1
  exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩

theorem LFunction_ne_zero_of_seven_eighths_lt_re
    (χ : RayOrthogonality.rayCharacters M) {s : ℂ}
    (hs : (7 / 8 : ℝ) < s.re) (hpole : ¬ (χ = 1 ∧ s = 1)) :
    LFunction (character M χ) s ≠ 0 := by
  apply HeckeFamily.LFunction_ne_zero_of_seven_eighths_lt_re _ hs
  rintro ⟨hχ, hs₁⟩
  exact hpole ⟨(principal_iff M χ).mp hχ, hs₁⟩

end

end OAI.SevenEighths.HeckeRayFamily

theorem Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeLfunctionNonvanishing :
    ∀ (χ : OAI.SevenEighths.HeckeFamily.Character) (s : ℂ),
      (7 / 8 : ℝ) < s.re → ¬ (χ.residue = 1 ∧ s = 1) → OAI.SevenEighths.HeckeFamily.LFunction χ s ≠ 0 := by
  intro χ s hs hpole
  exact OAI.SevenEighths.HeckeFamily.LFunction_ne_zero_of_seven_eighths_lt_re χ hs hpole
