import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiPrimePacketsCharacterDetectsSurjectivity :
    (∀ (H G : Type) [Group H] [CommGroup G] [Finite G] (f : H →* G),
      Function.Surjective f ↔
        ∀ χ : G →* ℂˣ, χ ≠ 1 → ∃ h : H, χ (f h) ≠ 1) := by
  intro H G _ _ _ f
  classical
  constructor
  · intro hf χ hχ
    have hex : ∃ g : G, χ g ≠ 1 := by
      by_contra hnone
      apply hχ
      apply DFunLike.ext
      intro g
      exact not_not.mp fun hn => hnone ⟨g, hn⟩
    obtain ⟨g, hg⟩ := hex
    obtain ⟨h, hh⟩ := hf g
    exact ⟨h, by simpa only [hh] using hg⟩
  · intro hdetect
    rw [← MonoidHom.range_eq_top]
    apply top_unique
    intro g _
    by_contra hnot
    have hq : QuotientGroup.mk' f.range g ≠ 1 := by
      intro he
      exact hnot ((QuotientGroup.eq_one_iff g).mp he)
    obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
      (G ⧸ f.range) ℂ hq
    let χ : G →* ℂˣ := ψ.comp (QuotientGroup.mk' f.range)
    have hχ : χ ≠ 1 := by
      intro he
      exact hψ (DFunLike.congr_fun he g)
    obtain ⟨h, hh⟩ := hdetect χ hχ
    apply hh
    change ψ (QuotientGroup.mk' f.range (f h)) = 1
    rw [show QuotientGroup.mk' f.range (f h) = 1 from
      (QuotientGroup.eq_one_iff _).mpr ⟨h, rfl⟩, map_one]
