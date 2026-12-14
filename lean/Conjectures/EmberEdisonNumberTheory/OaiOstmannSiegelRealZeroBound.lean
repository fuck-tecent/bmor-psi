import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.OaiDirichletSevenEighthsZeroFree

/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SiegelBoundProof.lean
Apache License 2.0.
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiOstmannSiegelRealZeroBound :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ) (hq : 0 < q) (χ : DirichletCharacter ℝ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ β : ℝ, 0 < β → β < 1 →
        @DirichletCharacter.LFunction q ⟨Nat.ne_of_gt hq⟩
          (χ.ringHomComp Complex.ofRealHom) (β : ℂ) = 0 →
        (1 - β)⁻¹ ≤ C * (q : ℝ) ^ ε) := by
  intro ε hε
  refine ⟨8, by norm_num, ?_⟩
  intro q hq χ _ _ β _ hβ1 hzero
  letI : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have hgap : β ≤ (7 / 8 : ℝ) := by
    by_contra! hβ
    have hre : (7 / 8 : ℝ) < (β : ℂ).re := by simpa only [Complex.ofReal_re] using hβ
    have hregular : ¬ (χ.ringHomComp Complex.ofRealHom = 1 ∧ (β : ℂ) = 1) := by
      intro h
      apply hβ1.ne
      exact_mod_cast h.2
    exact (Conjectures.EmberEdisonNumberTheory.OaiDirichletSevenEighthsZeroFree.1
      q (χ.ringHomComp Complex.ofRealHom) (β : ℂ) hre hregular) hzero
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  calc
    (1 - β)⁻¹ = 1 / (1 - β) := (one_div _).symm
    _ ≤ 8 := (div_le_iff₀ (sub_pos.mpr hβ1)).mpr (by linarith)
    _ ≤ 8 * (q : ℝ) ^ ε := le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hq1 hε.le)
