import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterInstances
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WeightedQuadraticCollisions
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SquareCharacterMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterFourthMoment.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate

open scoped OAI.Ostmann.CharacterInstances

theorem mellin_field_dual_orthogonality {p : ℕ} [Fact p.Prime]
    (x z : ZMod p) :
    (∑ χ : MulChar (ZMod p) ℂ, χ x * conj (χ z)) =
      if x = z ∧ x ≠ 0 then (Fintype.card (ZMod p)ˣ : ℂ) else 0 := by
  classical
  by_cases hx : x = 0
  · simp [hx, MulChar.map_zero]
  by_cases hz : z = 0
  · simp [hz, MulChar.map_zero]
  have h := mellin_dual_orthogonality (Units.mk0 x hx) (Units.mk0 z hz)
  have heq : (x = z ∧ x ≠ 0) ↔ x = z := and_iff_left hx
  simpa only [Units.val_mk0, Units.mk0_inj, heq] using h

noncomputable def weightedCharacterSum {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℝ) (χ : MulChar (ZMod p) ℂ) (a : ZMod p) : ℂ :=
  ∑ b : ZMod p, (w b : ℂ) * χ (a - b)

theorem weightedCharacterSum_fourth_expansion {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℝ) (χ : MulChar (ZMod p) ℂ) (a : ZMod p) :
    ((‖weightedCharacterSum w χ a‖ ^ 4 : ℝ) : ℂ) =
      ∑ b₁ : ZMod p, ∑ b₂ : ZMod p, ∑ b₃ : ZMod p, ∑ b₄ : ZMod p,
        ((w b₁ * w b₂ * w b₃ * w b₄ : ℝ) : ℂ) *
          χ ((a - b₁) * (a - b₂)) * conj (χ ((a - b₃) * (a - b₄))) := by
  have hconj : conj (weightedCharacterSum w χ a) =
      ∑ b : ZMod p, (w b : ℂ) * conj (χ (a - b)) := by
    simp [weightedCharacterSum, map_sum, map_mul]
  calc
    _ = (weightedCharacterSum w χ a * conj (weightedCharacterSum w χ a)) ^ 2 := by
      rw [Complex.mul_conj']
      push_cast
      ring
    _ = (∑ b₁ : ZMod p, (w b₁ : ℂ) * conj (χ (a - b₁))) *
        (∑ b₂ : ZMod p, (w b₂ : ℂ) * conj (χ (a - b₂))) *
        (∑ b₃ : ZMod p, (w b₃ : ℂ) * χ (a - b₃)) *
        (∑ b₄ : ZMod p, (w b₄ : ℂ) * χ (a - b₄)) := by
      rw [hconj]
      unfold weightedCharacterSum
      ring
    _ = _ := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b₁ _
      apply Finset.sum_congr rfl
      intro b₂ _
      apply Finset.sum_congr rfl
      intro b₃ _
      apply Finset.sum_congr rfl
      intro b₄ _
      simp only [map_mul, Complex.ofReal_mul]
      ring

theorem weightedCharacterSum_fourth_character_sum {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℝ) (a : ZMod p) :
    (∑ χ : MulChar (ZMod p) ℂ, ‖weightedCharacterSum w χ a‖ ^ 4) =
      (Fintype.card (ZMod p)ˣ : ℝ) *
        ∑ b₁ : ZMod p, ∑ b₂ : ZMod p, ∑ b₃ : ZMod p, ∑ b₄ : ZMod p,
          if (a - b₁) * (a - b₂) = (a - b₃) * (a - b₄) ∧
              (a - b₁) * (a - b₂) ≠ 0 then w b₁ * w b₂ * w b₃ * w b₄ else 0 := by
  classical
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast]
  simp_rw [weightedCharacterSum_fourth_expansion]
  calc
    _ = ∑ b₁ : ZMod p, ∑ b₂ : ZMod p, ∑ b₃ : ZMod p, ∑ b₄ : ZMod p,
        ((w b₁ * w b₂ * w b₃ * w b₄ : ℝ) : ℂ) *
          ∑ χ : MulChar (ZMod p) ℂ,
            χ ((a - b₁) * (a - b₂)) * conj (χ ((a - b₃) * (a - b₄))) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b₂ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b₃ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b₄ _
      apply Finset.sum_congr rfl
      intro χ _
      ring
    _ = _ := by
      simp_rw [mellin_field_dual_orthogonality]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b₁ _
      apply Finset.sum_congr rfl
      intro b₂ _
      apply Finset.sum_congr rfl
      intro b₃ _
      apply Finset.sum_congr rfl
      intro b₄ _
      split_ifs <;> push_cast <;> ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Characters/CharacterFourthBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

open scoped OAI.Ostmann.CharacterInstances

theorem weightedCharacterSum_fourth_bound {p : ℕ} [Fact p.Prime]
    (w : ZMod p → ℝ) (hw : ∀ b, 0 ≤ w b) :
    (∑ χ : MulChar (ZMod p) ℂ, ∑ a : ZMod p, ‖weightedCharacterSum w χ a‖ ^ 4) /
      (Fintype.card (ZMod p)ˣ : ℝ) ≤
        2 * (p : ℝ) * (∑ b : ZMod p, w b ^ 2) ^ 2 + (∑ b : ZMod p, w b) ^ 4 := by
  classical
  let W : ZMod p → ZMod p → ZMod p → ZMod p → ℝ :=
    fun b₁ b₂ b₃ b₄ => w b₁ * w b₂ * w b₃ * w b₄
  let V : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ :=
    fun a b₁ b₂ b₃ b₄ =>
      if (a - b₁) * (a - b₂) = (a - b₃) * (a - b₄) ∧
          (a - b₁) * (a - b₂) ≠ 0 then W b₁ b₂ b₃ b₄ else 0
  have hW (b₁ b₂ b₃ b₄ : ZMod p) : 0 ≤ W b₁ b₂ b₃ b₄ :=
    mul_nonneg (mul_nonneg (mul_nonneg (hw _) (hw _)) (hw _)) (hw _)
  have hswap : (∑ a : ZMod p, ∑ b₁ : ZMod p, ∑ b₂ : ZMod p,
      ∑ b₃ : ZMod p, ∑ b₄ : ZMod p, V a b₁ b₂ b₃ b₄) =
      ∑ b₁ : ZMod p, ∑ b₂ : ZMod p, ∑ b₃ : ZMod p,
        ∑ b₄ : ZMod p, ∑ a : ZMod p, V a b₁ b₂ b₃ b₄ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b₂ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b₃ _
    rw [Finset.sum_comm]
  have hlocal (b₁ b₂ b₃ b₄ : ZMod p) : (∑ a : ZMod p, V a b₁ b₂ b₃ b₄) ≤
      W b₁ b₂ b₃ b₄ *
        ((Finset.univ.filter (fun a : ZMod p =>
          (a - b₁) * (a - b₂) = (a - b₃) * (a - b₄))).card : ℝ) := by
    calc
      _ ≤ ∑ a : ZMod p,
          if (a - b₁) * (a - b₂) = (a - b₃) * (a - b₄) then W b₁ b₂ b₃ b₄ else 0 := by
        apply Finset.sum_le_sum
        intro a _
        dsimp only [V]
        by_cases he : (a - b₁) * (a - b₂) = (a - b₃) * (a - b₄)
        · rw [ite_eq_left he]
          by_cases hn : (a - b₁) * (a - b₂) ≠ 0
          · rw [ite_eq_left ⟨he, hn⟩]
          · rw [ite_eq_right (fun h => hn h.2)]
            exact hW b₁ b₂ b₃ b₄
        · rw [ite_eq_right he, ite_eq_right (fun h => he h.1)]
      _ = _ := by
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
        ring
  have hsum : (∑ a : ZMod p, ∑ b₁ : ZMod p, ∑ b₂ : ZMod p,
      ∑ b₃ : ZMod p, ∑ b₄ : ZMod p, V a b₁ b₂ b₃ b₄) ≤
      2 * (p : ℝ) * (∑ b : ZMod p, w b ^ 2) ^ 2 + (∑ b : ZMod p, w b) ^ 4 := by
    rw [hswap]
    calc
      _ ≤ ∑ b₁ : ZMod p, ∑ b₂ : ZMod p, ∑ b₃ : ZMod p, ∑ b₄ : ZMod p,
          W b₁ b₂ b₃ b₄ *
            ((Finset.univ.filter (fun a : ZMod p =>
              (a - b₁) * (a - b₂) = (a - b₃) * (a - b₄))).card : ℝ) := by
        exact Finset.sum_le_sum fun b₁ _ => Finset.sum_le_sum fun b₂ _ =>
          Finset.sum_le_sum fun b₃ _ => Finset.sum_le_sum fun b₄ _ => hlocal b₁ b₂ b₃ b₄
      _ ≤ _ := by simpa only [W, ZMod.card] using weighted_quadratic_collisions_le w hw
  have hcard : 0 < (Fintype.card (ZMod p)ˣ : ℝ) := by
    exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hcard).mpr
  rw [Finset.sum_comm]
  simp_rw [weightedCharacterSum_fourth_character_sum]
  rw [← Finset.mul_sum]
  simpa only [V, W, mul_comm] using mul_le_mul_of_nonneg_left hsum hcard.le

end Ostmann

end OAI

end
