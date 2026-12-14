import Mathlib
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.Field
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7Primary
import Conjectures.Goldbach.AgfHighdegShanksSevenHinzTpChenTheorem.K7EmbBox

/-! Target reduction for the totally positive Chen theorem in `𝓞 K7`.

* `BalancedChen` is the Chen statement for archimedeanly balanced totally positive `w`:
  some prime `p` in the thin box `boxW w` has `w - p` prime or a product of two primes.
* `totallyPos_chen_O7` removes the balance condition by totally positive unit
  normalization (`normalize_totallyPos`) and multiplication by the inverse unit.
* `shanks7_chen_frozen` transports the result across `ringEquivO7` to the frozen
  `Polynomial ℤ ⧸ I` statement. -/

open NumberField CMGold
open scoped Classical

noncomputable section

namespace Shanks7

/-- Chen's theorem for balanced totally positive elements of `𝓞 K7`, with the prime
summand `p` taken in the thin box `boxW w`. -/
def BalancedChen : Prop :=
  ∃ N₀ : ℕ, ∀ w : 𝓞 K7, (∀ v, 0 < realVal w v) →
    (∀ v : InfinitePlace K7,
      cmin7 * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) ≤ realVal w v ∧
      realVal w v ≤ cmax7 * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ))) →
    N₀ ≤ CMGold.nrm w →
    ∃ p ∈ boxW w, Prime p ∧
      (Prime (w - p) ∨ ∃ a b : 𝓞 K7, Prime a ∧ Prime b ∧ w - p = a * b)

/-- Chen's theorem for all sufficiently large totally positive elements of `𝓞 K7`. -/
theorem totallyPos_chen_O7 (hB : BalancedChen) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ z : 𝓞 K7,
      (∀ v, 0 < realVal z v) → N₀ ≤ CMGold.nrm z →
      ∃ p q : 𝓞 K7,
        (∀ v, 0 < realVal p v) ∧ (∀ v, 0 < realVal q v) ∧ Prime p ∧
        (Prime q ∨ ∃ a b : 𝓞 K7, Prime a ∧ Prime b ∧ q = a * b) ∧ p + q = z := by
  obtain ⟨N₀, hN₀⟩ := hB
  refine ⟨max N₀ 1, le_max_right _ _, fun z hz hnz => ?_⟩
  obtain ⟨u, hu_tp, hnrm, hbd⟩ := normalize_totallyPos z hz
  set w : 𝓞 K7 := (u : 𝓞 K7) * z with hw_def
  have hw_tp : ∀ v, 0 < realVal w v := fun v => by
    rw [hw_def, realVal_mul]; exact mul_pos (hu_tp v) (hz v)
  have hw_bal : ∀ v : InfinitePlace K7,
      cmin7 * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) ≤ realVal w v ∧
      realVal w v ≤ cmax7 * (CMGold.nrm w : ℝ) ^ (1 / (3 : ℝ)) := by
    intro v; rw [hnrm]; exact hbd v
  have hw_ge : N₀ ≤ CMGold.nrm w := by
    rw [hnrm]; exact le_trans (le_max_left _ _) hnz
  obtain ⟨p, hpB, hp, hq⟩ := hN₀ w hw_tp hw_bal hw_ge
  let uinv : 𝓞 K7 := ((u⁻¹ : (𝓞 K7)ˣ) : 𝓞 K7)
  have huinv_tp : ∀ v, 0 < realVal uinv v := realVal_inv_pos hu_tp
  have hprime_mul : ∀ r : 𝓞 K7, Prime r → Prime (uinv * r) := fun r hr => by
    have hass : Associated r (uinv * r) := ⟨u⁻¹, mul_comm _ _⟩
    exact hass.prime hr
  refine ⟨uinv * p, uinv * (w - p),
    fun v => by rw [realVal_mul]; exact mul_pos (huinv_tp v) (boxW_pos hw_tp hpB v),
    fun v => by rw [realVal_mul]; exact mul_pos (huinv_tp v) (boxW_sub_pos hw_tp hpB v),
    hprime_mul p hp, ?_, ?_⟩
  · rcases hq with hq | ⟨a, b, ha, hb, hab⟩
    · exact Or.inl (hprime_mul _ hq)
    · refine Or.inr ⟨uinv * a, b, hprime_mul a ha, hb, ?_⟩
      rw [hab, mul_assoc]
  · calc uinv * p + uinv * (w - p) = uinv * w := by ring
      _ = ((u⁻¹ * u : (𝓞 K7)ˣ) : 𝓞 K7) * z := by rw [hw_def, Units.val_mul, mul_assoc]
      _ = z := by rw [inv_mul_cancel, Units.val_one, one_mul]

private lemma mk_eq_symm_mkO7 (x y z : ℤ) :
    Ideal.Quotient.mk shanksIdealZ
        (Polynomial.C x + Polynomial.C y * Polynomial.X + Polynomial.C z * Polynomial.X ^ 2) =
      ringEquivO7.symm (mkO7 x y z) := by
  rw [← ringEquivO7_mk x y z, RingEquiv.symm_apply_apply]

/-- Transport `totallyPos_chen_O7` across `ringEquivO7` to the exact frozen statement. -/
theorem shanks7_chen_frozen (hB : BalancedChen) :
    let I : Ideal (Polynomial ℤ) :=
      Ideal.span {Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X - 1}
    let mk7 : ℤ → ℤ → ℤ → Polynomial ℤ ⧸ I := fun a b c =>
      Ideal.Quotient.mk I (Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2)
    let tr7' : ℤ → ℤ → ℤ → ℤ := fun a b c => 3 * a - b + 5 * c
    let s27' : ℤ → ℤ → ℤ → ℤ := fun a b c =>
      3 * a ^ 2 - 2 * a * b + 10 * a * c - 2 * b ^ 2 - b * c + 6 * c ^ 2
    let nm7' : ℤ → ℤ → ℤ → ℤ := fun a b c =>
      a ^ 3 - a ^ 2 * b + 5 * a ^ 2 * c - 2 * a * b ^ 2 - a * b * c + 6 * a * c ^ 2 +
        b ^ 3 - b ^ 2 * c - 2 * b * c ^ 2 + c ^ 3
    ∃ N₀ : ℕ, ∀ a b c : ℤ,
      0 < tr7' a b c → 0 < s27' a b c → (N₀ : ℤ) ≤ nm7' a b c →
      ∃ x₁ y₁ z₁ x₂ y₂ z₂ : ℤ,
        0 < tr7' x₁ y₁ z₁ ∧ 0 < s27' x₁ y₁ z₁ ∧ 0 < nm7' x₁ y₁ z₁ ∧
        0 < tr7' x₂ y₂ z₂ ∧ 0 < s27' x₂ y₂ z₂ ∧ 0 < nm7' x₂ y₂ z₂ ∧
        Prime (mk7 x₁ y₁ z₁) ∧
        (Prime (mk7 x₂ y₂ z₂) ∨ ∃ u v : Polynomial ℤ ⧸ I, Prime u ∧ Prime v ∧ mk7 x₂ y₂ z₂ = u * v) ∧
        x₁ + x₂ = a ∧ y₁ + y₂ = b ∧ z₁ + z₂ = c := by
  dsimp only
  obtain ⟨N₀, hN₀, hmain⟩ := totallyPos_chen_O7 hB
  refine ⟨N₀, fun a b c htr hs2 hnm => ?_⟩
  have hnm_pos : (0 : ℤ) < nm7 a b c := by
    have : (1 : ℤ) ≤ (N₀ : ℤ) := by exact_mod_cast hN₀
    unfold nm7; linarith
  have htp : ∀ v, 0 < realVal (mkO7 a b c) v :=
    (totallyPos_iff_symm a b c).mp ⟨htr, hs2, hnm_pos⟩
  have hnrm_ge : N₀ ≤ CMGold.nrm (mkO7 a b c) := by
    have hn : (CMGold.nrm (mkO7 a b c) : ℤ) = nm7 a b c := by
      rw [CMGold.nrm, ← norm_mkO7]
      exact Int.natAbs_of_nonneg (by rw [norm_mkO7]; exact hnm_pos.le)
    exact_mod_cast (show (N₀ : ℤ) ≤ (CMGold.nrm (mkO7 a b c) : ℤ) by rw [hn]; exact hnm)
  obtain ⟨p, q, hp_tp, hq_tp, hp_p, hq_p, hsum⟩ := hmain (mkO7 a b c) htp hnrm_ge
  obtain ⟨x₁, y₁, z₁, rfl⟩ := discr_K7_and_basis.2 p
  obtain ⟨x₂, y₂, z₂, rfl⟩ := discr_K7_and_basis.2 q
  obtain ⟨h1a, h1b, h1c⟩ := (totallyPos_iff_symm x₁ y₁ z₁).mpr hp_tp
  obtain ⟨h2a, h2b, h2c⟩ := (totallyPos_iff_symm x₂ y₂ z₂).mpr hq_tp
  have hprime_symm : ∀ r : 𝓞 K7, Prime r → Prime (ringEquivO7.symm r) := fun r hr =>
    (MulEquiv.prime_iff ringEquivO7.symm.toMulEquiv).mpr hr
  have hprime_back : ∀ x y z : ℤ, Prime (mkO7 x y z) →
      Prime (Ideal.Quotient.mk shanksIdealZ
        (Polynomial.C x + Polynomial.C y * Polynomial.X + Polynomial.C z * Polynomial.X ^ 2)) := by
    intro x y z hp
    rw [mk_eq_symm_mkO7]
    exact hprime_symm _ hp
  have hsum_mk : mkO7 (x₁ + x₂) (y₁ + y₂) (z₁ + z₂) = mkO7 a b c := by
    rw [← hsum]; unfold mkO7; push_cast; ring
  obtain ⟨hx, hy, hz⟩ := mkO7_injective hsum_mk
  refine ⟨x₁, y₁, z₁, x₂, y₂, z₂, h1a, h1b, h1c, h2a, h2b, h2c,
    hprime_back x₁ y₁ z₁ hp_p, ?_, hx, hy, hz⟩
  rcases hq_p with hq | ⟨u, v, hu, hv, huv⟩
  · exact Or.inl (hprime_back x₂ y₂ z₂ hq)
  · refine Or.inr ⟨ringEquivO7.symm u, ringEquivO7.symm v, hprime_symm u hu, hprime_symm v hv, ?_⟩
    exact (mk_eq_symm_mkO7 x₂ y₂ z₂).trans ((congrArg ringEquivO7.symm huv).trans (map_mul _ _ _))

end Shanks7
end
