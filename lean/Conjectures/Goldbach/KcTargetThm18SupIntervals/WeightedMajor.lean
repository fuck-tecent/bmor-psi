import Mathlib
import Conjectures.Goldbach.KcTargetThm16Interval.Major
import Conjectures.Goldbach.KcTargetThm18SupIntervals.Defs

/-!
Uniform major-arc bilinear estimate for arbitrary bounded weights `0 ≤ η u ≤ 1`
(no Lipschitz or smoothness assumption on `η`), using Halasz-Montgomery duality
on `w' b = η (b / Y) * ee (-θ * b)` together with `KcThm18.CondMAll` and
`KcThm16.HypP`. Adapted from `KcTargetCor110ShortList/SubsetMajor.lean` to the
`KcTargetThm16Interval` framework (no condition `m * n < N`).
-/

noncomputable section

namespace KcThm18

open Finset KcThm16Maj
open scoped Classical ComplexConjugate

private lemma lift_ne_one {Q N q : ℕ} [NeZero Q] [NeZero (N * q)] (hQ : Q ∣ N * q)
    (ψ : DirichletCharacter ℂ Q) (hψ : ψ ≠ 1) :
    DirichletCharacter.changeLevel hQ ψ ≠ 1 := by
  intro heq
  apply hψ
  apply MulChar.ext
  intro x
  obtain ⟨y, hy⟩ := ZMod.unitsMap_surjective hQ x
  have hb : ((y : ZMod (N * q)).val).Coprime (N * q) := ZMod.val_coe_unit_coprime y
  have hbx : (((y : ZMod (N * q)).val : ℕ) : ZMod Q) = (x : ZMod Q) := by
    rw [ZMod.natCast_val, ← hy, ZMod.unitsMap_val]
  have hb' : IsCoprime (((y : ZMod (N * q)).val : ℕ) : ℤ) ((N * q : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr hb
  have e1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hQ hb'
  simp only [Int.cast_natCast] at e1
  have h1 : (DirichletCharacter.changeLevel hQ ψ) (((y : ZMod (N * q)).val : ℕ) : ZMod (N * q)) = 1 := by
    rw [heq]
    exact MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hb)
  rw [hbx] at e1
  rw [← e1, h1]
  exact (MulChar.one_apply x.isUnit).symm

private lemma char_star_eq_inv {Q : ℕ} (χ : DirichletCharacter ℂ Q) {b : ℕ}
    (hb : b.Coprime Q) : star (χ (b : ZMod Q)) = χ⁻¹ (b : ZMod Q) := by
  have hu : IsUnit (b : ZMod Q) := (ZMod.isUnit_iff_coprime b Q).mpr hb
  have hmul : χ (b : ZMod Q) * χ⁻¹ (b : ZMod Q) = 1 := by
    rw [mul_comm, ← MulChar.mul_apply, MulChar.inv_mul, MulChar.one_apply hu]
  have hn1 : ‖χ (b : ZMod Q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
  have hn2 : ‖χ⁻¹ (b : ZMod Q)‖ ≤ 1 := DirichletCharacter.norm_le_one χ⁻¹ _
  have hnorm_ge : 1 ≤ ‖χ (b : ZMod Q)‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
      _ = ‖χ (b : ZMod Q) * χ⁻¹ (b : ZMod Q)‖ := by rw [hmul]
      _ = ‖χ (b : ZMod Q)‖ * ‖χ⁻¹ (b : ZMod Q)‖ := norm_mul _ _
      _ ≤ ‖χ (b : ZMod Q)‖ * 1 := mul_le_mul_of_nonneg_left hn2 (norm_nonneg _)
      _ = ‖χ (b : ZMod Q)‖ := mul_one _
  have hnorm_eq : ‖χ (b : ZMod Q)‖ = 1 := le_antisymm hn1 hnorm_ge
  have hconj : star (χ (b : ZMod Q)) * χ (b : ZMod Q) = 1 := by
    change (starRingEnd ℂ) (χ (b : ZMod Q)) * χ (b : ZMod Q) = 1
    rw [Complex.conj_mul', hnorm_eq]; norm_num
  calc star (χ (b : ZMod Q)) = star (χ (b : ZMod Q)) * 1 := (mul_one _).symm
    _ = star (χ (b : ZMod Q)) * (χ (b : ZMod Q) * χ⁻¹ (b : ZMod Q)) := by rw [hmul]
    _ = (star (χ (b : ZMod Q)) * χ (b : ZMod Q)) * χ⁻¹ (b : ZMod Q) := (mul_assoc _ _ _).symm
    _ = 1 * χ⁻¹ (b : ZMod Q) := by rw [hconj]
    _ = χ⁻¹ (b : ZMod Q) := one_mul _

/-- Halasz-Montgomery large-values cardinality bound for arbitrary bounded `w` on `a ⊆ [Y, 4Y]`. -/
theorem halasz_montgomery_card {Q Y : ℕ} [NeZero Q] (a : Finset ℕ) (w : ℕ → ℂ)
    (hY : 1 ≤ Y) (ha : a ⊆ Finset.Icc Y (4 * Y)) (hw : ∀ b ∈ a, ‖w b‖ ≤ 1)
    (hab : ∀ b ∈ a, b.Coprime Q) (B Z : ℝ) (hB : 0 ≤ B) (hZ : 0 < Z)
    (hOff : ∀ ψ : DirichletCharacter ℂ Q, ψ ≠ 1 → ‖∑ b ∈ a, ψ (b : ZMod Q)‖ ≤ B)
    (hSmall : 8 * B / (Y : ℝ) ≤ 1 / Z ^ 2) :
    (((Finset.univ : Finset (DirichletCharacter ℂ Q)).filter
      (fun χ => (Y : ℝ) / Z < ‖ch Q a w χ‖)).card : ℝ) ≤ 32 * Z ^ 2 := by
  let S := (Finset.univ : Finset (DirichletCharacter ℂ Q)).filter
    (fun χ => (Y : ℝ) / Z < ‖ch Q a w χ‖)
  change (S.card : ℝ) ≤ 32 * Z ^ 2
  by_cases hEmpty : S = ∅
  · rw [hEmpty, Finset.card_empty, Nat.cast_zero]; positivity
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hYpos : (0 : ℝ) < Y := by positivity
  have hacard : (a.card : ℝ) ≤ 4 * Y := by
    have h1 := Finset.card_le_card ha
    rw [Nat.card_Icc] at h1
    exact_mod_cast h1.trans (by omega : 4 * Y + 1 - Y ≤ 4 * Y)
  let T : ℝ := ∑ χ ∈ S, ‖ch Q a w χ‖ ^ 2
  have hT_lo : (S.card : ℝ) * ((Y : ℝ) / Z) ^ 2 ≤ T := by
    calc (S.card : ℝ) * ((Y : ℝ) / Z) ^ 2 = ∑ _χ ∈ S, ((Y : ℝ) / Z) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ χ ∈ S, ‖ch Q a w χ‖ ^ 2 := by
          refine Finset.sum_le_sum fun χ hχ => ?_
          have hlt := (Finset.mem_filter.mp hχ).2
          exact pow_le_pow_left₀ (by positivity) hlt.le 2
  have hT_pos : 0 < T := by
    obtain ⟨χ₀, hχ₀⟩ := hSne
    have hlt := (Finset.mem_filter.mp hχ₀).2
    have h1 : 0 < ‖ch Q a w χ₀‖ ^ 2 := sq_pos_of_pos (lt_trans (by positivity) hlt)
    exact lt_of_lt_of_le h1 (Finset.single_le_sum (f := fun χ => ‖ch Q a w χ‖ ^ 2)
      (fun _ _ => sq_nonneg _) hχ₀)
  let c : DirichletCharacter ℂ Q → ℂ := fun χ => star (ch Q a w χ)
  have hc_norm : ∀ χ, ‖c χ‖ = ‖ch Q a w χ‖ := fun χ => norm_star _
  have hTC : (T : ℂ) = ∑ b ∈ a, w b * ∑ χ ∈ S, c χ * χ (b : ZMod Q) := by
    have h1 : (T : ℂ) = ∑ χ ∈ S, c χ * ch Q a w χ := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun χ _ => ?_
      change (((‖ch Q a w χ‖ : ℝ) ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) (ch Q a w χ) * ch Q a w χ
      push_cast
      exact (Complex.conj_mul' (ch Q a w χ)).symm
    rw [h1]
    have h2 : (∑ χ ∈ S, c χ * ch Q a w χ) = ∑ χ ∈ S, ∑ b ∈ a, c χ * (w b * χ (b : ZMod Q)) := by
      refine Finset.sum_congr rfl fun χ _ => ?_
      unfold ch; rw [Finset.mul_sum]
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => by ring
  have hT_cs : T ^ 2 ≤ (a.card : ℝ) * ∑ b ∈ a, ‖∑ χ ∈ S, c χ * χ (b : ZMod Q)‖ ^ 2 := by
    have h1 : T ≤ ∑ b ∈ a, ‖∑ χ ∈ S, c χ * χ (b : ZMod Q)‖ := by
      calc T = ‖(T : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hT_pos.le]
        _ = ‖∑ b ∈ a, w b * ∑ χ ∈ S, c χ * χ (b : ZMod Q)‖ := by rw [hTC]
        _ ≤ ∑ b ∈ a, ‖w b * ∑ χ ∈ S, c χ * χ (b : ZMod Q)‖ := norm_sum_le _ _
        _ ≤ ∑ b ∈ a, ‖∑ χ ∈ S, c χ * χ (b : ZMod Q)‖ := by
            refine Finset.sum_le_sum fun b hb => ?_
            rw [norm_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (hw b hb)
    have hsq := sq_sum_le_card_mul_sum_sq (s := a) (f := fun b => ‖∑ χ ∈ S, c χ * χ (b : ZMod Q)‖)
    exact (pow_le_pow_left₀ hT_pos.le h1 2).trans hsq
  have hOff' : ∀ χ₁ χ₂ : DirichletCharacter ℂ Q,
      ‖∑ b ∈ a, (χ₁ * χ₂⁻¹) (b : ZMod Q)‖ ≤ (if χ₁ = χ₂ then 4 * (Y : ℝ) else 0) + B := by
    intro χ₁ χ₂
    by_cases h : χ₁ = χ₂
    · rw [ite_eq_left h]
      calc ‖∑ b ∈ a, (χ₁ * χ₂⁻¹) (b : ZMod Q)‖
          ≤ ∑ b ∈ a, ‖(χ₁ * χ₂⁻¹) (b : ZMod Q)‖ := norm_sum_le _ _
        _ ≤ ∑ _b ∈ a, (1 : ℝ) := Finset.sum_le_sum fun b _ => DirichletCharacter.norm_le_one _ _
        _ = a.card := by simp
        _ ≤ 4 * Y := hacard
        _ ≤ 4 * Y + B := le_add_of_nonneg_right hB
    · rw [ite_eq_right h, zero_add]
      refine hOff (χ₁ * χ₂⁻¹) fun heq => h ?_
      exact mul_inv_eq_one.mp heq
  have hDouble : (∑ b ∈ a, ‖∑ χ ∈ S, c χ * χ (b : ZMod Q)‖ ^ 2) ≤
      4 * (Y : ℝ) * T + B * (S.card : ℝ) * T := by
    let LHS : ℝ := ∑ b ∈ a, ‖∑ χ ∈ S, c χ * χ (b : ZMod Q)‖ ^ 2
    have hLHS_nn : 0 ≤ LHS := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hEqC : (LHS : ℂ) = ∑ χ₁ ∈ S, ∑ χ₂ ∈ S,
        c χ₁ * star (c χ₂) * ∑ b ∈ a, (χ₁ * χ₂⁻¹) (b : ZMod Q) := by
      calc (LHS : ℂ)
          = ∑ b ∈ a, ((‖∑ χ ∈ S, c χ * χ (b : ZMod Q)‖ ^ 2 : ℝ) : ℂ) := by
              simp only [LHS, Complex.ofReal_sum]
        _ = ∑ b ∈ a, (∑ χ ∈ S, c χ * χ (b : ZMod Q)) *
              star (∑ χ ∈ S, c χ * χ (b : ZMod Q)) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              push_cast
              exact (Complex.mul_conj' _).symm
        _ = ∑ b ∈ a, ∑ χ₁ ∈ S, ∑ χ₂ ∈ S,
              c χ₁ * star (c χ₂) * (χ₁ * χ₂⁻¹) (b : ZMod Q) := by
              refine Finset.sum_congr rfl fun b hb => ?_
              rw [star_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun χ₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun χ₂ _ => ?_
              rw [star_mul, MulChar.mul_apply, char_star_eq_inv χ₂ (hab b hb)]
              ring
        _ = ∑ χ₁ ∈ S, ∑ χ₂ ∈ S, ∑ b ∈ a,
              c χ₁ * star (c χ₂) * (χ₁ * χ₂⁻¹) (b : ZMod Q) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun χ₁ _ => Finset.sum_comm
        _ = ∑ χ₁ ∈ S, ∑ χ₂ ∈ S, c χ₁ * star (c χ₂) * ∑ b ∈ a, (χ₁ * χ₂⁻¹) (b : ZMod Q) := by
              refine Finset.sum_congr rfl fun χ₁ _ =>
                Finset.sum_congr rfl fun χ₂ _ => (Finset.mul_sum _ _ _).symm
    have hLHS_le : LHS ≤ ∑ χ₁ ∈ S, ∑ χ₂ ∈ S,
        ‖c χ₁‖ * ‖c χ₂‖ * ((if χ₁ = χ₂ then 4 * (Y : ℝ) else 0) + B) := by
      calc LHS = ‖(LHS : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLHS_nn]
        _ = ‖∑ χ₁ ∈ S, ∑ χ₂ ∈ S, c χ₁ * star (c χ₂) * ∑ b ∈ a, (χ₁ * χ₂⁻¹) (b : ZMod Q)‖ := by
              rw [hEqC]
        _ ≤ ∑ χ₁ ∈ S, ∑ χ₂ ∈ S, ‖c χ₁ * star (c χ₂) * ∑ b ∈ a, (χ₁ * χ₂⁻¹) (b : ZMod Q)‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
        _ ≤ ∑ χ₁ ∈ S, ∑ χ₂ ∈ S, ‖c χ₁‖ * ‖c χ₂‖ * ((if χ₁ = χ₂ then 4 * (Y : ℝ) else 0) + B) := by
              refine Finset.sum_le_sum fun χ₁ _ => Finset.sum_le_sum fun χ₂ _ => ?_
              rw [norm_mul, norm_mul, norm_star (c χ₂)]
              exact mul_le_mul_of_nonneg_left (hOff' χ₁ χ₂)
                (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hDiag : (∑ χ₁ ∈ S, ∑ χ₂ ∈ S, ‖c χ₁‖ * ‖c χ₂‖ *
        (if χ₁ = χ₂ then 4 * (Y : ℝ) else 0)) = 4 * (Y : ℝ) * T := by
      calc ∑ χ₁ ∈ S, ∑ χ₂ ∈ S, ‖c χ₁‖ * ‖c χ₂‖ * (if χ₁ = χ₂ then 4 * (Y : ℝ) else 0)
          = ∑ χ₁ ∈ S, ∑ χ₂ ∈ S, (if χ₁ = χ₂ then 4 * (Y : ℝ) * ‖ch Q a w χ₁‖ ^ 2 else 0) := by
              refine Finset.sum_congr rfl fun χ₁ _ => Finset.sum_congr rfl fun χ₂ _ => ?_
              split_ifs with heq
              · subst heq; rw [hc_norm]; ring
              · ring
        _ = ∑ χ₁ ∈ S, 4 * (Y : ℝ) * ‖ch Q a w χ₁‖ ^ 2 := by
              refine Finset.sum_congr rfl fun χ₁ hχ₁ => ?_
              rw [Finset.sum_ite_eq S χ₁ (fun _ => 4 * (Y : ℝ) * ‖ch Q a w χ₁‖ ^ 2),
                ite_eq_left hχ₁]
        _ = 4 * (Y : ℝ) * T := by rw [← Finset.mul_sum]
    have hOffSum : (∑ χ₁ ∈ S, ∑ χ₂ ∈ S, ‖c χ₁‖ * ‖c χ₂‖ * B) ≤ B * (S.card : ℝ) * T := by
      have hfactor : (∑ χ₁ ∈ S, ∑ χ₂ ∈ S, ‖c χ₁‖ * ‖c χ₂‖ * B) =
          B * (∑ χ ∈ S, ‖c χ‖) ^ 2 := by
        calc ∑ χ₁ ∈ S, ∑ χ₂ ∈ S, ‖c χ₁‖ * ‖c χ₂‖ * B
            = ∑ χ₁ ∈ S, B * ‖c χ₁‖ * ∑ χ₂ ∈ S, ‖c χ₂‖ := by
                refine Finset.sum_congr rfl fun χ₁ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun χ₂ _ => by ring
          _ = B * (∑ χ₁ ∈ S, ‖c χ₁‖) * (∑ χ₂ ∈ S, ‖c χ₂‖) := by
                rw [← Finset.sum_mul]; simp only [Finset.mul_sum]
          _ = B * (∑ χ ∈ S, ‖c χ‖) ^ 2 := by ring
      have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun χ => ‖c χ‖)
      have hT_c : ∑ χ ∈ S, ‖c χ‖ ^ 2 = T := Finset.sum_congr rfl fun χ _ => by rw [hc_norm]
      rw [hT_c] at hcs
      rw [hfactor]
      calc B * (∑ χ ∈ S, ‖c χ‖) ^ 2 ≤ B * ((S.card : ℝ) * T) :=
            mul_le_mul_of_nonneg_left hcs hB
        _ = B * (S.card : ℝ) * T := by ring
    have hsplit : (∑ χ₁ ∈ S, ∑ χ₂ ∈ S,
        ‖c χ₁‖ * ‖c χ₂‖ * ((if χ₁ = χ₂ then 4 * (Y : ℝ) else 0) + B)) =
        (∑ χ₁ ∈ S, ∑ χ₂ ∈ S, ‖c χ₁‖ * ‖c χ₂‖ * (if χ₁ = χ₂ then 4 * (Y : ℝ) else 0)) +
        (∑ χ₁ ∈ S, ∑ χ₂ ∈ S, ‖c χ₁‖ * ‖c χ₂‖ * B) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, hDiag] at hLHS_le
    exact hLHS_le.trans (by gcongr)
  have hT_le : T ^ 2 ≤ (16 * (Y : ℝ) ^ 2 + 4 * (Y : ℝ) * B * (S.card : ℝ)) * T := by
    calc T ^ 2 ≤ (a.card : ℝ) * (4 * (Y : ℝ) * T + B * (S.card : ℝ) * T) :=
          hT_cs.trans (mul_le_mul_of_nonneg_left hDouble (Nat.cast_nonneg _))
      _ ≤ (4 * Y) * (4 * (Y : ℝ) * T + B * (S.card : ℝ) * T) := by
          apply mul_le_mul_of_nonneg_right hacard
          have : 0 ≤ (S.card : ℝ) * T := by positivity
          have : 0 ≤ B * (S.card : ℝ) * T := by positivity
          positivity
      _ = (16 * (Y : ℝ) ^ 2 + 4 * (Y : ℝ) * B * (S.card : ℝ)) * T := by ring
  have hT_lin : T ≤ 16 * (Y : ℝ) ^ 2 + 4 * (Y : ℝ) * B * (S.card : ℝ) := by
    have hsq : T * T ≤ (16 * (Y : ℝ) ^ 2 + 4 * (Y : ℝ) * B * (S.card : ℝ)) * T := by
      linarith only [hT_le, show T ^ 2 = T * T by ring]
    exact le_of_mul_le_mul_right hsq hT_pos
  have h4YB : 4 * (Y : ℝ) * B ≤ ((Y : ℝ) / Z) ^ 2 / 2 := by
    calc 4 * (Y : ℝ) * B = (Y : ℝ) ^ 2 * (8 * B / (Y : ℝ)) / 2 := by field_simp; ring
      _ ≤ (Y : ℝ) ^ 2 * (1 / Z ^ 2) / 2 := by gcongr
      _ = ((Y : ℝ) / Z) ^ 2 / 2 := by ring
  have hS_step : (S.card : ℝ) * ((Y : ℝ) / Z) ^ 2 ≤
      16 * (Y : ℝ) ^ 2 + (S.card : ℝ) * (((Y : ℝ) / Z) ^ 2 / 2) := by
    calc (S.card : ℝ) * ((Y : ℝ) / Z) ^ 2 ≤ T := hT_lo
      _ ≤ 16 * (Y : ℝ) ^ 2 + 4 * (Y : ℝ) * B * (S.card : ℝ) := hT_lin
      _ ≤ 16 * (Y : ℝ) ^ 2 + (((Y : ℝ) / Z) ^ 2 / 2) * (S.card : ℝ) := by gcongr
      _ = 16 * (Y : ℝ) ^ 2 + (S.card : ℝ) * (((Y : ℝ) / Z) ^ 2 / 2) := by ring
  have hS_half : (S.card : ℝ) * ((Y : ℝ) / Z) ^ 2 ≤ 32 * (Y : ℝ) ^ 2 := by linarith only [hS_step]
  have hYZpos : 0 < ((Y : ℝ) / Z) ^ 2 := by positivity
  rw [← le_div_iff₀ hYZpos] at hS_half
  refine hS_half.trans_eq ?_
  field_simp

private lemma off_char_bound {A₀ A₁ : ℝ} {N k' Y q Q : ℕ} {lam : ℕ → ℝ} [NeZero q] [NeZero (N * q)]
    [NeZero Q] (hN : 1 ≤ N) (hpos : 0 < lam 1)
    (hsep : ∀ i : ℕ, 1 ≤ i → i < k' + 1 → 7 * lam i ≤ lam (i + 1))
    (hP : KcThm16.HypP N A₀ A₁ (lam 1)) (hq1 : 1 ≤ q) (hqL : (q : ℝ) ≤ Real.log N ^ A₀)
    (hN2 : Real.exp (2 * lam 1) ≤ N) (hY : 1 ≤ Y)
    (hcop : ∀ b ∈ KcThm16.AY N (k' + 1) lam Y, b.Coprime (q * N))
    (hQ : Q ∣ N * q) (ψ : DirichletCharacter ℂ Q) (hψ : ψ ≠ 1)
    (a : Finset ℕ) (ha : cvx (KcThm16.AY N (k' + 1) lam Y) a) :
    ‖∑ b ∈ a, ψ (b : ZMod Q)‖ ≤
      3 * Real.log N ^ (-A₁) * (4 * Y * (1 + Real.log (4 * Y))) := by
  let ψ' := DirichletCharacter.changeLevel hQ ψ
  have hψ' : ψ' ≠ 1 := lift_ne_one hQ ψ hψ
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h1Y : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hlog4 : 0 ≤ Real.log (4 * (Y : ℝ)) := Real.log_nonneg (by linarith)
  let B : ℝ := 3 * Real.log N ^ (-A₁) * (4 * Y * (1 + Real.log (4 * Y)))
  have hB0 : 0 ≤ B := by positivity
  have hsum : (∑ b ∈ a, ψ (b : ZMod Q)) = ∑ b ∈ a, ψ' (b : ZMod (N * q)) := by
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbc : b.Coprime (N * q) := by rw [mul_comm]; exact hcop b (ha.1 hb)
    have e := DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hQ (Nat.isCoprime_iff_coprime.mpr hbc)
    simp only [Int.cast_natCast] at e
    exact e.symm
  rw [hsum]
  refine AY_cvx_sum _ B ?_ hB0 a ha
  intro lo hi h1 h2 h3
  have hlo : 1 ≤ lo := hY.trans h1
  have h := asum hN hpos hsep hP hq1 hqL ψ' hψ' hN2 lo hi hlo (by omega)
  refine h.trans ?_
  have hhi : (1 : ℝ) ≤ hi := by exact_mod_cast hlo.trans h2
  have hhi4 : (hi : ℝ) ≤ 4 * Y := by exact_mod_cast h3
  have hl1 : Real.log (hi : ℝ) ≤ Real.log (4 * Y) := Real.log_le_log (by linarith) hhi4
  have hl0 : 0 ≤ Real.log (hi : ℝ) := Real.log_nonneg hhi
  simp only [B]
  gcongr

private lemma U_part_all {N q Q M₁ a b : ℕ} [NeZero q] [NeZero (N * q)] {A₀ A₁ Zu : ℝ}
    {α u : ℕ → ℂ} {cL : ℂ} (hu : ∀ m, u m = cL⁻¹ * α m) (I : Finset ℕ) (hIsub : I ⊆ Finset.Ioc a b)
    (hα0 : ∀ m, m ∉ I → α m = 0) (hcop : ∀ m ∈ I, m.Coprime (q * N))
    (ha1 : M₁ ≤ a) (hb1 : b ≤ 2 * M₁) (hM : CondMAll N A₀ A₁ M₁ α)
    (hQ : Q ∣ N * q) (hq1 : 1 ≤ q) (hqW : (q : ℝ) ≤ Real.log N ^ A₀)
    (hL0 : 0 ≤ Real.log (N : ℝ))
    (hcZ : ‖cL⁻¹‖ * Real.log N ^ (-A₁) ≤ 1 / Zu)
    (i' : Finset ℕ) (hi' : cvx I i') (χ : DirichletCharacter ℂ Q) :
    ‖ch Q i' u χ‖ ≤ M₁ / Zu := by
  have hZ : 0 ≤ 1 / Zu := (by positivity : 0 ≤ ‖cL⁻¹‖ * Real.log N ^ (-A₁)).trans hcZ
  rcases i'.eq_empty_or_nonempty with he | hne'
  · simp only [ch, he, Finset.sum_empty, norm_zero]
    have : (0 : ℝ) ≤ M₁ * (1 / Zu) := by positivity
    simpa [div_eq_mul_inv] using this
  let χ' := DirichletCharacter.changeLevel hQ χ
  have hlo : i'.min' hne' ∈ I := hi'.1 (Finset.min'_mem _ _)
  have hhi : i'.max' hne' ∈ I := hi'.1 (Finset.max'_mem _ _)
  obtain ⟨hlo1, _⟩ := Finset.mem_Ioc.mp (hIsub hlo)
  obtain ⟨_, hhi2⟩ := Finset.mem_Ioc.mp (hIsub hhi)
  have hsub' : i' ⊆ Finset.Ioc (i'.min' hne' - 1) (i'.max' hne') := fun m hm =>
    Finset.mem_Ioc.mpr ⟨by have := i'.min'_le m hm; omega, i'.le_max' m hm⟩
  have hsum : ch Q i' u χ = cL⁻¹ * ∑ m ∈ Finset.Ioc (i'.min' hne' - 1) (i'.max' hne'),
      α m * χ' (m : ZMod (N * q)) * ((m : ℂ) ^ (Complex.I * ((0 : ℝ) : ℂ))) := by
    unfold ch
    have e1 : (∑ m ∈ i', u m * χ (m : ZMod Q)) =
        ∑ m ∈ i', cL⁻¹ * (α m * χ' (m : ZMod (N * q)) * ((m : ℂ) ^ (Complex.I * ((0 : ℝ) : ℂ)))) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmc : m.Coprime (N * q) := by rw [mul_comm]; exact hcop m (hi'.1 hm)
      have e := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ hQ (Nat.isCoprime_iff_coprime.mpr hmc)
      simp only [Int.cast_natCast] at e
      rw [← e, hu m]
      simp only [Complex.ofReal_zero, mul_zero, Complex.cpow_zero, mul_one]
      ring
    rw [e1, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_subset hsub' fun m hm hm' => ?_
    have h0 : α m = 0 := by
      by_contra hα
      have hmI : m ∈ I := by by_contra h; exact hα (hα0 m h)
      obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hm
      exact hm' (hi'.2 _ (Finset.min'_mem _ _) _ (Finset.max'_mem _ _) m hmI (by omega) h2)
    simp [h0]
  rw [hsum, norm_mul]
  have hc := hM q hq1 hqW χ' 0 (by simpa using Real.rpow_nonneg hL0 A₁)
    (i'.min' hne' - 1) (i'.max' hne') (by omega) (by omega)
  calc ‖cL⁻¹‖ * ‖∑ m ∈ Finset.Ioc (i'.min' hne' - 1) (i'.max' hne'),
        α m * χ' (m : ZMod (N * q)) * ((m : ℂ) ^ (Complex.I * ((0 : ℝ) : ℂ)))‖
      ≤ ‖cL⁻¹‖ * ((M₁ : ℝ) * Real.log N ^ (-A₁)) := mul_le_mul_of_nonneg_left hc (norm_nonneg _)
    _ = M₁ * (‖cL⁻¹‖ * Real.log N ^ (-A₁)) := by ring
    _ ≤ M₁ * (1 / Zu) := mul_le_mul_of_nonneg_left hcZ (by positivity)
    _ = M₁ / Zu := by ring

private lemma layer_bound_split {Q : ℕ} [NeZero Q] (a i j : Finset ℕ) (w u v : ℕ → ℂ)
    (S : Finset (DirichletCharacter ℂ Q)) (Y M P Zw Zu s Tj : ℝ) (X : ℕ)
    (hY : 0 ≤ Y) (hM : 0 ≤ M) (hP : 0 ≤ P) (_hZw : 0 < Zw) (hZu : 0 < Zu) (_hTj : 0 ≤ Tj)
    (hw : ∀ b ∈ a, ‖w b‖ ≤ 1) (hacard : (a.card : ℝ) ≤ 4 * Y)
    (hu : ∀ m ∈ i, ‖u m‖ ≤ 1) (hv : ∀ l ∈ j, ‖v l‖ ≤ P) (hjc : (j.card : ℝ) ≤ Tj)
    (hmn : ∀ m ∈ i, ∀ l ∈ j, 1 ≤ m * l ∧ m * l ≤ X ∧ m * l ≤ 4 * Q)
    (hS : (S.card : ℝ) ≤ s) (hUS : ∀ χ ∈ S, ‖ch Q i u χ‖ ≤ M / Zu)
    (hLS : ∀ χ, χ ∉ S → ‖ch Q a w χ‖ ≤ Y / Zw) :
    layer Q a i j w u v ≤ (Y / Zw) ^ 2 * (4 * P ^ 2 * ∑ x ∈ Finset.Icc 1 X, (x.divisors.card : ℝ) ^ 2) +
      (Q.totient : ℝ)⁻¹ * (s * (4 * Y * (M / Zu) * (P * Tj)) ^ 2) := by
  have hL : ∀ χ : DirichletCharacter ℂ Q, ‖ch Q a w χ‖ ≤ 4 * Y := by
    intro χ
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _b ∈ a, (1 : ℝ) := Finset.sum_le_sum fun b hb => by
            rw [norm_mul]
            exact (mul_le_mul (hw b hb) (DirichletCharacter.norm_le_one χ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      _ = a.card := by simp
      _ ≤ _ := hacard
  have hV : ∀ χ : DirichletCharacter ℂ Q, ‖ch Q j v χ‖ ≤ P * Tj := by
    intro χ
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _b ∈ j, P := Finset.sum_le_sum fun b hb => by
            rw [norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)).trans
              (hv b hb)
      _ = j.card * P := by simp
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hjc hP
  let c : ℝ := (4 * Y * (M / Zu) * (P * Tj)) ^ 2
  have hpt : ∀ χ : DirichletCharacter ℂ Q, ‖ch Q a w χ * ch Q i u χ * ch Q j v χ‖ ^ 2 ≤
      (Y / Zw) ^ 2 * ‖ch Q i u χ * ch Q j v χ‖ ^ 2 + (if χ ∈ S then c else 0) := by
    intro χ
    by_cases h : χ ∈ S
    · rw [ite_eq_left h]
      refine le_add_of_nonneg_of_le (by positivity) ?_
      rw [norm_mul, norm_mul]
      apply pow_le_pow_left₀ (by positivity)
      gcongr
      · exact hL χ
      · exact hUS χ h
      · exact hV χ
    · rw [ite_eq_right h, add_zero, mul_assoc, norm_mul, mul_pow]
      gcongr
      exact hLS χ h
  have hpair := fiber_pair_bound Q X i j u v P hP hu hv hmn
  have hsum : (∑ χ : DirichletCharacter ℂ Q, ‖ch Q a w χ * ch Q i u χ * ch Q j v χ‖ ^ 2) ≤
      (Y / Zw) ^ 2 * (∑ χ : DirichletCharacter ℂ Q, ‖ch Q i u χ * ch Q j v χ‖ ^ 2) + s * c := by
    refine (Finset.sum_le_sum fun χ _ => hpt χ).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    gcongr
  unfold layer
  have hφ : 0 ≤ (Q.totient : ℝ)⁻¹ := by positivity
  calc (Q.totient : ℝ)⁻¹ * ∑ χ : DirichletCharacter ℂ Q, ‖ch Q a w χ * ch Q i u χ * ch Q j v χ‖ ^ 2
      ≤ (Q.totient : ℝ)⁻¹ * ((Y / Zw) ^ 2 *
          (∑ χ : DirichletCharacter ℂ Q, ‖ch Q i u χ * ch Q j v χ‖ ^ 2) + s * c) :=
        mul_le_mul_of_nonneg_left hsum hφ
    _ = (Y / Zw) ^ 2 * ((Q.totient : ℝ)⁻¹ *
          ∑ χ : DirichletCharacter ℂ Q, ‖ch Q i u χ * ch Q j v χ‖ ^ 2) +
        (Q.totient : ℝ)⁻¹ * (s * c) := by ring
    _ ≤ _ := by gcongr

private lemma cell_bound_split (q N : ℕ) [NeZero q] [NeZero N] (a i j : Finset ℕ) (w u v : ℕ → ℂ)
    (Y M T : ℕ) (P Z : ℝ) (hY : 1 ≤ Y) (hP : 100 ≤ P) (hZ : 0 < Z)
    (ha : a ⊆ Finset.Icc Y (4 * Y)) (hw : ∀ b ∈ a, ‖w b‖ ≤ 1) (hab : ∀ b ∈ a, b.Coprime (q * N))
    (hi : i ⊆ Finset.Ioc M (2 * M)) (hu : ∀ m ∈ i, ‖u m‖ ≤ 1) (him : ∀ m ∈ i, m.Coprime (q * N))
    (hj : j ⊆ Finset.Ioc T (2 * T)) (hv : ∀ n, ‖v n‖ ≤ P)
    (hMT : M * T ≤ N)
    (hD : ∀ X : ℕ, X ≤ 4 * M * T → (∑ x ∈ Finset.Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ X * P ^ 3)
    (hphi : ∀ Q : ℕ, 0 < Q → Q ∣ q * N → (Q : ℝ) ≤ Q.totient * P)
    (hsumd : (∑ d ∈ (q * N).divisors, (1 : ℝ) / d) ≤ P)
    (hU : ∀ (Q : ℕ) [NeZero Q], Q ∣ q * N → ∀ χ : DirichletCharacter ℂ Q, ‖ch Q i u χ‖ ≤ M / Z ^ 2)
    (B : ℝ) (hB : 0 ≤ B)
    (hOff : ∀ (Q : ℕ) [NeZero Q], Q ∣ q * N → ∀ ψ : DirichletCharacter ℂ Q, ψ ≠ 1 →
      ‖∑ b ∈ a, ψ (b : ZMod Q)‖ ≤ B)
    (hSmall : 8 * B / (Y : ℝ) ≤ 1 / Z ^ 2) :
    eng (q * N) a i j (fun b m n => w b * u m * v n) ≤
      P ^ 7 * (Y : ℝ) ^ 2 * ((M : ℝ) * T) / Z ^ 2 := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hR : 0 < q * N := Nat.mul_pos hq0 hN0
  have hP0 : 0 < P := by linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hMTr : (M : ℝ) * T ≤ N := by exact_mod_cast hMT
  have hacard : (a.card : ℝ) ≤ 4 * Y := by
    have h := Finset.card_le_card ha
    rw [Nat.card_Icc] at h
    exact_mod_cast h.trans (by omega : 4 * Y + 1 - Y ≤ 4 * Y)
  rw [fiber_eq (q * N) a i j w u v hR hab him]
  let cst : ℝ := (Y : ℝ) ^ 2 * ((M : ℝ) * T) / Z ^ 2
  have hcst : 0 ≤ cst := by positivity
  have hlay : ∀ d ∈ (q * N).divisors, lay (q * N) d a i j w u v ≤ P ^ 6 * cst * (1 / d) := by
    intro d hd
    obtain ⟨hdR, _⟩ := Nat.mem_divisors.mp hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdR hR
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
    set Q := q * N / d with hQdef
    have hQ0 : 0 < Q := Nat.div_pos (Nat.le_of_dvd hR hdR) hd0
    have hdQ : d * Q = q * N := Nat.mul_div_cancel' hdR
    have hQR : Q ∣ q * N := ⟨d, by rw [← hdQ, mul_comm]⟩
    have : NeZero Q := ⟨hQ0.ne'⟩
    have hQr : (Q : ℝ) * d = q * N := by
      have : ((d * Q : ℕ) : ℝ) = ((q * N : ℕ) : ℝ) := by rw [hdQ]
      push_cast at this; linarith
    unfold lay
    rw [dite_eq_right hQ0.ne']
    let X := 4 * M * T / d
    have hXr : (X : ℝ) ≤ 4 * M * T / d := by
      have := Nat.cast_div_le (α := ℝ) (m := 4 * M * T) (n := d)
      push_cast at this; exact this
    have hmn' : ∀ m ∈ i, ∀ l ∈ divset j d, 1 ≤ m * l ∧ m * l ≤ X ∧ m * l ≤ 4 * Q := by
      intro m hm l hl
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hl
      obtain ⟨hnj, hdn⟩ := Finset.mem_filter.mp hn
      obtain ⟨hm1, hm2⟩ := Finset.mem_Ioc.mp (hi hm)
      obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp (hj hnj)
      have he : m * (n / d) * d = m * n := by rw [mul_assoc, Nat.div_mul_cancel hdn]
      have hmn4 : m * n ≤ 4 * M * T := by
        calc m * n ≤ (2 * M) * (2 * T) := Nat.mul_le_mul hm2 hn2
          _ = 4 * M * T := by ring
      refine ⟨?_, ?_, ?_⟩
      · have : 0 < m * n := Nat.mul_pos (by omega) (by omega)
        exact Nat.pos_of_mul_pos_right (show 0 < m * (n / d) * d by omega)
      · apply (Nat.le_div_iff_mul_le hd0).mpr
        rw [he]
        exact hmn4
      · have h1 : m * (n / d) * d ≤ 4 * Q * d := by
          rw [he]
          calc m * n ≤ 4 * (M * T) := by simpa [mul_assoc] using hmn4
            _ ≤ 4 * N := Nat.mul_le_mul_left 4 hMT
            _ ≤ 4 * (q * N) := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left N hq0)
            _ = 4 * (d * Q) := by rw [hdQ]
            _ = 4 * Q * d := by ring
        exact Nat.le_of_mul_le_mul_right h1 hd0
    have hjc := card_divset_le j T d hj hd0
    let S := (Finset.univ : Finset (DirichletCharacter ℂ Q)).filter
      (fun χ => (Y : ℝ) / Z < ‖ch Q a w χ‖)
    have hScard : (S.card : ℝ) ≤ 32 * Z ^ 2 :=
      halasz_montgomery_card a w hY ha hw (fun b hb => (hab b hb).coprime_dvd_right hQR)
        B Z hB hZ (hOff Q hQR) hSmall
    have hLS : ∀ χ : DirichletCharacter ℂ Q, χ ∉ S → ‖ch Q a w χ‖ ≤ Y / Z := by
      intro χ hχ
      by_contra hlt
      push Not at hlt
      exact hχ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hlb := layer_bound_split a i (divset j d) w u (fun l => v (d * l)) S
      (Y : ℝ) (M : ℝ) P Z (Z ^ 2) (32 * Z ^ 2) (2 * T / d) X
      (by positivity) (by positivity) hP0.le hZ (by positivity) (by positivity)
      hw hacard hu (fun l _ => hv _) hjc hmn' hScard (fun χ _ => hU Q hQR χ) hLS
    refine hlb.trans ?_
    have hDX := hD X (Nat.div_le_self _ _)
    have hφ : 0 < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ0
    have hφ' : (Q.totient : ℝ)⁻¹ ≤ P * d / N := by
      have h1 := hphi Q hQ0 hQR
      rw [inv_le_iff_one_le_mul₀ hφ]
      have hqN : (N : ℝ) ≤ Q * d := by
        rw [hQr]
        have : (1 : ℝ) ≤ q := by exact_mod_cast hq0
        nlinarith
      calc (1 : ℝ) = N / N := (div_self hNr.ne').symm
        _ ≤ (Q * d) / N := by gcongr
        _ ≤ (Q.totient * P) * d / N := by gcongr
        _ = _ := by ring
    have t1 : (Y / Z : ℝ) ^ 2 * (4 * P ^ 2 * ∑ x ∈ Finset.Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤
        16 * P ^ 5 * cst * (1 / d) := by
      calc _ ≤ (Y / Z : ℝ) ^ 2 * (4 * P ^ 2 * ((4 * M * T / d) * P ^ 3)) := by
            gcongr
            exact hDX.trans (mul_le_mul_of_nonneg_right hXr (by positivity))
        _ = _ := by simp only [cst]; field_simp; ring
    have t2 : (Q.totient : ℝ)⁻¹ * ((32 * Z ^ 2) * (4 * Y * (M / Z ^ 2) * (P * (2 * T / d))) ^ 2) ≤
        2048 * P ^ 3 * cst * (1 / d) := by
      calc _ ≤ (P * d / N) * ((32 * Z ^ 2) * (4 * Y * (M / Z ^ 2) * (P * (2 * T / d))) ^ 2) :=
            mul_le_mul_of_nonneg_right hφ' (by positivity)
        _ = 2048 * P ^ 3 * cst * (1 / d) * ((M * T) / N) := by
            simp only [cst]; field_simp; ring
        _ ≤ 2048 * P ^ 3 * cst * (1 / d) * 1 := by
            gcongr
            rw [div_le_one hNr]; exact hMTr
        _ = _ := by ring
    have hP2 : 16 * P ^ 5 + 2048 * P ^ 3 ≤ P ^ 6 := by
      have h3 : 0 ≤ P ^ 3 := by positivity
      have h5 : 16 * P ^ 2 + 2048 ≤ P ^ 3 := by nlinarith
      calc 16 * P ^ 5 + 2048 * P ^ 3 = P ^ 3 * (16 * P ^ 2 + 2048) := by ring
        _ ≤ P ^ 3 * P ^ 3 := mul_le_mul_of_nonneg_left h5 h3
        _ = P ^ 6 := by ring
    calc _ ≤ 16 * P ^ 5 * cst * (1 / d) + 2048 * P ^ 3 * cst * (1 / d) := add_le_add t1 t2
      _ = (16 * P ^ 5 + 2048 * P ^ 3) * (cst * (1 / d)) := by ring
      _ ≤ P ^ 6 * (cst * (1 / d)) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑ d ∈ (q * N).divisors, P ^ 6 * cst * (1 / d) := Finset.sum_le_sum hlay
    _ = P ^ 6 * cst * ∑ d ∈ (q * N).divisors, (1 : ℝ) / d := by rw [Finset.mul_sum]
    _ ≤ P ^ 6 * cst * P := by gcongr
    _ = _ := by simp only [cst]; ring

set_option maxHeartbeats 1600000 in
private theorem arc_energy_unif {N k' M₁ M₂ a b Y K : ℕ} [NeZero N] {lam : ℕ → ℝ}
    {A₀ A₁ Cb P Z W kk : ℝ} {A I J : Finset ℕ} {α u β : ℕ → ℂ} {cL : ℂ} {η : ℝ → ℝ}
    (hA : A = KcThm16.AY N (k' + 1) lam Y)
    (hBox : BoxEst Cb) (hCb : 0 < Cb)
    (hη1 : ∀ x, |η x| ≤ 1)
    (hpos : 0 < lam 1) (hsep : ∀ i : ℕ, 1 ≤ i → i < k' + 1 → 7 * lam i ≤ lam (i + 1))
    (hP : KcThm16.HypP N A₀ A₁ (lam 1)) (hexp2 : Real.exp (2 * lam 1) ≤ N)
    (hM : CondMAll N A₀ A₁ M₁ α) (hu : ∀ m, u m = cL⁻¹ * α m)
    (hα0 : ∀ m, m ∉ I → α m = 0) (hIsub : I ⊆ Finset.Ioc a b) (ha1 : M₁ ≤ a) (hb1 : b ≤ 2 * M₁)
    (hIM : I ⊆ Finset.Ioc M₁ (2 * M₁)) (hJM : J ⊆ Finset.Ioc M₂ (2 * M₂))
    (hu1 : ∀ m, ‖u m‖ ≤ 1) (hvP : ∀ n, ‖β n‖ ≤ P)
    (hMN : M₁ * M₂ ≤ N)
    (hD : ∀ X : ℕ, X ≤ 4 * M₁ * M₂ →
      (∑ x ∈ Finset.Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ X * P ^ 3)
    (hY : 1 ≤ Y) (hK : 0 < K) (hM10 : 0 < M₁) (hM20 : 0 < M₂)
    (hL1 : 1 < Real.log N) (hW : W = Real.log N ^ A₀) (hW1 : 1 ≤ W) (hWN : W ≤ N)
    (hP100 : 100 ≤ P) (hP4 : 4 * Real.log N + 2 ≤ P) (hZ0 : 0 < Z)
    (hcZ : ‖cL⁻¹‖ * Real.log N ^ (-A₁) ≤ 1 / Z ^ 2)
    (hIcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ W → ∀ m ∈ I, m.Coprime (q * N))
    (hAcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ W → ∀ b ∈ A, b.Coprime (q * N))
    (hlogY : Real.log (4 * Y) ≤ 2 + kk)
    (hLsmall : 96 * (3 + kk) * Real.log N ^ (-A₁) ≤ 1 / Z ^ 2)
    (k : ℤ) (θ : ℝ) (hθ : θ ∈ arcs W Y) :
    eng N A I J (phaseShift N Y (etaW η Y) u β θ k) ≤ (1 + |(k : ℝ)|) ^ 2 *
      ((Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) *
        (W * Cb * ((K : ℝ) ^ 6 * P ^ 7 / Z ^ 2 + (W / K) ^ 2 * P ^ 2 * (256 * P ^ 3)))) := by
  obtain ⟨_, _, q, hq, j, _, _, hδ⟩ := hθ
  obtain ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : 1 ≤ N := hN0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hY0 : 0 < Y := hY
  have hYr : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have hP0 : 0 < P := by linarith
  have hqW : (q : ℝ) ≤ W := (Nat.cast_le.mpr hq2).trans (Nat.floor_le (by linarith))
  have hqW' : (q : ℝ) ≤ Real.log N ^ A₀ := hW ▸ hqW
  have : NeZero q := ⟨by omega⟩
  have : NeZero (N * q) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have : NeZero (q * N) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hR : 0 < q * N := Nat.mul_pos (by omega) hN0
  have hA4 : A ⊆ Finset.Icc Y (4 * Y) := by rw [hA]; exact Finset.filter_subset _ _
  set δ := θ - (j : ℝ) / q with hδdef
  let w' : ℕ → ℂ := fun b => etaW η Y b * ee (-θ * b)
  have hw' : ∀ b ∈ A, ‖w' b‖ ≤ 1 := by
    intro b _
    simp only [w', etaW]
    rw [norm_mul, ee_size, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact hη1 _
  have hlogqN : Real.log ((q * N : ℕ) : ℝ) ≤ 2 * Real.log N := by
    have hqN : (q : ℝ) * N ≤ (N : ℝ) * N := mul_le_mul_of_nonneg_right (hqW.trans hWN) hNr.le
    have h1 : Real.log ((q * N : ℕ) : ℝ) ≤ Real.log ((N : ℝ) * N) := by
      apply Real.log_le_log (by positivity)
      push_cast; exact hqN
    rw [Real.log_mul hNr.ne' hNr.ne'] at h1
    linarith
  have hphi : ∀ Q : ℕ, 0 < Q → Q ∣ q * N → (Q : ℝ) ≤ Q.totient * P := by
    intro Q hQ0 hQ
    refine (totient_lower Q hQ0).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have h1 : Real.log (Q : ℝ) ≤ Real.log ((q * N : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hQ0) (by exact_mod_cast Nat.le_of_dvd hR hQ)
    linarith
  have hsumd : (∑ d ∈ (q * N).divisors, (1 : ℝ) / d) ≤ P :=
    (sum_inv_divisors_le (q * N)).trans (by linarith)
  have hprod : ∀ m ∈ I, ∀ n ∈ J, 1 ≤ m * n ∧ m * n ≤ 4 * M₁ * M₂ ∧ m * n ≤ 4 * (q * N) := by
    intro m hm n hn
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (hIM hm)
    obtain ⟨h3, h4⟩ := Finset.mem_Ioc.mp (hJM hn)
    have hmn4 : m * n ≤ 4 * M₁ * M₂ := by
      calc m * n ≤ (2 * M₁) * (2 * M₂) := Nat.mul_le_mul h2 h4
        _ = 4 * M₁ * M₂ := by ring
    refine ⟨Nat.mul_pos (by omega) (by omega), hmn4, ?_⟩
    calc m * n ≤ 4 * (M₁ * M₂) := by simpa [mul_assoc] using hmn4
      _ ≤ 4 * N := Nat.mul_le_mul_left 4 hMN
      _ ≤ 4 * (q * N) := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left N (by omega))
  have hcount := count_part (P := P) A I J hR hY hA4 (hAcop q hq1 hqW) hprod (hD _ le_rfl)
  let Boff : ℝ := 3 * Real.log N ^ (-A₁) * (4 * Y * (1 + Real.log (4 * Y)))
  have hBoff0 : 0 ≤ Boff := by
    have hlog4 : 0 ≤ Real.log (4 * (Y : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  have hBsmall : 8 * Boff / (Y : ℝ) ≤ 1 / Z ^ 2 := by
    have h1 : 8 * Boff / (Y : ℝ) = 96 * (1 + Real.log (4 * Y)) * Real.log N ^ (-A₁) := by
      simp only [Boff]; field_simp; ring
    rw [h1]
    have hlog1 : 1 + Real.log (4 * (Y : ℝ)) ≤ 3 + kk := by linarith
    have hLA : 0 ≤ Real.log (N : ℝ) ^ (-A₁) := Real.rpow_nonneg hL0.le _
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog1 (by norm_num)) hLA).trans hLsmall
  have hEc : ∀ a', cvx A a' → ∀ i', cvx I i' → ∀ j' ⊆ J,
      eng (q * N) a' i' j' (fun b m n => w' b * u m * β n) ≤
        P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2 := by
    intro a' ha' i' hi' j' hj'
    have hUq : ∀ (Q : ℕ) [NeZero Q], Q ∣ q * N → ∀ χ : DirichletCharacter ℂ Q,
        ‖ch Q i' u χ‖ ≤ M₁ / Z ^ 2 := fun Q _ hQ χ =>
      U_part_all hu I hIsub hα0 (hIcop q hq1 hqW) ha1 hb1 hM (by rw [mul_comm]; exact hQ)
        hq1 hqW' hL0.le hcZ i' hi' χ
    have hOff : ∀ (Q : ℕ) [NeZero Q], Q ∣ q * N → ∀ ψ : DirichletCharacter ℂ Q, ψ ≠ 1 →
        ‖∑ b ∈ a', ψ (b : ZMod Q)‖ ≤ Boff := fun Q _ hQ ψ hψ =>
      off_char_bound hN1 hpos hsep hP hq1 hqW' hexp2 hY (hA ▸ hAcop q hq1 hqW)
        (by rw [mul_comm]; exact hQ) ψ hψ a' (hA ▸ ha')
    exact cell_bound_split q N a' i' j' w' u β Y M₁ M₂ P Z hY hP100 hZ0 (ha'.1.trans hA4)
      (fun b hb => hw' b (ha'.1 hb)) (fun b hb => hAcop q hq1 hqW b (ha'.1 hb))
      (hi'.1.trans hIM) (fun m _ => hu1 m) (fun m hm => hIcop q hq1 hqW m (hi'.1 hm))
      (hj'.trans hJM) hvP hMN hD hphi hsumd hUq Boff hBoff0 hOff hBsmall
  set W' : ℝ := W * (1 + |(k : ℝ)|) with hW'def
  set δ' : ℝ := δ + (k : ℝ) / (40 * (Y : ℝ)) with hδ'def
  have hW'0 : 0 ≤ W' := by rw [hW'def]; positivity
  have hδ' : |δ'| ≤ 2 * W' / (Y : ℝ) := by
    rw [hδ'def, hW'def]
    have h1 : |δ + (k : ℝ) / (40 * (Y : ℝ))| ≤ |δ| + |(k : ℝ) / (40 * (Y : ℝ))| := abs_add_le _ _
    have h2 : |(k : ℝ) / (40 * (Y : ℝ))| = |(k : ℝ)| / (40 * (Y : ℝ)) := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 40 * (Y : ℝ) by positivity)]
    have h3 : |(k : ℝ)| / (40 * (Y : ℝ)) ≤ 2 * W * |(k : ℝ)| / (Y : ℝ) := by
      rw [div_le_div_iff₀ (show (0 : ℝ) < 40 * (Y : ℝ) by positivity) (by positivity)]
      have hky : 0 ≤ |(k : ℝ)| * (Y : ℝ) := by positivity
      have heq : 2 * W * |(k : ℝ)| * (40 * (Y : ℝ)) = (80 * W) * (|(k : ℝ)| * (Y : ℝ)) := by ring
      rw [heq]
      nlinarith
    have h4 : 2 * W / (Y : ℝ) + 2 * W * |(k : ℝ)| / (Y : ℝ) =
        2 * (W * (1 + |(k : ℝ)|)) / (Y : ℝ) := by ring
    linarith
  have hbx := hBox N M₁ M₂ Y (q * N) K A I J w' u β W' P
    (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2)
    (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂))
    δ' hM10 hM20 hY0 hK hW'0 hP0.le (by positivity) (by positivity) hMN hA4 hIM hJM hw'
    (fun m _ => hu1 m) (fun n _ => hvP n) hδ' hcount hEc
  have hk1 : (1 : ℝ) ≤ (1 + |(k : ℝ)|) ^ 2 := by nlinarith [abs_nonneg (k : ℝ)]
  have hbx' :
      Cb * ((K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2) +
          (W' / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂))) ≤
      (1 + |(k : ℝ)|) ^ 2 *
        (Cb * ((K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2) +
          (W / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂)))) := by
    have hterm1 : (K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2) ≤
        (1 + |(k : ℝ)|) ^ 2 *
          ((K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2)) :=
      le_mul_of_one_le_left (by positivity) hk1
    have hterm2 : (W' / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂)) =
        (1 + |(k : ℝ)|) ^ 2 *
          ((W / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂))) := by
      rw [hW'def]; ring
    rw [hterm2]
    have hsum := add_le_add hterm1 (le_refl
      ((1 + |(k : ℝ)|) ^ 2 *
        ((W / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂)))))
    calc Cb * _ ≤ Cb * ((1 + |(k : ℝ)|) ^ 2 *
            ((K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2)) +
          (1 + |(k : ℝ)|) ^ 2 *
            ((W / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂)))) :=
          mul_le_mul_of_nonneg_left hsum hCb.le
      _ = _ := by ring
  calc eng N A I J (phaseShift N Y (etaW η Y) u β θ k)
      ≤ q * eng (q * N) A I J (fun b m n => etaW η Y b * ee (-θ * b) * u m * β n *
          ee (((θ - (j : ℝ) / q) + (k : ℝ) / (40 * (Y : ℝ))) * (↑(b * m * n) : ℝ) / N)) :=
        phaseShift_le N Y q A I J (etaW η Y) u β j k θ hN0 hY0 hq1
    _ ≤ q * (Cb * ((K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2) +
          (W' / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂)))) :=
        mul_le_mul_of_nonneg_left hbx (by positivity)
    _ ≤ q * ((1 + |(k : ℝ)|) ^ 2 *
          (Cb * ((K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2) +
            (W / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂))))) :=
        mul_le_mul_of_nonneg_left hbx' (by positivity)
    _ ≤ W * ((1 + |(k : ℝ)|) ^ 2 *
          (Cb * ((K : ℝ) ^ 6 * (P ^ 7 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) / Z ^ 2) +
            (W / K) ^ 2 * P ^ 2 * (256 * P ^ 3 * (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂))))) :=
        mul_le_mul_of_nonneg_right hqW (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
private theorem main_estimate_unif {θ₂ ζ C E A₀ A₁ B₀ δc γ₀ Cb Cψ C' P Z : ℝ} {N k' : ℕ} [NeZero N]
    {lam : ℕ → ℝ} {M₁ M₂ a b c₂ d₂ Y K : ℕ} {α β : ℕ → ℂ} {η ψ : ℝ → ℝ}
    (hBox : BoxEst Cb) (hCb : 0 < Cb)
    (hMaj : MajEst ψ Cψ) (hCψ : 0 < Cψ)
    (hη01 : ∀ x, 0 ≤ η x ∧ η x ≤ 1)
    (hA₀ : 0 < A₀)
    (hfam : KcThm16.Family N (k' + 1) lam B₀ θ₂)
    (hran : KcThm16.Ranges103 N δc γ₀ M₁ M₂ a b c₂ d₂)
    (hco : KcThm16.CoeffsRough N C ζ a b c₂ d₂ α β)
    (hM : CondMAll N A₀ A₁ M₁ α) (hP : KcThm16.HypP N A₀ A₁ (lam 1))
    (hY : 1 ≤ Y) (hne : (KcThm16.AY N (k' + 1) lam Y).Nonempty)
    (hK : 0 < K)
    (hL1 : 1 < Real.log N)
    (hpos : 0 < lam 1)
    (hWexp : Real.log N ^ A₀ < Real.exp (lam 1))
    (hWz : Real.log N ^ A₀ < Real.exp (Real.log N ^ ζ))
    (hexp2 : Real.exp (2 * lam 1) ≤ N)
    (hWN : Real.log N ^ A₀ ≤ N)
    (hP100 : 100 ≤ P) (hPC : Real.log N ^ C ≤ P)
    (hP4 : 4 * Real.log N + 2 ≤ P) (hZ0 : 0 < Z)
    (hD : ∀ X : ℕ, X ≤ 4 * M₁ * M₂ →
      (∑ x ∈ Finset.Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ X * P ^ 3)
    (hZU : (Real.log N ^ C)⁻¹ * Real.log N ^ (-A₁) ≤ 1 / Z ^ 2)
    (hLsmall : 96 * (3 + (k' + 1) * Real.log N) * Real.log N ^ (-A₁) ≤ 1 / Z ^ 2)
    (hfinal : Cψ * ((Real.log N ^ C) ^ 2 * (Real.log N ^ A₀ * Cb *
        ((K : ℝ) ^ 6 * P ^ 7 / Z ^ 2 + (Real.log N ^ A₀ / K) ^ 2 * P ^ 2 * (256 * P ^ 3))) *
          (16 * (Real.log N ^ A₀) ^ 3)) ≤ C' * Real.log N ^ (-E)) :
    ‖KcThm16.QmajY N (k' + 1) lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
      C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * Real.log (N : ℝ) ^ (-E) := by
  obtain ⟨_, _, hsep⟩ := hfam
  obtain ⟨hM1, hM2, _, hX2, ha1, _, hb1, hc1, _, hd1⟩ := hran
  obtain ⟨hαb, hβb, hαs, _⟩ := hco
  have hL0 : 0 < Real.log (N : ℝ) := by linarith
  have hN0 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hW1 : 1 ≤ Real.log N ^ A₀ := Real.one_le_rpow hL1.le hA₀.le
  have hY0 : 0 < Y := hY
  have hNd : 0 < (N : ℝ) ^ δc := Real.rpow_pos_of_pos hNr _
  have hM10 : 0 < M₁ := by exact_mod_cast hNd.trans_le hM1
  have hM20 : 0 < M₂ := by exact_mod_cast hNd.trans_le hM2
  have hMN : M₁ * M₂ ≤ N := by exact_mod_cast hX2
  have hη1 : ∀ x, |η x| ≤ 1 := fun x => by
    rw [abs_of_nonneg (hη01 x).1]; exact (hη01 x).2
  have hLC : 0 < Real.log (N : ℝ) ^ C := Real.rpow_pos_of_pos hL0 C
  set I := (Finset.Ioc a b).filter (fun m => (m = 1 ∨ Real.exp (Real.log N ^ ζ) < (m.minFac : ℝ)) ∧
    Nat.Coprime m N) with hIdef
  set cL : ℂ := ((Real.log N ^ C : ℝ) : ℂ) with hcLdef
  have hcL : cL ≠ 0 := by rw [hcLdef]; exact_mod_cast hLC.ne'
  set u : ℕ → ℂ := fun m => cL⁻¹ * α m with hudef
  have hα0 : ∀ m, m ∉ I → α m = 0 := by
    intro m hm
    apply hαs m
    rintro ⟨h1, h2, h3, h4⟩
    exact hm (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h1, h2⟩, h3, h4⟩)
  have hIsub : I ⊆ Finset.Ioc a b := Finset.filter_subset _ _
  have hIM : I ⊆ Finset.Ioc M₁ (2 * M₁) := fun m hm => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp (hIsub hm)
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hJM : Finset.Ioc c₂ d₂ ⊆ Finset.Ioc M₂ (2 * M₂) := fun n hn => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hn
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hcn : ‖cL⁻¹‖ = (Real.log N ^ C)⁻¹ := by
    rw [hcLdef, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLC]
  have hu1 : ∀ m, ‖u m‖ ≤ 1 := by
    intro m
    rw [hudef, norm_mul, hcn, inv_mul_le_iff₀ hLC, mul_one]
    exact hαb m
  have hIcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ A₀ → ∀ m ∈ I, m.Coprime (q * N) := by
    intro q hq1 hqW m hm
    obtain ⟨_, hr, hcN⟩ := Finset.mem_filter.mp hm
    refine Nat.Coprime.mul_right ?_ hcN
    rcases hr with h | h
    · rw [h]; exact Nat.coprime_one_left q
    · apply Nat.coprime_of_lt_minFac (by omega)
      have : (q : ℝ) < m.minFac := hqW.trans_lt (hWz.trans h)
      exact_mod_cast this
  have hAcop : ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log N ^ A₀ →
      ∀ b ∈ KcThm16.AY N (k' + 1) lam Y, b.Coprime (q * N) :=
    fun q hq1 hqW => AY_coprime hpos hsep hq1 (hqW.trans_lt hWexp)
  have hYk : Y ≤ N ^ (k' + 1) := AY_le hpos hsep hne
  have hlogY : Real.log (4 * Y) ≤ 2 + (k' + 1) * Real.log N := by
    have h1 : Real.log (4 * (Y : ℝ)) = Real.log 4 + Real.log Y :=
      Real.log_mul (by norm_num) (by positivity)
    have h2 : Real.log (Y : ℝ) ≤ (k' + 1) * Real.log N := by
      have : (Y : ℝ) ≤ (N : ℝ) ^ (k' + 1) := by exact_mod_cast hYk
      have h3 := Real.log_le_log (by positivity) this
      rw [Real.log_pow] at h3
      push_cast at h3
      exact h3
    have h4 : Real.log (4 : ℝ) ≤ 2 := by
      have h5 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    linarith
  have hsu : ∀ r, star (u r) = cL⁻¹ * star (α r) := by
    intro r
    rw [hudef, hcLdef]
    simp only [star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hker : ∀ t a' b', KcThm16.Hmaj N ψ A₀ Y t a' b' =
      ker (arcs (Real.log N ^ A₀) Y) ψ N Y t a' b' := fun _ _ _ => rfl
  have hQ : KcThm16.QmajY N (k' + 1) lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y =
      cL ^ 2 * majorC (arcs (Real.log N ^ A₀) Y) N Y (KcThm16.AY N (k' + 1) lam Y) I
        (Finset.Ioc c₂ d₂) η ψ u β := by
    unfold KcThm16.QmajY majorC
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [← Finset.sum_subset hIsub (fun m _ hm => by simp [hα0 m hm]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.sum_subset hIsub (fun r _ hr => by simp [hα0 r hr]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hsu, hker, hudef]
    field_simp
  set Et : ℝ := (Y : ℝ) ^ 2 * ((M₁ : ℝ) * M₂) * (Real.log N ^ A₀ * Cb * ((K : ℝ) ^ 6 * P ^ 7 / Z ^ 2 +
    (Real.log N ^ A₀ / K) ^ 2 * P ^ 2 * (256 * P ^ 3))) with hEt
  have hEt0 : 0 ≤ Et := by
    have : 0 ≤ P := by linarith
    positivity
  have hb : ∀ k : ℤ, ∀ θ ∈ arcs (Real.log N ^ A₀) Y,
      eng N (KcThm16.AY N (k' + 1) lam Y) I (Finset.Ioc c₂ d₂) (phaseShift N Y (etaW η Y) u β θ k) ≤
        (1 + |(k : ℝ)|) ^ 2 * Et :=
    fun k θ hθ => arc_energy_unif rfl hBox hCb hη1 hpos hsep hP hexp2 hM (fun m => rfl) hα0 hIsub
      ha1 hb1 hIM hJM hu1 (fun n => (hβb n).trans hPC) hMN hD hY hK hM10 hM20 hL1 rfl
      hW1 hWN hP100 hP4 hZ0 (by rw [hcn]; exact hZU) hIcop hAcop hlogY hLsmall k θ hθ
  have hmn16 : ∀ b' ∈ KcThm16.AY N (k' + 1) lam Y, ∀ m ∈ I, ∀ n ∈ Finset.Ioc c₂ d₂,
      b' * m * n ≤ 16 * Y * N := by
    intro b' hb' m hm n hn
    have hb4 : b' ≤ 4 * Y := (Finset.mem_Icc.mp ((Finset.filter_subset _ _) hb')).2
    have hm2 : m ≤ 2 * M₁ := (Finset.mem_Ioc.mp (hIM hm)).2
    have hn2 : n ≤ 2 * M₂ := (Finset.mem_Ioc.mp (hJM hn)).2
    calc b' * m * n ≤ (4 * Y) * (2 * M₁) * (2 * M₂) :=
          Nat.mul_le_mul (Nat.mul_le_mul hb4 hm2) hn2
      _ = 16 * Y * (M₁ * M₂) := by ring
      _ ≤ 16 * Y * N := Nat.mul_le_mul_left (16 * Y) hMN
  have hmaj := hMaj N Y (KcThm16.AY N (k' + 1) lam Y) I (Finset.Ioc c₂ d₂) η u β
    (Real.log N ^ A₀) Et hW1 hN0 hY0 hmn16 hEt0 hb
  rw [hQ, norm_mul, norm_pow]
  have hcn' : ‖cL‖ = Real.log N ^ C := by
    rw [hcLdef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hLC]
  rw [hcn']
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY0
  calc (Real.log N ^ C) ^ 2 * ‖majorC (arcs (Real.log N ^ A₀) Y) N Y (KcThm16.AY N (k' + 1) lam Y)
        I (Finset.Ioc c₂ d₂) η ψ u β‖ ≤ (Real.log N ^ C) ^ 2 *
        (Cψ * (Et * (16 * (Real.log N ^ A₀) ^ 3 / Y))) :=
        mul_le_mul_of_nonneg_left hmaj (by positivity)
    _ = ((M₁ : ℝ) * M₂) * Y * (Cψ * ((Real.log N ^ C) ^ 2 * (Real.log N ^ A₀ * Cb *
          ((K : ℝ) ^ 6 * P ^ 7 / Z ^ 2 + (Real.log N ^ A₀ / K) ^ 2 * P ^ 2 * (256 * P ^ 3))) *
          (16 * (Real.log N ^ A₀) ^ 3))) := by
        rw [hEt]; field_simp
    _ ≤ ((M₁ : ℝ) * M₂) * Y * (C' * Real.log N ^ (-E)) :=
        mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = _ := by ring

private theorem isCutoff_cutoff0_local : KcThm16.IsCutoff KcThm16.cutoff0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      (((contDiff_const.sub (contDiff_id.pow 2))).div_const 9)
  · intro u hu
    have h2 : u ^ 2 ≤ 16 := by
      have := sq_abs u
      nlinarith [abs_nonneg u]
    exact Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith)
  · intro u hu
    have h2 : 25 ≤ u ^ 2 := by
      have := sq_abs u
      nlinarith [abs_nonneg u]
    exact Real.smoothTransition.zero_of_nonpos (by
      apply div_nonpos_of_nonpos_of_nonneg <;> linarith)
  · intro u
    simp only [KcThm16.cutoff0, neg_sq]
  · intro u
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

set_option maxHeartbeats 1600000 in
/-- Uniform weighted major-arc estimate for arbitrary cutoff `ψ` satisfying `KcThm16.IsCutoff ψ`
and arbitrary bounded `0 ≤ η u ≤ 1` (quantified inside `∃ C' N₀`). -/
theorem prop33_sharp_weighted_cutoff
    (θ₂ ζ C E A₀ γ₀ : ℝ) (ψ : ℝ → ℝ) (k : ℕ)
    (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hθ₂ζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hC : 0 < C) (hE : 0 < E) (hA₀ : 0 < A₀) (_hγ₀ : 1 ≤ γ₀)
    (hψ : KcThm16.IsCutoff ψ) (hk : 1 ≤ k) :
    ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ B₀ : ℝ, 2 ≤ B₀ → A₁ + 2 ≤ B₀ →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∀ lam : ℕ → ℝ, KcThm16.Family N k lam B₀ θ₂ →
        ∀ M₁ M₂ a b c₂ d₂ : ℕ, KcThm16.Ranges103 N δ γ₀ M₁ M₂ a b c₂ d₂ →
        ∀ α β : ℕ → ℂ, KcThm16.CoeffsRough N C ζ a b c₂ d₂ α β →
        CondMAll N A₀ A₁ M₁ α →
        KcThm16.HypP N A₀ A₁ (lam 1) →
        ∀ Y : ℕ, 1 ≤ Y → (KcThm16.AY N k lam Y).Nonempty →
        ∀ η : ℝ → ℝ, (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
          ‖KcThm16.QmajY N k lam η ψ A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
            C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * (Real.log (N : ℝ)) ^ (-E) := by
  set D : ℝ := C + A₀ + 3 with hDdef
  set κ : ℝ := C + 3 * A₀ + 3 * D + E with hκdef
  set z : ℝ := C + 2 * A₀ + 3 * κ + 4 * D + E with hzdef
  set A₁ : ℝ := 2 * z + 4 * A₀ + 4 with hA₁def
  have hD0 : 0 < D := by rw [hDdef]; linarith
  have hκ0 : 0 < κ := by rw [hκdef]; linarith
  have hz0 : 0 < z := by rw [hzdef]; linarith
  refine ⟨A₁, by rw [hA₁def]; linarith, ?_⟩
  intro B₀ hB₀2 hB₀A δc hδc _
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨Cb, hCb, hBox⟩ := boxEst_exists
  obtain ⟨Cψ, hCψ, hMaj⟩ := majEst_exists ψ hψ.1 hψ.2.2.1
  obtain ⟨C₃, hC₃, N₃, hτ⟩ := tau_bound
  set ck : ℝ := 96 * ((k' : ℝ) + 4) with hckdef
  set L₀ : ℝ := max (max 5 (8 * C₃ * ((N₃ : ℝ) + 5))) (max ck ((2 * A₀ / ζ + 1) ^ (2 / ζ)))
    with hL₀def
  refine ⟨5120 * Cψ * Cb, by positivity, max (⌈Real.exp L₀⌉₊) (N₃ + 8), ?_⟩
  intro N _ hN lam hfam M₁ M₂ a b c₂ d₂ hran α β hco hM hP Y hY hne η hη01
  set L := Real.log (N : ℝ) with hLdef
  have hN8 : N₃ + 8 ≤ N := (le_max_right _ _).trans hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hLL₀ : L₀ ≤ L := by
    have h1 : Real.exp L₀ ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN)
    rw [hLdef, ← Real.log_exp L₀]
    exact Real.log_le_log (Real.exp_pos _) h1
  have hL5 : 5 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLL₀
  have hL4 : 4 ≤ L := by linarith
  have hLC3 : 8 * C₃ * ((N₃ : ℝ) + 5) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLL₀
  have hLck : ck ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLL₀
  have hLζ : (2 * A₀ / ζ + 1) ^ (2 / ζ) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hLL₀
  have hL1 : 1 < L := by linarith
  have hL0 : 0 < L := by linarith
  have hexpL : Real.exp L = N := by rw [hLdef, Real.exp_log hNr]
  obtain ⟨hlam1, hlamk, hsep⟩ := hfam
  have hlogL : 0 < Real.log L := Real.log_pos hL1
  have hpos : 0 < lam 1 := by
    have : 0 < B₀ * Real.log L := by positivity
    linarith
  have hexpB : L ^ B₀ ≤ Real.exp (lam 1) := by
    rw [Real.rpow_def_of_pos hL0]
    exact Real.exp_le_exp.mpr (by rw [mul_comm]; exact hlam1)
  have hWexp : L ^ A₀ < Real.exp (lam 1) :=
    lt_of_lt_of_le (Real.rpow_lt_rpow_of_exponent_lt hL1 (by rw [hA₁def] at hB₀A; linarith)) hexpB
  have hlam1k : lam 1 ≤ L ^ θ₂ :=
    (lam_ge_first hpos hsep (k' + 1) (by omega) le_rfl).trans hlamk
  have hsqrt : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by
    rw [← Real.rpow_add hL0]; norm_num
  have hsqrt2 : 2 ≤ L ^ ((1 : ℝ) / 2) := by
    have : (4 : ℝ) ^ ((1 : ℝ) / 2) ≤ L ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow (by norm_num) hL4 (by norm_num)
    have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    linarith
  have hexp2 : Real.exp (2 * lam 1) ≤ N := by
    rw [← hexpL]
    apply Real.exp_le_exp.mpr
    have h1 : L ^ θ₂ ≤ L ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hL1.le hθ₂'.le
    have h2 : 0 ≤ L ^ ((1 : ℝ) / 2) := by positivity
    nlinarith
  have hWz : L ^ A₀ < Real.exp (L ^ ζ) := by
    have hζ0 : 0 < ζ := hθ₂.trans hθ₂ζ
    have h1 : Real.log L ≤ L ^ (ζ / 2) / (ζ / 2) := Real.log_le_rpow_div hL0.le (by linarith)
    have h2 : 2 * A₀ / ζ + 1 ≤ L ^ (ζ / 2) := by
      have := Real.rpow_le_rpow (by positivity) hLζ (show (0 : ℝ) ≤ ζ / 2 by linarith)
      rwa [← Real.rpow_mul (by positivity), show 2 / ζ * (ζ / 2) = 1 by field_simp,
        Real.rpow_one] at this
    have h3 : L ^ (ζ / 2) * L ^ (ζ / 2) = L ^ ζ := by rw [← Real.rpow_add hL0]; ring_nf
    have h4 : A₀ * Real.log L < L ^ ζ := by
      have hp : 0 < L ^ (ζ / 2) := by positivity
      calc A₀ * Real.log L ≤ A₀ * (L ^ (ζ / 2) / (ζ / 2)) := mul_le_mul_of_nonneg_left h1 hA₀.le
        _ = (2 * A₀ / ζ) * L ^ (ζ / 2) := by field_simp
        _ < (2 * A₀ / ζ + 1) * L ^ (ζ / 2) := by nlinarith
        _ ≤ L ^ (ζ / 2) * L ^ (ζ / 2) := mul_le_mul_of_nonneg_right h2 hp.le
        _ = L ^ ζ := h3
    rw [Real.rpow_def_of_pos hL0]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hWN : L ^ A₀ ≤ N := by
    rw [← hexpL]
    refine hWz.le.trans (Real.exp_le_exp.mpr ?_)
    have := Real.rpow_le_rpow_of_exponent_le hL1.le hζ1.le
    simpa using this
  have hL3 : L ^ (3 : ℝ) = L ^ 3 := by norm_cast
  obtain ⟨hP100, hP4⟩ := P_facts hL5 (show 3 ≤ D by rw [hDdef]; linarith)
  have hPC : L ^ C ≤ L ^ D := Real.rpow_le_rpow_of_exponent_le hL1.le (by rw [hDdef]; linarith)
  have hD : ∀ X : ℕ, X ≤ 4 * M₁ * M₂ →
      (∑ x ∈ Finset.Icc 1 X, (x.divisors.card : ℝ) ^ 2) ≤ X * (L ^ D) ^ 3 := by
    intro X hX
    rcases Nat.eq_zero_or_pos X with h0 | hX1
    · subst h0; simp
    have hMN : M₁ * M₂ ≤ N := by exact_mod_cast hran.2.2.2.1
    have hXN : X ≤ 4 * N := hX.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 4 hMN)
    have hlog : Real.log ((X + N₃ + 4 : ℕ) : ℝ) ≤ 2 * L := by
      have h1 : ((X + N₃ + 4 : ℕ) : ℝ) ≤ (N : ℝ) * N := by
        have : X + N₃ + 4 ≤ N * N := by nlinarith
        exact_mod_cast this
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hNr.ne' hNr.ne'] at h2
      linarith
    have hlog0 : 0 ≤ Real.log ((X + N₃ + 4 : ℕ) : ℝ) := Real.log_nonneg (by norm_cast; omega)
    have hXr : (1 : ℝ) ≤ X := by exact_mod_cast hX1
    have hsize : ((X + N₃ + 4 : ℕ) : ℝ) ≤ X * ((N₃ : ℝ) + 5) := by push_cast; nlinarith
    refine (hτ X).trans ?_
    have hL3D : 8 * C₃ * ((N₃ : ℝ) + 5) * L ^ 3 ≤ (L ^ D) ^ 3 := by
      have : L ^ 3 * L ≤ (L ^ D) ^ 3 := by
        have h1 : L ^ (3 : ℝ) * L ^ (1 : ℝ) ≤ (L ^ D) ^ 3 := by
          rw [← Real.rpow_add hL0, ← Real.rpow_mul_natCast hL0.le]
          apply Real.rpow_le_rpow_of_exponent_le hL1.le
          rw [hDdef]; push_cast; nlinarith
        rwa [hL3, Real.rpow_one] at h1
      have h0 : 0 ≤ L ^ 3 := by positivity
      nlinarith
    calc C₃ * ((X + N₃ + 4 : ℕ) : ℝ) * Real.log ((X + N₃ + 4 : ℕ) : ℝ) ^ 3
        ≤ C₃ * (X * ((N₃ : ℝ) + 5)) * (2 * L) ^ 3 := by gcongr
      _ = X * (8 * C₃ * ((N₃ : ℝ) + 5) * L ^ 3) := by ring
      _ ≤ X * (L ^ D) ^ 3 := by gcongr
  have hLκ : 1 ≤ L ^ κ := Real.one_le_rpow hL1.le hκ0.le
  obtain ⟨hK1, hK2, hK0⟩ := ceil_bounds hLκ
  have hZU : (L ^ C)⁻¹ * L ^ (-A₁) ≤ 1 / (L ^ z) ^ 2 := by
    rw [← Real.rpow_neg hL0.le, ← Real.rpow_add hL0, one_div, ← Real.rpow_mul_natCast hL0.le,
      ← Real.rpow_neg hL0.le]
    exact Real.rpow_le_rpow_of_exponent_le hL1.le (by rw [hA₁def]; push_cast; linarith)
  have hLsmall : 96 * (3 + (k' + 1) * L) * L ^ (-A₁) ≤ 1 / (L ^ z) ^ 2 := by
    have h1 : 96 * (3 + ((k' : ℝ) + 1) * L) ≤ L ^ (2 : ℝ) := by
      have ha : 3 + ((k' : ℝ) + 1) * L ≤ ((k' : ℝ) + 4) * L := by nlinarith
      have hb : 96 * (3 + ((k' : ℝ) + 1) * L) ≤ ck * L := by
        rw [hckdef]; nlinarith
      have hc : ck * L ≤ L * L := mul_le_mul_of_nonneg_right hLck hL0.le
      have hd : L * L = L ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      exact (hb.trans hc).trans_eq hd
    have h2 : L ^ (2 : ℝ) * L ^ (-A₁) ≤ 1 / (L ^ z) ^ 2 := by
      rw [← Real.rpow_add hL0, one_div, ← Real.rpow_mul_natCast hL0.le, ← Real.rpow_neg hL0.le]
      exact Real.rpow_le_rpow_of_exponent_le hL1.le (by rw [hA₁def]; push_cast; linarith)
    exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hL0.le _)).trans h2
  have hfinal0 := final_ineq (L := L) (C := C) (A₀ := A₀) (D := D) (κ := κ) (z := z) (E := E)
    (Cb := Cb) (K := (⌈L ^ κ⌉₊ : ℝ)) hL1.le hCb hK1 hK2 (by rw [hκdef]; ring)
    (by rw [hzdef]; ring) hD0.le hE.le
  have hfinal : Cψ * ((L ^ C) ^ 2 * (L ^ A₀ * Cb *
      ((⌈L ^ κ⌉₊ : ℝ) ^ 6 * (L ^ D) ^ 7 / (L ^ z) ^ 2 +
        (L ^ A₀ / (⌈L ^ κ⌉₊ : ℝ)) ^ 2 * (L ^ D) ^ 2 * (256 * (L ^ D) ^ 3))) *
      (16 * (L ^ A₀) ^ 3)) ≤ (5120 * Cψ * Cb) * L ^ (-E) := by
    calc Cψ * _ ≤ Cψ * (5120 * Cb * L ^ (-E)) := mul_le_mul_of_nonneg_left hfinal0 hCψ.le
      _ = (5120 * Cψ * Cb) * L ^ (-E) := by ring
  exact main_estimate_unif (P := L ^ D) (Z := L ^ z) (K := ⌈L ^ κ⌉₊)
    hBox hCb hMaj hCψ hη01 hA₀ ⟨hlam1, hlamk, hsep⟩ hran hco hM hP hY hne hK0 hL1 hpos
    hWexp hWz hexp2 hWN hP100 hPC hP4 (by positivity) hD hZU hLsmall hfinal

/-- Uniform weighted major-arc estimate specialized to `KcThm16.cutoff0`. -/
theorem prop33_sharp_weighted
    (θ₂ ζ C E A₀ γ₀ : ℝ) (k : ℕ)
    (hθ₂ : 0 < θ₂) (hθ₂' : θ₂ < 1 / 2) (hθ₂ζ : θ₂ < ζ) (hζ1 : ζ < 1)
    (hC : 0 < C) (hE : 0 < E) (hA₀ : 0 < A₀) (hγ₀ : 1 ≤ γ₀) (hk : 1 ≤ k) :
    ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ B₀ : ℝ, 2 ≤ B₀ → A₁ + 2 ≤ B₀ →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 →
      ∃ C' : ℝ, 0 < C' ∧ ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        ∀ lam : ℕ → ℝ, KcThm16.Family N k lam B₀ θ₂ →
        ∀ M₁ M₂ a b c₂ d₂ : ℕ, KcThm16.Ranges103 N δ γ₀ M₁ M₂ a b c₂ d₂ →
        ∀ α β : ℕ → ℂ, KcThm16.CoeffsRough N C ζ a b c₂ d₂ α β →
        CondMAll N A₀ A₁ M₁ α →
        KcThm16.HypP N A₀ A₁ (lam 1) →
        ∀ Y : ℕ, 1 ≤ Y → (KcThm16.AY N k lam Y).Nonempty →
        ∀ η : ℝ → ℝ, (∀ u, 0 ≤ η u ∧ η u ≤ 1) →
          ‖KcThm16.QmajY N k lam η KcThm16.cutoff0 A₀ (Finset.Ioc a b) (Finset.Ioc c₂ d₂) α β Y‖ ≤
            C' * ((M₁ : ℝ) * (M₂ : ℝ)) * (Y : ℝ) * (Real.log (N : ℝ)) ^ (-E) :=
  prop33_sharp_weighted_cutoff θ₂ ζ C E A₀ γ₀ KcThm16.cutoff0 k
    hθ₂ hθ₂' hθ₂ζ hζ1 hC hE hA₀ hγ₀ isCutoff_cutoff0_local hk

end KcThm18
