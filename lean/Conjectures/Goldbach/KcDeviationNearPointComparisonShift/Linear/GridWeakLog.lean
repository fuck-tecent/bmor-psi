import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.WeakProduct

/- Finite quadratic level estimates with logarithmic loss.
Original goldbach-frontier authors and contributors; Apache-2.0. -/
namespace KcNpcShift

open Finset

noncomputable section

noncomputable def quadraticLogLoss (δ : ℝ) : ℝ := Real.log 2 + (4 * δ)⁻¹

noncomputable def quadraticLogWeakConstant (C δ : ℝ) : ℝ :=
  Real.sqrt (C * quadraticLogLoss δ)

theorem quadraticLogLoss_pos {δ : ℝ} (hδ : 0 < δ) : 0 < quadraticLogLoss δ := by
  unfold quadraticLogLoss
  exact add_pos_of_nonneg_of_pos (Real.log_nonneg (by norm_num)) (inv_pos.mpr (by positivity))

theorem log_two_mul_le_card_rpow {m δ : ℝ} (hm : 1 ≤ m) (hδ : 0 < δ) :
    Real.log (2 * m) ≤ quadraticLogLoss δ * m ^ (4 * δ) := by
  have hmp : 0 < m := zero_lt_one.trans_le hm
  have he : 0 < 4 * δ := by positivity
  have hp : 1 ≤ m ^ (4 * δ) := Real.one_le_rpow hm he.le
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc : Real.log 2 ≤ Real.log 2 * m ^ (4 * δ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hp hlog2
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hmp.ne']
  calc
    Real.log 2 + Real.log m ≤ Real.log 2 * m ^ (4 * δ) + m ^ (4 * δ) / (4 * δ) := add_le_add hc
      (Real.log_le_rpow_div hmp.le he)
    _ = quadraticLogLoss δ * m ^ (4 * δ) := by
      unfold quadraticLogLoss
      rw [div_eq_mul_inv]
      ring

theorem quadratic_log_level_to_weighted_bound
    {m C N δ v : ℝ} (hm : 1 ≤ m) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hδ : 0 < δ)
    (hlevel : v ^ 2 * m ≤ C * N ^ 2 * Real.log (2 * m)) :
    v * m ^ (1 / 2 - 2 * δ) ≤ quadraticLogWeakConstant C δ * N := by
  have hmp : 0 < m := zero_lt_one.trans_le hm
  have hpowpos : 0 < m ^ (4 * δ) := Real.rpow_pos_of_pos hmp _
  have hcardpow : (m ^ (1 / 2 - 2 * δ)) ^ 2 * m ^ (4 * δ) = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hmp.le, ← Real.rpow_add hmp]
    have he : (1 / 2 - 2 * δ) * ((2 : ℕ) : ℝ) + 4 * δ = 1 := by
      norm_num
      <;> ring
    rw [he, Real.rpow_one]
  have hKsq : (quadraticLogWeakConstant C δ) ^ 2 = C * quadraticLogLoss δ := by
    unfold quadraticLogWeakConstant
    exact Real.sq_sqrt (mul_nonneg hC (quadraticLogLoss_pos hδ).le)
  have hbound : (v * m ^ (1 / 2 - 2 * δ)) ^ 2 * m ^ (4 * δ) ≤
      (quadraticLogWeakConstant C δ * N) ^ 2 * m ^ (4 * δ) := by
    calc
      _ = v ^ 2 * ((m ^ (1 / 2 - 2 * δ)) ^ 2 * m ^ (4 * δ)) := by ring
      _ = v ^ 2 * m := by rw [hcardpow]
      _ ≤ C * N ^ 2 * Real.log (2 * m) := hlevel
      _ ≤ C * N ^ 2 * (quadraticLogLoss δ * m ^ (4 * δ)) :=
        mul_le_mul_of_nonneg_left (log_two_mul_le_card_rpow hm hδ)
          (mul_nonneg hC (sq_nonneg N))
      _ = _ := by rw [mul_pow, hKsq]; ring
  have hsquare : (v * m ^ (1 / 2 - 2 * δ)) ^ 2 ≤
      (quadraticLogWeakConstant C δ * N) ^ 2 := le_of_mul_le_mul_right hbound hpowpos
  exact le_of_sq_le_sq hsquare (mul_nonneg (Real.sqrt_nonneg _) hN)

theorem gridWeak_of_quadratic_log_level
    {ι : Type*} (S : Finset ι) (f : ι → ℝ) (C N δ : ℝ)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hC : 0 ≤ C) (hN : 0 ≤ N) (hδ : 0 < δ)
    (level : ∀ E : Finset ι, E ⊆ S → E.Nonempty → ∀ v : ℝ, 0 < v →
      (∀ i ∈ E, v ≤ f i) →
      v ^ 2 * E.card ≤ C * N ^ 2 * Real.log (2 * (E.card : ℝ))) :
    GridWeak S f (quadraticLogWeakConstant C δ * N) (1 / 2 - 2 * δ) := by
  apply gridWeak_of_level hf (mul_nonneg (Real.sqrt_nonneg _) hN)
  intro E hES hE v hv hvalues
  have hm : 1 ≤ (E.card : ℝ) := by exact_mod_cast card_pos.mpr hE
  exact quadratic_log_level_to_weighted_bound hm hC hN hδ (level E hES hE v hv hvalues)

theorem gridWeak_of_quadratic_log_level_with_error
    {ι : Type*} (S : Finset ι) (f : ι → ℝ) (C N δ E0 : ℝ)
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hδ : 0 < δ)
    (hcard : (S.card : ℝ) ≤ 32 * N) (herror : E0 ≤ Real.sqrt N)
    (level : ∀ E : Finset ι, E ⊆ S → E.Nonempty → ∀ v : ℝ, E0 < v →
      (∀ i ∈ E, v ≤ f i) →
      (v - E0) ^ 2 * E.card ≤ C * N ^ 2 * Real.log (2 * (E.card : ℝ))) :
    GridWeak S f ((quadraticLogWeakConstant C δ + Real.sqrt 32) * N)
      (1 / 2 - 2 * δ) := by
  have htruncated : GridWeak S (fun i => max 0 (f i - E0))
      (quadraticLogWeakConstant C δ * N) (1 / 2 - 2 * δ) := by
    apply gridWeak_of_quadratic_log_level S (fun i => max 0 (f i - E0)) C N δ
      (fun _ _ => le_max_left _ _) hC hN hδ
    intro E hES hE v hv hvalues
    have hvalues' : ∀ i ∈ E, v + E0 ≤ f i := by
      intro i hi
      have h := hvalues i hi
      by_cases hp : 0 ≤ f i - E0
      · rw [max_eq_right hp] at h
        linarith
      · rw [max_eq_left (le_of_not_ge hp)] at h
        linarith
    have h := level E hES hE (v + E0) (by linarith) hvalues'
    simpa only [add_sub_cancel_right] using h
  intro E hES hE
  obtain ⟨i, hi, hi'⟩ := htruncated E hES hE
  have hm : 1 ≤ (E.card : ℝ) := by exact_mod_cast card_pos.mpr hE
  have hmN : (E.card : ℝ) ≤ 32 * N :=
    (show (E.card : ℝ) ≤ S.card by exact_mod_cast card_le_card hES).trans hcard
  have hpowle : (E.card : ℝ) ^ (1 / 2 - 2 * δ) ≤ Real.sqrt E.card := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hm (by linarith)
  have hsqrt : Real.sqrt E.card ≤ Real.sqrt 32 * Real.sqrt N := by
    calc
      _ ≤ Real.sqrt (32 * N) := Real.sqrt_le_sqrt hmN
      _ = _ := Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 32) N
  have hsmall : E0 * (E.card : ℝ) ^ (1 / 2 - 2 * δ) ≤ Real.sqrt 32 * N := by
    calc
      _ ≤ Real.sqrt N * Real.sqrt E.card :=
        mul_le_mul herror hpowle (by positivity) (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt N * (Real.sqrt 32 * Real.sqrt N) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
      _ = Real.sqrt 32 * (Real.sqrt N) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hN]
  have hfi : f i ≤ max 0 (f i - E0) + E0 := by
    have h := le_max_right 0 (f i - E0)
    linarith
  refine ⟨i, hi, ?_⟩
  calc
    _ ≤ (max 0 (f i - E0) + E0) * (E.card : ℝ) ^ (1 / 2 - 2 * δ) :=
      mul_le_mul_of_nonneg_right hfi (by positivity)
    _ = max 0 (f i - E0) * (E.card : ℝ) ^ (1 / 2 - 2 * δ) +
        E0 * (E.card : ℝ) ^ (1 / 2 - 2 * δ) := by ring
    _ ≤ quadraticLogWeakConstant C δ * N + Real.sqrt 32 * N := add_le_add hi' hsmall
    _ = _ := by ring

end
end KcNpcShift
