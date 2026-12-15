import Conjectures.Erdos.P398.FiberLocal
import Conjectures.Erdos.Oai14Beal.CyclicPart01

-- Alex Berish, Azerite Labs
-- SPDX-License-Identifier: Apache-2.0

/-! The rational one-point specialization of openai/math's cyclic Global
inequality. Unlike Cyclic/FiberGlobal.lean, the choice of test slope and
whether to use an active flag depends on the prime. -/

namespace Brocard.FiberCalc
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber Real Finset
noncomputable section

lemma orbit {z : Qbar} {X : ℤ} (hx : 1 < X.natAbs)
    (hz : z^2 = (X : Qbar)) (w : Qbar) :
    ∃ R : Finset Qbar, z ∈ R ∧ -z ∈ R ∧ R.card ≤ 4 ∧
      inverseStable w R ∧ (∀ a ∈ R, a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1) := by
  classical
  let R : Finset Qbar := {z, -z, z⁻¹, -z⁻¹}
  have mem (a : Qbar) : a ∈ R ↔ a^2 = (X : Qbar) ∨ (a⁻¹)^2 = (X : Qbar) := by
    simp only [R, mem_insert, mem_singleton, ← hz, sq_eq_sq_iff_eq_or_eq_neg,
      inv_eq_iff_eq_inv, inv_neg, or_assoc]
  have h0 : (X : Qbar) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have h1 : (X : Qbar) ≠ 1 := by exact_mod_cast show X ≠ 1 from by omega
  refine ⟨R, by simp [R], by simp [R], ?_, ?_, ?_⟩
  · have c := card_insert_le z ({-z, z⁻¹, -z⁻¹} : Finset Qbar)
    have d := card_insert_le (-z) ({z⁻¹, -z⁻¹} : Finset Qbar)
    have e := card_insert_le (z⁻¹) ({-z⁻¹} : Finset Qbar)
    rw [card_singleton] at e
    unfold R
    omega
  · intro a ha σ
    have sq (b : Qbar) (hb : b^2 = (X : Qbar)) : (σ b)^2 = (X : Qbar) := by
      rw [← map_pow, hb, map_intCast]
    have hσ : σ a ∈ R := by
      rw [mem, ← map_inv₀]
      exact (mem a).mp ha |>.imp (sq a) (sq a⁻¹)
    refine ⟨fun _ => hσ, fun _ => ?_⟩
    rw [mem, inv_inv, or_comm]
    exact (mem _).mp hσ
  · intro a ha
    rw [mem] at ha
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> simp [Ne.symm h0, Ne.symm h1] at ha

lemma at_infinity {X : ℤ} {U : ℕ} (hu : 1 < U) (ex : X.natAbs = U)
    {z : ℂ} (hz : z^2 = (X : ℂ)) :
    log (‖z‖ ^ ((2:ℝ)/3) + 1) ≤ 1/3 * log U + 1 := by
  have hU : 1 ≤ (U:ℝ) := by exact_mod_cast hu.le
  have h2 : ‖z‖ ^ 2 = (U:ℝ) := by
    rw [← norm_pow, hz, ← ex]
    simp
  have hr : ‖z‖ ^ ((2:ℝ)/3) = (U:ℝ) ^ ((1:ℝ)/3) := by
    rw [← h2, ← rpow_natCast_mul (norm_nonneg _)]
    norm_num
  rw [hr]
  have ge := one_le_rpow hU (by norm_num : (0:ℝ) ≤ 1/3)
  have pos : 0 < (U:ℝ) := by linarith
  refine (log_le_log (by positivity)
    (show (U:ℝ)^((1:ℝ)/3) + 1 ≤ 2 * (U:ℝ)^((1:ℝ)/3) by linarith)).trans ?_
  rw [log_mul (by norm_num) (by positivity), log_rpow pos]
  linarith only [log_two_lt_d9]


end
end Brocard.FiberCalc
