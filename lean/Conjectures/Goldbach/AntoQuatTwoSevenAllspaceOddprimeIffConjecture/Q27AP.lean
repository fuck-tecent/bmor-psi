import Mathlib

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25AP.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).

namespace Q27
open Finset
open scoped Classical
noncomputable section

variable {m : ℕ} [NeZero m]

def twistedWin (s : Finset ℕ) (w : ℕ → ℝ) (χ : DirichletCharacter ℂ m) : ℂ :=
  ∑ n ∈ s, (χ (n : ZMod m) * (w n : ℂ) - (if χ = 1 then (1 : ℂ) else 0))

def winErr (s : Finset ℕ) (w : ℕ → ℝ) (a : ZMod m) : ℝ :=
  (∑ n ∈ s.filter (fun n : ℕ => (n : ZMod m) = a), w n) - s.card / (m.totient : ℝ)

lemma winErr_sq (s : Finset ℕ) (w : ℕ → ℝ) (a : ZMod m) (ha : IsUnit a) :
    (m.totient : ℝ) * (winErr s w a)^2 ≤
      ∑ χ : DirichletCharacter ℂ m, ‖twistedWin s w χ‖ ^ 2 := by
  have hφ : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  have hm : (∑ χ : DirichletCharacter ℂ m,
      χ a⁻¹ * (if χ = 1 then (1 : ℂ) else 0)) = 1 := by
    have hi : IsUnit a⁻¹ := by
      obtain ⟨u, rfl⟩ := ha
      simp [ZMod.inv_coe_unit]
    simp [mul_ite, MulChar.one_apply hi]
  have hsum : (∑ χ : DirichletCharacter ℂ m, χ a⁻¹ * twistedWin s w χ) =
      (m.totient : ℂ) * (winErr s w a : ℂ) := by
    simp only [twistedWin, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrow (n : ℕ) : (∑ χ : DirichletCharacter ℂ m, χ a⁻¹ *
        (χ (n : ZMod m) * (w n : ℂ) - (if χ = 1 then (1 : ℂ) else 0))) =
        (if (n : ZMod m) = a then (m.totient : ℂ) * w n else 0) - 1 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hm, ← mul_assoc, ← Finset.sum_mul]
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha]
      by_cases he : a = (n : ZMod m)
      · simp only [ite_eq_left he, ite_eq_left he.symm]
      · simp only [ite_eq_right he, ite_eq_right (Ne.symm he),zero_mul]
    simp only [hrow, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    unfold winErr
    push_cast
    rw [mul_sub, mul_div_cancel₀ _ (show (m.totient : ℂ) ≠ 0 by exact_mod_cast hφ.ne')]
    simp only [Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
  have hcard : ((Finset.univ : Finset (DirichletCharacter ℂ m)).card : ℝ) = m.totient := by
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m]
  have hbound : (m.totient : ℝ) * |winErr s w a| ≤
      ∑ χ : DirichletCharacter ℂ m, ‖twistedWin s w χ‖ := by
    have h := norm_sum_le (Finset.univ : Finset (DirichletCharacter ℂ m))
      (fun χ => χ a⁻¹ * twistedWin s w χ)
    rw [hsum, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at h
    refine h.trans (Finset.sum_le_sum fun χ _ => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  have hsq := (pow_le_pow_left₀ (by positivity) hbound 2).trans
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun χ : DirichletCharacter ℂ m => ‖twistedWin s w χ‖))
  rw [hcard, mul_pow, sq_abs, sq (m.totient : ℝ), mul_assoc] at hsq
  exact (mul_le_mul_iff_right₀ hφ).mp hsq

lemma moving_win_energy {ι : Type*} (I : Finset ι) (s : ι → Finset ℕ) (w : ℕ → ℝ)
    (a : ι → ZMod m) (ha : ∀ i ∈ I, IsUnit (a i)) (B : ℝ)
    (hB : ∀ χ : DirichletCharacter ℂ m, ∑ i ∈ I, ‖twistedWin (s i) w χ‖ ^ 2 ≤ B) :
    ∑ i ∈ I, (winErr (s i) w (a i)) ^ 2 ≤ B := by
  have hφ : 0 < (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos m)
  apply (mul_le_mul_iff_right₀ hφ).mp
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i hi => winErr_sq (s i) w (a i) (ha i hi))).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (fun χ _ => hB χ)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m]

end
end Q27
