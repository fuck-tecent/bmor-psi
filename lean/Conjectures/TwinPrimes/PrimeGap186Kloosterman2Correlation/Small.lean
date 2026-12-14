import Conjectures.TwinPrimes.PrimeGap186Kloosterman2Correlation.Correlation

open Finset
open scoped ComplexConjugate
namespace Prime186Sharp
open Dwork.FKM Dwork.Tau
variable {p : ℕ} [Fact p.Prime]

theorem secondMoment (p : ℕ) [Fact p.Prime] :
    ∑ x : ZMod p, ‖kl x‖^2 ≤ (p : ℝ)^2 := by
  have hf (x : ZMod p) :
      kl x * kl x = ∑ u : (ZMod p)ˣ,
        phase (u : ZMod p) * (kl x * phase (x * (u : ZMod p)⁻¹)) := by
    conv => lhs; arg 2; unfold kl
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [phase_add, div_eq_mul_inv]
    ring
  have hi (u : (ZMod p)ˣ) :
      (∑ x : ZMod p, phase (u : ZMod p) * (kl x * phase (x * (u : ZMod p)⁻¹))) = p := by
    rw [← mul_sum, kl_fourier (inv_ne_zero u.ne_zero), mul_left_comm, ← phase_add]
    rw [div_inv_eq_mul, neg_one_mul, add_neg_cancel, phase_zero, mul_one]
  have he : (∑ x : ZMod p, ‖kl x‖^2 : ℝ) =
      (Fintype.card (ZMod p)ˣ : ℝ) * (p : ℝ) := by
    apply Complex.ofReal_injective
    have h (x : ZMod p) : (‖kl x‖ : ℂ)^2 = kl x * kl x := by
      rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, conj_kl]
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, h, hf]
    rw [sum_comm]
    simp only [hi, sum_const, card_univ, nsmul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_natCast]
  rw [he, sq]
  have hh := Fintype.card_le_of_injective (Units.val : (ZMod p)ˣ → ZMod p) Units.val_injective
  rw [ZMod.card] at hh
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hh) (Nat.cast_nonneg _)

theorem small {A B : ZMod p} (hA : A ≠ 0) (hB : B ≠ 0) (hp : p ≤ 64) :
    ‖∑ t : ZMod p, if t ≠ 0 ∧ t ≠ -1 then kl (A/t) * kl (B/(t+1)) else 0‖ ≤
      8 * (p : ℝ) * Real.sqrt p := by
  have h (c : ZMod p) (hc : c ≠ 0) (s : ZMod p) :
      ∑ t : ZMod p, ‖kl (c/(t+s))‖^2 ≤ (p:ℝ)^2 := by
    refine le_trans (le_of_eq ?_) (secondMoment p)
    refine Fintype.sum_equiv (((Equiv.addRight s).trans (Equiv.inv (ZMod p))).trans
      (Equiv.mulLeft₀ c hc)) _ _ fun t => ?_
    simp only [Equiv.trans_apply, Equiv.inv_apply,
      Equiv.mulLeft₀_apply, div_eq_mul_inv]
    rfl
  have ha := h A hA 0
  simp only [add_zero] at ha
  refine le_trans (norm_sum_le _ _) ?_
  calc
    _ ≤ ∑ t : ZMod p, (‖kl (A/t)‖^2 + ‖kl (B/(t+1))‖^2) / 2 := by
      refine sum_le_sum fun t _ => ?_
      split
      · rw [norm_mul]
        nlinarith [sq_nonneg (‖kl (A/t)‖ - ‖kl (B/(t+1))‖)]
      · rw [norm_zero]
        positivity
    _ ≤ (p:ℝ)^2 := by
      rw [← sum_div, sum_add_distrib]
      linarith [h B hB 1]
    _ ≤ 8 * (p : ℝ) * Real.sqrt p := by
      have hh : Real.sqrt (p : ℝ) ≤ 8 :=
        (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num; exact_mod_cast hp⟩)
      have h0 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
      rw [sq, mul_comm 8, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith [Real.sqrt_nonneg (p:ℝ)])
        (Nat.cast_nonneg _)
end Prime186Sharp
