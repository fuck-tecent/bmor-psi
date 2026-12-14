import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.PhaseDefs

open Finset
noncomputable section
namespace Slope

/-- One complete residue system, centred at zero. -/
def fullFreq (m : ℕ) : Finset ℤ :=
  Ico (-((m / 2 : ℕ) : ℤ)) ((m : ℤ) - ((m / 2 : ℕ) : ℤ))

private theorem sum_full (m : ℕ) [NeZero m] (f : ZMod m → ℂ) :
    ∑ h ∈ fullFreq m, f h = ∑ h : ZMod m, f h := by
  have hinj : Set.InjOn (fun h : ℤ => (h : ZMod m)) (fullFreq m) := by
    intro h hh k hk he
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hh
    obtain ⟨k₁,k₂⟩ := mem_Ico.mp hk
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub h k m).mp he
    have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    omega
  have hi : (fullFreq m).image (fun h : ℤ => (h : ZMod m)) = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_image_iff.mpr hinj, card_univ, ZMod.card, fullFreq, Int.card_Ico]
    omega
  rw [← hi, sum_image hinj]

private theorem prod_phase (m : ℕ) [NeZero m] (h : ℤ) (i j r : ℕ) :
    e (-(h : ℝ) * i / m) * e (-(h : ℝ) * j / m) * e ((h : ℝ) * r / m) =
    ZMod.stdAddChar ((h : ZMod m) * ((r : ZMod m) - ((i+j : ℕ) : ZMod m))) := by
  have hc : (h : ZMod m) * ((r : ZMod m) - ((i+j : ℕ) : ZMod m)) =
      ((h * ((r : ℤ) - ↑(i+j)) : ℤ) : ZMod m) := by push_cast; rfl
  rw [hc, ZMod.stdAddChar_coe]
  unfold e
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_sum (m : ℕ) [NeZero m] (r i j : ℕ) :
    (∑ h ∈ fullFreq m,
      e (-(h : ℝ) * i / m) * e (-(h : ℝ) * j / m) * e ((h : ℝ) * r / m)) =
      hit m r (i+j) * (m : ℂ) := by
  simp_rw [prod_phase]
  rw [sum_full m (fun h => ZMod.stdAddChar (h * ((r : ZMod m) - ((i+j : ℕ) : ZMod m)))),
    AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar m), ZMod.card]
  have he : (r : ZMod m) - ((i+j : ℕ) : ZMod m) = 0 ↔ Nat.ModEq m (i+j) r := by
    rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff]
    exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  simp only [he, hit]
  split <;> simp

theorem tri_fourier (D m r : ℕ) (hD : 0 < D) (hm : 0 < m) :
    tri D (hit m r) = ∑ h ∈ fullFreq m, wave D m h * e ((h : ℝ)*r/m) := by
  have : NeZero m := ⟨hm.ne'⟩
  symm
  unfold wave
  simp_rw [div_mul_eq_mul_div, sq, sum_mul, mul_sum, sum_mul]
  rw [← sum_div, sum_comm]
  simp_rw [sum_comm (s := fullFreq m) (t := range D), phase_sum, ← sum_mul]
  unfold tri
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hdc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  field_simp

theorem wave_zero (D m : ℕ) (hD : 0 < D) (hm : 0 < m) :
    wave D m 0 = (D : ℂ) / m := by
  have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hdc : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  simp [wave, e]
  field_simp

theorem wave_norm (D m : ℕ) (h : ℤ) (hD : 0 < D) (hm : 0 < m) :
    ‖wave D m h‖ ≤ (D : ℝ) / m := by
  have he (x : ℝ) : ‖e x‖ = 1 := by simp [e, Complex.norm_exp]
  have hb : ‖∑ i ∈ range D, e (-(h : ℝ) * i / m)‖ ≤ (D : ℝ) := by
    apply (norm_sum_le _ _).trans
    simp [he]
  rw [wave, norm_div, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hb 2)
    (by positivity : 0 ≤ (D : ℝ) * m)).trans ?_
  apply le_of_eq
  field_simp

end Slope
end
