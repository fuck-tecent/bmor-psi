import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.PhaseDefs

/-! A geometric sum estimate for the triangular weight and its two-sided tail. -/

open Finset
noncomputable section
namespace Slope

private lemma wave_gap {x : ℝ} (hx : 2 * |x| ≤ 1) : 2 * |x| ≤ ‖e x - 1‖ := by
  have ht : |Real.pi * x| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    nlinarith [Real.pi_pos]
  have hs := Real.mul_abs_le_abs_sin ht
  rw [abs_mul, abs_of_pos Real.pi_pos,
    show 2 / Real.pi * (Real.pi * |x|) = 2 * |x| by
      field_simp] at hs
  unfold e
  rw [show 2 * (Real.pi : ℂ) * Complex.I * x =
      Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    show 2 * Real.pi * x / 2 = Real.pi * x by ring,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg (Real.sin (Real.pi * x))]

private lemma wave_sum (D : ℕ) {x : ℝ} (hx : 2 * |x| ≤ 1) :
    ‖∑ i ∈ range D, e x ^ i‖ * |x| ≤ 1 := by
  have he : ‖e x‖ = 1 := by simp [e, Complex.norm_exp]
  have h : ‖∑ i ∈ range D, e x ^ i‖ * (2 * |x|) ≤ 2 := by
    calc
      _ ≤ ‖∑ i ∈ range D, e x ^ i‖ * ‖e x - 1‖ :=
        mul_le_mul_of_nonneg_left (wave_gap hx) (norm_nonneg _)
      _ = ‖e x ^ D - 1‖ := by rw [← norm_mul, geom_sum_mul]
      _ ≤ ‖e x ^ D‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, he, one_pow, norm_one]; norm_num
  linarith

theorem wave_decay (D m : ℕ) (h : ℤ) (hD : 0 < D) (hm : 0 < m) (hh : h ≠ 0)
    (hsmall : 2 * |h| ≤ (m:ℤ)) :
    ‖wave D m h‖ ≤ (m:ℝ) / ((D:ℝ) * (h:ℝ)^2) := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hh' : (h:ℝ) ≠ 0 := by exact_mod_cast hh
  have hs : 2 * |(h:ℝ)| ≤ m := by exact_mod_cast hsmall
  have hx : 2 * |-(h:ℝ) / m| ≤ 1 := by
    rw [abs_div, abs_neg, abs_of_pos hm', ← mul_div_assoc, div_le_iff₀ hm', one_mul]
    exact hs
  have hw := wave_sum D hx
  rw [abs_div, abs_neg, abs_of_pos hm', ← mul_div_assoc, div_le_iff₀ hm', one_mul] at hw
  have hp (i : ℕ) : e (-(h:ℝ) * i / m) = e (-(h:ℝ) / m) ^ i := by
    unfold e
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  unfold wave
  simp_rw [hp]
  rw [norm_div, norm_pow, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
  have hw' := pow_le_pow_left₀ (by positivity) hw 2
  rw [mul_pow, sq_abs] at hw'
  have hsq : 0 < (h : ℝ)^2 := sq_pos_of_ne_zero hh'
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg (α := ℝ) D)]

private lemma wave_telescope (D m H : ℕ) (hH : 0 < H) :
    ∑ i ∈ Ico H (max H m), (m:ℝ) / ((D:ℝ) * ((i:ℝ)+1)^2) ≤
      (m:ℝ) / ((D:ℝ)*H) := by
  let f : ℕ → ℝ := fun i => -((m:ℝ) / D) * (1 / (i:ℝ))
  calc
    _ ≤ ∑ i ∈ Ico H (max H m), (f (i+1) - f i) := by
      refine sum_le_sum fun i hi => ?_
      have hi' : 0 < (i:ℝ) := by exact_mod_cast hH.trans_le (mem_Ico.mp hi).1
      have h : 1 / ((i:ℝ)+1)^2 ≤ 1 / (i:ℝ) - 1 / ((i:ℝ)+1) := by
        field_simp
        linarith
      dsimp [f]
      push_cast
      rw [← div_div]
      convert mul_le_mul_of_nonneg_left h (show 0 ≤ (m:ℝ) / D by positivity) using 1 <;> ring
    _ = f (max H m) - f H := sum_Ico_sub f (le_max_left _ _)
    _ ≤ (m:ℝ) / ((D:ℝ)*H) := by
      have h : f (max H m) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by exact neg_nonpos.mpr (by positivity)) (by positivity)
      rw [sub_eq_add_neg, show -f H = (m:ℝ) / ((D:ℝ)*H) by dsimp [f]; ring]
      exact add_le_of_nonpos_left h

private lemma wave_half (D m H : ℕ) (F : Finset ℤ)
    (hD : 0 < D) (hm : 0 < m) (hH : 0 < H)
    (hF : ∀ h ∈ F, (H:ℤ) < |h| ∧ 2 * |h| ≤ (m:ℤ))
    (hinj : Set.InjOn Int.natAbs (F : Set ℤ)) :
    ∑ h ∈ F, ‖wave D m h‖ ≤ (m:ℝ) / ((D:ℝ)*H) := by
  let idx : ℤ → ℕ := fun h => h.natAbs - 1
  have hslot (h : ℤ) (hh : h ∈ F) : H < h.natAbs ∧ h.natAbs ≤ m := by
    have h' := hF h hh
    rw [← Int.natCast_natAbs] at h'
    omega
  have hidx : Set.InjOn idx (F : Set ℤ) := by
    intro x hx y hy heq
    apply hinj hx hy
    have h₁ := hslot x hx
    have h₂ := hslot y hy
    change x.natAbs - 1 = y.natAbs - 1 at heq
    omega
  have hsub : F.image idx ⊆ Ico H (max H m) := by
    intro i hi
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hi
    have h := hslot x hx
    rw [mem_Ico]
    dsimp [idx]
    omega
  calc
    _ ≤ ∑ i ∈ F.image idx, (m:ℝ) / ((D:ℝ) * ((i:ℝ)+1)^2) := by
      rw [sum_image hidx]
      refine sum_le_sum fun h hh => ?_
      have h' := hslot h hh
      have ha : ((idx h:ℝ)+1) = |(h:ℝ)| := by
        rw [← Nat.cast_add_one, show idx h + 1 = h.natAbs by dsimp [idx]; omega]
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      rw [ha, sq_abs]
      exact wave_decay D m h hD hm (by omega) (hF h hh).2
    _ ≤ ∑ i ∈ Ico H (max H m), (m:ℝ) / ((D:ℝ) * ((i:ℝ)+1)^2) :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ _ := wave_telescope D m H hH

theorem wave_tail (D m H : ℕ) (F : Finset ℤ)
    (hD : 0 < D) (hm : 0 < m) (hH : 0 < H)
    (hF : ∀ h ∈ F, (H:ℤ) < |h| ∧ 2 * |h| ≤ (m:ℤ)) :
    ∑ h ∈ F, ‖wave D m h‖ ≤ 2 * m / ((D:ℝ)*H) := by
  rw [← sum_filter_add_sum_filter_not F (fun h => 0 ≤ h),
    show 2 * (m:ℝ) / ((D:ℝ)*H) = m / ((D:ℝ)*H) + m / ((D:ℝ)*H) by ring]
  apply add_le_add
  · refine wave_half D m H _ hD hm hH (fun h hh => hF h (mem_filter.mp hh).1) ?_
    intro x hx y hy heq
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    omega
  · refine wave_half D m H _ hD hm hH (fun h hh => hF h (mem_filter.mp hh).1) ?_
    intro x hx y hy heq
    have h₁ := (mem_filter.mp hx).2
    have h₂ := (mem_filter.mp hy).2
    omega

end Slope
end
