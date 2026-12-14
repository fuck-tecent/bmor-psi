import Conjectures.Goldbach.Ogp02GowersShort.Band

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

theorem last_half {g : ℕ → ℂ} (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1) {y Z : ℕ} (hz : Z = y / 2) :
    ‖∑ n ∈ Ioc Z y, g n‖ ≤ ‖∑ n ∈ Ioc Z (2 * Z), g n‖ + 1 := by
  rcases (show y = 2 * Z ∨ y = 2 * Z + 1 by omega) with h | h
  · rw [h]; linarith
  · rw [h, sum_Ioc_succ_top (by omega : Z ≤ 2 * Z)]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (hg _ (by omega)))

/- Maximize a penalized initial sum and compare with the sum at half the length. -/
theorem find_interval {g : ℕ → ℂ} (hg : ∀ n, 0 < n → ‖g n‖ ≤ 1)
    {D : ℝ} {X : ℕ} (hd : 128 ≤ D) (hl : D ^ 50 ≤ Real.log X)
    (hh : (X : ℝ) / D ≤ ‖∑ n ∈ Ioc 0 X, g n‖) :
    ∃ Z : ℕ, 1 ≤ Z ∧ 2 * Z ≤ X ∧ (X : ℝ) / D ^ 4 ≤ ‖∑ n ∈ Ioc Z (2 * Z), g n‖ := by
  have h0 : 0 < D := by linarith
  have hX : 16 * D ^ 2 ≤ (X : ℝ) := by
    linarith [reserve hd (by decide : (2 : ℕ) < 50), Real.log_le_self (Nat.cast_nonneg (α := ℝ) X),
      sq_nonneg D]
  let S := fun t => ∑ n ∈ Ioc 0 t, g n
  obtain ⟨y, hy, hmax⟩ := exists_max_image (Icc 0 X) (fun t => 2 * D * ‖S t‖ - (t : ℝ))
    ⟨X, mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩⟩
  have hys : ‖S y‖ ≤ (y : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    have hv := sum_le_card_nsmul (Ioc 0 y) (fun n => ‖g n‖) 1
      (fun n hn => hg n (mem_Ioc.mp hn).1)
    simpa only [Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul, mul_one] using hv
  have hxy : (X : ℝ) ≤ 2 * D * y := by
    have hmx := hmax X (mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩)
    change (X : ℝ) / D ≤ ‖S X‖ at hh
    have hw := (div_le_iff₀ h0).mp hh
    linarith [mul_le_mul_of_nonneg_left hys (by positivity : 0 ≤ 2 * D), Nat.cast_nonneg (α := ℝ) y]
  let Z := y / 2
  have hy2 : 2 ≤ y := by
    by_contra! hy'
    have h : (y : ℝ) ≤ 1 := by exact_mod_cast (show y ≤ 1 by omega)
    nlinarith
  have hyX := (mem_Icc.mp hy).2
  have hz : 2 * Z ≤ y := by unfold Z; omega
  refine ⟨Z, (by unfold Z; omega), hz.trans hyX, ?_⟩
  have hmy := hmax Z (mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  have hsplit : S y = S Z + ∑ n ∈ Ioc Z y, g n :=
    (sum_Ioc_consecutive g (Nat.zero_le _) (by omega : Z ≤ y)).symm
  have hdif : (y : ℝ) ≤ 4 * D * (‖∑ n ∈ Ioc Z (2 * Z), g n‖ + 1) := by
    have hnorm : ‖S y‖ ≤ ‖S Z‖ + (‖∑ n ∈ Ioc Z (2 * Z), g n‖ + 1) := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add le_rfl (last_half hg rfl))
    linarith only [hmy, mul_le_mul_of_nonneg_left hnorm h0.le,
      (show 2 * (Z : ℝ) ≤ y by exact_mod_cast hz)]
  have hlarge : (X : ℝ) / (8 * D ^ 2) ≤ ‖∑ n ∈ Ioc Z (2 * Z), g n‖ + 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hxy, mul_le_mul_of_nonneg_left hdif h0.le]
  have hsmall := (one_le_div (by positivity : 0 < 16 * D ^ 2)).mpr hX
  have hnum : (X : ℝ) / D ^ 4 ≤ (X : ℝ) / (16 * D ^ 2) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith [reserve hd (by decide : (2 : ℕ) < 4), sq_nonneg D])
  rw [show (X : ℝ) / (8 * D ^ 2) = 2 * ((X : ℝ) / (16 * D ^ 2)) by ring] at hlarge
  linarith only [hsmall, hnum, hlarge]

end OGPWindow.High
