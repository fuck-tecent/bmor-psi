import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.C1.MinContr.Lat

/-! H-C1, MinContrShift: counting positions in one slope window, forked from
`ChowlaRMC.wgood_full_card` and `ChowlaRMC.wgood_line_card`
(Conjectures.Goldbach.ChowlaRelativeMomentContraction).  In the target fork the box of radius
`520 D Y + 20` bounds these counts; at the shift the box is large, but the major-arc kernel
vanishes unless the determinant is `≤ 10 D Y`, which keeps the positions in one slope window
(Lat.lean), where the lattice argument applies with the constant `10 ^ 14`. -/

namespace KcThm26.CM.KSC

noncomputable section

open ChowlaRUON ChowlaRMC KcThm26.CM Classical

theorem tau_lower {W : Finset Point} {s r : ℝ} (hW : PosOK W s r) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    {w : Point} (hw : w ∈ W) : 1 / 16 ≤ tau r w := by
  obtain ⟨-, h1, h2⟩ := hW w hw
  have hs0 : 0 < s := by linarith [hs.1]
  have hτ0 : 0 < tau r w := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hs0.le hc]
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
  nlinarith [mul_le_mul_of_nonneg_right hs.2 hτ0.le]

/-- The slope difference is at most `256` times the determinant. -/
theorem slope_close {W : Finset Point} {s r : ℝ} (hW : PosOK W s r) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    {w z : Point} (hw : w ∈ W) (hz : z ∈ W) :
    |slope r w - slope r z| ≤ 256 * |((det w z : ℤ) : ℝ)| := by
  have h1 := tau_lower hW hs hw
  have h2 := tau_lower hW hs hz
  have hw0 : tau r w ≠ 0 := by linarith
  have hz0 : tau r z ≠ 0 := by linarith
  have hpp : 1 / 256 ≤ tau r w * tau r z := by nlinarith
  have hpos : 0 < tau r w * tau r z := by linarith
  have e : slope r w - slope r z = -((det w z : ℤ) : ℝ) / (tau r w * tau r z) := by
    unfold slope
    rw [div_sub_div _ _ hw0 hz0]
    congr 1
    unfold tau det
    push_cast
    ring
  rw [e, abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos]
  have := abs_nonneg ((det w z : ℤ) : ℝ)
  nlinarith

/-- Count of a slope window (forked from `ChowlaRMC.wgood_full_card`). -/
theorem wg_band_card {W : Finset Point} {Y D d : ℕ} {s r : ℝ} {v : Point}
    (hW : PosOK W s r) (hY : 1 ≤ Y) (hD : 1 ≤ D) (hDd : D ≤ d) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    (hv : Int.gcd v.1 v.2 = 1) (S : Finset Point) (hS : S ⊆ wgS W Y d r v)
    (hband : ∀ w ∈ S, ∀ z ∈ S, |slope r w - slope r z| ≤ 8192 * (D : ℝ) * (Y : ℝ)) :
    (S.card : ℝ) ≤ 10 ^ 14 * (Y : ℝ) := by
  obtain he | ⟨z₀, hz₀⟩ := S.eq_empty_or_nonempty
  · simp [he]
  obtain ⟨hdio, hinj, hregion, _⟩ := band_coords hW hY hD hDd hs hv S hS hband hz₀
  obtain ⟨a, b, c, e, hmat, A, B, hA, hB, hAB, hrect⟩ := lattice_boxK Y hY _ hdio
  let f₀ (z : Point) : Point := (a * z.1 + b * z.2, c * z.1 + e * z.2)
  let f := f₀ ∘ kap z₀ d
  have hi : Set.InjOn f (S : Set Point) := (LATOP_unimod_injective hmat).comp_injOn hinj
  have hm : Set.MapsTo f (S : Set Point)
      ((Finset.Icc (-(A : ℤ)) A ×ˢ Finset.Icc (-(B : ℤ)) B : Finset Point) : Set Point) := by
    intro z hz
    obtain ⟨h₁, h₂, h₃⟩ := hregion z hz
    have hboxed := hrect _ _ h₁ h₂ h₃
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp hboxed.1),
      Finset.mem_Icc.mpr (abs_le.mp hboxed.2)⟩
  have hc := Finset.card_le_card_of_injOn f hm hi
  rw [Finset.card_product, Int.card_Icc, Int.card_Icc] at hc
  have hend (n : ℕ) : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [hend, hend] at hc
  have hc' : (S.card : ℝ) ≤ (2 * (A : ℝ) + 1) * (2 * (B : ℝ) + 1) := by exact_mod_cast hc
  have hy : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have ha' : (Y : ℝ) ^ ((1 : ℝ) / 2) ≤ Y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (1 : ℝ) / 2 ≤ 1)
  have hb' : (Y : ℝ) ^ ((4 : ℝ) / 5) ≤ Y := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hy (by norm_num : (4 : ℝ) / 5 ≤ 1)
  nlinarith only [hc', hA, hB, hAB, ha', hb', hy]

/-- Count of a slope window on a line modulo `p` (forked from `ChowlaRMC.wgood_line_card`). -/
theorem wg_line_card {W : Finset Point} {Y D d p : ℕ} [Fact p.Prime] {s r : ℝ} {v : Point}
    (hW : PosOK W s r) (hY : 1 ≤ Y) (hD : 1 ≤ D) (hDd : D ≤ d) (hs : s ∈ Set.Icc (1 : ℝ) 16)
    (hv : Int.gcd v.1 v.2 = 1) (hpd : ¬ p ∣ d)
    (S : Finset Point) (hS : S ⊆ wgS W Y d r v)
    (hband : ∀ w ∈ S, ∀ z ∈ S, |slope r w - slope r z| ≤ 8192 * (D : ℝ) * (Y : ℝ))
    (hline : ∀ x ∈ S, ∀ y ∈ S, (p : ℤ) ∣ det x y) :
    (S.card : ℝ) ≤ 10 ^ 14 * ((Y : ℝ) / p + (Y : ℝ) ^ ((4 : ℝ) / 5)) := by
  obtain hEmpty | ⟨zs, hzs⟩ := S.eq_empty_or_nonempty
  · subst S
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity
  obtain ⟨hdio, hinj, hregion, hdet⟩ := band_coords hW hY hD hDd hs hv S hS hband hzs
  obtain ⟨a, b, c, e, hmat, A, B, hA, hB, hAB, hrect⟩ := lattice_boxK Y hY _ hdio
  let f₀ (z : Point) : Point := (a * z.1 + b * z.2, c * z.1 + e * z.2)
  let f := f₀ ∘ kap zs d
  have hfi : Set.InjOn f (S : Set Point) := (LATOP_unimod_injective hmat).comp_injOn hinj
  have hbox : ∀ z ∈ S.image f, |z.1| ≤ (A : ℤ) ∧ |z.2| ≤ (B : ℤ) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h₁, h₂, h₃⟩ := hregion w hw
    exact hrect _ _ h₁ h₂ h₃
  have hfl : ∀ x ∈ S.image f, ∀ y ∈ S.image f, (p : ℤ) ∣ det x y := by
    intro x hx y hy
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    have hfdet (u t : Point) : det (f₀ u) (f₀ t) = det u t := by
      unfold f₀ det
      dsimp only
      linear_combination (u.1 * t.2 - u.2 * t.1) * hmat
    have hdw := (mem_wgS (hS hw)).2.1
    have hdz := (mem_wgS (hS hz)).2.1
    have hdvd : (d : ℤ) ∣ det w z := dvd_det_of_primitive hv hdw hdz
    have heq : det (f w) (f z) * (d : ℤ) = - det w z := by
      change det (f₀ _) (f₀ _) * _ = _
      rw [hfdet, ← show (- det w z) / (d : ℤ) = det (kap zs d w) (kap zs d z) from
        hdet w hw z hz]
      exact Int.ediv_mul_cancel (dvd_neg.mpr hdvd)
    have hmod := congrArg (fun n : ℤ => (n : ZMod p)) heq
    have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hline w hw z hz)
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_neg, hzero, neg_zero] at hmod
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      ((mul_eq_zero.mp hmod).resolve_right (fun h => hpd ((ZMod.natCast_eq_zero_iff d p).mp h)))
  have h := line_box_card (S.image f) hbox hfl
  rw [Finset.card_image_of_injOn hfi] at h
  have hy : (1 : ℝ) ≤ Y := by exact_mod_cast hY
  have h₁ : (Y : ℝ) ^ ((1 : ℝ) / 2) ≤ (Y : ℝ) ^ ((4 : ℝ) / 5) :=
    Real.rpow_le_rpow_of_exponent_le hy (by norm_num)
  have h₂ : 1 ≤ (Y : ℝ) ^ ((4 : ℝ) / 5) := Real.one_le_rpow hy (by norm_num)
  have h₃ : (A : ℝ) * B / p ≤ 10 ^ 13 * (Y : ℝ) / p :=
    div_le_div_of_nonneg_right hAB (Nat.cast_nonneg _)
  have h₄ := mul_le_mul_of_nonneg_left h₁ (by norm_num : (0 : ℝ) ≤ 10 ^ 13)
  have h₅ : 0 ≤ (Y : ℝ) / p := by positivity
  simp only [div_eq_mul_inv, mul_assoc] at h h₃ h₅ ⊢
  linarith only [h, hA, hB, h₃, h₄, h₅, h₂]

end

end KcThm26.CM.KSC
