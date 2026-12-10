import Conjectures.Goldbach.KcOmegaSlicePoissonTv.WideSieve
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.BeyondPbCltSliceMainPeak

-- Adapted from KcOmegaBeyondPbClt.SliceMainPeak by whyself.
namespace KcWide

open KcBeyondPbClt Real Filter Finset
open scoped BigOperators Classical

lemma wide_peak (b : ℤ) (hb : b ≠ 0) (hbe : Even b)
    (Hc : ℝ) (hHc : 0 ≤ Hc) (M0 : ℝ) (hM0 : 0 < M0) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x0 : ℕ, 16 ≤ x0 ∧ ∀ x : ℕ, x0 ≤ x → ∀ h i : ℕ,
      1 ≤ h → (h : ℝ) ≤ Hc * Real.log (Real.log (x : ℝ)) →
      |(i : ℝ) - (KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))| ≤
        M0 * Real.sqrt ((KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))) →
      |(sliceCount b h i x : ℝ) - sliceMain b h i x| ≤ δ * sliceMain b h i x := by
  set P : ℕ := KcSatheShift.Pb b with hPdef
  have hP3 : 3 ≤ P := by have := Pb_gt_two hb hbe; omega
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (Pb_prime hb).pos
  set δ1 : ℝ := min (δ / 3) 1 with hδ1def
  have hδ1 : 0 < δ1 := lt_min (by positivity) one_pos
  set θ : ℝ := min (δ / 4) (1 / 2) with hθdef
  have hθ : 0 < θ := lt_min (by positivity) (by norm_num)
  have hθ12 : θ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨x1, hx1⟩ := wide_slicePset_asymp b hb hbe Hc hHc δ1 hδ1
  obtain ⟨x2, hx2_16, hx2⟩ := main_term_approx hb hbe hM0 hθ hθ12
  obtain ⟨x3, hx3⟩ := KcSatheShift.ev_log2_ge (max 4 (4 * M0 ^ 2 * (P : ℝ) + 1))
  refine ⟨max (max x1 x2) (max x3 16), le_trans (le_max_right x3 16) (le_max_right _ _), ?_⟩
  intro x hx h i hh1 hh_le hi_box
  have hx1' : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2' : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3' : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx16 : 16 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  set L2 : ℝ := Real.log (Real.log (x : ℝ)) with hL2def
  have hL2_big : max 4 (4 * M0 ^ 2 * (P : ℝ) + 1) ≤ L2 := hx3 x hx3'
  have hL2_4 : 4 ≤ L2 := le_trans (le_max_left _ _) hL2_big
  have hL2_M0 : 4 * M0 ^ 2 * (P : ℝ) ≤ L2 := by
    have := le_trans (le_max_right _ _) hL2_big; linarith only [this]
  have hL2pos : 0 < L2 := by linarith only [hL2_4]
  have hM0_half : M0 * Real.sqrt ((P : ℝ) * L2) ≤ L2 / 2 := by
    have hsq : (M0 * Real.sqrt ((P : ℝ) * L2)) ^ 2 ≤ (L2 / 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have h1 : 4 * M0 ^ 2 * (P : ℝ) * L2 ≤ L2 * L2 := mul_le_mul_of_nonneg_right hL2_M0 hL2pos.le
      have e1 : M0 ^ 2 * ((P : ℝ) * L2) = (4 * M0 ^ 2 * (P : ℝ) * L2) / 4 := by ring
      have e2 : (L2 / 2) ^ 2 = L2 * L2 / 4 := by ring
      linarith only [h1, e1, e2]
    have h1 := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)] at h1
    exact h1
  have hi_lo : ((P : ℝ) / 2) * L2 ≤ (i : ℝ) := by
    have h1 := (abs_le.mp hi_box).1
    have hP3R : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP3
    nlinarith only [h1, hM0_half, hP3R, hL2pos]
  have hi1 : 1 ≤ i := by
    have hP3R : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP3
    have : (1 : ℝ) ≤ (i : ℝ) := by nlinarith only [hi_lo, hP3R, hL2_4]
    exact_mod_cast this
  have hi_hi : (i : ℝ) ≤ MainPeak.R_of b * L2 := by
    have h1 := (abs_le.mp hi_box).2
    unfold MainPeak.R_of
    linarith only [h1, hM0_half]
  have hbox : WideBox b Hc x h i := ⟨hh1, hi1, hh_le, hi_lo, hi_hi⟩
  have hS1 := hx1 x hx1' h i hbox
  have hS2 := hx2 x hx2' h i hi_box
  set M_app : ℝ := KcSatheShift.Afun false (bShift b) ((i : ℝ) / KcSatheShift.mb (bShift b) x) *
      (KcSatheShift.Hstar (bShift b) x i / (P : ℝ) ^ h) with hMapp
  set M_ref : ℝ := sliceMain b h i x with hMref
  have hMref_pos : 0 < M_ref := sliceMain_pos hb hbe hx16
  have hMapp_le : M_app ≤ (3 / 2) * M_ref := by
    have h1 := (abs_le.mp hS2).2
    have h2 : θ * M_ref ≤ (1 / 2) * M_ref := mul_le_mul_of_nonneg_right hθ12 hMref_pos.le
    linarith only [h1, h2]
  have hδ1_le : δ1 ≤ δ / 3 := min_le_left _ _
  have hθ_le : θ ≤ δ / 4 := min_le_left _ _
  have hS1' : |(sliceCount b h i x : ℝ) - M_app| ≤ (δ / 2) * M_ref := by
    rw [sliceCount_eq_card_slicePset hb h i x]
    have hMapp_nn : 0 ≤ M_app := by
      have h1 := (abs_le.mp hS2).1
      have h2 : θ * M_ref ≤ (1 / 2) * M_ref := mul_le_mul_of_nonneg_right hθ12 hMref_pos.le
      linarith only [h1, h2, hMref_pos]
    calc |((MainPeak.slicePset b h i x).card : ℝ) - M_app|
        ≤ δ1 * M_app := hS1
      _ ≤ (δ / 3) * ((3 / 2) * M_ref) := mul_le_mul hδ1_le hMapp_le hMapp_nn (by positivity)
      _ = (δ / 2) * M_ref := by ring
  have htri : |(sliceCount b h i x : ℝ) - M_ref| ≤
      |(sliceCount b h i x : ℝ) - M_app| + |M_app - M_ref| := by
    have h1 : (sliceCount b h i x : ℝ) - M_ref =
        ((sliceCount b h i x : ℝ) - M_app) + (M_app - M_ref) := by ring
    rw [h1]; exact abs_add_le _ _
  have hS2' : |M_app - M_ref| ≤ (δ / 4) * M_ref :=
    hS2.trans (mul_le_mul_of_nonneg_right hθ_le hMref_pos.le)
  have hδ_pos : 0 ≤ (δ / 4) * M_ref := by positivity
  linarith only [htri, hS1', hS2', hδ_pos]

end KcWide
