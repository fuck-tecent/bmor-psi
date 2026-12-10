import Mathlib
import Conjectures.Goldbach.KcOmegaBeyondPb.SlicePeakSieve
import Conjectures.Goldbach.KcOmegaBeyondPb.BadSliceTail
import Conjectures.Goldbach.KcOmegaBeyondPb.EulerRegimes

/-!
# Theorem 1.14 (`Conjectures.Goldbach.KcOmegaBeyondPb`): Beyond `P_b log log x`

Assembles the full uniform asymptotic for `π_j(x; b)` across `L2 / C ≤ r ≤ C * L2`:
* Subcritical regime `L2 / C ≤ r ≤ (P_b - η₀) * L2`: `KcBeyondPb.regime_subcritical`
  via `KcOmegaSatheShift` and `SrBounds.subcritical_Sr_ratio`.
* Near-critical and supercritical regime `(P_b - η₀) * L2 ≤ r ≤ C * L2`:
  decomposes `pib b (r + 1) x` into exact `P_b^h`-slices, evaluates the peak band
  `1 ≤ h ≤ r, |(r - h) - P_b L2| ≤ 2 η₀ L2` via `SlicePeak.slicePset_asymp_log`
  and `EulerRegimes.main_term_approx_band`, and controls all non-peak slices via
  `BadSliceTail.badSlices_bound`.
-/

namespace KcBeyondPb

noncomputable section

open Finset Real Filter KcBeyondPbClt KcBeyondPb.SlicePeak
open scoped BigOperators Classical

private lemma sliceMain_eq_Fdag_tS {b : ℤ} {x r h : ℕ} (hh : 1 ≤ h) :
    sliceMain b h (r - h) x =
      Fdag b (KcSatheShift.Pb b : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
        tS (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r h := by
  unfold sliceMain tS
  rw [mainCoeff_eq_gP_Fdag, ite_eq_right_iff.mpr (fun h0 => by omega)]
  unfold gP
  ring

private lemma supercritical_good_sum {b : ℤ} (hb : b ≠ 0) (heven : Even b)
    {C ε M_F θ δ_p η₀ : ℝ} (hθ12 : θ ≤ 1 / 2) (hη₀_18 : η₀ ≤ 1 / 8)
    (hθ_le : θ ≤ ε / (16 * (M_F + 1))) (hδp_le : δ_p ≤ ε / (16 * (M_F + 1)))
    (hδp_pos : 0 < δ_p) (hMF_pos : 0 < M_F) (hε : 0 < ε)
    (hFP_pos : 0 < Fdag b (KcSatheShift.Pb b : ℝ)) (hFP_le : Fdag b (KcSatheShift.Pb b : ℝ) ≤ M_F)
    {x r : ℕ} (hx16 : 16 ≤ x) (hL2_4 : 4 ≤ Real.log (Real.log (x : ℝ)))
    (hrhi : (r : ℝ) ≤ C * Real.log (Real.log (x : ℝ)))
    (hpk : ∀ h i : ℕ, InSliceBoxLog b C x h i →
      |((MainPeak.slicePset b h i x).card : ℝ) -
        KcSatheShift.Afun false (b * (KcSatheShift.Pb b : ℤ)) ((i : ℝ) / KcSatheShift.mb (b * (KcSatheShift.Pb b : ℤ)) x) *
          (KcSatheShift.Hstar (b * (KcSatheShift.Pb b : ℤ)) x i / (KcSatheShift.Pb b : ℝ) ^ h)| ≤
        δ_p * (KcSatheShift.Afun false (b * (KcSatheShift.Pb b : ℤ)) ((i : ℝ) / KcSatheShift.mb (b * (KcSatheShift.Pb b : ℤ)) x) *
          (KcSatheShift.Hstar (b * (KcSatheShift.Pb b : ℤ)) x i / (KcSatheShift.Pb b : ℝ) ^ h)))
    (hbd : ∀ h i : ℕ, |(i : ℝ) - (KcSatheShift.Pb b : ℝ) * Real.log (Real.log (x : ℝ))| ≤
      2 * η₀ * Real.log (Real.log (x : ℝ)) →
      |KcSatheShift.Afun false (bShift b) ((i : ℝ) / KcSatheShift.mb (bShift b) x) *
          (KcSatheShift.Hstar (bShift b) x i / (KcSatheShift.Pb b : ℝ) ^ h) -
        sliceMain b h i x| ≤ θ * sliceMain b h i x) :
    |(∑ h ∈ GoodSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ)) -
      Fdag b (KcSatheShift.Pb b : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
        ∑ h ∈ GoodSliceSet b η₀ x r, tS (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r h| ≤
      (ε / 4) * (((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * Sr (KcSatheShift.Pb b) (Real.log (Real.log (x : ℝ))) r) := by
  set P := KcSatheShift.Pb b
  set L2 := Real.log (Real.log (x : ℝ))
  have hP3 : 3 ≤ P := by have := Pb_gt_two hb heven; omega
  have hP3r : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP3
  have hL2pos : 0 < L2 := by linarith only [hL2_4]
  have hcoef : (2 * δ_p + θ) * Fdag b (P : ℝ) ≤ ε / 4 := by
    have h3 : 2 * δ_p + θ ≤ 3 * (ε / (16 * (M_F + 1))) := by linarith only [hδp_le, hθ_le]
    have h4 : (2 * δ_p + θ) * Fdag b (P : ℝ) ≤ 3 * (ε / (16 * (M_F + 1))) * (M_F + 1) :=
      mul_le_mul h3 (by linarith only [hFP_le]) hFP_pos.le (by positivity)
    have h5 : 3 * (ε / (16 * (M_F + 1))) * (M_F + 1) = 3 * ε / 16 := by field_simp
    linarith only [h4, h5, hε]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hper : ∀ h ∈ GoodSliceSet b η₀ x r,
      |(sliceCount b h (r - h) x : ℝ) -
        Fdag b (P : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * tS P L2 r h| ≤
      (ε / 4) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * tS P L2 r h := by
    intro h hh
    obtain ⟨hhrng, hh1, hi_lo, hi_hi⟩ := Finset.mem_filter.mp hh
    have hhr : h ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hhrng)
    have hh_C : (h : ℝ) ≤ C * L2 := le_trans (by exact_mod_cast hhr) hrhi
    have hi1 : 1 ≤ r - h := by
      have : (1 : ℝ) ≤ ((r - h : ℕ) : ℝ) := by nlinarith only [hP3r, hη₀_18, hL2_4, hi_lo]
      exact_mod_cast this
    have hi_box_abs : |((r - h : ℕ) : ℝ) - (P : ℝ) * L2| ≤ 2 * η₀ * L2 :=
      abs_le.mpr ⟨by linarith only [hi_lo], by linarith only [hi_hi]⟩
    have hbox : InSliceBoxLog b C x h (r - h) := by
      refine ⟨hh1, hi1, hh_C, ?_, ?_⟩
      · nlinarith only [hP3r, hη₀_18, hL2_4, hi_lo]
      · unfold KcBeyondPbClt.MainPeak.R_of; nlinarith only [hη₀_18, hL2_4, hi_hi]
    have hasymp := hpk h (r - h) hbox
    have hband := hbd h (r - h) hi_box_abs
    rw [← sliceCount_eq_card_slicePset hb h (r - h) x] at hasymp
    set N : ℝ := (sliceCount b h (r - h) x : ℝ)
    set A_h : ℝ := KcSatheShift.Afun false (bShift b) (((r - h : ℕ) : ℝ) / KcSatheShift.mb (bShift b) x) *
      (KcSatheShift.Hstar (bShift b) x (r - h) / (P : ℝ) ^ h)
    set M_h : ℝ := sliceMain b h (r - h) x
    have hMh_pos : 0 < M_h := sliceMain_pos hb heven hx16
    have hAh_le : A_h ≤ 2 * M_h := by
      have h1 := (abs_le.mp hband).2
      have : θ ≤ 1 := hθ12.trans (by norm_num)
      nlinarith only [h1, this, hMh_pos]
    have htri : |N - M_h| ≤ (2 * δ_p + θ) * M_h := by
      change |N - A_h| ≤ δ_p * A_h at hasymp
      have h1 : |N - M_h| ≤ |N - A_h| + |A_h - M_h| := abs_sub_le N A_h M_h
      have h2 : δ_p * A_h ≤ 2 * δ_p * M_h := by nlinarith only [hδp_pos, hAh_le]
      linarith only [h1, h2, hasymp, hband]
    rw [← sliceMain_eq_Fdag_tS hh1]
    refine htri.trans ?_
    dsimp only [M_h]
    rw [sliceMain_eq_Fdag_tS hh1]
    have hnn : 0 ≤ ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * tS P L2 r h :=
      mul_nonneg (by positivity) (tS_nonneg P hP3 L2 hL2pos.le r h)
    have hmul := mul_le_mul_of_nonneg_right hcoef hnn
    linarith only [hmul,
      show (2 * δ_p + θ) * (Fdag b (P : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * tS P L2 r h) =
        (2 * δ_p + θ) * Fdag b (P : ℝ) * (((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * tS P L2 r h) by ring,
      show ε / 4 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * tS P L2 r h =
        ε / 4 * (((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * tS P L2 r h) by ring]
  calc |∑ h ∈ GoodSliceSet b η₀ x r, ((sliceCount b h (r - h) x : ℝ) -
          Fdag b (P : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * tS P L2 r h)|
      ≤ ∑ h ∈ GoodSliceSet b η₀ x r, |(sliceCount b h (r - h) x : ℝ) -
          Fdag b (P : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * tS P L2 r h| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ h ∈ GoodSliceSet b η₀ x r, (ε / 4) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * tS P L2 r h :=
        Finset.sum_le_sum hper
    _ = (ε / 4) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ∑ h ∈ GoodSliceSet b η₀ x r, tS P L2 r h := by
        rw [← Finset.mul_sum]
    _ ≤ (ε / 4) * (((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * Sr P L2 r) := by
        rw [show (ε / 4) * (((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * Sr P L2 r) =
          (ε / 4) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * Sr P L2 r by ring]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Sr_eq]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun h _ _ => tS_nonneg P hP3 L2 hL2pos.le r h)

private lemma regime_supercritical {b : ℤ} (hb : b ≠ 0) (heven : Even b) {C ε : ℝ}
    (hC : 1 ≤ C) (hε : 0 < ε) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ η₀ ≤ 1 / 4 ∧
    ∃ x₀ : ℕ, 16 ≤ x₀ ∧ ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 ≤ j →
      let L2 : ℝ := Real.log (Real.log (x : ℝ))
      let r : ℕ := j - 1
      ((KcSatheShift.Pb b : ℝ) - η₀) * L2 ≤ (r : ℝ) → (r : ℝ) ≤ C * L2 →
      let α : ℝ := min ((r : ℝ) / L2) (KcSatheShift.Pb b : ℝ)
      |(KcSatheShift.pib b j x : ℝ) -
        Fdag b α * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
          Sr (KcSatheShift.Pb b) L2 r| ≤
        ε * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * Sr (KcSatheShift.Pb b) L2 r := by
  set P := KcSatheShift.Pb b
  have hP3 : 3 ≤ P := by have := Pb_gt_two hb heven; omega
  have hP3r : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP3
  have hPpos : (0 : ℝ) < (P : ℝ) := by linarith
  have hgP_pos : 0 < gP b := gP_pos hb heven
  obtain ⟨_, M_F, L_F, hMF_pos, hLF_pos, hF_bd, hF_lip⟩ := euler_at_props hb heven
  obtain ⟨K_sv, hKsv_pos, hBad⟩ := badSlices_bound b hb heven C hC
  set θ : ℝ := min (1 / 4) (ε / (16 * (M_F + 1)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
  have hθ12 : θ ≤ 1 / 2 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨η_b, hηb_pos, hηb18, hBand⟩ := main_term_approx_band hb heven hθ_pos hθ12
  set η₀ : ℝ := min η_b (min (ε / (8 * (K_sv + 1)))
    (min (ε * (P : ℝ) / (32 * gP b * (M_F + 1))) (ε / (8 * (L_F + 1)))))
  have hη₀_pos : 0 < η₀ :=
    lt_min hηb_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have hη₀_b : η₀ ≤ η_b := min_le_left _ _
  have hη₀_18 : η₀ ≤ 1 / 8 := hη₀_b.trans hηb18
  have hη₀_14 : η₀ ≤ 1 / 4 := hη₀_18.trans (by norm_num)
  refine ⟨η₀, hη₀_pos, hη₀_14, ?_⟩
  set δ_p : ℝ := min (1 / 4) (ε / (16 * (M_F + 1)))
  have hδp_pos : 0 < δ_p := lt_min (by norm_num) (by positivity)
  set ε₁ : ℝ := min (ε / 8) (ε / (8 * (M_F + 1)))
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by positivity)
  obtain ⟨x_pk, hx_pk⟩ := slicePset_asymp_log b hb heven C (by linarith) δ_p hδp_pos
  obtain ⟨x_bd, hxbd16, hx_bd⟩ := hBand η₀ hη₀_pos hη₀_b
  obtain ⟨x_sv, hxsv16, hx_sv⟩ := hBad η₀ hη₀_pos hη₀_14 ε₁ hε₁_pos
  obtain ⟨x_top, hx_top⟩ := eventually_atTop.mp
    ((tendsto_id_div_log_rpow (C * Real.log (P : ℝ) + 2)).eventually_ge_atTop (16 / ε))
  obtain ⟨x_L2, hx_L2⟩ := KcSatheShift.ev_log2_ge 4
  refine ⟨max (max (max x_pk x_bd) (max x_sv x_top)) (max x_L2 16), by omega, ?_⟩
  intro x hx j hj L2 r hrlo hrhi α
  have hx_pk' : x_pk ≤ x := by omega
  have hx_bd' : x_bd ≤ x := by omega
  have hx_sv' : x_sv ≤ x := by omega
  have hx_top' : x_top ≤ x := by omega
  have hx_L2' : x_L2 ≤ x := by omega
  have hx16 : 16 ≤ x := by omega
  have hL2_4 : 4 ≤ L2 := hx_L2 x hx_L2'
  have hL2pos : 0 < L2 := by linarith
  have hL_gt1 : 1 < Real.log (x : ℝ) := by
    have : (1 : ℝ) < Real.exp L2 := Real.one_lt_exp_iff.mpr (by linarith)
    have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    rwa [Real.exp_log hLpos] at this
  have hLpos : 0 < Real.log (x : ℝ) := by linarith
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hSr_nn : 0 ≤ Sr P L2 r := Sr_nonneg P hP3 L2 hL2pos.le r
  set M_tot : ℝ := ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * Sr P L2 r
  have hMtot_nn : 0 ≤ M_tot := mul_nonneg (by positivity) hSr_nn
  have hFP_pos : 0 < Fdag b (P : ℝ) := (hF_bd (P : ℝ) hPpos.le le_rfl).1
  have hFP_le : Fdag b (P : ℝ) ≤ M_F := (hF_bd (P : ℝ) hPpos.le le_rfl).2
  -- 1. Good slices: uniform relative approximation
  have hgood : |(∑ h ∈ GoodSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ)) -
      Fdag b (P : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
        ∑ h ∈ GoodSliceSet b η₀ x r, tS P L2 r h| ≤ (ε / 4) * M_tot :=
    supercritical_good_sum hb heven hθ12 hη₀_18 (min_le_right _ _) (min_le_right _ _)
      hδp_pos hMF_pos hε hFP_pos hFP_le hx16 hL2_4 hrhi (hx_pk x hx_pk') (hx_bd x hx_bd')
  -- 2. Bad slices on both `sliceCount` and `Sr`
  obtain ⟨hbad_cnt, hbad_sr⟩ := hx_sv x hx_sv' r hrlo hrhi
  have hbad_cnt' : ∑ h ∈ BadSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ) ≤ (ε / 4) * M_tot := by
    have h1 : K_sv * η₀ ≤ ε / 8 := by
      have hη1 : η₀ ≤ ε / (8 * (K_sv + 1)) := hη₀_b.trans (le_refl _) |> fun _ =>
        le_trans (min_le_right _ _) (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_left hη1 hKsv_pos.le
      have h3 : K_sv * (ε / (8 * (K_sv + 1))) ≤ ε / 8 := by
        rw [show K_sv * (ε / (8 * (K_sv + 1))) = (K_sv / (K_sv + 1)) * (ε / 8) by field_simp]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      linarith
    have h2 : ε₁ ≤ ε / 8 := min_le_left _ _
    exact hbad_cnt.trans (by
      have := mul_le_mul_of_nonneg_right (show K_sv * η₀ + ε₁ ≤ ε / 4 by linarith) hMtot_nn
      dsimp only [M_tot] at this ⊢; linarith)
  have hbad_sr' : Fdag b (P : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
      ∑ h ∈ BadSliceSet b η₀ x r, tS P L2 r h ≤ (ε / 4) * M_tot := by
    have h1 : M_F * (4 * gP b * η₀ / (P : ℝ)) ≤ ε / 8 := by
      have hη2 : η₀ ≤ ε * (P : ℝ) / (32 * gP b * (M_F + 1)) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have h2 := mul_le_mul_of_nonneg_left hη2 (show 0 ≤ M_F * (4 * gP b / (P : ℝ)) by positivity)
      have h3 : M_F * (4 * gP b / (P : ℝ)) * (ε * (P : ℝ) / (32 * gP b * (M_F + 1))) =
          (M_F / (M_F + 1)) * (ε / 8) := by field_simp; ring
      have h4 : (M_F / (M_F + 1)) * (ε / 8) ≤ ε / 8 :=
        mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      linarith only [h2, h3, h4, show M_F * (4 * gP b * η₀ / (P : ℝ)) = M_F * (4 * gP b / (P : ℝ)) * η₀ by ring]
    have h2 : M_F * ε₁ ≤ ε / 8 := by
      have hε2 : ε₁ ≤ ε / (8 * (M_F + 1)) := min_le_right _ _
      have h3 := mul_le_mul_of_nonneg_left hε2 hMF_pos.le
      have h4 : M_F * (ε / (8 * (M_F + 1))) = (M_F / (M_F + 1)) * (ε / 8) := by field_simp
      have h5 : (M_F / (M_F + 1)) * (ε / 8) ≤ ε / 8 :=
        mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      linarith
    have h3 : Fdag b (P : ℝ) * (4 * gP b * η₀ / (P : ℝ) + ε₁) ≤ ε / 4 := by
      have ha : Fdag b (P : ℝ) * (4 * gP b * η₀ / (P : ℝ) + ε₁) ≤ M_F * (4 * gP b * η₀ / (P : ℝ) + ε₁) :=
        mul_le_mul_of_nonneg_right hFP_le (by positivity)
      linarith
    calc Fdag b (P : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ∑ h ∈ BadSliceSet b η₀ x r, tS P L2 r h
        ≤ Fdag b (P : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
            ((4 * gP b * η₀ / (P : ℝ) + ε₁) * Sr P L2 r) :=
          mul_le_mul_of_nonneg_left hbad_sr (by positivity)
      _ = (Fdag b (P : ℝ) * (4 * gP b * η₀ / (P : ℝ) + ε₁)) * M_tot := by dsimp only [M_tot]; ring
      _ ≤ (ε / 4) * M_tot := mul_le_mul_of_nonneg_right h3 hMtot_nn
  -- 3. Top slice `pib - ∑ sliceCount ∈ [0, 2]`
  have htop_bd : |(KcSatheShift.pib b j x : ℝ) -
      ∑ h ∈ Finset.range (r + 1), (sliceCount b h (r - h) x : ℝ)| ≤ (ε / 8) * M_tot := by
    have hj_eq : r + 1 = j := Nat.sub_add_cancel hj
    have htb := pib_sub_sum_sliceCount_bounds hb r x
    have habs2 : |(KcSatheShift.pib b j x : ℝ) -
        ∑ h ∈ Finset.range (r + 1), (sliceCount b h (r - h) x : ℝ)| ≤ 2 := by
      rw [← hj_eq, abs_of_nonneg htb.1]; exact htb.2
    have hPr_le : (P : ℝ) ^ r ≤ Real.log (x : ℝ) ^ (C * Real.log (P : ℝ)) :=
      Ph_le_L_rpow (by omega) hLpos hrhi
    have hSr_lb : (Real.log (x : ℝ) ^ (C * Real.log (P : ℝ)))⁻¹ ≤ Sr P L2 r :=
      (inv_anti₀ (pow_pos hPpos r) hPr_le).trans (Sr_ge P hP3 L2 hL2pos.le r)
    have hMtot_lb : (x : ℝ) / Real.log (x : ℝ) ^ (C * Real.log (P : ℝ) + 2) ≤ M_tot := by
      have hrew : (x : ℝ) / Real.log (x : ℝ) ^ (C * Real.log (P : ℝ) + 2) =
          ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * (Real.log (x : ℝ) ^ (C * Real.log (P : ℝ)))⁻¹ := by
        rw [Real.rpow_add hLpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp [hLpos.ne', (Real.rpow_pos_of_pos hLpos _).ne']
      rw [hrew]; exact mul_le_mul_of_nonneg_left hSr_lb (by positivity)
    have h16 : 16 / ε ≤ M_tot := (hx_top x hx_top').trans hMtot_lb
    have h2 : 2 ≤ (ε / 8) * M_tot := by
      have := (div_le_iff₀ hε).mp h16; linarith
    exact habs2.trans h2
  -- 4. Shift `Fdag b P` to `Fdag b α`
  have hshift : |Fdag b (P : ℝ) * M_tot - Fdag b α * M_tot| ≤ (ε / 8) * M_tot := by
    rw [← sub_mul, abs_mul, abs_of_nonneg hMtot_nn]
    have hα0 : 0 ≤ α := le_min (div_nonneg (Nat.cast_nonneg r) hL2pos.le) hPpos.le
    have hαP : α ≤ (P : ℝ) := min_le_right _ _
    have hα_lo : (P : ℝ) - η₀ ≤ α := le_min ((le_div_iff₀ hL2pos).mpr hrlo) (by linarith)
    have hα_dist : |(P : ℝ) - α| ≤ η₀ := by rw [abs_of_nonneg (by linarith)]; linarith
    have hlip := (hF_lip (P : ℝ) α hPpos.le le_rfl hα0 hαP).trans
      (mul_le_mul_of_nonneg_left hα_dist hLF_pos.le)
    have hLF_η : L_F * η₀ ≤ ε / 8 := by
      have hη3 : η₀ ≤ ε / (8 * (L_F + 1)) :=
        le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
      have h1 := mul_le_mul_of_nonneg_left hη3 hLF_pos.le
      have h2 : L_F * (ε / (8 * (L_F + 1))) = (L_F / (L_F + 1)) * (ε / 8) := by field_simp
      have h3 : (L_F / (L_F + 1)) * (ε / 8) ≤ ε / 8 :=
        mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      linarith
    exact mul_le_mul_of_nonneg_right (hlip.trans hLF_η) hMtot_nn
  -- 5. Combine all 5 error bounds
  have hsum_cnt_split : ∑ h ∈ Finset.range (r + 1), (sliceCount b h (r - h) x : ℝ) =
      (∑ h ∈ GoodSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ)) +
      (∑ h ∈ BadSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ)) := by
    rw [range_eq_good_union_bad b η₀ x r, Finset.sum_union (disjoint_good_bad b η₀ x r)]
  have hsum_sr_split : Sr P L2 r =
      (∑ h ∈ GoodSliceSet b η₀ x r, tS P L2 r h) + (∑ h ∈ BadSliceSet b η₀ x r, tS P L2 r h) := by
    rw [Sr_eq, range_eq_good_union_bad b η₀ x r, Finset.sum_union (disjoint_good_bad b η₀ x r)]
  have hbad_cnt_nn : 0 ≤ ∑ h ∈ BadSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hbad_sr_nn : 0 ≤ Fdag b (P : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
      ∑ h ∈ BadSliceSet b η₀ x r, tS P L2 r h :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun h _ => tS_nonneg P hP3 L2 hL2pos.le r h)
  have hdiff_eq : (KcSatheShift.pib b j x : ℝ) - Fdag b α * M_tot =
      ((KcSatheShift.pib b j x : ℝ) - ∑ h ∈ Finset.range (r + 1), (sliceCount b h (r - h) x : ℝ)) +
      ((∑ h ∈ GoodSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ)) -
        Fdag b (P : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ∑ h ∈ GoodSliceSet b η₀ x r, tS P L2 r h) +
      (∑ h ∈ BadSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ)) -
      (Fdag b (P : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ∑ h ∈ BadSliceSet b η₀ x r, tS P L2 r h) +
      (Fdag b (P : ℝ) * M_tot - Fdag b α * M_tot) := by
    rw [hsum_cnt_split]; dsimp only [M_tot]; rw [hsum_sr_split]; ring
  have hgoal_eq : Fdag b α * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * Sr P L2 r = Fdag b α * M_tot := by
    dsimp only [M_tot]; ring
  rw [hgoal_eq, hdiff_eq]
  have htri1 := abs_add_le
    (((KcSatheShift.pib b j x : ℝ) - ∑ h ∈ Finset.range (r + 1), (sliceCount b h (r - h) x : ℝ)) +
      ((∑ h ∈ GoodSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ)) -
        Fdag b (P : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ∑ h ∈ GoodSliceSet b η₀ x r, tS P L2 r h) +
      (∑ h ∈ BadSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ)) -
      (Fdag b (P : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ∑ h ∈ BadSliceSet b η₀ x r, tS P L2 r h))
    (Fdag b (P : ℝ) * M_tot - Fdag b α * M_tot)
  have htri2 := abs_sub
    (((KcSatheShift.pib b j x : ℝ) - ∑ h ∈ Finset.range (r + 1), (sliceCount b h (r - h) x : ℝ)) +
      ((∑ h ∈ GoodSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ)) -
        Fdag b (P : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ∑ h ∈ GoodSliceSet b η₀ x r, tS P L2 r h) +
      (∑ h ∈ BadSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ)))
    (Fdag b (P : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ∑ h ∈ BadSliceSet b η₀ x r, tS P L2 r h)
  have htri3 := abs_add_le
    (((KcSatheShift.pib b j x : ℝ) - ∑ h ∈ Finset.range (r + 1), (sliceCount b h (r - h) x : ℝ)) +
      ((∑ h ∈ GoodSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ)) -
        Fdag b (P : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ∑ h ∈ GoodSliceSet b η₀ x r, tS P L2 r h))
    (∑ h ∈ BadSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ))
  have htri4 := abs_add_le
    ((KcSatheShift.pib b j x : ℝ) - ∑ h ∈ Finset.range (r + 1), (sliceCount b h (r - h) x : ℝ))
    ((∑ h ∈ GoodSliceSet b η₀ x r, (sliceCount b h (r - h) x : ℝ)) -
      Fdag b (P : ℝ) * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ∑ h ∈ GoodSliceSet b η₀ x r, tS P L2 r h)
  rw [abs_of_nonneg hbad_cnt_nn] at htri3
  rw [abs_of_nonneg hbad_sr_nn] at htri2
  have hMrew : ε * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * Sr P L2 r = ε * M_tot := by dsimp only [M_tot]; ring
  rw [hMrew]
  linarith only [htri1, htri2, htri3, htri4, htop_bd, hgood, hbad_cnt', hbad_sr', hshift]

end

end KcBeyondPb

theorem Conjectures.Goldbach.KcOmegaBeyondPb : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sb : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let P : ℤ → ℕ := fun b => sInf {p : ℕ | Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)}
    let gP : ℤ → ℝ := fun b => ((P b : ℝ) - 1)/((P b : ℝ) - 2)
    let Phi : ℤ → ℝ → ℕ → ℝ := fun b ξ p => if Nat.Prime p ∧ 2 < p ∧ ¬ ((p:ℤ) ∣ b) then 1 + ((p:ℝ)-1)*ξ/(((p:ℝ)-2)*((p:ℝ)-ξ)) else 1
    let pib : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j)).card
    let w : ℤ → ℕ → ℝ := fun b h => if h = 0 then 1 else gP b
    let Sr : ℤ → ℕ → ℕ → ℝ := fun b x r => ∑ h ∈ Finset.range (r+1), w b h * ((P b : ℝ)^h)⁻¹ * (Real.log (Real.log (x:ℝ)))^(r-h) / ((Nat.factorial (r-h) : ℝ))
    ∀ b : ℤ, b ≠ 0 → Even b → ∀ C : ℝ, 1 ≤ C → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 ≤ j →
      let L2 : ℝ := Real.log (Real.log (x:ℝ))
      let r : ℕ := j - 1
      L2 / C ≤ (r : ℝ) → (r : ℝ) ≤ C * L2 →
      let α : ℝ := min ((r:ℝ)/L2) (P b : ℝ)
      ∃ G : ℝ, Filter.Tendsto (fun y : ℕ => ∏ p ∈ (Finset.range y).filter (fun p => Nat.Prime p ∧ p ≠ P b), Real.exp (α * Real.log (1 - 1/(p:ℝ))) * Phi b α p) Filter.atTop (nhds G) ∧
        |(pib b j x : ℝ) - Sb b / Real.Gamma (1 + α) * Real.exp (α * Real.log (1 - 1/(P b:ℝ))) * G * ((x:ℝ)/(Real.log (x:ℝ))^2) * Sr b x r| ≤ ε * ((x:ℝ)/(Real.log (x:ℝ))^2) * Sr b x r) := by
  classical
  dsimp only
  intro b hb heven C hC ε hε
  obtain ⟨htend_at, _⟩ := KcBeyondPb.euler_at_props hb heven
  obtain ⟨η₀, hη₀_pos, hη₀_14, x_sup, hxsup16, hx_sup⟩ :=
    KcBeyondPb.regime_supercritical hb heven hC hε
  obtain ⟨x_sub, _, hx_sub⟩ :=
    KcBeyondPb.regime_subcritical hb heven hC hη₀_pos hη₀_14 hε
  obtain ⟨x_L2, hx_L2⟩ := KcSatheShift.ev_log2_ge 4
  refine ⟨max (max x_sup x_sub) x_L2, ?_⟩
  intro x hx j hj hrlo hrhi
  set L2 : ℝ := Real.log (Real.log (x : ℝ))
  set r : ℕ := j - 1
  set α : ℝ := min ((r : ℝ) / L2) (KcSatheShift.Pb b : ℝ)
  have hx_sup' : x_sup ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx_sub' : x_sub ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx_L2' : x_L2 ≤ x := le_trans (le_max_right _ _) hx
  have hL2pos : 0 < L2 := by have := hx_L2 x hx_L2'; linarith
  have hPpos : (0 : ℝ) < (KcSatheShift.Pb b : ℝ) := by exact_mod_cast (KcBeyondPbClt.Pb_prime hb).pos
  have hα0 : 0 ≤ α := le_min (div_nonneg (Nat.cast_nonneg r) hL2pos.le) hPpos.le
  have hαP : α ≤ (KcSatheShift.Pb b : ℝ) := min_le_right _ _
  refine ⟨KcBeyondPb.GAt b α, htend_at α hα0 hαP, ?_⟩
  change |(KcSatheShift.pib b j x : ℝ) -
      KcBeyondPb.Fdag b α * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
        KcBeyondPb.Sr (KcSatheShift.Pb b) L2 r| ≤
    ε * ((x : ℝ) / (Real.log (x : ℝ)) ^ 2) * KcBeyondPb.Sr (KcSatheShift.Pb b) L2 r
  by_cases hsub : (r : ℝ) ≤ ((KcSatheShift.Pb b : ℝ) - η₀) * L2
  · have hα_eq : α = (r : ℝ) / L2 := min_eq_left (by rw [div_le_iff₀ hL2pos]; nlinarith)
    have h1 := hx_sub x hx_sub' j hj hrlo hsub
    rw [hα_eq]
    exact h1
  · exact hx_sup x hx_sup' j hj (le_of_not_ge hsub) hrhi
