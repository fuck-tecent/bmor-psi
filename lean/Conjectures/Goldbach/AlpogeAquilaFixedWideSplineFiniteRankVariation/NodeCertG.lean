import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.NodeTicksG
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.SplitTailProjection
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.GridDataG

section

noncomputable section

open Set MeasureTheory

namespace AquilaSpline
namespace FiniteWideG

open NodeCert

theorem G2_tick : ‖G2vec‖ ≤ tickValue curvatureBoundTickG := by
  apply G2vec_bound.trans
  have H := tick_ratio 962244 normUnit (b := 1000000) (by decide)
  rw [show tickValue normUnit = 1 by norm_num [tickValue, NodeCert.normUnit], mul_one] at H
  exact H

theorem cTail_tick : (15 / 10000 : ℝ) ≤ tickValue cTailTickG := by
  have H := tick_ratio 15 normUnit (b := 10000) (by decide)
  rw [show tickValue normUnit = 1 by norm_num [tickValue, NodeCert.normUnit], mul_one] at H
  exact H

theorem deltaTickG_bound {h : ℤ} (hh : 0 ≤ h) :
    tightLocalError (Fit.eps * position h) ≤ tickValue (deltaTickG h) := by
  have hh0 := position_nonneg hh
  have hc0 : 0 ≤ Fit.eps * position h := mul_nonneg Fit.eps_pos.le hh0
  have hB : (0 : ℕ) < (5000 * posUnit) ^ 3 := by decide
  let Q := quartUp (h.toNat ^ 3) ((5000 * posUnit) ^ 3)
  have hp : (Fit.eps * position h) ^ 3 ≤ tickValue Q ^ 4 := by
    have H := tick_quart_pow (h.toNat ^ 3) hB
    push_cast at H
    rw [position_nat hh]
    apply H.trans_eq' (by unfold Fit.eps; ring)
  have he : (Fit.eps * position h) ^ (3 / 4 : ℝ) ≤ tickValue Q := by
    have h1 := Mesh.rpow_from_power hc0 (tickValue_nonneg Q) 3 4 (by decide) hp
    simpa only [Nat.cast_ofNat] using h1
  have he2 : (Fit.eps * position h) ^ (3 / 2 : ℝ) ≤ tickValue Q ^ 2 := by
    have hsq : ((Fit.eps * position h) ^ (3 / 4 : ℝ)) ^ 2 = (Fit.eps * position h) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hc0]
      norm_num
    rw [← hsq]
    exact (sq_le_sq₀ (Real.rpow_nonneg hc0 _) (tickValue_nonneg Q)).2 he
  have hlin : 20 * (Fit.eps * position h) ≤
      tickValue (ceilDiv (20 * h.toNat * normUnit) (5000 * posUnit)) := by
    have H := tick_ratio (20 * h.toNat) normUnit (b := 5000 * posUnit) (by decide)
    rw [show tickValue normUnit = 1 by norm_num [tickValue, NodeCert.normUnit], mul_one] at H
    rw [position_nat hh]
    apply le_trans _ H
    push_cast
    unfold Fit.eps
    exact le_of_eq (by ring)
  have hq1 : (41 / 10 : ℝ) * (Fit.eps * position h) ^ (3 / 4 : ℝ) ≤ tickValue (ceilDiv (41 * Q) 10) :=
    (mul_le_mul_of_nonneg_left he (by norm_num)).trans (tick_ratio 41 Q (b := 10) (by decide))
  have hq2 : 34 * (Fit.eps * position h) ^ (3 / 2 : ℝ) ≤ tickValue (ceilDiv (34 * Q * Q) normUnit) := by
    have H := tick_ratio (34 * Q) Q (b := normUnit) normUnit_pos
    have H' : (34 : ℝ) * tickValue Q ^ 2 ≤ tickValue (ceilDiv (34 * Q * Q) normUnit) := by
      apply H.trans_eq'
      unfold tickValue
      push_cast
      ring
    exact (mul_le_mul_of_nonneg_left he2 (by norm_num)).trans H'
  rw [deltaTickG, tickValue_add, tickValue_add, tickValue_add]
  unfold tightLocalError
  rw [← Real.rpow_natCast, ← Real.rpow_mul hc0]
  norm_num only [Nat.cast_ofNat, show (3 / 4 : ℝ) * 2 = 3 / 2 by norm_num]
  linarith [one_over_tick (b := 5000) (by decide), hlin, hq1, hq2]

theorem position_ge_one_of_posUnit_le {l : ℤ} (hl : (posUnit : ℤ) ≤ l) : 1 ≤ position l := by
  unfold position
  have hp : (0 : ℝ) < (posUnit : ℝ) := by exact_mod_cast posUnit_pos
  have hlr : (posUnit : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  exact (one_le_div hp).mpr hlr

theorem position_le_five_of_le_wide {x : ℤ} (hx : x ≤ wide) : position x ≤ 5 := by
  have hxr : (x : ℝ) ≤ (wide : ℝ) := by exact_mod_cast hx
  have hp : (0 : ℝ) < (posUnit : ℝ) := by exact_mod_cast posUnit_pos
  have h := div_le_div_of_nonneg_right hxr hp.le
  exact h.trans_eq wide_position

theorem nodeField_G_toLp {s v : ℤ} (m : ℕ) :
    ∃ (F : ℝ → ℝ) (hf : MemLp F 2),
      hf.toLp F = nodeField s v m Gvec ∧
      (0 ≤ s → s ≤ wide → 0 ≤ v → v ≤ wide →
        ∃ a b : ℝ, Function.support F ⊆ Icc a b ∧ b - a ≤ 40) := by
  by_cases h1 : m = 1
  · refine ⟨stepDiff (position v) G, memLp_step G_memLp _, ?_, ?_⟩
    · simp only [nodeField, ite_eq_left h1]
      exact (diffL_eq_step G_memLp _).symm
    · intro _ _ hv hv5
      have hw := G_step_width (position_nonneg hv) (position_le_five_of_le_wide hv5)
      exact ⟨-15 - position v, 15, hw.1, hw.2⟩
  · by_cases h2 : m = 2
    · refine ⟨stepDiff (position v) (stepDiff (position s) G),
        memLp_step (memLp_step G_memLp _) _, ?_, ?_⟩
      · simp only [nodeField, ite_eq_right h1, ite_eq_left h2]
        rw [← diffL_eq_step (memLp_step G_memLp _), ← diffL_eq_step G_memLp]
        change diffL (position v) (diffL (position s) Gvec) = _
        rfl
      · intro hs hs5 hv hv5
        have hw := G_double_step_width (position_nonneg hs) (position_le_five_of_le_wide hs5)
          (position_nonneg hv) (position_le_five_of_le_wide hv5)
        exact ⟨-15 - position s - position v, 15, hw.1, hw.2⟩
    · refine ⟨G, G_memLp, ?_, ?_⟩
      · simp only [nodeField, ite_eq_right h1, ite_eq_right h2]
        rfl
      · intro _ _ _ _
        exact ⟨-15, 15, G_support, by norm_num⟩

theorem smoothTickG_spectral {l s v : ℤ} (hl : 0 < l) (hs : 0 ≤ s) (hs5 : s ≤ wide)
    (hv : 0 ≤ v) (hv5 : v ≤ wide) (m raw curv proj : ℕ)
    (hmiss : 1 - KernelCert.retained ≤ 26834 / 1000000)
    (hraw : ‖nodeField s v m Gvec‖ ≤ tickValue raw)
    (hcurv : ‖nodeField s v m G2vec‖ ≤ tickValue curv)
    (hproj : ‖KernelCert.projected (position l) (nodeField s v m Gvec)‖ ≤ tickValue proj) :
    ‖spectralMap (position l) (nodeField s v m Gvec)‖ ≤ tickValue (smoothTickG l raw curv proj) := by
  have hcurv_term : (position l) ^ 2 / (8 * 16 ^ 2 : ℝ) * ‖nodeField s v m G2vec‖ ≤
      tickValue (ceilDiv (l.toNat ^ 2 * curv) (posUnit ^ 2 * 2048)) := by
    have H := tick_ratio (l.toNat ^ 2) curv (b := posUnit ^ 2 * 2048) (by decide)
    push_cast at H
    rw [position_nat hl.le]
    have h1 : ((l.toNat : ℝ) / posUnit) ^ 2 / (8 * 16 ^ 2 : ℝ) * ‖nodeField s v m G2vec‖ ≤
        ((l.toNat : ℝ) / posUnit) ^ 2 / (8 * 16 ^ 2 : ℝ) * tickValue curv :=
      mul_le_mul_of_nonneg_left hcurv (by positivity)
    exact h1.trans (H.trans_eq' (by ring))
  unfold smoothTickG
  by_cases hge : (posUnit : ℤ) ≤ l
  · rw [if_pos hge, tickValue_add, tickValue_add]
    obtain ⟨F, hf, hEq, hSupp⟩ := nodeField_G_toLp (s := s) (v := v) m
    obtain ⟨a, b, hab, hbw⟩ := hSupp hs hs5 hv hv5
    have h1 : orbitSlope (hf.toLp F) (nodeField s v m G1vec) := by
      rw [hEq]; exact nodeField_slope s v m Gvec_slope
    have h2 : orbitSlope (nodeField s v m G1vec) (nodeField s v m G2vec) :=
      nodeField_slope s v m G1vec_slope
    have ht := split_smooth_projection hf hab hbw (position_ge_one_of_posUnit_le hge) h1 h2
    rw [hEq] at ht
    have hg : Real.sqrt (‖KernelCert.projected (position l) (nodeField s v m Gvec)‖ ^ 2 +
        (15 / 10000) * ‖nodeField s v m Gvec‖ ^ 2) ≤
        tickValue (gaugeTick proj raw cTailTickG) :=
      gauge_tick_bound (norm_nonneg _) (norm_nonneg _) (by norm_num) hproj hraw cTail_tick
    have hgap : (8 / 1000 : ℝ) * ‖nodeField s v m Gvec‖ ≤ tickValue (ceilDiv (8 * raw) 1000) :=
      (mul_le_mul_of_nonneg_left hraw (by norm_num)).trans (tick_ratio 8 raw (b := 1000) (by decide))
    linarith only [ht, hg, hgap, hcurv_term]
  · rw [if_neg hge, tickValue_add, tickValue_add]
    have ht := KernelCert.smooth_projection (position_pos hl)
      (nodeField_slope s v m Gvec_slope) (nodeField_slope s v m G1vec_slope)
    have hgap : (1 - KernelCert.retained) * ‖nodeField s v m Gvec‖ ≤
        tickValue (ceilDiv (26834 * raw) 1000000) :=
      (mul_le_mul hmiss hraw (norm_nonneg _) (by norm_num)).trans
        (tick_ratio 26834 raw (b := 1000000) (by decide))
    linarith only [ht, hproj, hgap, hcurv_term]

theorem curvatureTickG_spectral {l : ℤ} (hl : 0 < l) (p : ℕ)
    (hmiss : 1 - KernelCert.retained ≤ 26834 / 1000000)
    (hp : ‖KernelCert.projected (position l) G2vec‖ ≤ tickValue p) :
    ‖spectralMap (position l) G2vec‖ ≤ tickValue (curvatureTickG l p) := by
  have hv_nonneg : (0 : ℝ) ≤ variationNumberG := by rw [variationNumberG_value]; norm_num
  have htail : variationNumberG * Real.sqrt (position l / 32) ≤
      tickValue (ceilDiv (21856 * sqrtUp l.toNat (32 * posUnit)) 10000) := by
    rw [variationNumberG_value]
    have hS : Real.sqrt (position l / 32) ≤ tickValue (sqrtUp l.toNat (32 * posUnit)) := by
      apply (Real.sqrt_le_iff).mpr
      refine ⟨tickValue_nonneg _, ?_⟩
      rw [position_nat hl.le]
      have H := tick_sqrt_sq l.toNat (b := 32 * posUnit) (by decide)
      push_cast at H
      apply H.trans_eq'
      ring
    exact (mul_le_mul_of_nonneg_left hS (by norm_num)).trans
      (tick_ratio 21856 _ (b := 10000) (by decide))
  unfold curvatureTickG
  by_cases hge : (posUnit : ℤ) ≤ l
  · rw [if_pos hge, tickValue_add, tickValue_add]
    have ht := split_rough_projection G2_memLp G2_support (by norm_num)
      (position_ge_one_of_posUnit_le hge) hv_nonneg curvature_exchange_G
    have hg : Real.sqrt (‖KernelCert.projected (position l) G2vec‖ ^ 2 +
        (15 / 10000) * ‖G2vec‖ ^ 2) ≤
        tickValue (gaugeTick p curvatureBoundTickG cTailTickG) :=
      gauge_tick_bound (norm_nonneg _) (norm_nonneg _) (by norm_num) hp G2_tick cTail_tick
    have hgap : (8 / 1000 : ℝ) * ‖G2vec‖ ≤ tickValue (ceilDiv (8 * curvatureBoundTickG) 1000) :=
      (mul_le_mul_of_nonneg_left G2_tick (by norm_num)).trans
        (tick_ratio 8 curvatureBoundTickG (b := 1000) (by decide))
    exact ht.trans (add_le_add (add_le_add hg hgap) htail)
  · rw [if_neg hge, tickValue_add, tickValue_add]
    have ht := rough_projection_general (position_pos hl) hv_nonneg curvature_exchange_G
    have hgap : (1 - KernelCert.retained) * ‖G2vec‖ ≤
        tickValue (ceilDiv (26834 * curvatureBoundTickG) 1000000) :=
      (mul_le_mul hmiss G2_tick (norm_nonneg _) (by norm_num)).trans
        (tick_ratio 26834 curvatureBoundTickG (b := 1000000) (by decide))
    linarith only [ht, hp, hgap, htail]

theorem sizeTickG_bound {l h s v : ℤ} (hl : 0 < l) (hh : 0 ≤ h)
    (hs : 0 ≤ s) (hs5 : s ≤ wide) (hv : 0 ≤ v) (hv5 : v ≤ wide)
    (m raw curv proj cap : ℕ) (hmiss : 1 - KernelCert.retained ≤ 26834 / 1000000)
    (hraw : ‖nodeField s v m Gvec‖ ≤ tickValue raw)
    (hcurv : ‖nodeField s v m G2vec‖ ≤ tickValue curv)
    (hproj : ‖KernelCert.projected (position l) (nodeField s v m Gvec)‖ ≤ tickValue proj)
    (hcap : m = 2 → ‖spectralMap (position l) G2vec‖ ≤ tickValue cap) :
    tightNodeSize (position l) (position h) (nodeField s v m Gvec) ≤
      tickValue (sizeTickG l h s v m raw curv proj cap) := by
  let U := nodeField s v m Gvec
  let T := smoothTickG l raw curv proj
  have hv' := position_nonneg hv
  have hs' := position_nonneg hs
  have hδ := deltaTickG_bound hh
  have hδ0 : 0 ≤ tightLocalError (Fit.eps * position h) :=
    tightLocalError_nonneg (mul_nonneg Fit.eps_pos.le (position_nonneg hh))
  have ht : ‖spectralMap (position l) U‖ ≤ tickValue T :=
    smoothTickG_spectral hl hs hs5 hv hv5 m raw curv proj hmiss hraw hcurv hproj
  by_cases hzero : (m = 1 ∨ m = 2) ∧ v = 0
  · obtain ⟨hm, rfl⟩ := hzero
    rcases hm with rfl | rfl <;>
      simp [nodeField, position, diffL, translateL_zero, tightNodeSize_zero, sizeTickG, tickValue_zero]
  rw [sizeTickG, ite_eq_right hzero]
  by_cases hm : m = 2
  · have heq : U = diffL (position v) (diffL (position s) Gvec) := by simp [U, nodeField, hm]
    have h1 := orbit_double_difference Gvec_slope G1vec_slope (position v) (position s)
    have h2 := orbit_double_difference (orbitSlope_spectral Gvec_slope (position l))
      (orbitSlope_spectral G1vec_slope (position l)) (position v) (position s)
    simp only [abs_of_nonneg hv', abs_of_nonneg hs'] at h1 h2
    have hT : ‖spectralMap (position l) U‖ ≤ tickValue (doubleCap s v cap) := by
      rw [heq, spectral_diff, spectral_diff]
      apply h2.trans (le_trans (mul_le_mul_of_nonneg_left (hcap hm) (mul_nonneg hv' hs')) _)
      rw [mul_comm (position v) (position s)]
      exact doubleCap_bound hs hv _
    have hE : ‖U‖ ≤ tickValue (doubleCap s v curvatureBoundTickG) := by
      rw [heq]
      apply h1.trans (le_trans (mul_le_mul_of_nonneg_left G2_tick (mul_nonneg hv' hs')) _)
      rw [mul_comm (position v) (position s)]
      exact doubleCap_bound hs hv _
    simp only [ite_eq_left hm]
    exact gauge_tick_bound (norm_nonneg _) (norm_nonneg _) hδ0
      (by rw [tickValue_min]; exact le_min ht hT)
      (by rw [tickValue_min]; exact le_min hraw hE) hδ
  · simp only [ite_eq_right hm]
    exact gauge_tick_bound (norm_nonneg _) (norm_nonneg _) hδ0 ht hraw hδ

theorem shortTickCalcG_bound {l h : ℤ} (hl : 0 < l) (hh : 0 ≤ h) (p : ℕ)
    (hmiss : 1 - KernelCert.retained ≤ 26834 / 1000000)
    (hp : ‖KernelCert.projected (position l) G2vec‖ ≤ tickValue p) :
    tightNodeSize (position l) (position h) G2vec ≤ rowValue (shortTickCalcG l h p) :=
  (gauge_tick_bound (norm_nonneg _) (norm_nonneg _)
    (tightLocalError_nonneg (mul_nonneg Fit.eps_pos.le (position_nonneg hh)))
    (curvatureTickG_spectral hl p hmiss hp) G2_tick (deltaTickG_bound hh)).trans (displayTick_bound _)

theorem sampleTickG_bound {q : ℕ} (hq : q = 1 ∨ q = 5) {l : ℤ} (hl : 0 < l) (h16 : 16 ∣ l)
    (s v : ℤ) (m : ℕ) (spec : Bool) :
    ‖rawNormVectorG q l s v m spec‖ ≤ tickValue (sampleTickG q l s v m spec) :=
  value_le_rootTick (norm_nonneg _) (rawNormDenG_pos _ _) (rawNorm_sq_G hq hl h16 s v m spec)

theorem sample_G2_projected {l : ℤ} (hl : 0 < l) (h16 : 16 ∣ l) :
    ‖KernelCert.projected (position l) G2vec‖ ≤ tickValue (sampleTickG 1 l 0 0 3 true) := by
  simpa only [rawNormVectorG, KernelCert.tickDifferences, gramProfileG, tickShift_position,
    show ¬ (1 : ℕ) = 5 by decide, or_true, ite_true, ite_false] using
    sampleTickG_bound (q := 1) (Or.inl rfl) hl h16 0 0 3 true

theorem fieldTickG_bound {l h s v : ℤ} (hl : 0 < l) (hh : 0 ≤ h)
    (hs : 0 ≤ s) (hs5 : s ≤ wide) (hv : 0 ≤ v) (hv5 : v ≤ wide)
    (h16 : 16 ∣ l) {m : ℕ} (hm : m ≤ 2) (hmiss : 1 - KernelCert.retained ≤ 26834 / 1000000) :
    tightNodeSize (position l) (position h) (nodeField s v m Gvec) ≤
      tickValue (fieldTickG l h s v m) := by
  have h1 := sampleTickG_bound (q := 5) (Or.inr rfl) hl h16 s v m false
  have h2 := sampleTickG_bound (q := 1) (Or.inl rfl) hl h16 s v m false
  have h3 := sampleTickG_bound (q := 5) (Or.inr rfl) hl h16 s v m true
  simp only [rawNormVectorG, gramProfileG, show ¬ (1 : ℕ) = 5 by decide, ite_true, ite_false,
    Bool.false_eq_true, tickDifferences_node _ _ _ hm, tickShift_position] at h1 h2 h3
  exact sizeTickG_bound hl hh hs hs5 hv hv5 _ _ _ _ _ hmiss h1 h2 h3
    (fun _ ↦ curvatureTickG_spectral hl _ hmiss (sample_G2_projected hl h16))

theorem sampleV_le_self {s : ℤ} (hs : 0 ≤ s) {j : ℕ} (hj : j ≤ 32) : sampleV s j ≤ s := by
  unfold sampleV
  have hmul : s * (j : ℤ) ≤ s * 32 := mul_le_mul_of_nonneg_left (by exact_mod_cast hj) hs
  exact (Int.ediv_le_iff_le_mul (by decide : (0 : ℤ) < 32)).mpr (by linarith)

theorem gridInt_le_wide {k : ℕ} (hk : k ≤ 456) : gridInt k ≤ wide := by
  have h : position (gridInt k) ≤ 5 := by
    rw [gridInt_position]
    exact (Mesh.grid_real_bounds k hk).2
  rw [← wide_position] at h
  unfold position at h
  have hp : (0 : ℝ) < (posUnit : ℝ) := by exact_mod_cast posUnit_pos
  have hle : (gridInt k : ℝ) ≤ (wide : ℝ) := (div_le_div_iff_of_pos_right hp).mp h
  exact_mod_cast hle

theorem calcNoneG_bound (hmiss : 1 - KernelCert.retained ≤ 26834 / 1000000) :
    tightNodeSize 5 5 Gvec ≤ rowValue calcNoneG := by
  have H := fieldTickG_bound (l := wide) (h := wide) (s := wide) (v := 0)
    (by decide) (by decide) (by decide) le_rfl (by decide) (by decide) (by decide)
    (m := 0) (by decide) hmiss
  simp only [nodeField, show ¬ (0 : ℕ) = 1 by decide, show ¬ (0 : ℕ) = 2 by decide,
    ite_false, wide_position] at H
  exact H.trans (displayTick_bound _)

theorem calcOneG_bound (hmiss : 1 - KernelCert.retained ≤ 26834 / 1000000) :
    tightOneNodes 31 5 ≤ rowValue calcOneG := by
  apply hatTick_bound (fun j ↦ fieldTickG wide wide wide (sampleV wide j) 1)
  intro j hj
  have hj32 : j ≤ 32 := by omega
  have H := fieldTickG_bound (l := wide) (h := wide) (s := wide) (v := sampleV wide j)
    (by decide) (by decide) (by decide) le_rfl
    (sampleV_nonneg (by decide) _) (sampleV_le_self (by decide) hj32) (by decide)
    (m := 1) (by decide) hmiss
  simpa only [nodeField, ite_true, sampleV_position (by decide : (32 : ℤ) ∣ wide), wide_position,
    show (31 : ℝ) + 1 = 32 by norm_num, Nat.cast_ofNat] using H

theorem sideTickG_bound {l h s : ℤ} (hl : 0 < l) (hh : 0 ≤ h)
    (hs : 0 ≤ s) (hs5 : s ≤ wide) (h16 : 16 ∣ l) (h32 : 32 ∣ s)
    (hmiss : 1 - KernelCert.retained ≤ 26834 / 1000000) :
    tightInnerNodes 31 (position l) (position h) (position s) ≤ rowValue (sideTickG l h s) := by
  apply hatTick_bound (fun j ↦ fieldTickG l h s (sampleV s j) 2)
  intro j hj
  have hj32 : j ≤ 32 := by omega
  have H := fieldTickG_bound hl hh hs hs5 (sampleV_nonneg hs j)
    ((sampleV_le_self hs hj32).trans hs5) h16 (m := 2) (by decide) hmiss
  simpa only [nodeField, show ¬ (2 : ℕ) = 1 by decide, ite_false, ite_true, sampleV_position h32,
    show (31 : ℝ) + 1 = 32 by norm_num, Nat.cast_ofNat] using H

theorem dyadicL_pos (i : ℕ) : 0 < dyadicL i := by unfold dyadicL; positivity

theorem dyadicL_dvd16 (i : ℕ) : (16 : ℤ) ∣ dyadicL i := by
  refine ⟨(2 : ℤ) ^ i, ?_⟩
  unfold dyadicL
  rw [pow_add]
  norm_num

theorem dyadicL_position (i : ℕ) : position (dyadicL i) = dyadicReal i := by
  unfold position dyadicL posUnit dyadicReal
  push_cast
  have h1 : (4194304 : ℝ) = (2 : ℝ) ^ (22 : ℤ) := by norm_num
  rw [h1, ← zpow_natCast, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

theorem calcDyadicShortG_bound (i : ℕ) (hmiss : 1 - KernelCert.retained ≤ 26834 / 1000000) :
    tightNodeSize (dyadicReal i) (2 * dyadicReal i) G2vec ≤ rowValue (calcDyadicShortG i) := by
  have H := shortTickCalcG_bound (l := dyadicL i) (h := 2 * dyadicL i)
    (dyadicL_pos i) (by linarith [dyadicL_pos i]) _ hmiss
    (sample_G2_projected (dyadicL_pos i) (dyadicL_dvd16 i))
  have h2 : position (2 * dyadicL i) = 2 * dyadicReal i := by
    rw [← dyadicL_position i]
    unfold position
    push_cast
    ring
  simpa only [dyadicL_position, h2, calcDyadicShortG] using H

theorem calcShortG_bound (k : ℕ) (hmiss : 1 - KernelCert.retained ≤ 26834 / 1000000) :
    tightNodeSize (Mesh.gridReal k) (Mesh.gridReal (k + 1)) G2vec ≤ rowValue (calcShortG k) := by
  have h16 : (16 : ℤ) ∣ gridInt k := dvd_trans (by decide : (16 : ℤ) ∣ 32) (gridInt_dvd k)
  simpa only [gridInt_position, calcShortG] using
    shortTickCalcG_bound (gridInt_positive k) (gridInt_positive (k + 1)).le _ hmiss
      (sample_G2_projected (gridInt_positive k) h16)

theorem calcLeftG_bound {k : ℕ} (hk : k < 456) (hmiss : 1 - KernelCert.retained ≤ 26834 / 1000000) :
    tightInnerNodes 31 (Mesh.gridReal k) (Mesh.gridReal (k + 1)) (Mesh.gridReal k) ≤
      rowValue (calcLeftG k) := by
  have h16 : (16 : ℤ) ∣ gridInt k := dvd_trans (by decide : (16 : ℤ) ∣ 32) (gridInt_dvd k)
  simpa only [gridInt_position, calcLeftG] using
    sideTickG_bound (gridInt_positive k) (gridInt_positive (k + 1)).le
      (gridInt_positive k).le (gridInt_le_wide hk.le) h16 (gridInt_dvd k) hmiss

theorem calcRightG_bound {k : ℕ} (hk : k < 456) (hmiss : 1 - KernelCert.retained ≤ 26834 / 1000000) :
    tightInnerNodes 31 (Mesh.gridReal k) (Mesh.gridReal (k + 1)) (Mesh.gridReal (k + 1)) ≤
      rowValue (calcRightG k) := by
  have h16 : (16 : ℤ) ∣ gridInt k := dvd_trans (by decide : (16 : ℤ) ∣ 32) (gridInt_dvd k)
  simpa only [gridInt_position, calcRightG] using
    sideTickG_bound (gridInt_positive k) (gridInt_positive (k + 1)).le
      (gridInt_positive (k + 1)).le (gridInt_le_wide hk) h16 (gridInt_dvd (k + 1)) hmiss

theorem endpointBoundsG_of_ticks (b : EndpointTicksG)
    (hmiss : 1 - KernelCert.retained ≤ 26834 / 1000000) : EndpointBoundsG := by
  constructor
  · rw [tickQ_value]; exact (calcNoneG_bound hmiss).trans (rowValue_mono b.none)
  · rw [tickQ_value]; exact (calcOneG_bound hmiss).trans (rowValue_mono b.one)
  · intro i hi
    rw [tickQ_value]; exact (calcDyadicShortG_bound i hmiss).trans (rowValue_mono (b.dyadicShort i hi))
  · intro k hk
    rw [tickQ_value]; exact (calcShortG_bound k hmiss).trans (rowValue_mono (b.short k hk))
  · intro k hk hk'
    rw [tickQ_value]; exact (calcLeftG_bound hk' hmiss).trans (rowValue_mono (b.left k hk hk'))
  · intro k hk hk'
    rw [tickQ_value]; exact (calcRightG_bound hk' hmiss).trans (rowValue_mono (b.right k hk hk'))

end FiniteWideG
end AquilaSpline

end
end
