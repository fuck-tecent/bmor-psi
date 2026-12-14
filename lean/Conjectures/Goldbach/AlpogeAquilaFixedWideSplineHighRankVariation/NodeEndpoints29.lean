import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.FastEval29
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NodeEndpoints

section

noncomputable section

open Set MeasureTheory AquilaSpline AquilaSpline.Fit AquilaSpline.KernelCert AquilaSpline.NodeCert

namespace WideSpline29

structure EndpointBounds29 : Prop where
  none : nodeSize (7 / 2) (7 / 2) B29vec ≤ (Mesh.tickQ noneTick29 : ℝ)
  one : oneNodes29 31 (7 / 2) ≤ (Mesh.tickQ oneTick29 : ℝ)
  short : ∀ k : ℕ, k < 192 →
    nodeSize (Mesh.gridReal k) (Mesh.gridReal (k + 1)) B2_29vec ≤ (Mesh.tickQ (shortTick29 k) : ℝ)
  left : ∀ k : ℕ, 192 ≤ k → k < 440 →
    innerNodes29 31 (Mesh.gridReal k) (Mesh.gridReal (k + 1)) (Mesh.gridReal k) ≤ (Mesh.tickQ (leftTick29 k) : ℝ)
  right : ∀ k : ℕ, 192 ≤ k → k < 440 →
    innerNodes29 31 (Mesh.gridReal k) (Mesh.gridReal (k + 1)) (Mesh.gridReal (k + 1)) ≤ (Mesh.tickQ (rightTick29 k) : ℝ)

structure EndpointTicks29 : Prop where
  none : calcNone29 ≤ noneTick29
  one : calcOne29 ≤ oneTick29
  short : ∀ k : ℕ, k < 192 → calcShort29 k ≤ shortTick29 k
  left : ∀ k : ℕ, 192 ≤ k → k < 440 → calcLeft29 k ≤ leftTick29 k
  right : ∀ k : ℕ, 192 ≤ k → k < 440 → calcRight29 k ≤ rightTick29 k

def gramProfile29 (q : ℕ) : RealL2 := if q = 5 then B29vec else B2_29vec

def rawNormVector29 (q : ℕ) (l s v : ℤ) (mode : ℕ) (spec : Bool) : RealL2 :=
  let f := tickDifferences (gramProfile29 q) s v mode
  if spec then projected (tickShift l) f else f

private theorem gramProfile29_corr {q : ℕ} (hq : q = 1 ∨ q = 5) (t : ℤ) :
    vecCorr (gramProfile29 q) (tickShift t) = (fastBare29 q t : ℝ) / (gramDen29 q : ℝ) := by
  have hp : 0 < latticeP := by decide
  rw [fastBare29_correct hq]
  rcases hq with rfl | rfl
  · change vecCorr (B2_29_memLp.toLp B2_29) _ = _
    rw [vecCorr_toLp, tickShift, corr_B2_29_integer hp]
    simp only [gramDen29, show ¬ (1 : ℕ) = 5 by decide, ite_false, one_mul, pow_one,
      Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rfl
  · change vecCorr (B29_memLp.toLp B29) _ = _
    rw [vecCorr_toLp, tickShift, corr_B29_integer hp]
    simp only [gramDen29, ite_true, Int.cast_neg, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    rfl

private theorem gramProfile29_projected_corr {q : ℕ} (hq : q = 1 ∨ q = 5)
    {l : ℤ} (hl : 0 < l) (h16 : 16 ∣ l) (t : ℤ) :
    vecCorr (projected (tickShift l) (gramProfile29 q)) (tickShift t) =
      (fastSpec29 q l t : ℝ) / (rawNormDen29 q true : ℝ) := by
  let A := fun k : ℤ ↦ -gramNumerator29 q latticeP (t + k * (l / 16))
  have he (k : ℤ) : vecCorr (gramProfile29 q) (tickShift t + tickShift l * (k : ℝ) / 16) =
      (A k : ℝ) / (gramDen29 q : ℝ) := by
    rw [tickShift_projected_offset h16, gramProfile29_corr hq, fastBare29_correct hq]
    rfl
  have hsum := integer_sum_divide offsets diagonal A (gramDen29 q) 34359738368
  rw [projected_corr]
  simp only [he]
  calc
    _ = ((∑ k ∈ offsets, diagonal k * A k : ℤ) : ℝ) / ((gramDen29 q * 34359738368 ^ 2 : ℤ) : ℝ) := hsum
    _ = _ := by rw [fastSpec29_correct hq hl h16]; rfl

theorem rawNorm29_sq {q : ℕ} (hq : q = 1 ∨ q = 5) {l : ℤ} (hl : 0 < l) (h16 : 16 ∣ l)
    (s v : ℤ) (mode : ℕ) (spec : Bool) :
    ‖rawNormVector29 q l s v mode spec‖ ^ 2 =
      (rawNormNum29 q l s v mode spec : ℝ) / (rawNormDen29 q spec : ℝ) := by
  cases spec
  · simpa only [rawNormVector29, rawNormNum29, rawNormDen29, Bool.false_eq_true, ite_false, mul_one] using
      tickDifferences_sq (gramProfile29 q) (fastBare29 q) (gramDen29 q) (gramProfile29_corr hq) s v mode
  · simp only [rawNormVector29, rawNormNum29, ite_true, projected_tickDifferences]
    exact tickDifferences_sq _ _ _ (gramProfile29_projected_corr hq hl h16) s v mode

private theorem sampleTick29_bound {q : ℕ} (hq : q = 1 ∨ q = 5) {l : ℤ} (hl : 0 < l) (h16 : 16 ∣ l)
    (s v : ℤ) (m : ℕ) (spec : Bool) :
    ‖rawNormVector29 q l s v m spec‖ ≤ tickValue (sampleTick29 q l s v m spec) :=
  value_le_rootTick (norm_nonneg _) (rawNormDen29_pos _ _) (rawNorm29_sq hq hl h16 s v m spec)

private theorem sample29_B2_projected {l : ℤ} (hl : 0 < l) (h16 : 16 ∣ l) :
    ‖projected (position l) B2_29vec‖ ≤ tickValue (sampleTick29 1 l 0 0 3 true) := by
  simpa only [rawNormVector29, tickDifferences, gramProfile29, tickShift_position,
    show ¬ (1 : ℕ) = 5 by decide, or_true, ite_true, ite_false] using
    sampleTick29_bound (q := 1) (Or.inl rfl) hl h16 0 0 3 true

private theorem B2_29_tick : ‖B2_29vec‖ ≤ tickValue curvatureBoundTick29 := by
  apply B2_29vec_bound.trans
  have H := tick_ratio 962244 NodeCert.normUnit (b := 1000000) (by decide)
  rw [show tickValue NodeCert.normUnit = 1 by norm_num [tickValue, NodeCert.normUnit], mul_one] at H
  exact H

private theorem curvature29_projection {s : ℝ} (hs : 0 < s) :
    ‖spectralMap s B2_29vec‖ ≤ ‖projected s B2_29vec‖ + (1 - retained) * ‖B2_29vec‖ +
      variationNumber29 * Real.sqrt (s / 32) := by
  have hT : 0 ≤ variationNumber29 := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  apply projection_bound s B2_29vec (by positivity)
  intro j _ z hz
  obtain ⟨hl, hh⟩ := fine_in_coarse j
  have hz' : z ∈ Icc (coarseLo j) (coarseHi j) := ⟨hl.trans hz.1.le, hz.2.trans hh⟩
  have h0 : 0 ≤ s * z - s * coarseLo j := sub_nonneg.mpr (mul_le_mul_of_nonneg_left hz'.1 hs.le)
  have h1 : s * z - s * coarseHi j ≤ 0 := sub_nonpos.mpr (mul_le_mul_of_nonneg_left hz'.2 hs.le)
  have hL := curvature29_exchange (s * z) (s * coarseLo j)
  have hR := curvature29_exchange (s * z) (s * coarseHi j)
  rw [abs_of_nonneg h0] at hL
  rw [abs_of_nonpos h1, neg_sub] at hR
  have hc := chord_holder (fun t ↦ translateL t B2_29vec)
    (mul_lt_mul_of_pos_left (coarse_strict j) hs) ⟨sub_nonneg.mp h0, sub_nonpos.mp h1⟩ hT hL hR
  rw [chord_scale hs.ne', ← mul_sub, coarse_width] at hc
  exact hc.trans_eq (by congr 2; ring)

private theorem curvatureTick29_bound {l : ℤ} (hl : 0 ≤ l) (p : ℕ) :
    tickValue p + (26834 / 1000000 : ℝ) * tickValue curvatureBoundTick29 +
      variationNumber29 * Real.sqrt (position l / 32) ≤ tickValue (curvatureTick29 l p) := by
  rw [curvatureTick29, tickValue_add, tickValue_add, variationNumber29_value]
  apply add_le_add (add_le_add le_rfl (tick_ratio _ _ (b := 1000000) (by decide)))
  have hS : Real.sqrt (position l / 32) ≤ tickValue (sqrtUp l.toNat (32 * posUnit)) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨tickValue_nonneg _, ?_⟩
    rw [position_nat hl]
    have H := tick_sqrt_sq l.toNat (b := 32 * posUnit) (by decide)
    push_cast at H
    apply H.trans_eq'
    ring
  exact (mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 21856 / 10000)).trans
    (tick_ratio _ _ (b := 10000) (by decide))

private theorem curvatureTick29_spectral {l : ℤ} (hl : 0 < l) (p : ℕ)
    (hp : ‖projected (position l) B2_29vec‖ ≤ tickValue p) :
    ‖spectralMap (position l) B2_29vec‖ ≤ tickValue (curvatureTick29 l p) := by
  apply (curvature29_projection (position_pos hl)).trans
  apply le_trans _ (curvatureTick29_bound hl.le p)
  exact add_le_add (add_le_add hp (mul_le_mul retained_error B2_29_tick (norm_nonneg _) (by norm_num))) le_rfl

private def nodeFn29 (s v : ℤ) (m : ℕ) : ℝ → ℝ :=
  if m = 1 then stepDiff (position v) B29
  else if m = 2 then stepDiff (position v) (stepDiff (position s) B29)
  else B29

private theorem nodeFn29_memLp (s v : ℤ) (m : ℕ) : MemLp (nodeFn29 s v m) 2 := by
  unfold nodeFn29
  split_ifs
  · exact memLp_step B29_memLp _
  · exact memLp_step (memLp_step B29_memLp _) _
  · exact B29_memLp

private theorem nodeField_eq_toLp29 (s v : ℤ) (m : ℕ) :
    nodeField s v m B29vec = (nodeFn29_memLp s v m).toLp (nodeFn29 s v m) := by
  unfold nodeField nodeFn29
  split_ifs with h1 h2
  · simp [B29vec, diffL_eq_step]
  · simp [B29vec, diffL_eq_step]
  · rfl

private theorem nodeFn29_support {s v : ℤ} (hs0 : 0 ≤ s) (hs : position s ≤ 7 / 2)
    (hv0 : 0 ≤ v) (hv : position v ≤ 7 / 2) (m : ℕ) :
    ∃ A B : ℝ, Function.support (nodeFn29 s v m) ⊆ Icc A B ∧ B - A ≤ 37 := by
  unfold nodeFn29
  split_ifs with h1 h2
  · refine ⟨-15 - position v, 15, step_support (position_nonneg hv0) B29_support, by linarith⟩
  · refine ⟨-15 - position s - position v, 15,
      step_support (position_nonneg hv0) (step_support (position_nonneg hs0) B29_support), by linarith⟩
  · refine ⟨-15, 15, B29_support, by norm_num⟩

private theorem sizeTick29_bound {l h s v : ℤ} (hl : 0 < l) (hh : 0 ≤ h)
    (hs0 : 0 ≤ s) (hs : position s ≤ 7 / 2) (hv0 : 0 ≤ v) (hv : position v ≤ 7 / 2)
    (m raw curv proj cap : ℕ)
    (hraw : ‖nodeField s v m B29vec‖ ≤ tickValue raw)
    (hcurv : ‖nodeField s v m B2_29vec‖ ≤ tickValue curv)
    (hproj : ‖projected (position l) (nodeField s v m B29vec)‖ ≤ tickValue proj)
    (hcap : m = 2 → ‖spectralMap (position l) B2_29vec‖ ≤ tickValue cap) :
    nodeSize (position l) (position h) (nodeField s v m B29vec) ≤
      tickValue (sizeTick29 l h s v m raw curv proj cap) := by
  let U := nodeField s v m B29vec
  let T := smoothTick29 l raw curv proj
  have hv' := position_nonneg hv0
  have hs' := position_nonneg hs0
  have hδ := delta_tick_bound hh
  obtain ⟨A, B, hsupp, hdiam⟩ := nodeFn29_support hs0 hs hv0 hv m
  have ht : ‖spectralMap (position l) U‖ ≤ tickValue T :=
    smoothTick29_bound (nodeFn29_memLp s v m) (nodeField_eq_toLp29 s v m) hl
      (nodeField_slope s v m B29_orbit) (nodeField_slope s v m B1_29_orbit)
      hsupp hdiam hraw hcurv hproj
  by_cases hzero : (m = 1 ∨ m = 2) ∧ v = 0
  · obtain ⟨hm, rfl⟩ := hzero
    rcases hm with rfl | rfl <;>
      simp [nodeField, position, diffL, translateL_zero, nodeSize_zero, sizeTick29, sizeTick29With, tickValue_zero]
  rw [sizeTick29, sizeTick29With, ite_eq_right hzero]
  by_cases hm : m = 2
  · have heq : U = diffL (position v) (diffL (position s) B29vec) := by simp [U, nodeField, hm]
    have h1 := orbit_double_difference B29_orbit B1_29_orbit (position v) (position s)
    have h2 := orbit_double_difference (orbitSlope_spectral B29_orbit (position l))
      (orbitSlope_spectral B1_29_orbit (position l)) (position v) (position s)
    simp only [abs_of_nonneg hv', abs_of_nonneg hs'] at h1 h2
    have hT : ‖spectralMap (position l) U‖ ≤ tickValue (doubleCap s v cap) := by
      rw [heq, spectral_diff, spectral_diff]
      apply h2.trans (le_trans (mul_le_mul_of_nonneg_left (hcap hm) (mul_nonneg hv' hs')) _)
      rw [mul_comm (position v) (position s)]
      exact doubleCap_bound hs0 hv0 _
    have hE : ‖U‖ ≤ tickValue (doubleCap s v curvatureBoundTick29) := by
      rw [heq]
      apply h1.trans (le_trans (mul_le_mul_of_nonneg_left B2_29_tick (mul_nonneg hv' hs')) _)
      rw [mul_comm (position v) (position s)]
      exact doubleCap_bound hs0 hv0 _
    simp only [ite_eq_left hm]
    exact gauge_tick_bound (norm_nonneg _) (norm_nonneg _) (nodeError_nonneg (position_nonneg hh))
      (by rw [tickValue_min]; exact le_min ht hT) (by rw [tickValue_min]; exact le_min hraw hE) hδ
  · simp only [ite_eq_right hm]
    exact gauge_tick_bound (norm_nonneg _) (norm_nonneg _) (nodeError_nonneg (position_nonneg hh)) ht hraw hδ

private theorem shortTickCalc29_bound {l h : ℤ} (hl : 0 < l) (hh : 0 ≤ h) (p : ℕ)
    (hp : ‖projected (position l) B2_29vec‖ ≤ tickValue p) :
    nodeSize (position l) (position h) B2_29vec ≤ rowValue (shortTickCalc29 l h p) :=
  (gauge_tick_bound (norm_nonneg _) (norm_nonneg _) (nodeError_nonneg (position_nonneg hh))
    (curvatureTick29_spectral hl p hp) B2_29_tick (delta_tick_bound hh)).trans (displayTick_bound _)

private theorem fieldTick29_bound {l h s v : ℤ} (hl : 0 < l) (hh : 0 ≤ h)
    (hs0 : 0 ≤ s) (hs : position s ≤ 7 / 2) (hv0 : 0 ≤ v) (hv : position v ≤ 7 / 2)
    (h16 : 16 ∣ l) {m : ℕ} (hm : m ≤ 2) :
    nodeSize (position l) (position h) (nodeField s v m B29vec) ≤ tickValue (fieldTick29 l h s v m) := by
  have h1 := sampleTick29_bound (q := 5) (Or.inr rfl) hl h16 s v m false
  have h2 := sampleTick29_bound (q := 1) (Or.inl rfl) hl h16 s v m false
  have h3 := sampleTick29_bound (q := 5) (Or.inr rfl) hl h16 s v m true
  simp only [rawNormVector29, gramProfile29, show ¬ (1 : ℕ) = 5 by decide, ite_true, ite_false,
    Bool.false_eq_true, tickDifferences_node _ _ _ hm, tickShift_position] at h1 h2 h3
  exact sizeTick29_bound hl hh hs0 hs hv0 hv _ _ _ _ _ h1 h2 h3
    (fun _ ↦ curvatureTick29_spectral hl _ (sample29_B2_projected hl h16))

theorem wide29_position : position wide29 = 7 / 2 := by norm_num [position, wide29, posUnit]

private theorem gridInt_le_seven_halves {k : ℕ} (hk : k ≤ 440) :
    position (gridInt k) ≤ 7 / 2 := by
  rw [gridInt_position]
  have hcheck : ∀ i : Fin 441, Mesh.gridQ i ≤ 7 / 2 := by decide +kernel
  have hh := hcheck ⟨k, by omega⟩
  change (Mesh.gridQ k : ℝ) ≤ (7 / 2 : ℝ)
  have hcast : ((Mesh.gridQ k : ℚ) : ℝ) ≤ ((7 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr hh
  simpa only [Rat.cast_div, Rat.cast_ofNat] using hcast

theorem calcNone29_bound : nodeSize (7 / 2) (7 / 2) B29vec ≤ rowValue calcNone29 := by
  have H := fieldTick29_bound (l := wide29) (h := wide29) (s := wide29) (v := 0)
    (by decide) (by decide) (by decide) (by rw [wide29_position])
    (by decide) (by norm_num [position, posUnit]) (by decide) (m := 0) (by decide)
  simp only [nodeField, show ¬ (0 : ℕ) = 1 by decide, show ¬ (0 : ℕ) = 2 by decide,
    ite_false, wide29_position] at H
  exact H.trans (displayTick_bound _)

theorem calcOne29_bound : oneNodes29 31 (7 / 2) ≤ rowValue calcOne29 := by
  apply hatTick_bound (fun j ↦ fieldTick29 wide29 wide29 wide29 (sampleV wide29 j) 1)
  intro j hj
  have hj32 : (j : ℝ) ≤ 32 := by exact_mod_cast (show j ≤ 32 by omega)
  have hv_le : position (sampleV wide29 j) ≤ 7 / 2 := by
    rw [sampleV_position (by decide : (32 : ℤ) ∣ wide29), wide29_position]
    nlinarith
  have H := fieldTick29_bound (l := wide29) (h := wide29) (s := wide29) (v := sampleV wide29 j)
    (by decide) (by decide) (by decide) (by rw [wide29_position])
    (sampleV_nonneg (by decide) _) hv_le (by decide) (m := 1) (by decide)
  simpa only [nodeField, ite_true, sampleV_position (by decide : (32 : ℤ) ∣ wide29),
    wide29_position, show (31 : ℝ) + 1 = 32 by norm_num, Nat.cast_ofNat] using H

theorem sideTick29_bound {l h s : ℤ} (hl : 0 < l) (hh : 0 ≤ h) (hs0 : 0 ≤ s) (hs : position s ≤ 7 / 2)
    (h16 : 16 ∣ l) (h32 : 32 ∣ s) :
    innerNodes29 31 (position l) (position h) (position s) ≤ rowValue (sideTick29 l h s) := by
  apply hatTick_bound (fun j ↦ fieldTick29 l h s (sampleV s j) 2)
  intro j hj
  have hj32 : (j : ℝ) ≤ 32 := by exact_mod_cast (show j ≤ 32 by omega)
  have hv_le : position (sampleV s j) ≤ 7 / 2 := by
    rw [sampleV_position h32]
    have hsp := position_nonneg hs0
    nlinarith
  have H := fieldTick29_bound hl hh hs0 hs (sampleV_nonneg hs0 j) hv_le h16 (m := 2) (by decide)
  simpa only [nodeField, show ¬ (2 : ℕ) = 1 by decide, ite_false, ite_true,
    sampleV_position h32, show (31 : ℝ) + 1 = 32 by norm_num, Nat.cast_ofNat] using H

theorem calcShort29_bound (k : ℕ) :
    nodeSize (Mesh.gridReal k) (Mesh.gridReal (k + 1)) B2_29vec ≤ rowValue (calcShort29 k) := by
  have h16 : (16 : ℤ) ∣ gridInt k := dvd_trans (by decide : (16 : ℤ) ∣ 32) (gridInt_dvd k)
  simpa only [gridInt_position, calcShort29] using
    shortTickCalc29_bound (gridInt_positive k) (gridInt_positive (k + 1)).le
      _ (sample29_B2_projected (gridInt_positive k) h16)

theorem calcLeft29_bound {k : ℕ} (hk : k < 440) :
    innerNodes29 31 (Mesh.gridReal k) (Mesh.gridReal (k + 1)) (Mesh.gridReal k) ≤
      rowValue (calcLeft29 k) := by
  have h16 : (16 : ℤ) ∣ gridInt k := dvd_trans (by decide : (16 : ℤ) ∣ 32) (gridInt_dvd k)
  simpa only [gridInt_position, calcLeft29] using
    sideTick29_bound (gridInt_positive k) (gridInt_positive (k + 1)).le
      (gridInt_positive k).le (gridInt_le_seven_halves (by omega)) h16 (gridInt_dvd k)

theorem calcRight29_bound {k : ℕ} (hk : k < 440) :
    innerNodes29 31 (Mesh.gridReal k) (Mesh.gridReal (k + 1)) (Mesh.gridReal (k + 1)) ≤
      rowValue (calcRight29 k) := by
  have h16 : (16 : ℤ) ∣ gridInt k := dvd_trans (by decide : (16 : ℤ) ∣ 32) (gridInt_dvd k)
  simpa only [gridInt_position, calcRight29] using
    sideTick29_bound (gridInt_positive k) (gridInt_positive (k + 1)).le
      (gridInt_positive (k + 1)).le (gridInt_le_seven_halves (by omega)) h16 (gridInt_dvd (k + 1))

theorem endpointBounds29_of_ticks (b : EndpointTicks29) : EndpointBounds29 := by
  constructor
  · rw [tickQ_value]; exact calcNone29_bound.trans (rowValue_mono b.none)
  · rw [tickQ_value]; exact calcOne29_bound.trans (rowValue_mono b.one)
  · intro k hk; rw [tickQ_value]; exact (calcShort29_bound k).trans (rowValue_mono (b.short k hk))
  · intro k hk hk'; rw [tickQ_value]; exact (calcLeft29_bound hk').trans (rowValue_mono (b.left k hk hk'))
  · intro k hk hk'; rw [tickQ_value]; exact (calcRight29_bound hk').trans (rowValue_mono (b.right k hk hk'))

end WideSpline29

end
end
