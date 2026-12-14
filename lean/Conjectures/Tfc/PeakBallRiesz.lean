import Mathlib

open MeasureTheory Filter Set Metric
open scoped Topology ENNReal

namespace PeakBallRieszAux

private abbrev X := EuclideanSpace ℝ (Fin 3)
private abbrev Y := EuclideanSpace ℝ (Fin 2)

private noncomputable def e0 : X := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma norm_e0 : ‖e0‖ = 1 := by
  simp [e0]

private noncomputable def householder (w : X) (hw : w ≠ 0) : X ≃ₗᵢ[ℝ] X := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  let f : X →ₗ[ℝ] X :=
    { toFun := fun x => x - (2 * @inner ℝ X _ x w / ‖w‖ ^ 2) • w
      map_add' := fun x y => by
        rw [inner_add_left, mul_add, add_div, add_smul]
        abel
      map_smul' := fun c x => by
        simp only [RingHom.id_apply, inner_smul_left, RCLike.conj_to_real]
        rw [show 2 * (c * @inner ℝ X _ x w) / ‖w‖ ^ 2 = c * (2 * @inner ℝ X _ x w / ‖w‖ ^ 2) by ring,
          mul_smul, smul_sub] }
  have hnorm : ∀ x : X, ‖f x‖ = ‖x‖ := by
    intro x
    have hsq : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right]
      rw [mul_pow, sq_abs]
      field_simp [hw2]
      ring
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  have hinv : ∀ x : X, f (f x) = x := by
    intro x
    dsimp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    have hinner : @inner ℝ X _ (x - (2 * @inner ℝ X _ x w / ‖w‖ ^ 2) • w) w =
        -@inner ℝ X _ x w := by
      rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
      field_simp [hw2]
      ring
    rw [hinner]
    rw [show 2 * -@inner ℝ X _ x w / ‖w‖ ^ 2 = -(2 * @inner ℝ X _ x w / ‖w‖ ^ 2) by ring,
      neg_smul, sub_neg_eq_add, sub_add_cancel]
  exact
    { toFun := f
      invFun := f
      map_add' := f.map_add
      map_smul' := f.map_smul
      left_inv := hinv
      right_inv := hinv
      norm_map' := hnorm }

private lemma householder_apply (w : X) (hw : w ≠ 0) (x : X) :
    householder w hw x = x - (2 * @inner ℝ X _ x w / ‖w‖ ^ 2) • w := rfl

private lemma exists_isometry_to_e0 (z : X) :
    ∃ L : X ≃ₗᵢ[ℝ] X, L z = ‖z‖ • e0 := by
  by_cases hz : z = ‖z‖ • e0
  · exact ⟨LinearIsometryEquiv.refl ℝ X, hz⟩
  · let w : X := z - ‖z‖ • e0
    have hw : w ≠ 0 := sub_ne_zero.mpr hz
    refine ⟨householder w hw, ?_⟩
    rw [householder_apply]
    have hw_sq : ‖w‖ ^ 2 = 2 * @inner ℝ X _ z w := by
      dsimp only [w]
      rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z), norm_e0, mul_one,
        inner_smul_right]
      ring
    have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    rw [← hw_sq, div_self hw2, one_smul]
    dsimp only [w]
    abel

private noncomputable def splitX : X ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Y) := by
  let toFun : X → WithLp 2 (ℝ × Y) := fun x =>
    WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun i : Fin 2 => x i.succ))
  let invFun : WithLp 2 (ℝ × Y) → X := fun p =>
    WithLp.toLp 2 (Fin.cons (WithLp.ofLp p).1 (fun i : Fin 2 => (WithLp.ofLp p).2 i))
  refine
    { toFun := toFun
      invFun := invFun
      map_add' := fun x y => by
        apply (WithLp.equiv 2 (ℝ × Y)).injective
        apply Prod.ext
        · rfl
        · ext i; rfl
      map_smul' := fun c x => by
        apply (WithLp.equiv 2 (ℝ × Y)).injective
        apply Prod.ext
        · rfl
        · ext i; rfl
      left_inv := fun x => by
        ext i
        fin_cases i <;> rfl
      right_inv := fun p => by
        apply (WithLp.equiv 2 (ℝ × Y)).injective
        apply Prod.ext
        · rfl
        · ext i; rfl
      norm_map' := fun x => by
        change ‖toFun x‖ = ‖x‖
        have hsq : ‖toFun x‖ ^ 2 = ‖x‖ ^ 2 := by
          dsimp only [toFun]
          rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          simp [Fin.sum_univ_three, Fin.sum_univ_two, Real.norm_eq_abs]
          ring
        nlinarith [norm_nonneg (toFun x), norm_nonneg x] }

private lemma measurePreserving_splitX_prod :
    MeasurePreserving ((MeasurableEquiv.toLp 2 (ℝ × Y)).symm ∘ splitX) volume volume :=
  (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ Y).comp splitX.measurePreserving

private lemma ball_inter_vol_e0 (r : ℝ) (hr0 : 0 ≤ r) (hr2 : r < 2) :
    (∫ x : X, (Metric.ball (0 : X) 1).indicator (fun _ => (1 : ℝ)) x *
        (Metric.ball (0 : X) 1).indicator (fun _ => (1 : ℝ)) (x - r • e0)) =
      Real.pi * (4 / 3 - r + r ^ 3 / 12) := by
  let B : Set X := Metric.ball (0 : X) 1
  let e : X ≃ᵐ ℝ × Y := splitX.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (ℝ × Y)).symm
  have he_mp : MeasurePreserving e volume volume := measurePreserving_splitX_prod
  let g : ℝ × Y → ℝ := fun p =>
    if p.1 ^ 2 + ‖p.2‖ ^ 2 < 1 ∧ (p.1 - r) ^ 2 + ‖p.2‖ ^ 2 < 1 then 1 else 0
  have hcomp : ∀ x : X,
      B.indicator (fun _ => (1 : ℝ)) x * B.indicator (fun _ => (1 : ℝ)) (x - r • e0) = g (e x) := by
    intro x
    have hnorm1 : ‖x‖ ^ 2 = (e x).1 ^ 2 + ‖(e x).2‖ ^ 2 := by
      have := splitX.norm_map x
      have hsq : ‖splitX x‖ ^ 2 = ‖x‖ ^ 2 := by rw [this]
      rw [← hsq]
      change ‖WithLp.toLp 2 (e x)‖ ^ 2 = (e x).1 ^ 2 + ‖(e x).2‖ ^ 2
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs]
    have hnorm2 : ‖x - r • e0‖ ^ 2 = ((e x).1 - r) ^ 2 + ‖(e x).2‖ ^ 2 := by
      have hsub : splitX (x - r • e0) = WithLp.toLp 2 ((e x).1 - r, (e x).2) := by
        apply (WithLp.equiv 2 (ℝ × Y)).injective
        apply Prod.ext
        · simp [e, splitX, e0]
        · ext i
          fin_cases i <;> simp [e, splitX, e0, EuclideanSpace.single]
      have hsq : ‖x - r • e0‖ ^ 2 = ‖splitX (x - r • e0)‖ ^ 2 := by rw [splitX.norm_map]
      rw [hsq, hsub, WithLp.prod_norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs]
    have hmem1 : x ∈ B ↔ (e x).1 ^ 2 + ‖(e x).2‖ ^ 2 < 1 := by
      dsimp only [B]
      rw [Metric.mem_ball, dist_zero_right]
      constructor
      · intro h
        rw [← hnorm1]
        nlinarith [norm_nonneg x]
      · intro h
        rw [← hnorm1] at h
        nlinarith [norm_nonneg x]
    have hmem2 : x - r • e0 ∈ B ↔ ((e x).1 - r) ^ 2 + ‖(e x).2‖ ^ 2 < 1 := by
      dsimp only [B]
      rw [Metric.mem_ball, dist_zero_right]
      constructor
      · intro h
        rw [← hnorm2]
        nlinarith [norm_nonneg (x - r • e0)]
      · intro h
        rw [← hnorm2] at h
        nlinarith [norm_nonneg (x - r • e0)]
    dsimp only [g]
    by_cases h1 : x ∈ B
    · by_cases h2 : x - r • e0 ∈ B
      · simp [indicator_of_mem h1, indicator_of_mem h2, hmem1.mp h1, hmem2.mp h2]
      · simp [indicator_of_mem h1, indicator_of_notMem h2, hmem1.mp h1, mt hmem2.mpr h2]
    · simp [indicator_of_notMem h1, mt hmem1.mpr h1]
  change (∫ x : X, B.indicator (fun _ => (1 : ℝ)) x * B.indicator (fun _ => (1 : ℝ)) (x - r • e0)) = _
  simp_rw [hcomp]
  rw [he_mp.integral_comp' g]
  have hg_int : Integrable g (volume.prod volume) := by
    have hdom : Integrable (fun p : ℝ × Y =>
        (Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ)) p.1 *
        (Metric.ball (0 : Y) 1).indicator (fun _ => (1 : ℝ)) p.2) (volume.prod volume) := by
      have h1 : Integrable ((Ioo (-1 : ℝ) 1).indicator (fun _ => (1 : ℝ))) volume :=
        (integrableOn_const (hs := measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo
      have h2 : Integrable ((Metric.ball (0 : Y) 1).indicator (fun _ => (1 : ℝ))) volume :=
        (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
      exact h1.mul_prod h2
    have hmeas : Measurable g := by
      dsimp only [g]
      refine Measurable.ite ?_ measurable_const measurable_const
      change MeasurableSet ({a : ℝ × Y | a.1 ^ 2 + ‖a.2‖ ^ 2 < 1} ∩ {a : ℝ × Y | (a.1 - r) ^ 2 + ‖a.2‖ ^ 2 < 1})
      refine MeasurableSet.inter ?_ ?_
      · exact measurableSet_lt ((measurable_fst.pow_const 2).add (continuous_norm.measurable.comp measurable_snd |>.pow_const 2)) measurable_const
      · exact measurableSet_lt (((measurable_fst.sub measurable_const).pow_const 2).add (continuous_norm.measurable.comp measurable_snd |>.pow_const 2)) measurable_const
    refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    dsimp only [g]
    split_ifs with hp
    · have hp1 : p.1 ∈ Ioo (-1 : ℝ) 1 := by
        rw [mem_Ioo]
        have : p.1 ^ 2 < 1 := by nlinarith [sq_nonneg ‖p.2‖]
        constructor <;> nlinarith
      have hp2 : p.2 ∈ Metric.ball (0 : Y) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        have : ‖p.2‖ ^ 2 < 1 := by nlinarith [sq_nonneg p.1]
        nlinarith [norm_nonneg p.2]
      simp [indicator_of_mem hp1, indicator_of_mem hp2]
    · simp only [norm_zero]
      exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
        (indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [Measure.volume_eq_prod, integral_prod g hg_int]
  -- Evaluate the inner integral over Y for each t : ℝ
  have hinner : ∀ t : ℝ, (∫ y : Y, g (t, y)) =
      (Ioo (r - 1) 1).indicator (fun s => Real.pi * (1 - max (s ^ 2) ((s - r) ^ 2))) t := by
    intro t
    by_cases ht : t ∈ Ioo (r - 1) 1
    · rw [indicator_of_mem ht]
      let m : ℝ := max (t ^ 2) ((t - r) ^ 2)
      have hm_lt1 : m < 1 := by
        dsimp only [m]
        rw [max_lt_iff]
        have h1 : -1 < t := by linarith [ht.1]
        have h2 : t < 1 := ht.2
        have h3 : -1 < t - r := by linarith [ht.1]
        have h4 : t - r < 1 := by linarith [ht.2]
        constructor <;> nlinarith
      let ρ : ℝ := Real.sqrt (1 - m)
      have hρ_nn : 0 ≤ ρ := Real.sqrt_nonneg _
      have hρ_sq : ρ ^ 2 = 1 - m := Real.sq_sqrt (by linarith)
      have hfun : (fun y : Y => g (t, y)) = (Metric.ball (0 : Y) ρ).indicator (fun _ => (1 : ℝ)) := by
        funext y
        dsimp only [g]
        have hiff : (t ^ 2 + ‖y‖ ^ 2 < 1 ∧ (t - r) ^ 2 + ‖y‖ ^ 2 < 1) ↔ y ∈ Metric.ball (0 : Y) ρ := by
          rw [Metric.mem_ball, dist_zero_right]
          have h1 : (t ^ 2 + ‖y‖ ^ 2 < 1 ∧ (t - r) ^ 2 + ‖y‖ ^ 2 < 1) ↔ ‖y‖ ^ 2 < 1 - m := by
            dsimp only [m]
            constructor
            · rintro ⟨ha, hb⟩
              have : max (t ^ 2) ((t - r) ^ 2) < 1 - ‖y‖ ^ 2 := max_lt (by linarith) (by linarith)
              linarith
            · intro h
              have hm1 : t ^ 2 ≤ max (t ^ 2) ((t - r) ^ 2) := le_max_left _ _
              have hm2 : (t - r) ^ 2 ≤ max (t ^ 2) ((t - r) ^ 2) := le_max_right _ _
              constructor <;> linarith
          rw [h1, ← hρ_sq]
          constructor
          · intro h; nlinarith [norm_nonneg y, hρ_nn]
          · intro h; nlinarith [norm_nonneg y, hρ_nn]
        by_cases hy : y ∈ Metric.ball (0 : Y) ρ
        · simp only [hiff.mpr hy, and_self, ↓reduceIte, indicator_of_mem hy]
        · simp only [mt hiff.mp hy, ↓reduceIte, indicator_of_notMem hy]
      rw [hfun, integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_one,
        Measure.real_def, EuclideanSpace.volume_ball_fin_two,
        ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ_nn,
        ENNReal.toReal_ofReal Real.pi_pos.le, hρ_sq, mul_comm]
    · rw [indicator_of_notMem ht]
      have h0 : ∀ y : Y, g (t, y) = 0 := by
        intro y
        dsimp only [g]
        have hnot : ¬ (t ^ 2 + ‖y‖ ^ 2 < 1 ∧ (t - r) ^ 2 + ‖y‖ ^ 2 < 1) := by
          rintro ⟨h1, h2⟩
          apply ht
          rw [mem_Ioo]
          have ht1 : t ^ 2 < 1 := by nlinarith [sq_nonneg ‖y‖]
          have ht2 : (t - r) ^ 2 < 1 := by nlinarith [sq_nonneg ‖y‖]
          constructor <;> nlinarith
        simp only [hnot, ↓reduceIte]
      simp [h0]
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo,
    MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : r - 1 ≤ 1)]
  have hmid_le1 : r - 1 ≤ r / 2 := by linarith
  have hmid_le2 : r / 2 ≤ 1 := by linarith
  have hcont_f : Continuous (fun s : ℝ => Real.pi * (1 - max (s ^ 2) ((s - r) ^ 2))) :=
    continuous_const.mul (continuous_const.sub ((continuous_pow 2).max ((continuous_id.sub continuous_const).pow 2)))
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_f.intervalIntegrable (r - 1) (r / 2))
    (hcont_f.intervalIntegrable (r / 2) 1)]
  have hleft : ∫ s in (r - 1)..(r / 2), Real.pi * (1 - max (s ^ 2) ((s - r) ^ 2)) =
      Real.pi * (2 / 3 - r / 2 + r ^ 3 / 24) := by
    have hcongr : ∫ s in (r - 1)..(r / 2), Real.pi * (1 - max (s ^ 2) ((s - r) ^ 2)) =
        ∫ s in (r - 1)..(r / 2), Real.pi * (1 - (s - r) ^ 2) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hmid_le1] at hs
      have hmax : max (s ^ 2) ((s - r) ^ 2) = (s - r) ^ 2 :=
        max_eq_right (by nlinarith [hs.2])
      rw [hmax]
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => 1 - u ^ 2) r,
      intervalIntegral.integral_sub intervalIntegrable_const ((continuous_pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_pow]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring
  have hright : ∫ s in (r / 2)..1, Real.pi * (1 - max (s ^ 2) ((s - r) ^ 2)) =
      Real.pi * (2 / 3 - r / 2 + r ^ 3 / 24) := by
    have hcongr : ∫ s in (r / 2)..1, Real.pi * (1 - max (s ^ 2) ((s - r) ^ 2)) =
        ∫ s in (r / 2)..1, Real.pi * (1 - s ^ 2) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le hmid_le2] at hs
      have hmax : max (s ^ 2) ((s - r) ^ 2) = s ^ 2 :=
        max_eq_left (by nlinarith [hs.1])
      rw [hmax]
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const ((continuous_pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_const, integral_pow]
    simp only [smul_eq_mul, Nat.cast_ofNat]
    ring
  rw [hleft, hright]
  ring

private lemma ball_inter_vol (z : X) :
    (∫ x : X, (Metric.ball (0 : X) 1).indicator (fun _ => (1 : ℝ)) x *
        (Metric.ball (0 : X) 1).indicator (fun _ => (1 : ℝ)) (x - z)) =
      if ‖z‖ < 2 then Real.pi * (4 / 3 - ‖z‖ + ‖z‖ ^ 3 / 12) else 0 := by
  let B : Set X := Metric.ball (0 : X) 1
  by_cases hz : ‖z‖ < 2
  · simp only [hz, ↓reduceIte]
    rcases exists_isometry_to_e0 z with ⟨L, hLz⟩
    have hcomp : ∀ x : X,
        B.indicator (fun _ => (1 : ℝ)) x * B.indicator (fun _ => (1 : ℝ)) (x - z) =
        B.indicator (fun _ => (1 : ℝ)) (L x) * B.indicator (fun _ => (1 : ℝ)) (L x - ‖z‖ • e0) := by
      intro x
      have h1 : x ∈ B ↔ L x ∈ B := by
        simp [B, Metric.mem_ball, dist_zero_right, L.norm_map]
      have h2 : x - z ∈ B ↔ L x - ‖z‖ • e0 ∈ B := by
        simp only [B, Metric.mem_ball, dist_zero_right]
        rw [← hLz, ← map_sub L x z, L.norm_map]
      by_cases hx1 : x ∈ B <;> by_cases hx2 : x - z ∈ B
      · simp [indicator_of_mem hx1, indicator_of_mem hx2,
          indicator_of_mem (h1.mp hx1), indicator_of_mem (h2.mp hx2)]
      · simp [indicator_of_mem hx1, indicator_of_notMem hx2,
          indicator_of_mem (h1.mp hx1), indicator_of_notMem (mt h2.mpr hx2)]
      · simp [indicator_of_notMem hx1, indicator_of_notMem (mt h1.mpr hx1)]
      · simp [indicator_of_notMem hx1, indicator_of_notMem (mt h1.mpr hx1)]
    change (∫ x : X, B.indicator (fun _ => (1 : ℝ)) x * B.indicator (fun _ => (1 : ℝ)) (x - z)) = _
    simp_rw [hcomp]
    have hLmp : MeasurePreserving L.toMeasurableEquiv volume volume := L.measurePreserving
    change (∫ x : X, B.indicator (fun _ => (1 : ℝ)) (L.toMeasurableEquiv x) *
      B.indicator (fun _ => (1 : ℝ)) (L.toMeasurableEquiv x - ‖z‖ • e0)) = _
    rw [hLmp.integral_comp'
      (fun y => B.indicator (fun _ => (1 : ℝ)) y * B.indicator (fun _ => (1 : ℝ)) (y - ‖z‖ • e0))]
    exact ball_inter_vol_e0 ‖z‖ (norm_nonneg z) hz
  · simp only [hz, ↓reduceIte]
    have h0 : ∀ x : X,
        B.indicator (fun _ => (1 : ℝ)) x * B.indicator (fun _ => (1 : ℝ)) (x - z) = 0 := by
      intro x
      by_cases hx1 : x ∈ B
      · have hx2 : x - z ∉ B := by
          intro h2
          apply hz
          have h1' : ‖x‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using hx1
          have h2' : ‖x - z‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using h2
          have htri : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
            have heq : z = x - (x - z) := by abel
            conv_lhs => rw [heq]
            exact norm_sub_le x (x - z)
          linarith
        simp [indicator_of_notMem hx2]
      · simp [indicator_of_notMem hx1]
    change (∫ x : X, B.indicator (fun _ => (1 : ℝ)) x * B.indicator (fun _ => (1 : ℝ)) (x - z)) = 0
    simp_rw [h0]
    exact integral_zero _ _

end PeakBallRieszAux

theorem Conjectures.Tfc.PeakBallRiesz : (by
    classical
    exact
    let X := EuclideanSpace ℝ (Fin 3);
    let B := Metric.ball (0:X) 1;
    let ω := (MeasureTheory.volume B).toReal;
    (∫ x in B, ∫ y in B, ‖x-y‖^((-2):ℝ) ∂MeasureTheory.volume ∂MeasureTheory.volume)
      = (9:ℝ)/4 * ω^2) := by
  classical
  intro X B ω
  have hω_eq : ω = Real.pi * 4 / 3 := by
    dsimp only [ω, B]
    rw [EuclideanSpace.volume_ball_fin_three]
    simp [ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ Real.pi * 4 / 3)]
  -- Step 1: Rewrite double integral over B × B via z = x - y
  have hinner_shift : ∀ x : X,
      (∫ y in B, ‖x - y‖ ^ (-2 : ℝ)) =
      ∫ z : X, B.indicator (fun _ => (1 : ℝ)) (x - z) * ‖z‖ ^ (-2 : ℝ) := by
    intro x
    rw [← integral_indicator measurableSet_ball]
    have h1 : (fun y : X => B.indicator (fun w => ‖x - w‖ ^ (-2 : ℝ)) y) =
        (fun y : X => B.indicator (fun _ => (1 : ℝ)) y * ‖x - y‖ ^ (-2 : ℝ)) := by
      funext y
      by_cases hy : y ∈ B <;> simp [hy]
    rw [h1]
    exact (integral_sub_left_eq_self
      (fun y : X => B.indicator (fun _ => (1 : ℝ)) y * ‖x - y‖ ^ (-2 : ℝ)) volume x).symm.trans (by
      congr 1; funext z; simp)
  have hlhs_eq : (∫ x in B, ∫ y in B, ‖x - y‖ ^ (-2 : ℝ)) =
      ∫ x : X, ∫ z : X,
        B.indicator (fun _ => (1 : ℝ)) x * B.indicator (fun _ => (1 : ℝ)) (x - z) * ‖z‖ ^ (-2 : ℝ) := by
    rw [← integral_indicator measurableSet_ball]
    congr 1; funext x
    change B.indicator (fun x => ∫ y in B, ‖x - y‖ ^ (-2 : ℝ)) x = _
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      simp only [one_mul, hinner_shift x]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]
      simp only [zero_mul, integral_zero]
  -- Step 2: Joint integrability for Fubini
  have hker_int : Integrable (fun z : X => (Metric.ball (0 : X) 2).indicator (fun w : X => ‖w‖ ^ (-2 : ℝ)) z) volume := by
    rw [integrable_indicator_iff measurableSet_ball]
    let f₁ : ℝ → ℝ := fun r => r ^ (-2 : ℝ)
    refine (integrableOn_fun_norm_addHaar (volume : Measure X) (f := f₁) (r := 2)).mpr ?_
    have hdim : Module.finrank ℝ X = 3 := by simp [X]
    rw [hdim]
    refine (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := (1 : ℝ))).congr_fun ?_ measurableSet_Ioo
    intro r hr
    change (1 : ℝ) = r ^ (3 - 1) • r ^ (-2 : ℝ)
    rw [show (3 - 1 : ℕ) = 2 by norm_num, smul_eq_mul, ← Real.rpow_natCast r 2,
      ← Real.rpow_add hr.1]
    norm_num
  have hB_int : Integrable (B.indicator (fun _ : X => (1 : ℝ))) volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have hF_int : Integrable (Function.uncurry fun x z : X =>
      B.indicator (fun _ => (1 : ℝ)) x * B.indicator (fun _ => (1 : ℝ)) (x - z) * ‖z‖ ^ (-2 : ℝ))
      (volume.prod volume) := by
    have hdom : Integrable (fun p : X × X =>
        B.indicator (fun _ => (1 : ℝ)) p.1 *
        (Metric.ball (0 : X) 2).indicator (fun w : X => ‖w‖ ^ (-2 : ℝ)) p.2) (volume.prod volume) :=
      hB_int.mul_prod hker_int
    have hmeas : Measurable (Function.uncurry fun x z : X =>
        B.indicator (fun _ => (1 : ℝ)) x * B.indicator (fun _ => (1 : ℝ)) (x - z) * ‖z‖ ^ (-2 : ℝ)) := by
      have h1 : Measurable (fun p : X × X => B.indicator (fun _ => (1 : ℝ)) p.1) :=
        (measurable_const.indicator measurableSet_ball).comp measurable_fst
      have h2 : Measurable (fun p : X × X => B.indicator (fun _ => (1 : ℝ)) (p.1 - p.2)) :=
        (measurable_const.indicator measurableSet_ball).comp (measurable_fst.sub measurable_snd)
      have h3 : Measurable (fun p : X × X => ‖p.2‖ ^ (-2 : ℝ)) :=
        (continuous_norm.measurable.comp measurable_snd).pow_const _
      exact (h1.mul h2).mul h3
    refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    dsimp only [Function.uncurry]
    by_cases h1 : p.1 ∈ B
    · by_cases h2 : p.1 - p.2 ∈ B
      · have hp2 : p.2 ∈ Metric.ball (0 : X) 2 := by
          rw [Metric.mem_ball, dist_zero_right]
          have ha : ‖p.1‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using h1
          have hb : ‖p.1 - p.2‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using h2
          have htri : ‖p.2‖ ≤ ‖p.1‖ + ‖p.1 - p.2‖ := by
            have heq : p.2 = p.1 - (p.1 - p.2) := by abel
            conv_lhs => rw [heq]
            exact norm_sub_le p.1 (p.1 - p.2)
          linarith
        simp only [indicator_of_mem h1, indicator_of_mem h2, indicator_of_mem hp2, one_mul]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      · simp only [indicator_of_mem h1, indicator_of_notMem h2, mul_zero, zero_mul, norm_zero, one_mul]
        exact indicator_nonneg (fun w _ => Real.rpow_nonneg (norm_nonneg w) _) p.2
    · simp only [indicator_of_notMem h1, zero_mul, norm_zero]
      exact le_rfl
  rw [hlhs_eq, integral_integral_swap hF_int]
  simp_rw [integral_mul_const]
  have hvol_z : ∀ z : X,
      (∫ x : X, B.indicator (fun _ => (1 : ℝ)) x * B.indicator (fun _ => (1 : ℝ)) (x - z)) * ‖z‖ ^ (-2 : ℝ) =
      (fun r : ℝ => (if r < 2 then Real.pi * (4 / 3 - r + r ^ 3 / 12) else 0) * r ^ (-2 : ℝ)) ‖z‖ := by
    intro z
    rw [PeakBallRieszAux.ball_inter_vol z]
  simp_rw [hvol_z]
  -- Step 3: Radial integration via integral_fun_norm_addHaar
  let f₂ : ℝ → ℝ := fun r => (if r < 2 then Real.pi * (4 / 3 - r + r ^ 3 / 12) else 0) * r ^ (-2 : ℝ)
  have hvol := integral_fun_norm_addHaar (volume : Measure X) f₂
  have hdim : Module.finrank ℝ X = 3 := by simp [X]
  have hball : (volume : Measure X).real (ball (0 : X) 1) = ω := rfl
  rw [hdim, hball, nsmul_eq_mul, smul_eq_mul] at hvol
  change (∫ z : X, f₂ ‖z‖) = (9 : ℝ) / 4 * ω ^ 2
  rw [hvol]
  dsimp only [f₂]
  have hrad : ∫ r in Ioi (0 : ℝ), r ^ (3 - 1) •
      ((if r < 2 then Real.pi * (4 / 3 - r + r ^ 3 / 12) else 0) * r ^ (-2 : ℝ)) = Real.pi := by
    have hsplit : Ioi (0 : ℝ) = Ioo 0 2 ∪ Ici 2 := (Ioo_union_Ici_eq_Ioi (by norm_num : (0 : ℝ) < 2)).symm
    have h1_int : IntegrableOn (fun r : ℝ => r ^ (3 - 1) •
        ((if r < 2 then Real.pi * (4 / 3 - r + r ^ 3 / 12) else 0) * r ^ (-2 : ℝ))) (Ioo 0 2) volume := by
      have hcont : ContinuousOn (fun r : ℝ => Real.pi * (4 / 3 - r + r ^ 3 / 12)) (Icc 0 2) :=
        (continuous_const.mul ((continuous_const.sub continuous_id).add ((continuous_pow 3).div_const 12))).continuousOn
      refine (hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun ?_ measurableSet_Ioo
      intro r hr
      simp only [hr.2, ↓reduceIte, show (3 - 1 : ℕ) = 2 by norm_num, smul_eq_mul]
      have hr2 : r ^ 2 * r ^ (-2 : ℝ) = 1 := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr.1]; norm_num
      calc
        Real.pi * (4 / 3 - r + r ^ 3 / 12) = (r ^ 2 * r ^ (-2 : ℝ)) * (Real.pi * (4 / 3 - r + r ^ 3 / 12)) := by
          rw [hr2, one_mul]
        _ = r ^ 2 * (Real.pi * (4 / 3 - r + r ^ 3 / 12) * r ^ (-2 : ℝ)) := by ring
    have h2_int : IntegrableOn (fun r : ℝ => r ^ (3 - 1) •
        ((if r < 2 then Real.pi * (4 / 3 - r + r ^ 3 / 12) else 0) * r ^ (-2 : ℝ))) (Ici 2) volume := by
      refine (integrableOn_zero (μ := volume) (s := Ici (2 : ℝ))).congr_fun ?_ measurableSet_Ici
      intro r hr
      simp [not_lt.mpr (mem_Ici.mp hr)]
    have hdisj : Disjoint (Ioo (0 : ℝ) 2) (Ici 2) :=
      Set.disjoint_left.mpr fun _ hx1 hx2 => not_le.mpr hx1.2 hx2
    rw [hsplit, setIntegral_union hdisj measurableSet_Ici h1_int h2_int]
    have h2_val : ∫ r in Ici (2 : ℝ), r ^ (3 - 1) •
        ((if r < 2 then Real.pi * (4 / 3 - r + r ^ 3 / 12) else 0) * r ^ (-2 : ℝ)) = 0 := by
      have : Set.EqOn (fun r : ℝ => r ^ (3 - 1) •
          ((if r < 2 then Real.pi * (4 / 3 - r + r ^ 3 / 12) else 0) * r ^ (-2 : ℝ))) (fun _ => 0) (Ici 2) := by
        intro r hr
        simp [not_lt.mpr (mem_Ici.mp hr)]
      rw [setIntegral_congr_fun measurableSet_Ici this, integral_zero]
    have h1_val : ∫ r in Ioo (0 : ℝ) 2, r ^ (3 - 1) •
        ((if r < 2 then Real.pi * (4 / 3 - r + r ^ 3 / 12) else 0) * r ^ (-2 : ℝ)) = Real.pi := by
      have heq : ∫ r in Ioo (0 : ℝ) 2, r ^ (3 - 1) •
          ((if r < 2 then Real.pi * (4 / 3 - r + r ^ 3 / 12) else 0) * r ^ (-2 : ℝ)) =
          ∫ r in Ioo (0 : ℝ) 2, Real.pi * (4 / 3 - r + r ^ 3 / 12) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun r hr => ?_
        simp only [hr.2, ↓reduceIte, show (3 - 1 : ℕ) = 2 by norm_num, smul_eq_mul]
        have hr2 : r ^ 2 * r ^ (-2 : ℝ) = 1 := by
          rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr.1]; norm_num
        calc
          r ^ 2 * (Real.pi * (4 / 3 - r + r ^ 3 / 12) * r ^ (-2 : ℝ))
              = (r ^ 2 * r ^ (-2 : ℝ)) * (Real.pi * (4 / 3 - r + r ^ 3 / 12)) := by ring
          _ = Real.pi * (4 / 3 - r + r ^ 3 / 12) := by rw [hr2, one_mul]
      rw [heq, MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
        intervalIntegral.integral_const_mul]
      have hpoly : ∫ x in (0 : ℝ)..2, ((4 : ℝ) / 3 - x + x ^ 3 / 12) = 1 := by
        let F : ℝ → ℝ := fun x => (4 : ℝ) / 3 * x - x ^ 2 / 2 + x ^ 4 / 48
        have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt F ((4 : ℝ) / 3 - x + x ^ 3 / 12) x := by
          intro x _
          have h1 : HasDerivAt (fun t : ℝ => (4 : ℝ) / 3 * t) ((4 : ℝ) / 3 * 1) x :=
            (hasDerivAt_id x).const_mul ((4 : ℝ) / 3)
          have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ((2 * x ^ (2 - 1)) / 2) x :=
            (hasDerivAt_pow 2 x).div_const 2
          have h3 : HasDerivAt (fun t : ℝ => t ^ 4 / 48) ((4 * x ^ (4 - 1)) / 48) x :=
            (hasDerivAt_pow 4 x).div_const 48
          convert (h1.sub h2).add h3 using 1
          ring
        have hint : IntervalIntegrable (fun x : ℝ => (4 : ℝ) / 3 - x + x ^ 3 / 12) volume 0 2 :=
          ((continuous_const.sub continuous_id).add ((continuous_pow 3).div_const 12)).intervalIntegrable 0 2
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
        dsimp only [F]
        norm_num
      rw [hpoly, mul_one]
    rw [h1_val, h2_val, add_zero]
  rw [hrad, hω_eq]
  ring
