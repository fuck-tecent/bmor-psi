import Mathlib

open Complex Real Set Filter Topology MeasureTheory FourierTransform
open scoped BigOperators Classical

namespace GouChowla

noncomputable section

/-- Normalized boxcar supported on `[-ρ, ρ]`. -/
def boxcar0 (ρ u : ℝ) : ℝ :=
  if |u| ≤ ρ then 1 / (2 * ρ) else 0

/-- `m`-fold convolution of `boxcar0 ρ` (valid for `m ≥ 1`). -/
def boxcarConv : ℕ → ℝ → ℝ → ℝ
  | 0, _, _ => 0
  | 1, ρ, u => boxcar0 ρ u
  | m + 2, ρ, u => ∫ v : ℝ, boxcarConv (m + 1) ρ (u - v) * boxcar0 ρ v

/-- Complex cardinal hyperbolic sine `sinh z / z` with removable value `1` at `0`. -/
def sincC (z : ℂ) : ℂ :=
  if z = 0 then 1 else Complex.sinh z / z

lemma boxcar0_nonneg {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) : 0 ≤ boxcar0 ρ u := by
  unfold boxcar0; split_ifs <;> positivity

lemma boxcar0_le_inv {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) : boxcar0 ρ u ≤ 1 / (2 * ρ) := by
  unfold boxcar0; split_ifs <;> [exact le_rfl; positivity]

lemma boxcar0_eq_zero_of_abs_gt {ρ u : ℝ} (hu : ρ < |u|) : boxcar0 ρ u = 0 := by
  unfold boxcar0
  have h : ¬ |u| ≤ ρ := not_le.mpr hu
  simp only [h, ↓reduceIte]

lemma boxcar0_measurable (ρ : ℝ) : Measurable (boxcar0 ρ) := by
  unfold boxcar0
  exact Measurable.ite (measurableSet_le measurable_abs measurable_const) measurable_const measurable_const

lemma boxcar0_integrable (ρ : ℝ) : Integrable (boxcar0 ρ) := by
  have heq : boxcar0 ρ = Set.indicator (Set.Icc (-ρ) ρ) (fun _ => 1 / (2 * ρ)) := by
    funext u; simp only [boxcar0, Set.indicator, Set.mem_Icc, abs_le]
  rw [heq]
  exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc

lemma boxcar0_intervalIntegrable (ρ a b : ℝ) :
    IntervalIntegrable (boxcar0 ρ) volume a b :=
  (boxcar0_integrable ρ).intervalIntegrable

lemma boxcar0_integral_eq_one {ρ : ℝ} (hρ : 0 < ρ) : ∫ u : ℝ, boxcar0 ρ u = 1 := by
  have heq : boxcar0 ρ = Set.indicator (Set.Icc (-ρ) ρ) (fun _ => 1 / (2 * ρ)) := by
    funext u; simp only [boxcar0, Set.indicator, Set.mem_Icc, abs_le]
  rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (by linarith)]
  have h2ρ : 2 * ρ ≠ 0 := by linarith
  field_simp [h2ρ]
  ring

lemma boxcar0_integral_mul_eq_interval {ρ : ℝ} (hρ : 0 < ρ) (f : ℝ → ℝ) :
    ∫ v : ℝ, f v * boxcar0 ρ v = (1 / (2 * ρ)) * ∫ v in (-ρ)..ρ, f v := by
  have heq : (fun v => f v * boxcar0 ρ v) =
      Set.indicator (Set.Icc (-ρ) ρ) (fun v => (1 / (2 * ρ)) * f v) := by
    funext v
    simp only [boxcar0, Set.indicator, Set.mem_Icc, abs_le]
    split_ifs <;> ring
  rw [heq, integral_indicator measurableSet_Icc]
  have hae : (Set.Ioc (-ρ) ρ : Set ℝ) =ᵐ[volume] Set.Icc (-ρ) ρ := Ioc_ae_eq_Icc
  rw [← setIntegral_congr_set hae, ← intervalIntegral.integral_of_le (by linarith : -ρ ≤ ρ),
    intervalIntegral.integral_const_mul]

lemma boxcarConv_two_eq {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    boxcarConv 2 ρ u = (1 / (2 * ρ)) * ∫ w in (u - ρ)..(u + ρ), boxcar0 ρ w := by
  change ∫ v : ℝ, boxcar0 ρ (u - v) * boxcar0 ρ v = _
  rw [boxcar0_integral_mul_eq_interval hρ (fun v => boxcar0 ρ (u - v))]
  congr 1
  have h1 := intervalIntegral.integral_comp_sub_left (fun w => boxcar0 ρ w) u (a := -ρ) (b := ρ)
  simp [sub_neg_eq_add] at h1 ⊢

lemma boxcarConv_two_lipschitz {ρ : ℝ} (hρ : 0 < ρ) (u₁ u₂ : ℝ) :
    |boxcarConv 2 ρ u₁ - boxcarConv 2 ρ u₂| ≤ (1 / (2 * ρ ^ 2)) * |u₁ - u₂| := by
  rw [boxcarConv_two_eq hρ u₁, boxcarConv_two_eq hρ u₂, ← mul_sub, abs_mul,
    abs_of_pos (by positivity : 0 < 1 / (2 * ρ))]
  have hdiff : (∫ w in (u₁ - ρ)..(u₁ + ρ), boxcar0 ρ w) -
      (∫ w in (u₂ - ρ)..(u₂ + ρ), boxcar0 ρ w) =
      (∫ w in (u₂ + ρ)..(u₁ + ρ), boxcar0 ρ w) -
      (∫ w in (u₂ - ρ)..(u₁ - ρ), boxcar0 ρ w) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (boxcar0_intervalIntegrable ρ (u₂ - ρ) (u₁ - ρ))
      (boxcar0_intervalIntegrable ρ (u₁ - ρ) (u₁ + ρ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (boxcar0_intervalIntegrable ρ (u₂ - ρ) (u₂ + ρ))
      (boxcar0_intervalIntegrable ρ (u₂ + ρ) (u₁ + ρ))
    linarith
  rw [hdiff]
  have hb1 : |∫ w in (u₂ + ρ)..(u₁ + ρ), boxcar0 ρ w| ≤ (1 / (2 * ρ)) * |u₁ - u₂| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / (2 * ρ))
      (a := u₂ + ρ) (b := u₁ + ρ) (f := boxcar0 ρ) fun w _ => by
        rw [Real.norm_of_nonneg (boxcar0_nonneg hρ w)]
        exact boxcar0_le_inv hρ w
    rw [Real.norm_eq_abs, show (u₁ + ρ) - (u₂ + ρ) = u₁ - u₂ by ring] at h
    exact h
  have hb2 : |∫ w in (u₂ - ρ)..(u₁ - ρ), boxcar0 ρ w| ≤ (1 / (2 * ρ)) * |u₁ - u₂| := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / (2 * ρ))
      (a := u₂ - ρ) (b := u₁ - ρ) (f := boxcar0 ρ) fun w _ => by
        rw [Real.norm_of_nonneg (boxcar0_nonneg hρ w)]
        exact boxcar0_le_inv hρ w
    rw [Real.norm_eq_abs, show (u₁ - ρ) - (u₂ - ρ) = u₁ - u₂ by ring] at h
    exact h
  have htri : |(∫ w in (u₂ + ρ)..(u₁ + ρ), boxcar0 ρ w) -
      (∫ w in (u₂ - ρ)..(u₁ - ρ), boxcar0 ρ w)| ≤
      |∫ w in (u₂ + ρ)..(u₁ + ρ), boxcar0 ρ w| + |∫ w in (u₂ - ρ)..(u₁ - ρ), boxcar0 ρ w| :=
    abs_sub _ _
  have hsum : |(∫ w in (u₂ + ρ)..(u₁ + ρ), boxcar0 ρ w) -
      (∫ w in (u₂ - ρ)..(u₁ - ρ), boxcar0 ρ w)| ≤ (1 / ρ) * |u₁ - u₂| := by
    have heq : (1 / (2 * ρ)) * |u₁ - u₂| + (1 / (2 * ρ)) * |u₁ - u₂| = (1 / ρ) * |u₁ - u₂| := by
      field_simp [hρ.ne']; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (2 * ρ))
  have hrew : (1 / (2 * ρ)) * ((1 / ρ) * |u₁ - u₂|) = (1 / (2 * ρ ^ 2)) * |u₁ - u₂| := by
    field_simp [hρ.ne']
  linarith

lemma boxcarConv_basic {m : ℕ} (hm : 1 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) :
    (∀ u : ℝ, 0 ≤ boxcarConv m ρ u) ∧
    (∀ u : ℝ, boxcarConv m ρ u ≤ 1 / (2 * ρ)) ∧
    (∀ u : ℝ, (m : ℝ) * ρ < |u| → boxcarConv m ρ u = 0) ∧
    Measurable (boxcarConv m ρ) ∧
    (2 ≤ m → ∀ u₁ u₂ : ℝ, |boxcarConv m ρ u₁ - boxcarConv m ρ u₂| ≤ (1 / (2 * ρ ^ 2)) * |u₁ - u₂|) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨boxcar0_nonneg hρ, boxcar0_le_inv hρ, ?_, boxcar0_measurable ρ, fun h2 => by omega⟩
      intro u hu
      exact boxcar0_eq_zero_of_abs_gt (by simpa using hu)
    | succ k' =>
      obtain ⟨hnn, hle, hsupp, hmeas, hlip⟩ := ih (by omega)
      have hint_u : ∀ u : ℝ, Integrable (fun v : ℝ => boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v) := by
        intro u
        refine ((boxcar0_integrable ρ).const_mul (1 / (2 * ρ))).mono' ?_ (Filter.Eventually.of_forall fun v => ?_)
        · exact ((hmeas.comp (measurable_const.sub measurable_id)).mul (boxcar0_measurable ρ)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (mul_nonneg (hnn _) (boxcar0_nonneg hρ _))]
          exact mul_le_mul_of_nonneg_right (hle _) (boxcar0_nonneg hρ _)
      have hnn' : ∀ u : ℝ, 0 ≤ boxcarConv (k' + 2) ρ u := fun u =>
        integral_nonneg fun v => mul_nonneg (hnn _) (boxcar0_nonneg hρ _)
      have hle' : ∀ u : ℝ, boxcarConv (k' + 2) ρ u ≤ 1 / (2 * ρ) := fun u => by
        change ∫ v : ℝ, boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v ≤ 1 / (2 * ρ)
        calc
          ∫ v : ℝ, boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v
            ≤ ∫ v : ℝ, (1 / (2 * ρ)) * boxcar0 ρ v :=
              integral_mono (hint_u u) ((boxcar0_integrable ρ).const_mul _) fun v =>
                mul_le_mul_of_nonneg_right (hle _) (boxcar0_nonneg hρ _)
          _ = 1 / (2 * ρ) := by rw [integral_const_mul, boxcar0_integral_eq_one hρ, mul_one]
      have hsupp' : ∀ u : ℝ, ((k' + 2 : ℕ) : ℝ) * ρ < |u| → boxcarConv (k' + 2) ρ u = 0 := by
        intro u hu
        change ∫ v : ℝ, boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v = 0
        have hzero : ∀ v : ℝ, boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v = 0 := by
          intro v
          by_cases hv : |v| ≤ ρ
          · have huv : ((k' + 1 : ℕ) : ℝ) * ρ < |u - v| := by
              have h1 : |u| - |v| ≤ |u - v| := abs_sub_abs_le_abs_sub u v
              push_cast at hu ⊢
              linarith
            rw [hsupp (u - v) huv, zero_mul]
          · rw [boxcar0_eq_zero_of_abs_gt (lt_of_not_ge hv), mul_zero]
        simp_rw [hzero, integral_zero]
      have hlip' : ∀ u₁ u₂ : ℝ, |boxcarConv (k' + 2) ρ u₁ - boxcarConv (k' + 2) ρ u₂| ≤
          (1 / (2 * ρ ^ 2)) * |u₁ - u₂| := by
        cases k' with
        | zero => exact boxcarConv_two_lipschitz hρ
        | succ k'' =>
          intro u₁ u₂
          have hlip_prev := hlip (by omega)
          change |(∫ v : ℝ, boxcarConv (k'' + 2) ρ (u₁ - v) * boxcar0 ρ v) -
              ∫ v : ℝ, boxcarConv (k'' + 2) ρ (u₂ - v) * boxcar0 ρ v| ≤ (1 / (2 * ρ ^ 2)) * |u₁ - u₂|
          rw [← integral_sub (hint_u u₁) (hint_u u₂)]
          calc
            |∫ v : ℝ, (boxcarConv (k'' + 2) ρ (u₁ - v) * boxcar0 ρ v -
                boxcarConv (k'' + 2) ρ (u₂ - v) * boxcar0 ρ v)|
              ≤ ∫ v : ℝ, |boxcarConv (k'' + 2) ρ (u₁ - v) * boxcar0 ρ v -
                boxcarConv (k'' + 2) ρ (u₂ - v) * boxcar0 ρ v| := by
                simpa [Real.norm_eq_abs] using
                  norm_integral_le_integral_norm (fun v : ℝ =>
                    boxcarConv (k'' + 2) ρ (u₁ - v) * boxcar0 ρ v -
                    boxcarConv (k'' + 2) ρ (u₂ - v) * boxcar0 ρ v)
            _ ≤ ∫ v : ℝ, ((1 / (2 * ρ ^ 2)) * |u₁ - u₂|) * boxcar0 ρ v := by
                refine integral_mono (((hint_u u₁).sub (hint_u u₂)).norm.congr
                  (Filter.Eventually.of_forall fun _ => Real.norm_eq_abs _))
                  ((boxcar0_integrable ρ).const_mul _) fun v => ?_
                rw [← sub_mul, abs_mul, abs_of_nonneg (boxcar0_nonneg hρ v)]
                have h1 := hlip_prev (u₁ - v) (u₂ - v)
                rw [show (u₁ - v) - (u₂ - v) = u₁ - u₂ by ring] at h1
                exact mul_le_mul_of_nonneg_right h1 (boxcar0_nonneg hρ v)
            _ = (1 / (2 * ρ ^ 2)) * |u₁ - u₂| := by
                rw [integral_const_mul, boxcar0_integral_eq_one hρ, mul_one]
      have hcont' : Continuous (boxcarConv (k' + 2) ρ) := by
        rw [Metric.continuous_iff]
        intro u ε hε
        refine ⟨ε * (2 * ρ ^ 2), by positivity, fun x hx => ?_⟩
        rw [Real.dist_eq] at hx ⊢
        have h1 := hlip' x u
        have h2 : (1 / (2 * ρ ^ 2)) * |x - u| < (1 / (2 * ρ ^ 2)) * (ε * (2 * ρ ^ 2)) :=
          mul_lt_mul_of_pos_left hx (by positivity)
        have h3 : (1 / (2 * ρ ^ 2)) * (ε * (2 * ρ ^ 2)) = ε := by field_simp [hρ.ne']
        linarith
      exact ⟨hnn', hle', hsupp', hcont'.measurable, fun _ => hlip'⟩

lemma boxcarConv_nonneg {m : ℕ} (hm : 1 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    0 ≤ boxcarConv m ρ u := (boxcarConv_basic hm hρ).1 u

lemma boxcarConv_le_inv {m : ℕ} (hm : 1 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ) :
    boxcarConv m ρ u ≤ 1 / (2 * ρ) := (boxcarConv_basic hm hρ).2.1 u

lemma boxcarConv_eq_zero_of_abs_gt {m : ℕ} (hm : 1 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) {u : ℝ}
    (hu : (m : ℝ) * ρ < |u|) : boxcarConv m ρ u = 0 := (boxcarConv_basic hm hρ).2.2.1 u hu

lemma boxcarConv_measurable {m : ℕ} (hm : 1 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) :
    Measurable (boxcarConv m ρ) := (boxcarConv_basic hm hρ).2.2.2.1

lemma boxcarConv_lipschitz {m : ℕ} (hm : 2 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) (u₁ u₂ : ℝ) :
    |boxcarConv m ρ u₁ - boxcarConv m ρ u₂| ≤ (1 / (2 * ρ ^ 2)) * |u₁ - u₂| :=
  (boxcarConv_basic (by omega) hρ).2.2.2.2 hm u₁ u₂

lemma boxcarConv_continuous {m : ℕ} (hm : 2 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) :
    Continuous (boxcarConv m ρ) := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε * (2 * ρ ^ 2), by positivity, fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  have h1 := boxcarConv_lipschitz hm hρ x u
  have h2 : (1 / (2 * ρ ^ 2)) * |x - u| < (1 / (2 * ρ ^ 2)) * (ε * (2 * ρ ^ 2)) :=
    mul_lt_mul_of_pos_left hx (by positivity)
  have h3 : (1 / (2 * ρ ^ 2)) * (ε * (2 * ρ ^ 2)) = ε := by field_simp [hρ.ne']
  linarith

lemma boxcarConv_integrable {m : ℕ} (hm : 1 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable (boxcarConv m ρ) := by
  have hle : ∀ u : ℝ, ‖boxcarConv m ρ u‖ ≤
      Set.indicator (Set.Icc (-(m : ℝ) * ρ) ((m : ℝ) * ρ)) (fun _ => 1 / (2 * ρ)) u := by
    intro u
    rw [Real.norm_of_nonneg (boxcarConv_nonneg hm hρ u)]
    by_cases hu : |u| ≤ (m : ℝ) * ρ
    · have hmem : u ∈ Set.Icc (-(m : ℝ) * ρ) ((m : ℝ) * ρ) := by
        simp only [Set.mem_Icc, neg_mul]; exact abs_le.mp hu
      simp only [Set.indicator_of_mem hmem]
      exact boxcarConv_le_inv hm hρ u
    · have hnot : u ∉ Set.Icc (-(m : ℝ) * ρ) ((m : ℝ) * ρ) := by
        simp only [Set.mem_Icc, neg_mul]; rw [← abs_le]; exact hu
      simp only [Set.indicator_of_notMem hnot]
      rw [boxcarConv_eq_zero_of_abs_gt hm hρ (lt_of_not_ge hu)]
  refine ((integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
    measurableSet_Icc).mono' (boxcarConv_measurable hm hρ).aestronglyMeasurable
    (Filter.Eventually.of_forall hle)

lemma boxcarConv_integral_eq_one {m : ℕ} (hm : 1 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ u : ℝ, boxcarConv m ρ u = 1 := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact boxcar0_integral_eq_one hρ
    | succ k' =>
      change ∫ u : ℝ, (∫ v : ℝ, boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v) = 1
      have hprod : Integrable (fun p : ℝ × ℝ => boxcarConv (k' + 1) ρ (p.1 - p.2) * boxcar0 ρ p.2)
          (volume.prod volume) := by
        rw [integrable_prod_iff]
        · constructor
          · refine Filter.Eventually.of_forall fun u => ?_
            refine ((boxcar0_integrable ρ).const_mul (1 / (2 * ρ))).mono' ?_
              (Filter.Eventually.of_forall fun v => ?_)
            · exact (((boxcarConv_measurable (by omega) hρ).comp
                (measurable_const.sub measurable_id)).mul (boxcar0_measurable ρ)).aestronglyMeasurable
            · rw [Real.norm_of_nonneg (mul_nonneg (boxcarConv_nonneg (by omega) hρ _)
                (boxcar0_nonneg hρ _))]
              exact mul_le_mul_of_nonneg_right (boxcarConv_le_inv (by omega) hρ _) (boxcar0_nonneg hρ _)
          · have hbd : ∀ u : ℝ, ‖∫ v : ℝ, ‖boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v‖‖ ≤
                boxcarConv (k' + 2) ρ u := by
              intro u
              rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
              refine le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun v => ?_))
              exact Real.norm_of_nonneg (mul_nonneg (boxcarConv_nonneg (by omega) hρ _) (boxcar0_nonneg hρ _))
            refine (boxcarConv_integrable (by omega : 1 ≤ k' + 2) hρ).mono' ?_
              (Filter.Eventually.of_forall hbd)
            exact ((boxcarConv_measurable (by omega) hρ).comp
              (measurable_fst.sub measurable_snd) |>.mul
              ((boxcar0_measurable ρ).comp measurable_snd)).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        · exact (((boxcarConv_measurable (by omega) hρ).comp (measurable_fst.sub measurable_snd)).mul
            ((boxcar0_measurable ρ).comp measurable_snd)).aestronglyMeasurable
      rw [MeasureTheory.integral_integral_swap hprod]
      have hinner : ∀ v : ℝ, (∫ u : ℝ, boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v) = boxcar0 ρ v := by
        intro v
        rw [integral_mul_const, integral_sub_right_eq_self (boxcarConv (k' + 1) ρ) v,
          ih (by omega), one_mul]
      simp_rw [hinner]
      exact boxcar0_integral_eq_one hρ

lemma boxcarConv_sq_integral_pos {m : ℕ} (hm : 1 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) :
    1 / (2 * (m : ℝ) * ρ) ≤ ∫ u : ℝ, (boxcarConv m ρ u) ^ 2 := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  let R : ℝ := (m : ℝ) * ρ
  have hR0 : 0 < R := mul_pos hm0 hρ
  have hsupp_eq : ∫ u : ℝ, boxcarConv m ρ u = ∫ u in (-R)..R, boxcarConv m ρ u := by
    have heq : boxcarConv m ρ = Set.indicator (Set.Icc (-R) R) (boxcarConv m ρ) := by
      funext u
      by_cases hu : |u| ≤ R
      · have hmem : u ∈ Set.Icc (-R) R := abs_le.mp hu
        rw [Set.indicator_of_mem hmem]
      · have hnot : u ∉ Set.Icc (-R) R := by rw [Set.mem_Icc, ← abs_le]; exact hu
        rw [Set.indicator_of_notMem hnot, boxcarConv_eq_zero_of_abs_gt hm hρ (lt_of_not_ge hu)]
    conv_lhs => rw [heq]
    rw [integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  have hsq_int : Integrable (fun u : ℝ => (boxcarConv m ρ u) ^ 2) := by
    refine ((boxcarConv_integrable hm hρ).const_mul (1 / (2 * ρ))).mono' ?_
      (Filter.Eventually.of_forall fun u => ?_)
    · exact ((boxcarConv_measurable hm hρ).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (boxcarConv_le_inv hm hρ u) (boxcarConv_nonneg hm hρ u)
  have hsq_eq : ∫ u : ℝ, (boxcarConv m ρ u) ^ 2 = ∫ u in (-R)..R, (boxcarConv m ρ u) ^ 2 := by
    have heq : (fun u => (boxcarConv m ρ u) ^ 2) =
        Set.indicator (Set.Icc (-R) R) (fun u => (boxcarConv m ρ u) ^ 2) := by
      funext u
      by_cases hu : |u| ≤ R
      · rw [Set.indicator_of_mem (abs_le.mp hu)]
      · have hnot : u ∉ Set.Icc (-R) R := by rw [Set.mem_Icc, ← abs_le]; exact hu
        rw [Set.indicator_of_notMem hnot, boxcarConv_eq_zero_of_abs_gt hm hρ (lt_of_not_ge hu), zero_pow (by norm_num)]
    conv_lhs => rw [heq]
    rw [integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
  -- Cauchy-Schwarz: ∫_{-R}^R (f u - 1/(2R))^2 du ≥ 0
  let c : ℝ := 1 / (2 * R)
  have hnn : 0 ≤ ∫ u in (-R)..R, (boxcarConv m ρ u - c) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun u _ => sq_nonneg _
  have hi2 : IntervalIntegrable (fun u : ℝ => (boxcarConv m ρ u) ^ 2) volume (-R) R :=
    hsq_int.intervalIntegrable
  have hi1 : IntervalIntegrable (fun u : ℝ => (2 * c) * boxcarConv m ρ u) volume (-R) R :=
    ((boxcarConv_integrable hm hρ).const_mul (2 * c)).intervalIntegrable
  have hexp : ∀ u : ℝ, (boxcarConv m ρ u - c) ^ 2 =
      (boxcarConv m ρ u) ^ 2 - (2 * c) * boxcarConv m ρ u + c ^ 2 := fun u => by ring
  simp_rw [hexp] at hnn
  rw [intervalIntegral.integral_add (hi2.sub hi1) intervalIntegrable_const,
    intervalIntegral.integral_sub hi2 hi1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
  have hint1 : ∫ u in (-R)..R, boxcarConv m ρ u = 1 := by
    rw [← hsupp_eq, boxcarConv_integral_eq_one hm hρ]
  rw [hint1, ← hsq_eq] at hnn
  have hlen : R - -R = 2 * R := by ring
  rw [hlen] at hnn
  have hcalc : (2 * c) * 1 - (2 * R) * c ^ 2 = 1 / (2 * (m : ℝ) * ρ) := by
    dsimp [c, R]; field_simp [hm0.ne', hρ.ne']; ring
  linarith

/-! ### Part 2: `sincC` and Laplace / Mellin / Fourier inversion -/

lemma sincC_eq_intervalIntegral (z : ℂ) :
    sincC z = (1 / 2 : ℂ) * ∫ v in (-1 : ℝ)..1, Complex.exp (z * (v : ℂ)) := by
  unfold sincC
  by_cases hz : z = 0
  · subst hz
    simp only [↓reduceIte, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      Complex.real_smul]
    push_cast; ring
  · simp only [hz, ↓reduceIte]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v : ℝ => Complex.exp (z * (v : ℂ)) / z)
      (f' := fun v : ℝ => Complex.exp (z * (v : ℂ)))
      (a := -1) (b := 1)
      (fun v _ => by
        have h1 : HasDerivAt (fun t : ℝ => z * (t : ℂ)) z v := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul z
        have h2 := (h1.cexp).div_const z
        rwa [mul_div_cancel_right₀ _ hz] at h2)
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)
    rw [hftc, Complex.sinh]
    push_cast
    field_simp [hz]

lemma sincC_conj (z : ℂ) : sincC (starRingEnd ℂ z) = starRingEnd ℂ (sincC z) := by
  unfold sincC
  by_cases hz : z = 0
  · subst hz; simp
  · have hz' : starRingEnd ℂ z ≠ 0 := by
      intro h; apply hz; have := congrArg (starRingEnd ℂ) h; simpa using this
    simp only [hz, hz', ↓reduceIte, map_div₀, Complex.sinh, map_sub, ← Complex.exp_conj,
      map_neg, map_ofNat]

lemma norm_sincC_le_exp (z : ℂ) : ‖sincC z‖ ≤ Real.exp |z.re| := by
  rw [sincC_eq_intervalIntegral, norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp |z.re|)
    (a := -1) (b := 1) (f := fun v : ℝ => Complex.exp (z * (v : ℂ))) fun v hv => by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
      rw [Complex.norm_exp]
      have hre : (z * (v : ℂ)).re = z.re * v := by simp
      rw [hre]
      refine Real.exp_le_exp.mpr ?_
      have hv1 : |v| ≤ 1 := abs_le.mpr ⟨hv.1.le, hv.2⟩
      calc
        z.re * v ≤ |z.re * v| := le_abs_self _
        _ = |z.re| * |v| := abs_mul _ _
        _ ≤ |z.re| * 1 := mul_le_mul_of_nonneg_left hv1 (abs_nonneg _)
        _ = |z.re| := mul_one _
  have hlen : |(1 : ℝ) - -1| = 2 := by norm_num
  rw [hlen] at hbd
  linarith

lemma norm_sincC_le_div {z : ℂ} (hz : z ≠ 0) : ‖sincC z‖ ≤ Real.exp |z.re| / ‖z‖ := by
  unfold sincC
  simp only [hz, ↓reduceIte, norm_div, Complex.sinh]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg z)
  have h1 : ‖Complex.exp z - Complex.exp (-z)‖ ≤ ‖Complex.exp z‖ + ‖Complex.exp (-z)‖ :=
    norm_sub_le _ _
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h1
  have h2 : Real.exp z.re ≤ Real.exp |z.re| := Real.exp_le_exp.mpr (le_abs_self _)
  have h3 : Real.exp (-z.re) ≤ Real.exp |z.re| := Real.exp_le_exp.mpr (neg_le_abs _)
  have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [htwo]
  linarith

lemma hasDerivAt_sincC (z : ℂ) :
    HasDerivAt sincC ((1 / 2 : ℂ) * ∫ v in (-1 : ℝ)..1, (v : ℂ) * Complex.exp (z * (v : ℂ))) z := by
  have heq : sincC = fun w : ℂ => (1 / 2 : ℂ) * ∫ v in (-1 : ℝ)..1, Complex.exp (w * (v : ℂ)) :=
    funext sincC_eq_intervalIntegral
  rw [heq]
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w : ℂ => fun v : ℝ => Complex.exp (w * (v : ℂ)))
    (F' := fun w : ℂ => fun v : ℝ => (v : ℂ) * Complex.exp (w * (v : ℂ)))
    (x₀ := z) (s := Metric.ball z 1) (a := -1) (b := 1)
    (bound := fun _ => Real.exp (‖z‖ + 1))
    (Metric.ball_mem_nhds z zero_lt_one)
    (Filter.Eventually.of_forall fun w =>
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)
    ((Complex.continuous_ofReal.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v hv => fun w hw => by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
      have hw1 : ‖w‖ ≤ ‖z‖ + 1 := by
        have h := norm_le_norm_sub_add w z
        have hd' : ‖w - z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        linarith
      have hv1 : |v| ≤ 1 := abs_le.mpr ⟨hv.1.le, hv.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (w * (v : ℂ)).re ≤ ‖z‖ + 1 := by
        have h1 : (w * (v : ℂ)).re ≤ ‖w * (v : ℂ)‖ := Complex.re_le_norm _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
        nlinarith [norm_nonneg w, abs_nonneg v]
      calc
        |v| * Real.exp (w * (v : ℂ)).re ≤ 1 * Real.exp (‖z‖ + 1) :=
          mul_le_mul hv1 (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) zero_le_one
        _ = Real.exp (‖z‖ + 1) := one_mul _)
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun v _ => fun w _ => by
      have h1 : HasDerivAt (fun u : ℂ => u * (v : ℂ)) (v : ℂ) w := by
        simpa using (hasDerivAt_id w).mul_const (v : ℂ)
      simpa [mul_comm] using h1.cexp)
  exact hd.2.const_mul (1 / 2 : ℂ)

lemma differentiable_sincC : Differentiable ℂ sincC :=
  fun z => (hasDerivAt_sincC z).differentiableAt

lemma norm_deriv_sincC_le_exp (z : ℂ) : ‖deriv sincC z‖ ≤ Real.exp |z.re| := by
  rw [(hasDerivAt_sincC z).deriv, norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hhalf]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := Real.exp |z.re|)
    (a := -1) (b := 1) (f := fun v : ℝ => (v : ℂ) * Complex.exp (z * (v : ℂ))) fun v hv => by
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
      have hv1 : |v| ≤ 1 := abs_le.mpr ⟨hv.1.le, hv.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (z * (v : ℂ)).re ≤ |z.re| := by
        have h1 : (z * (v : ℂ)).re = z.re * v := by simp
        rw [h1]
        calc
          z.re * v ≤ |z.re * v| := le_abs_self _
          _ = |z.re| * |v| := abs_mul _ _
          _ ≤ |z.re| * 1 := mul_le_mul_of_nonneg_left hv1 (abs_nonneg _)
          _ = |z.re| := mul_one _
      calc
        |v| * Real.exp (z * (v : ℂ)).re ≤ 1 * Real.exp |z.re| :=
          mul_le_mul hv1 (Real.exp_le_exp.mpr hre) (Real.exp_nonneg _) zero_le_one
        _ = Real.exp |z.re| := one_mul _
  have hlen : |(1 : ℝ) - -1| = 2 := by norm_num
  rw [hlen] at hbd
  linarith

lemma norm_deriv_sincC_le_div {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖deriv sincC z‖ ≤ 2 * Real.exp |z.re| / ‖z‖ := by
  have hz0 : z ≠ 0 := by intro h; subst h; simp at hz; norm_num at hz
  have hder : HasDerivAt sincC ((Complex.cosh z * z - Complex.sinh z) / z ^ 2) z := by
    have h1 : HasDerivAt (fun w : ℂ => Complex.sinh w / w)
        ((Complex.cosh z * z - Complex.sinh z * 1) / z ^ 2) z :=
      (Complex.hasDerivAt_sinh z).div (hasDerivAt_id z) hz0
    rw [mul_one] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
    unfold sincC; simp only [hw, ↓reduceIte]
  rw [hder.deriv, norm_div, norm_pow]
  have hcosh : ‖Complex.cosh z‖ ≤ Real.exp |z.re| := by
    rw [Complex.cosh, norm_div]
    have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [htwo]
    have h1 := norm_add_le (Complex.exp z) (Complex.exp (-z))
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h1
    have h2 : Real.exp z.re ≤ Real.exp |z.re| := Real.exp_le_exp.mpr (le_abs_self _)
    have h3 : Real.exp (-z.re) ≤ Real.exp |z.re| := Real.exp_le_exp.mpr (neg_le_abs _)
    linarith
  have hsinh : ‖Complex.sinh z‖ ≤ Real.exp |z.re| := by
    rw [Complex.sinh, norm_div]
    have htwo : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [htwo]
    have h1 := norm_sub_le (Complex.exp z) (Complex.exp (-z))
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at h1
    have h2 : Real.exp z.re ≤ Real.exp |z.re| := Real.exp_le_exp.mpr (le_abs_self _)
    have h3 : Real.exp (-z.re) ≤ Real.exp |z.re| := Real.exp_le_exp.mpr (neg_le_abs _)
    linarith
  have hnum : ‖Complex.cosh z * z - Complex.sinh z‖ ≤ 2 * Real.exp |z.re| * ‖z‖ := by
    have h1 := norm_sub_le (Complex.cosh z * z) (Complex.sinh z)
    rw [norm_mul] at h1
    nlinarith [Real.exp_pos |z.re|]
  have hpos : 0 < ‖z‖ := by linarith
  calc
    ‖Complex.cosh z * z - Complex.sinh z‖ / ‖z‖ ^ 2
      ≤ (2 * Real.exp |z.re| * ‖z‖) / ‖z‖ ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = 2 * Real.exp |z.re| / ‖z‖ := by field_simp [hpos.ne']

lemma boxcar0_laplace {ρ : ℝ} (hρ : 0 < ρ) (s : ℂ) :
    ∫ u : ℝ, (boxcar0 ρ u : ℂ) * Complex.exp (-s * (u : ℂ)) = sincC ((ρ : ℂ) * s) := by
  have heq : (fun u : ℝ => (boxcar0 ρ u : ℂ) * Complex.exp (-s * (u : ℂ))) =
      Set.indicator (Set.Icc (-ρ) ρ) (fun u => ((1 / (2 * ρ) : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ))) := by
    funext u
    simp only [boxcar0, Set.indicator, Set.mem_Icc, abs_le]
    split_ifs <;> simp
  rw [heq, integral_indicator measurableSet_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith : -ρ ≤ ρ), intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_comp_mul_left
    (f := fun u : ℝ => Complex.exp (-s * (u : ℂ))) (a := -1) (b := 1) (c := ρ) hρ.ne'
  simp only [mul_neg, mul_one] at hsub
  have hrew : (∫ u in (-ρ)..ρ, Complex.exp (-s * (u : ℂ))) =
      (ρ : ℂ) * ∫ v in (-1 : ℝ)..1, Complex.exp (-((ρ : ℂ) * s) * (v : ℂ)) := by
    have h1 : ∀ v : ℝ, Complex.exp (-s * ((ρ * v : ℝ) : ℂ)) =
        Complex.exp (-((ρ : ℂ) * s) * (v : ℂ)) := fun v => by push_cast; ring_nf
    simp_rw [h1] at hsub
    have h2 : (ρ⁻¹ : ℝ) • ∫ u in (-ρ)..ρ, Complex.exp (-s * (u : ℂ)) =
        ((ρ⁻¹ : ℝ) : ℂ) * ∫ u in (-ρ)..ρ, Complex.exp (-s * (u : ℂ)) := by
      rw [Complex.real_smul]
    rw [h2] at hsub
    have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
    calc
      ∫ u in (-ρ)..ρ, Complex.exp (-s * (u : ℂ))
        = (ρ : ℂ) * (((ρ⁻¹ : ℝ) : ℂ) * ∫ u in (-ρ)..ρ, Complex.exp (-s * (u : ℂ))) := by
          push_cast; field_simp [hρne]
      _ = (ρ : ℂ) * ∫ v in (-1 : ℝ)..1, Complex.exp (-((ρ : ℂ) * s) * (v : ℂ)) := by rw [hsub]
  rw [hrew]
  have hneg := intervalIntegral.integral_comp_neg
    (f := fun v : ℝ => Complex.exp (((ρ : ℂ) * s) * (v : ℂ))) (a := -1) (b := 1)
  simp only [neg_neg, mul_neg, Complex.ofReal_neg] at hneg
  have hneg' : ∫ v in (-1 : ℝ)..1, Complex.exp (-((ρ : ℂ) * s) * (v : ℂ)) =
      ∫ v in (-1 : ℝ)..1, Complex.exp (((ρ : ℂ) * s) * (v : ℂ)) := by
    have h1 : ∀ v : ℝ, Complex.exp (-((ρ : ℂ) * s) * (v : ℂ)) =
        Complex.exp (-(((ρ : ℂ) * s) * (v : ℂ))) := fun v => by congr 1; ring
    simp_rw [h1]
    exact hneg
  rw [hneg', sincC_eq_intervalIntegral]
  have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ.ne'
  push_cast
  field_simp [hρne]

lemma boxcarConv_laplace {m : ℕ} (hm : 1 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) (s : ℂ) :
    ∫ u : ℝ, (boxcarConv m ρ u : ℂ) * Complex.exp (-s * (u : ℂ)) = (sincC ((ρ : ℂ) * s)) ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => rw [pow_one]; exact boxcar0_laplace hρ s
    | succ k' =>
      have hpull : ∀ u : ℝ, (boxcarConv (k' + 2) ρ u : ℂ) * Complex.exp (-s * (u : ℂ)) =
          ∫ v : ℝ, ((boxcarConv (k' + 1) ρ (u - v) : ℂ) * Complex.exp (-s * ((u - v : ℝ) : ℂ))) *
            ((boxcar0 ρ v : ℂ) * Complex.exp (-s * (v : ℂ))) := by
        intro u
        have hint_u : Integrable (fun v : ℝ => boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v) := by
          refine ((boxcar0_integrable ρ).const_mul (1 / (2 * ρ))).mono' ?_
            (Filter.Eventually.of_forall fun v => ?_)
          · exact (((boxcarConv_measurable (by omega) hρ).comp (measurable_const.sub measurable_id)).mul
              (boxcar0_measurable ρ)).aestronglyMeasurable
          · rw [Real.norm_of_nonneg (mul_nonneg (boxcarConv_nonneg (by omega) hρ _) (boxcar0_nonneg hρ _))]
            exact mul_le_mul_of_nonneg_right (boxcarConv_le_inv (by omega) hρ _) (boxcar0_nonneg hρ _)
        have hcoe : ((∫ v : ℝ, boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v : ℝ) : ℂ) =
            ∫ v : ℝ, ((boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v : ℝ) : ℂ) :=
          (Complex.ofRealCLM.integral_comp_comm hint_u).symm
        change ((∫ v : ℝ, boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v : ℝ) : ℂ) *
            Complex.exp (-s * (u : ℂ)) = _
        rw [hcoe, ← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
        push_cast
        have hexp : Complex.exp (-s * ((u : ℂ) - (v : ℂ))) * Complex.exp (-s * (v : ℂ)) =
            Complex.exp (-s * (u : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        calc
          (boxcarConv (k' + 1) ρ (u - v) : ℂ) * (boxcar0 ρ v : ℂ) * Complex.exp (-s * (u : ℂ))
            = (boxcarConv (k' + 1) ρ (u - v) : ℂ) * (boxcar0 ρ v : ℂ) *
                (Complex.exp (-s * ((u : ℂ) - (v : ℂ))) * Complex.exp (-s * (v : ℂ))) := by
              rw [hexp]
          _ = ((boxcarConv (k' + 1) ρ (u - v) : ℂ) * Complex.exp (-s * ((u : ℂ) - (v : ℂ)))) *
                ((boxcar0 ρ v : ℂ) * Complex.exp (-s * (v : ℂ))) := by ring
      simp_rw [hpull]
      let R : ℝ := ((k' + 2 : ℕ) : ℝ) * ρ
      have hprod_int : Integrable (fun p : ℝ × ℝ =>
          ((boxcarConv (k' + 1) ρ (p.1 - p.2) : ℂ) * Complex.exp (-s * ((p.1 - p.2 : ℝ) : ℂ))) *
            ((boxcar0 ρ p.2 : ℂ) * Complex.exp (-s * (p.2 : ℂ)))) (volume.prod volume) := by
        rw [integrable_prod_iff]
        · constructor
          · refine Filter.Eventually.of_forall fun u => ?_
            have hbound : ∀ v : ℝ,
                ‖((boxcarConv (k' + 1) ρ (u - v) : ℂ) * Complex.exp (-s * ((u - v : ℝ) : ℂ))) *
                  ((boxcar0 ρ v : ℂ) * Complex.exp (-s * (v : ℂ)))‖ ≤
                (1 / (2 * ρ) * Real.exp (|s.re| * R)) * boxcar0 ρ v := by
              intro v
              by_cases hv : |v| ≤ ρ
              · by_cases huv : |u - v| ≤ ((k' + 1 : ℕ) : ℝ) * ρ
                · have huR : |u| ≤ R := by
                    have htri : |u| ≤ |u - v| + |v| := by
                      simpa [sub_add_cancel] using abs_add_le (u - v) v
                    dsimp [R]; push_cast at huv ⊢; linarith
                  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (boxcarConv_nonneg (by omega) hρ _),
                    Real.norm_of_nonneg (boxcar0_nonneg hρ _),
                    Complex.norm_exp, Complex.norm_exp]
                  have hre : (-s * ((u - v : ℝ) : ℂ)).re + (-s * (v : ℂ)).re = -s.re * u := by
                    simp; ring
                  have hexp : Real.exp (-s * ((u - v : ℝ) : ℂ)).re * Real.exp (-s * (v : ℂ)).re ≤
                      Real.exp (|s.re| * R) := by
                    rw [← Real.exp_add, hre]
                    refine Real.exp_le_exp.mpr ?_
                    calc
                      -s.re * u ≤ |-s.re * u| := le_abs_self _
                      _ = |s.re| * |u| := by rw [abs_mul, abs_neg]
                      _ ≤ |s.re| * R := mul_le_mul_of_nonneg_left huR (abs_nonneg _)
                  have hle1 := boxcarConv_le_inv (by omega : 1 ≤ k' + 1) hρ (u - v)
                  have hmul1 : boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v ≤
                      (1 / (2 * ρ)) * boxcar0 ρ v :=
                    mul_le_mul_of_nonneg_right hle1 (boxcar0_nonneg hρ v)
                  have hrearr :
                      boxcarConv (k' + 1) ρ (u - v) * Real.exp (-s * ((u - v : ℝ) : ℂ)).re *
                        (boxcar0 ρ v * Real.exp (-s * (v : ℂ)).re) =
                      (boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v) *
                        (Real.exp (-s * ((u - v : ℝ) : ℂ)).re * Real.exp (-s * (v : ℂ)).re) := by
                    ring
                  rw [hrearr]
                  calc
                    (boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v) *
                        (Real.exp (-s * ((u - v : ℝ) : ℂ)).re * Real.exp (-s * (v : ℂ)).re)
                      ≤ ((1 / (2 * ρ)) * boxcar0 ρ v) * Real.exp (|s.re| * R) :=
                        mul_le_mul hmul1 hexp (by positivity) (mul_nonneg (by positivity) (boxcar0_nonneg hρ v))
                    _ = (1 / (2 * ρ) * Real.exp (|s.re| * R)) * boxcar0 ρ v := by ring
                · rw [boxcarConv_eq_zero_of_abs_gt (by omega) hρ (lt_of_not_ge huv)]
                  simp only [Complex.ofReal_zero, zero_mul, norm_zero]
                  exact mul_nonneg (by positivity) (boxcar0_nonneg hρ v)
              · rw [boxcar0_eq_zero_of_abs_gt (lt_of_not_ge hv)]
                simp
            refine ((boxcar0_integrable ρ).const_mul _).mono' ?_ (Filter.Eventually.of_forall hbound)
            exact (((Complex.continuous_ofReal.measurable.comp
              ((boxcarConv_measurable (by omega) hρ).comp (measurable_const.sub measurable_id))).mul
              (Complex.continuous_exp.measurable.comp (measurable_const.mul
                (Complex.continuous_ofReal.measurable.comp (measurable_const.sub measurable_id))))).mul
              ((Complex.continuous_ofReal.measurable.comp (boxcar0_measurable ρ)).mul
              (Complex.continuous_exp.measurable.comp (measurable_const.mul
                Complex.continuous_ofReal.measurable)))).aestronglyMeasurable
          · have hbd : ∀ u : ℝ,
                ‖∫ v : ℝ, ‖((boxcarConv (k' + 1) ρ (u - v) : ℂ) * Complex.exp (-s * ((u - v : ℝ) : ℂ))) *
                  ((boxcar0 ρ v : ℂ) * Complex.exp (-s * (v : ℂ)))‖‖ ≤
                Real.exp (|s.re| * R) * boxcarConv (k' + 2) ρ u := by
              intro u
              rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
              have hint_v : Integrable (fun v : ℝ => boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v) := by
                refine ((boxcar0_integrable ρ).const_mul (1 / (2 * ρ))).mono' ?_
                  (Filter.Eventually.of_forall fun v => ?_)
                · exact (((boxcarConv_measurable (by omega) hρ).comp (measurable_const.sub measurable_id)).mul
                    (boxcar0_measurable ρ)).aestronglyMeasurable
                · rw [Real.norm_of_nonneg (mul_nonneg (boxcarConv_nonneg (by omega) hρ _) (boxcar0_nonneg hρ _))]
                  exact mul_le_mul_of_nonneg_right (boxcarConv_le_inv (by omega) hρ _) (boxcar0_nonneg hρ _)
              have hpt : ∀ v : ℝ,
                  ‖((boxcarConv (k' + 1) ρ (u - v) : ℂ) * Complex.exp (-s * ((u - v : ℝ) : ℂ))) *
                    ((boxcar0 ρ v : ℂ) * Complex.exp (-s * (v : ℂ)))‖ ≤
                  Real.exp (|s.re| * R) * (boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v) := by
                intro v
                by_cases hu : |u| ≤ R
                · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                    Real.norm_of_nonneg (boxcarConv_nonneg (by omega) hρ _),
                    Real.norm_of_nonneg (boxcar0_nonneg hρ _),
                    Complex.norm_exp, Complex.norm_exp]
                  have hre : (-s * ((u - v : ℝ) : ℂ)).re + (-s * (v : ℂ)).re = -s.re * u := by
                    simp; ring
                  have hexp : Real.exp (-s * ((u - v : ℝ) : ℂ)).re * Real.exp (-s * (v : ℂ)).re ≤
                      Real.exp (|s.re| * R) := by
                    rw [← Real.exp_add, hre]
                    refine Real.exp_le_exp.mpr ?_
                    calc
                      -s.re * u ≤ |-s.re * u| := le_abs_self _
                      _ = |s.re| * |u| := by rw [abs_mul, abs_neg]
                      _ ≤ |s.re| * R := mul_le_mul_of_nonneg_left hu (abs_nonneg _)
                  have hnn1 : 0 ≤ boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v :=
                    mul_nonneg (boxcarConv_nonneg (by omega) hρ _) (boxcar0_nonneg hρ _)
                  nlinarith
                · by_cases hv : |v| ≤ ρ
                  · have huv : ((k' + 1 : ℕ) : ℝ) * ρ < |u - v| := by
                      have h1 : |u| - |v| ≤ |u - v| := abs_sub_abs_le_abs_sub u v
                      dsimp [R] at hu; push_cast at hu ⊢; linarith
                    rw [boxcarConv_eq_zero_of_abs_gt (by omega) hρ huv]
                    simp
                  · rw [boxcar0_eq_zero_of_abs_gt (lt_of_not_ge hv)]
                    simp
              calc
                ∫ v : ℝ, ‖((boxcarConv (k' + 1) ρ (u - v) : ℂ) * Complex.exp (-s * ((u - v : ℝ) : ℂ))) *
                    ((boxcar0 ρ v : ℂ) * Complex.exp (-s * (v : ℂ)))‖
                  ≤ ∫ v : ℝ, Real.exp (|s.re| * R) * (boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v) := by
                    refine integral_mono ?_ (hint_v.const_mul _) hpt
                    refine (hint_v.const_mul _).mono' ?_ (Filter.Eventually.of_forall fun v => by
                      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt v)
                    exact (((Complex.continuous_ofReal.measurable.comp
                      ((boxcarConv_measurable (by omega) hρ).comp (measurable_const.sub measurable_id))).mul
                      (Complex.continuous_exp.measurable.comp (measurable_const.mul
                        (Complex.continuous_ofReal.measurable.comp (measurable_const.sub measurable_id))))).mul
                      ((Complex.continuous_ofReal.measurable.comp (boxcar0_measurable ρ)).mul
                      (Complex.continuous_exp.measurable.comp (measurable_const.mul
                        Complex.continuous_ofReal.measurable)))).norm.aestronglyMeasurable
                _ = Real.exp (|s.re| * R) * boxcarConv (k' + 2) ρ u := integral_const_mul _ _
            refine ((boxcarConv_integrable (by omega : 1 ≤ k' + 2) hρ).const_mul _).mono' ?_
              (Filter.Eventually.of_forall hbd)
            exact (((Complex.continuous_ofReal.measurable.comp
              ((boxcarConv_measurable (by omega) hρ).comp (measurable_fst.sub measurable_snd))).mul
              (Complex.continuous_exp.measurable.comp (measurable_const.mul
                (Complex.continuous_ofReal.measurable.comp (measurable_fst.sub measurable_snd))))).mul
              ((Complex.continuous_ofReal.measurable.comp ((boxcar0_measurable ρ).comp measurable_snd)).mul
              (Complex.continuous_exp.measurable.comp (measurable_const.mul
                (Complex.continuous_ofReal.measurable.comp measurable_snd))))).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
        · exact (((Complex.continuous_ofReal.measurable.comp
            ((boxcarConv_measurable (by omega) hρ).comp (measurable_fst.sub measurable_snd))).mul
            (Complex.continuous_exp.measurable.comp (measurable_const.mul
              (Complex.continuous_ofReal.measurable.comp (measurable_fst.sub measurable_snd))))).mul
            ((Complex.continuous_ofReal.measurable.comp ((boxcar0_measurable ρ).comp measurable_snd)).mul
            (Complex.continuous_exp.measurable.comp (measurable_const.mul
              (Complex.continuous_ofReal.measurable.comp measurable_snd))))).aestronglyMeasurable
      rw [MeasureTheory.integral_integral_swap hprod_int]
      have hinner : ∀ v : ℝ,
          ∫ u : ℝ, ((boxcarConv (k' + 1) ρ (u - v) : ℂ) * Complex.exp (-s * ((u - v : ℝ) : ℂ))) *
            ((boxcar0 ρ v : ℂ) * Complex.exp (-s * (v : ℂ))) =
          (sincC ((ρ : ℂ) * s)) ^ (k' + 1) * ((boxcar0 ρ v : ℂ) * Complex.exp (-s * (v : ℂ))) := by
        intro v
        rw [integral_mul_const,
          integral_sub_right_eq_self (fun w : ℝ => (boxcarConv (k' + 1) ρ w : ℂ) * Complex.exp (-s * (w : ℂ))) v,
          ih (by omega)]
      simp_rw [hinner, integral_const_mul, boxcar0_laplace hρ s, pow_succ]

/-- Integrability of `(sincC (ρ * (σ + i t))) ^ m` for `m ≥ 2`. -/
lemma integrable_sincC_pow_vertical {m : ℕ} (hm : 2 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) (σ : ℝ) :
    Integrable (fun t : ℝ => (sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) ^ m) := by
  let M : ℝ := 2 * Real.exp (ρ * |σ|) * max 1 (1 / ρ)
  have hM : 0 ≤ M := by positivity
  have hdom : Integrable (fun t : ℝ => M ^ m * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (M ^ m)
  refine hdom.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · have hcont : Continuous (fun t : ℝ => (sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) ^ m) :=
      ((differentiable_sincC.continuous.comp
        (continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).pow m)
    exact hcont.aestronglyMeasurable
  · rw [norm_pow]
    have hre : |((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)).re| = ρ * |σ| := by
      have : ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)).re = ρ * σ := by simp
      rw [this, abs_mul, abs_of_pos hρ]
    have hsqrt_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have h1 : ‖sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
        M / Real.sqrt (1 + t ^ 2) := by
      by_cases ht : |t| ≤ 1
      · have hsq : Real.sqrt (1 + t ^ 2) ≤ 2 := by
          rw [Real.sqrt_le_iff]
          constructor
          · norm_num
          · have htsq : t ^ 2 ≤ 1 := by
              have : |t| ^ 2 ≤ 1 := by nlinarith [abs_nonneg t]
              linarith [sq_abs t]
            linarith
        have hbase := norm_sincC_le_exp ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))
        rw [hre] at hbase
        rw [le_div_iff₀ hsqrt_pos]
        have hmax : 1 ≤ max 1 (1 / ρ) := le_max_left _ _
        have hexp : 0 ≤ Real.exp (ρ * |σ|) := Real.exp_nonneg _
        calc
          ‖sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ * Real.sqrt (1 + t ^ 2)
            ≤ Real.exp (ρ * |σ|) * 2 :=
              mul_le_mul hbase hsq hsqrt_pos.le hexp
          _ = 2 * Real.exp (ρ * |σ|) * 1 := by ring
          _ ≤ 2 * Real.exp (ρ * |σ|) * max 1 (1 / ρ) :=
              mul_le_mul_of_nonneg_left hmax (by positivity)
      · have ht1 : 1 < |t| := lt_of_not_ge ht
        have hsq : Real.sqrt (1 + t ^ 2) ≤ 2 * |t| := by
          rw [Real.sqrt_le_iff]
          constructor
          · positivity
          · have : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
            nlinarith [sq_abs t]
        have hz_norm : ρ * |t| ≤ ‖(ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
          have him : |((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)).im| = ρ * |t| := by
            have : ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)).im = ρ * t := by simp
            rw [this, abs_mul, abs_of_pos hρ]
          rw [← him]
          exact Complex.abs_im_le_norm _
        have hz_ne : (ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
          intro h
          have : 0 < ρ * |t| := mul_pos hρ (by linarith)
          rw [h, norm_zero] at hz_norm
          linarith
        have hbase := norm_sincC_le_div hz_ne
        rw [hre] at hbase
        have hbase' : ‖sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
            Real.exp (ρ * |σ|) / (ρ * |t|) :=
          hbase.trans (div_le_div_of_nonneg_left (Real.exp_nonneg _) (mul_pos hρ (by linarith)) hz_norm)
        rw [le_div_iff₀ hsqrt_pos]
        have hmax : 1 / ρ ≤ max 1 (1 / ρ) := le_max_right _ _
        have hdiv : Real.exp (ρ * |σ|) / (ρ * |t|) * (2 * |t|) = 2 * Real.exp (ρ * |σ|) * (1 / ρ) := by
          have htne : |t| ≠ 0 := by linarith
          field_simp [hρ.ne', htne]
        calc
          ‖sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ * Real.sqrt (1 + t ^ 2)
            ≤ (Real.exp (ρ * |σ|) / (ρ * |t|)) * (2 * |t|) :=
              mul_le_mul hbase' hsq hsqrt_pos.le (by positivity)
          _ = 2 * Real.exp (ρ * |σ|) * (1 / ρ) := hdiv
          _ ≤ 2 * Real.exp (ρ * |σ|) * max 1 (1 / ρ) :=
              mul_le_mul_of_nonneg_left hmax (by positivity)
    have hpow := pow_le_pow_left₀ (norm_nonneg _) h1 m
    rw [div_pow] at hpow
    have hsq_ge : 1 ≤ Real.sqrt (1 + t ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith
    have hden : (1 + t ^ 2) ≤ (Real.sqrt (1 + t ^ 2)) ^ m := by
      calc
        1 + t ^ 2 = (Real.sqrt (1 + t ^ 2)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ (Real.sqrt (1 + t ^ 2)) ^ m := pow_le_pow_right₀ hsq_ge hm
    calc
      ‖sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ^ m
        ≤ M ^ m / (Real.sqrt (1 + t ^ 2)) ^ m := hpow
      _ ≤ M ^ m / (1 + t ^ 2) := div_le_div_of_nonneg_left (pow_nonneg hM m) (by positivity) hden
      _ = M ^ m * (1 + t ^ 2)⁻¹ := div_eq_mul_inv _ _

lemma boxcar0_even (ρ u : ℝ) : boxcar0 ρ (-u) = boxcar0 ρ u := by
  unfold boxcar0
  rw [abs_neg]

lemma boxcarConv_even {m : ℕ} (hm : 1 ≤ m) {ρ : ℝ} (u : ℝ) :
    boxcarConv m ρ (-u) = boxcarConv m ρ u := by
  induction m generalizing u with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact boxcar0_even ρ u
    | succ k' =>
      change ∫ v : ℝ, boxcarConv (k' + 1) ρ (-u - v) * boxcar0 ρ v =
        ∫ v : ℝ, boxcarConv (k' + 1) ρ (u - v) * boxcar0 ρ v
      rw [← integral_neg_eq_self (fun v : ℝ => boxcarConv (k' + 1) ρ (-u - v) * boxcar0 ρ v)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only
      rw [show -u - -v = -(u - v) by ring, ih (by omega) (u - v), boxcar0_even]

/-- Vertical Fourier/Mellin inversion for `boxcarConv m ρ` (`m ≥ 2`). -/
lemma boxcarConv_vertical_inversion {m : ℕ} (hm : 2 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) (σ u : ℝ) :
    (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, (sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) ^ m *
        Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) =
    (boxcarConv m ρ u : ℂ) := by
  let g : ℝ → ℂ := fun v => (boxcarConv m ρ v : ℂ) * Complex.exp (-(σ : ℂ) * (v : ℂ))
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp (boxcarConv_continuous hm hρ)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hg_int : Integrable g := by
    let R : ℝ := (m : ℝ) * ρ
    have hm1 : 1 ≤ m := by omega
    refine ((boxcarConv_integrable hm1 hρ).const_mul (Real.exp (|σ| * R))).mono'
      hg_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    by_cases hv : |v| ≤ R
    · dsimp [g]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (boxcarConv_nonneg hm1 hρ v),
        Complex.norm_exp]
      have hre : (-(σ : ℂ) * (v : ℂ)).re = -σ * v := by simp
      rw [hre]
      have hexp : Real.exp (-σ * v) ≤ Real.exp (|σ| * R) := by
        refine Real.exp_le_exp.mpr ?_
        calc
          -σ * v ≤ |-σ * v| := le_abs_self _
          _ = |σ| * |v| := by rw [abs_mul, abs_neg]
          _ ≤ |σ| * R := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hexp (boxcarConv_nonneg hm1 hρ v)
    · dsimp [g]
      rw [boxcarConv_eq_zero_of_abs_gt hm1 hρ (lt_of_not_ge hv)]
      simp
  have hfourier : ∀ ξ : ℝ, FourierTransform.fourier g ξ =
      (sincC ((ρ : ℂ) * ((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))) ^ m := by
    intro ξ
    rw [Real.fourier_eq]
    have hcongr : (fun v : ℝ => Real.fourierChar (-inner ℝ v ξ) • g v) =
        fun v : ℝ => (boxcarConv m ρ v : ℂ) *
          Complex.exp (-((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * (v : ℂ)) := by
      funext v
      dsimp [g]
      rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
      have hexp : Complex.exp (((2 * Real.pi * -(ξ * (starRingEnd ℝ) v) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-(σ : ℂ) * (v : ℂ)) =
          Complex.exp (-((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * (v : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [conj_trivial]
        push_cast
        ring
      calc
        Complex.exp (((2 * Real.pi * -(ξ * (starRingEnd ℝ) v) : ℝ) : ℂ) * Complex.I) *
            ((boxcarConv m ρ v : ℂ) * Complex.exp (-(σ : ℂ) * (v : ℂ)))
          = (boxcarConv m ρ v : ℂ) *
              (Complex.exp (((2 * Real.pi * -(ξ * (starRingEnd ℝ) v) : ℝ) : ℂ) * Complex.I) *
                Complex.exp (-(σ : ℂ) * (v : ℂ))) := by ring
        _ = (boxcarConv m ρ v : ℂ) *
              Complex.exp (-((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) * (v : ℂ)) := by
            rw [hexp]
    rw [hcongr]
    exact boxcarConv_laplace (by omega) hρ ((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)
  have hfg_int : Integrable (FourierTransform.fourier g) := by
    have heq : FourierTransform.fourier g =
        fun ξ : ℝ => (sincC ((ρ : ℂ) * ((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I))) ^ m :=
      funext hfourier
    rw [heq]
    exact (integrable_sincC_pow_vertical hm hρ σ).comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  have hinv := congrFun (hg_cont.fourierInv_fourier_eq hg_int hfg_int) u
  rw [Real.fourierInv_eq] at hinv
  let F : ℝ → ℂ := fun t =>
    (sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) ^ m *
      Complex.exp ((t : ℂ) * Complex.I * (u : ℂ))
  have hF_eq : (fun ξ : ℝ => Real.fourierChar (inner ℝ ξ u) • FourierTransform.fourier g ξ) =
      fun ξ : ℝ => F (2 * Real.pi * ξ) := by
    funext ξ
    rw [hfourier ξ, Circle.smul_def, smul_eq_mul, Real.fourierChar_apply]
    dsimp [F]
    rw [mul_comm]
    congr 2
    simp only [conj_trivial]
    push_cast
    ring
  rw [hF_eq, MeasureTheory.Measure.integral_comp_mul_left F (2 * Real.pi)] at hinv
  rw [abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)), Complex.real_smul] at hinv
  have hgu : g u * Complex.exp ((σ : ℂ) * (u : ℂ)) = (boxcarConv m ρ u : ℂ) := by
    dsimp [g]
    rw [mul_assoc, ← Complex.exp_add]
    have : -(σ : ℂ) * (u : ℂ) + (σ : ℂ) * (u : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero, mul_one]
  calc
    (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, (sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) ^ m *
          Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))
      = (1 / (2 * Real.pi) : ℂ) *
          ((∫ t : ℝ, F t) * Complex.exp ((σ : ℂ) * (u : ℂ))) := by
        congr 1
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
        dsimp [F]
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        ring
    _ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * (∫ t : ℝ, F t) * Complex.exp ((σ : ℂ) * (u : ℂ)) := by
        push_cast; ring
    _ = g u * Complex.exp ((σ : ℂ) * (u : ℂ)) := by rw [hinv]
    _ = (boxcarConv m ρ u : ℂ) := hgu

/-- Exact vanishing of the shifted Parseval integral of `(sincC (ρ * (σ + i ·))) ^ m`
when the shift `d` exceeds the diameter `2 m ρ` of `boxcarConv m ρ`. -/
lemma sincC_parseval_zero {m : ℕ} (hm : 2 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) (σ τ d : ℝ)
    (hd : 2 * (m : ℝ) * ρ < d) :
    ∫ x : ℝ, (sincC ((ρ : ℂ) * ((σ : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I))) ^ m *
      (sincC ((ρ : ℂ) * ((σ : ℂ) - (x : ℂ) * Complex.I))) ^ m *
      Complex.exp (-((x : ℂ) * Complex.I * (d : ℂ))) = 0 := by
  have h1 : ∀ x : ℝ,
      (sincC ((ρ : ℂ) * ((σ : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I))) ^ m *
        (sincC ((ρ : ℂ) * ((σ : ℂ) - (x : ℂ) * Complex.I))) ^ m *
        Complex.exp (-((x : ℂ) * Complex.I * (d : ℂ))) =
      ∫ v : ℝ, (boxcarConv m ρ v : ℂ) *
        Complex.exp (-((σ : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I) * (v : ℂ)) *
        ((sincC ((ρ : ℂ) * ((σ : ℂ) - (x : ℂ) * Complex.I))) ^ m *
          Complex.exp (-((x : ℂ) * Complex.I * (d : ℂ)))) := by
    intro x
    rw [integral_mul_const, boxcarConv_laplace (by omega) hρ, mul_assoc]
  simp_rw [h1]
  let R : ℝ := (m : ℝ) * ρ
  have hprod : Integrable (fun p : ℝ × ℝ =>
      (boxcarConv m ρ p.2 : ℂ) *
        Complex.exp (-((σ : ℂ) + ((p.1 + τ : ℝ) : ℂ) * Complex.I) * (p.2 : ℂ)) *
        ((sincC ((ρ : ℂ) * ((σ : ℂ) - (p.1 : ℂ) * Complex.I))) ^ m *
          Complex.exp (-((p.1 : ℂ) * Complex.I * (d : ℂ))))) (volume.prod volume) := by
    have hfx : Integrable (fun x : ℝ =>
        ‖(sincC ((ρ : ℂ) * ((σ : ℂ) - (x : ℂ) * Complex.I))) ^ m‖) := by
      have hneg := (integrable_sincC_pow_vertical hm hρ σ).comp_neg
      have hcongr : (fun x : ℝ => ‖(sincC ((ρ : ℂ) * ((σ : ℂ) - (x : ℂ) * Complex.I))) ^ m‖) =
          fun x : ℝ => ‖(sincC ((ρ : ℂ) * ((σ : ℂ) + ((-x : ℝ) : ℂ) * Complex.I))) ^ m‖ := by
        funext x; congr 4; push_cast; ring
      rw [hcongr]
      exact hneg.norm
    have hfv : Integrable (fun v : ℝ => Real.exp (|σ| * R) * boxcarConv m ρ v) :=
      (boxcarConv_integrable (by omega) hρ).const_mul _
    refine (hfx.mul_prod hfv).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (((Complex.continuous_ofReal.measurable.comp ((boxcarConv_measurable (by omega) hρ).comp measurable_snd)).mul
        (Complex.continuous_exp.measurable.comp ((measurable_const.add
          ((Complex.continuous_ofReal.measurable.comp (measurable_fst.add measurable_const)).mul measurable_const)).neg.mul
          (Complex.continuous_ofReal.measurable.comp measurable_snd)))).mul
        (((differentiable_sincC.continuous.measurable.comp (measurable_const.mul
          (measurable_const.sub ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul measurable_const)))).pow_const m).mul
        (Complex.continuous_exp.measurable.comp
          (((Complex.continuous_ofReal.measurable.comp measurable_fst).mul measurable_const).mul measurable_const).neg))).aestronglyMeasurable
    · by_cases hv : |p.2| ≤ R
      · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (boxcarConv_nonneg (by omega) hρ p.2),
          Complex.norm_exp, Complex.norm_exp]
        have hre1 : (-((σ : ℂ) + ((p.1 + τ : ℝ) : ℂ) * Complex.I) * (p.2 : ℂ)).re = -σ * p.2 := by
          simp
        have hre2 : (-((p.1 : ℂ) * Complex.I * (d : ℂ))).re = 0 := by simp
        rw [hre1, hre2, Real.exp_zero, mul_one]
        have hexp : Real.exp (-σ * p.2) ≤ Real.exp (|σ| * R) := by
          refine Real.exp_le_exp.mpr ?_
          calc
            -σ * p.2 ≤ |-σ * p.2| := le_abs_self _
            _ = |σ| * |p.2| := by rw [abs_mul, abs_neg]
            _ ≤ |σ| * R := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
        have hnn : 0 ≤ ‖(sincC ((ρ : ℂ) * ((σ : ℂ) - (p.1 : ℂ) * Complex.I))) ^ m‖ *
            boxcarConv m ρ p.2 := mul_nonneg (norm_nonneg _) (boxcarConv_nonneg (by omega) hρ p.2)
        nlinarith
      · rw [boxcarConv_eq_zero_of_abs_gt (by omega) hρ (lt_of_not_ge hv)]
        simp
  rw [MeasureTheory.integral_integral_swap hprod]
  have hzero : ∀ v : ℝ,
      ∫ x : ℝ, (boxcarConv m ρ v : ℂ) *
        Complex.exp (-((σ : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I) * (v : ℂ)) *
        ((sincC ((ρ : ℂ) * ((σ : ℂ) - (x : ℂ) * Complex.I))) ^ m *
          Complex.exp (-((x : ℂ) * Complex.I * (d : ℂ)))) = 0 := by
    intro v
    by_cases hv : |v| ≤ R
    · have hvd : R < |v + d| := by
        have h1 : d - |v| ≤ |v + d| := by
          have := abs_sub_abs_le_abs_sub d (-v)
          rw [abs_neg, sub_neg_eq_add, add_comm] at this
          have hd0 : 0 ≤ d := by
            have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
            nlinarith
          rw [abs_of_nonneg hd0] at this
          exact this
        dsimp [R] at hv ⊢
        linarith
      have hbc0 : boxcarConv m ρ (v + d) = 0 := boxcarConv_eq_zero_of_abs_gt (by omega) hρ hvd
      have hfactor : ∀ x : ℝ,
          (boxcarConv m ρ v : ℂ) *
            Complex.exp (-((σ : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I) * (v : ℂ)) *
            ((sincC ((ρ : ℂ) * ((σ : ℂ) - (x : ℂ) * Complex.I))) ^ m *
              Complex.exp (-((x : ℂ) * Complex.I * (d : ℂ)))) =
          ((boxcarConv m ρ v : ℂ) * Complex.exp (-((σ : ℂ) + (τ : ℂ) * Complex.I) * (v : ℂ)) *
            Complex.exp (-(σ : ℂ) * ((v + d : ℝ) : ℂ))) *
          ((sincC ((ρ : ℂ) * ((σ : ℂ) + ((-x : ℝ) : ℂ) * Complex.I))) ^ m *
            Complex.exp (((σ : ℂ) + ((-x : ℝ) : ℂ) * Complex.I) * ((v + d : ℝ) : ℂ))) := by
        intro x
        have harg : ((σ : ℂ) - (x : ℂ) * Complex.I) = (σ : ℂ) + ((-x : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg]
        have hexp1 : Complex.exp (-((σ : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I) * (v : ℂ)) *
            Complex.exp (-((x : ℂ) * Complex.I * (d : ℂ))) =
            Complex.exp (-((σ : ℂ) + (τ : ℂ) * Complex.I) * (v : ℂ)) *
            Complex.exp (-(σ : ℂ) * ((v + d : ℝ) : ℂ)) *
            Complex.exp (((σ : ℂ) + ((-x : ℝ) : ℂ) * Complex.I) * ((v + d : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
          congr 1; push_cast; ring
        calc
          (boxcarConv m ρ v : ℂ) *
              Complex.exp (-((σ : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I) * (v : ℂ)) *
              ((sincC ((ρ : ℂ) * ((σ : ℂ) + ((-x : ℝ) : ℂ) * Complex.I))) ^ m *
                Complex.exp (-((x : ℂ) * Complex.I * (d : ℂ))))
            = (boxcarConv m ρ v : ℂ) *
                (sincC ((ρ : ℂ) * ((σ : ℂ) + ((-x : ℝ) : ℂ) * Complex.I))) ^ m *
                (Complex.exp (-((σ : ℂ) + ((x + τ : ℝ) : ℂ) * Complex.I) * (v : ℂ)) *
                  Complex.exp (-((x : ℂ) * Complex.I * (d : ℂ)))) := by ring
          _ = (boxcarConv m ρ v : ℂ) *
                (sincC ((ρ : ℂ) * ((σ : ℂ) + ((-x : ℝ) : ℂ) * Complex.I))) ^ m *
                (Complex.exp (-((σ : ℂ) + (τ : ℂ) * Complex.I) * (v : ℂ)) *
                  Complex.exp (-(σ : ℂ) * ((v + d : ℝ) : ℂ)) *
                  Complex.exp (((σ : ℂ) + ((-x : ℝ) : ℂ) * Complex.I) * ((v + d : ℝ) : ℂ))) := by
              rw [hexp1]
          _ = _ := by ring
      simp_rw [hfactor]
      rw [integral_const_mul,
        integral_neg_eq_self (fun t : ℝ =>
          (sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) ^ m *
            Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * ((v + d : ℝ) : ℂ)))]
      have hinv := boxcarConv_vertical_inversion hm hρ σ (v + d)
      rw [hbc0, Complex.ofReal_zero] at hinv
      have hpi : (1 / (2 * Real.pi) : ℂ) ≠ 0 :=
        one_div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      have hint0 : ∫ t : ℝ, (sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) ^ m *
          Complex.exp (((σ : ℂ) + (t : ℂ) * Complex.I) * ((v + d : ℝ) : ℂ)) = 0 :=
        (mul_eq_zero.mp hinv).resolve_left hpi
      rw [hint0, mul_zero]
    · have hv0 : boxcarConv m ρ v = 0 := boxcarConv_eq_zero_of_abs_gt (by omega) hρ (lt_of_not_ge hv)
      simp [hv0]
  simp_rw [hzero, integral_zero]

/-! ### Part 3: Vertical value & derivative bounds for `(sincC (ρ * (σ + i t))) ^ m` -/

lemma norm_sincC_pow_vertical_le_exp {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (σ t : ℝ) :
    ‖(sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ ≤
      Real.exp ((m : ℝ) * ρ * |σ|) := by
  rw [norm_pow]
  have h1 := norm_sincC_le_exp ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))
  have hre : |((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)).re| = ρ * |σ| := by
    have : ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)).re = ρ * σ := by simp
    rw [this, abs_mul, abs_of_pos hρ]
  rw [hre] at h1
  calc
    ‖sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ^ m
      ≤ (Real.exp (ρ * |σ|)) ^ m := pow_le_pow_left₀ (norm_nonneg _) h1 m
    _ = Real.exp ((m : ℝ) * ρ * |σ|) := by rw [← Real.exp_nat_mul]; congr 1; ring

lemma norm_sincC_pow_vertical_le_div {m : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (σ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    ‖(sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) ^ m‖ ≤
      (Real.exp (ρ * |σ|) / (ρ * |t|)) ^ m := by
  rw [norm_pow]
  have hz_norm : ρ * |t| ≤ ‖(ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)‖ := by
    have him : |((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)).im| = ρ * |t| := by
      have : ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)).im = ρ * t := by simp
      rw [this, abs_mul, abs_of_pos hρ]
    rw [← him]
    exact Complex.abs_im_le_norm _
  have hρt : 0 < ρ * |t| := mul_pos hρ (abs_pos.mpr ht)
  have hz_ne : (ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hz_norm; linarith
  have h1 := norm_sincC_le_div hz_ne
  have hre : |((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)).re| = ρ * |σ| := by
    have : ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)).re = ρ * σ := by simp
    rw [this, abs_mul, abs_of_pos hρ]
  rw [hre] at h1
  have h2 : ‖sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      Real.exp (ρ * |σ|) / (ρ * |t|) :=
    h1.trans (div_le_div_of_nonneg_left (Real.exp_nonneg _) hρt hz_norm)
  exact pow_le_pow_left₀ (norm_nonneg _) h2 m

lemma hasDerivAt_sincC_pow_vertical (m : ℕ) (ρ σ t : ℝ) :
    HasDerivAt (fun u : ℝ => (sincC ((ρ : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I))) ^ m)
      ((m : ℂ) * (sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I))) ^ (m - 1) *
        (deriv sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) * ((ρ : ℂ) * Complex.I))) t := by
  have hlin : HasDerivAt (fun u : ℝ => (ρ : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I))
      ((ρ : ℂ) * Complex.I) t := by
    have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * Complex.I) Complex.I t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
    have h2 : HasDerivAt (fun u : ℝ => (σ : ℂ) + (u : ℂ) * Complex.I) Complex.I t :=
      h1.const_add (σ : ℂ)
    exact h2.const_mul (ρ : ℂ)
  have hcomp : HasDerivAt (fun u : ℝ => sincC ((ρ : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I)))
      (deriv sincC ((ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)) * ((ρ : ℂ) * Complex.I)) t :=
    (differentiable_sincC _).hasDerivAt.comp t hlin
  exact hcomp.pow m

lemma norm_deriv_sincC_pow_vertical_le_exp {m : ℕ} (hm : 1 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) (σ t : ℝ) :
    ‖deriv (fun u : ℝ => (sincC ((ρ : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I))) ^ m) t‖ ≤
      (m : ℝ) * ρ * Real.exp ((m : ℝ) * ρ * |σ|) := by
  rw [(hasDerivAt_sincC_pow_vertical m ρ σ t).deriv]
  set z : ℂ := (ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hre : |z.re| = ρ * |σ| := by
    have : z.re = ρ * σ := by simp [z]
    rw [this, abs_mul, abs_of_pos hρ]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg hρ.le, Complex.norm_I, mul_one]
  have h1 : ‖sincC z‖ ^ (m - 1) ≤ (Real.exp (ρ * |σ|)) ^ (m - 1) := by
    have hs := norm_sincC_le_exp z
    rw [hre] at hs
    exact pow_le_pow_left₀ (norm_nonneg _) hs (m - 1)
  have h2 : ‖deriv sincC z‖ ≤ Real.exp (ρ * |σ|) := by
    have hd := norm_deriv_sincC_le_exp z
    rwa [hre] at hd
  have hexp : (Real.exp (ρ * |σ|)) ^ (m - 1) * Real.exp (ρ * |σ|) =
      Real.exp ((m : ℝ) * ρ * |σ|) := by
    rw [← pow_succ, Nat.sub_add_cancel hm, ← Real.exp_nat_mul]
    congr 1; ring
  calc
    (m : ℝ) * ‖sincC z‖ ^ (m - 1) * (‖deriv sincC z‖ * ρ)
      ≤ (m : ℝ) * (Real.exp (ρ * |σ|)) ^ (m - 1) * (Real.exp (ρ * |σ|) * ρ) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right h2 hρ.le) (by positivity) (by positivity)
    _ = (m : ℝ) * ρ * ((Real.exp (ρ * |σ|)) ^ (m - 1) * Real.exp (ρ * |σ|)) := by ring
    _ = (m : ℝ) * ρ * Real.exp ((m : ℝ) * ρ * |σ|) := by rw [hexp]

lemma norm_deriv_sincC_pow_vertical_le_div {m : ℕ} (hm : 1 ≤ m) {ρ : ℝ} (hρ : 0 < ρ)
    (σ : ℝ) {t : ℝ} (ht : 1 ≤ ρ * |t|) :
    ‖deriv (fun u : ℝ => (sincC ((ρ : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I))) ^ m) t‖ ≤
      2 * (m : ℝ) * ρ * (Real.exp (ρ * |σ|) / (ρ * |t|)) ^ m := by
  rw [(hasDerivAt_sincC_pow_vertical m ρ σ t).deriv]
  set z : ℂ := (ρ : ℂ) * ((σ : ℂ) + (t : ℂ) * Complex.I)
  have hre : |z.re| = ρ * |σ| := by
    have : z.re = ρ * σ := by simp [z]
    rw [this, abs_mul, abs_of_pos hρ]
  have hz_norm : ρ * |t| ≤ ‖z‖ := by
    have him : |z.im| = ρ * |t| := by
      have : z.im = ρ * t := by simp [z]
      rw [this, abs_mul, abs_of_pos hρ]
    rw [← him]
    exact Complex.abs_im_le_norm z
  have hz1 : 1 ≤ ‖z‖ := ht.trans hz_norm
  have hz_ne : z ≠ 0 := by intro h; rw [h, norm_zero] at hz1; linarith
  have hρt : 0 < ρ * |t| := by linarith
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_of_nonneg hρ.le, Complex.norm_I, mul_one]
  have h1 : ‖sincC z‖ ^ (m - 1) ≤ (Real.exp (ρ * |σ|) / (ρ * |t|)) ^ (m - 1) := by
    have hs := norm_sincC_le_div hz_ne
    rw [hre] at hs
    have hs' := hs.trans (div_le_div_of_nonneg_left (Real.exp_nonneg _) hρt hz_norm)
    exact pow_le_pow_left₀ (norm_nonneg _) hs' (m - 1)
  have h2 : ‖deriv sincC z‖ ≤ 2 * (Real.exp (ρ * |σ|) / (ρ * |t|)) := by
    have hd := norm_deriv_sincC_le_div hz1
    rw [hre] at hd
    have hd' := hd.trans (div_le_div_of_nonneg_left (by positivity) hρt hz_norm)
    simpa [mul_div_assoc] using hd'
  have hpow : (Real.exp (ρ * |σ|) / (ρ * |t|)) ^ (m - 1) * (Real.exp (ρ * |σ|) / (ρ * |t|)) =
      (Real.exp (ρ * |σ|) / (ρ * |t|)) ^ m := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  calc
    (m : ℝ) * ‖sincC z‖ ^ (m - 1) * (‖deriv sincC z‖ * ρ)
      ≤ (m : ℝ) * (Real.exp (ρ * |σ|) / (ρ * |t|)) ^ (m - 1) *
          ((2 * (Real.exp (ρ * |σ|) / (ρ * |t|))) * ρ) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right h2 hρ.le) (by positivity) (by positivity)
    _ = 2 * (m : ℝ) * ρ *
          ((Real.exp (ρ * |σ|) / (ρ * |t|)) ^ (m - 1) * (Real.exp (ρ * |σ|) / (ρ * |t|))) := by
        ring
    _ = 2 * (m : ℝ) * ρ * (Real.exp (ρ * |σ|) / (ρ * |t|)) ^ m := by rw [hpow]

end

end GouChowla
