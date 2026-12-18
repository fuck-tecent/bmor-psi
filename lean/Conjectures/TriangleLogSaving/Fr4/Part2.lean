import Conjectures.TriangleLogSaving.Fr4.Part1

namespace Conjectures.TriangleLogSaving.Fr4Aux

open scoped BigOperators Real ComplexConjugate
open Finset MeasureTheory

noncomputable section

/-! ### Section 3: Tent window and Fourier bound -/

def tentW (a b Δ x : ℝ) : ℝ :=
  (1 / Δ ^ 2) * ∫ u in Set.Icc (-Δ / 2) (Δ / 2), ∫ v in Set.Icc (-Δ / 2) (Δ / 2),
    Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (x - u - v)

lemma measurable_tentW (a b Δ : ℝ) : Measurable (tentW a b Δ) := by
  unfold tentW; refine Measurable.const_mul ?_ _
  have hm1 : StronglyMeasurable (Function.uncurry fun (p : ℝ × ℝ) (v : ℝ) =>
      Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (p.1 - p.2 - v)) :=
    (Measurable.indicator measurable_const measurableSet_Icc |>.comp
      (((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)).sub measurable_snd)).stronglyMeasurable
  have hm2 : StronglyMeasurable (Function.uncurry fun (x : ℝ) (u : ℝ) =>
      ∫ v in Set.Icc (-Δ / 2) (Δ / 2), Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (x - u - v)) :=
    hm1.integral_prod_right
  exact hm2.integral_prod_right.measurable

lemma tentW_nonneg (a b Δ x : ℝ) : 0 ≤ tentW a b Δ x :=
  mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Icc fun _ _ =>
    setIntegral_nonneg measurableSet_Icc fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)

lemma tentW_le_one (a b : ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) : tentW a b Δ x ≤ 1 := by
  unfold tentW
  have hint_v (u : ℝ) : IntegrableOn (fun v : ℝ => Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (x - u - v))
      (Set.Icc (-Δ / 2) (Δ / 2)) :=
    int_bdd ((Measurable.indicator measurable_const measurableSet_Icc).comp
      (measurable_const.sub measurable_id)) (C := 1) (a := -Δ / 2) (b := Δ / 2) fun v => by
        change ‖Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (x - u - v)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
        by_cases hm : x - u - v ∈ Set.Icc a b
        · rw [Set.indicator_of_mem hm]
        · rw [Set.indicator_of_notMem hm]; norm_num
  have hm_uv : StronglyMeasurable (Function.uncurry fun (u : ℝ) (v : ℝ) =>
      Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (x - u - v)) :=
    ((Measurable.indicator measurable_const measurableSet_Icc).comp
      ((measurable_const.sub measurable_fst).sub measurable_snd)).stronglyMeasurable
  have hvol_I : (volume.restrict (Set.Icc (-Δ / 2) (Δ / 2))).real Set.univ = Δ := by
    rw [Measure.real_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hint_u : IntegrableOn (fun u => ∫ v in Set.Icc (-Δ / 2) (Δ / 2),
      Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (x - u - v)) (Set.Icc (-Δ / 2) (Δ / 2)) :=
    int_bdd hm_uv.integral_prod_right.measurable
      (C := Δ) fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
        calc _ ≤ ∫ _v in Set.Icc (-Δ / 2) (Δ / 2), (1 : ℝ) := setIntegral_mono_on (hint_v u)
              (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun v _ => by
                by_cases hm : x - u - v ∈ Set.Icc a b <;> [rw [Set.indicator_of_mem hm]; rw [Set.indicator_of_notMem hm]] <;> norm_num
          _ = Δ := by simp only [integral_const, smul_eq_mul, hvol_I, mul_one]
  calc _ ≤ (1 / Δ ^ 2) * ∫ _u in Set.Icc (-Δ / 2) (Δ / 2), Δ := mul_le_mul_of_nonneg_left (setIntegral_mono_on hint_u
        (integrableOn_const (C := Δ) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun u _ => by
          calc _ ≤ ∫ _v in Set.Icc (-Δ / 2) (Δ / 2), (1 : ℝ) := setIntegral_mono_on (hint_v u)
                (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun v _ => by
                  by_cases hm : x - u - v ∈ Set.Icc a b <;> [rw [Set.indicator_of_mem hm]; rw [Set.indicator_of_notMem hm]] <;> norm_num
            _ = Δ := by simp only [integral_const, smul_eq_mul, hvol_I, mul_one]) (by positivity)
    _ = 1 := by simp only [integral_const, smul_eq_mul, hvol_I]; field_simp

lemma tentW_eq_one_of_mem {a b Δ x : ℝ} (hΔ : 0 < Δ) (hx : x ∈ Set.Icc (a + Δ) (b - Δ)) :
    tentW a b Δ x = 1 := by
  unfold tentW
  have hvol_I : (volume.restrict (Set.Icc (-Δ / 2) (Δ / 2))).real Set.univ = Δ := by
    rw [Measure.real_def, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  calc (1 / Δ ^ 2) * ∫ u in Set.Icc (-Δ / 2) (Δ / 2), ∫ v in Set.Icc (-Δ / 2) (Δ / 2),
        Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (x - u - v)
      = (1 / Δ ^ 2) * ∫ _u in Set.Icc (-Δ / 2) (Δ / 2), ∫ _v in Set.Icc (-Δ / 2) (Δ / 2), (1 : ℝ) := by
        congr 1; exact setIntegral_congr_fun measurableSet_Icc fun u hu => setIntegral_congr_fun measurableSet_Icc fun v hv =>
          Set.indicator_of_mem (show x - u - v ∈ Set.Icc a b from ⟨by linarith [hx.1, hu.2, hv.2], by linarith [hx.2, hu.1, hv.1]⟩) _
    _ = 1 := by simp only [integral_const, smul_eq_mul, hvol_I, mul_one]; field_simp

lemma tentW_eq_zero_of_not_mem {a b Δ x : ℝ} (hx : x ∉ Set.Icc (a - Δ) (b + Δ)) :
    tentW a b Δ x = 0 := by
  unfold tentW
  calc (1 / Δ ^ 2) * ∫ u in Set.Icc (-Δ / 2) (Δ / 2), ∫ v in Set.Icc (-Δ / 2) (Δ / 2),
        Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (x - u - v)
      = (1 / Δ ^ 2) * ∫ _u in Set.Icc (-Δ / 2) (Δ / 2), (0 : ℝ) := by
        congr 1; refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
        rw [setIntegral_congr_fun measurableSet_Icc fun v hv =>
          Set.indicator_of_notMem (fun hm => hx ⟨by linarith [hm.1, hu.1, hv.1], by linarith [hm.2, hu.2, hv.2]⟩) _]; simp
    _ = 0 := by simp

lemma abs_ind_sub_tentW_le {a b Δ : ℝ} (hΔ : 0 < Δ) (_hab : a ≤ b) (x : ℝ) :
    |Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) x - tentW a b Δ x| ≤
      tentW (a - 2 * Δ) (a + 2 * Δ) Δ x + tentW (b - 2 * Δ) (b + 2 * Δ) Δ x := by
  have hw0 := tentW_nonneg a b Δ x; have hw1 := tentW_le_one a b hΔ x
  have ha0 := tentW_nonneg (a - 2 * Δ) (a + 2 * Δ) Δ x; have hb0 := tentW_nonneg (b - 2 * Δ) (b + 2 * Δ) Δ x
  have hdiff : |Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) x - tentW a b Δ x| ≤ 1 := by
    by_cases hm : x ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hm]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [Set.indicator_of_notMem hm]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  by_cases hx1 : x < a - Δ
  · rw [Set.indicator_of_notMem (fun h => by linarith [h.1]), tentW_eq_zero_of_not_mem (fun h => by linarith [h.1]), sub_zero, abs_zero]; linarith
  · push Not at hx1; by_cases hx2 : x ≤ a + Δ
    · linarith [tentW_eq_one_of_mem hΔ (a := a - 2 * Δ) (b := a + 2 * Δ) (x := x) ⟨by linarith, by linarith⟩]
    · push Not at hx2; by_cases hx3 : x < b - Δ
      · rw [Set.indicator_of_mem (show x ∈ Set.Icc a b from ⟨by linarith, by linarith⟩), tentW_eq_one_of_mem hΔ ⟨by linarith, by linarith⟩, sub_self, abs_zero]; linarith
      · push Not at hx3; by_cases hx4 : x ≤ b + Δ
        · linarith [tentW_eq_one_of_mem hΔ (a := b - 2 * Δ) (b := b + 2 * Δ) (x := x) ⟨by linarith, by linarith⟩]
        · push Not at hx4; rw [Set.indicator_of_notMem (fun h => by linarith [h.2]),
            tentW_eq_zero_of_not_mem (fun h => by linarith [h.2]), sub_zero, abs_zero]; linarith

lemma integral_Icc_eExp_bound {a b : ℝ} (hab : a ≤ b) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖∫ x in Set.Icc a b, eExp ξ x‖ ≤ min (b - a) (1 / (Real.pi * |ξ|)) := by
  refine le_min ?_ ?_
  · calc _ ≤ ∫ _x in Set.Icc a b, (1 : ℝ) := (norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on (int_bdd (measurable_eExp ξ).norm (C := 1) fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_eExp])
            (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x _ => by rw [norm_eExp])
      _ = b - a := by simp [hab]
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    have hξC : (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hξ)
    have hint : ∫ x in a..b, eExp ξ x =
        eExp ξ b / (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) -
          eExp ξ a / (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => eExp ξ t / (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)))
        (f' := eExp ξ) (fun x _ => ?_)
        (intervalIntegrable_bdd (measurable_eExp ξ) (C := 1) (fun y => by rw [norm_eExp]) a b)
      have hd1 : HasDerivAt (fun t : ℝ => 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ) * (t : ℂ)) (2 * Real.pi * Complex.I * (ξ : ℂ)) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul _
      simpa [eExp, mul_div_cancel_right₀ _ hξC] using ((Complex.hasDerivAt_exp _).comp x hd1).div_const (2 * Real.pi * Complex.I * (ξ : ℂ))
    rw [hint, ← sub_div, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, mul_one]
    have hnum : ‖eExp ξ b - eExp ξ a‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_eExp, norm_eExp]; norm_num)
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans_eq (by field_simp)

lemma tentWhat_eq_prod {a b Δ : ℝ} (hab : a ≤ b) (hΔ : 0 < Δ) (ξ : ℝ) :
    ∫ x in Set.Icc (a - Δ) (b + Δ), (tentW a b Δ x : ℂ) * eExp ξ x =
      ((1 / (Δ : ℂ) ^ 2) * (∫ u in Set.Icc (-Δ / 2) (Δ / 2), eExp ξ u) *
        (∫ v in Set.Icc (-Δ / 2) (Δ / 2), eExp ξ v)) * (∫ t in Set.Icc a b, eExp ξ t) := by
  let S := Set.Icc (a - Δ) (b + Δ); let I := Set.Icc (-Δ / 2) (Δ / 2)
  have hSfin : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact measure_Icc_lt_top⟩
  have hIfin : IsFiniteMeasure (volume.restrict I) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]; exact measure_Icc_lt_top⟩
  have hpush : ∀ x : ℝ, (tentW a b Δ x : ℂ) * eExp ξ x = (1 / (Δ : ℂ) ^ 2) * ∫ u in I, ∫ v in I,
      ((Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (x - u - v) : ℝ) : ℂ) * eExp ξ x := fun x => by
    unfold tentW; rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, mul_assoc]
    congr 1
    have h1 : ((∫ u in I, ∫ v in I, (Set.Icc a b).indicator (fun _ => (1 : ℝ)) (x - u - v) : ℝ) : ℂ) =
        ∫ u in I, ((∫ v in I, (Set.Icc a b).indicator (fun _ => (1 : ℝ)) (x - u - v) : ℝ) : ℂ) :=
      (integral_ofReal (μ := volume.restrict I) (𝕜 := ℂ)
        (f := fun u : ℝ => ∫ v in I, (Set.Icc a b).indicator (fun _ => (1 : ℝ)) (x - u - v))).symm
    have h2 : ∀ u : ℝ, ((∫ v in I, (Set.Icc a b).indicator (fun _ => (1 : ℝ)) (x - u - v) : ℝ) : ℂ) * eExp ξ x =
        ∫ v in I, (((Set.Icc a b).indicator (fun _ => (1 : ℝ)) (x - u - v) : ℝ) : ℂ) * eExp ξ x := fun u => by
      have hu1 : ((∫ v in I, (Set.Icc a b).indicator (fun _ => (1 : ℝ)) (x - u - v) : ℝ) : ℂ) =
          ∫ v in I, (((Set.Icc a b).indicator (fun _ => (1 : ℝ)) (x - u - v) : ℝ) : ℂ) :=
        (integral_ofReal (μ := volume.restrict I) (𝕜 := ℂ)
          (f := fun v : ℝ => (Set.Icc a b).indicator (fun _ => (1 : ℝ)) (x - u - v))).symm
      rw [hu1, ← integral_mul_const]
    rw [h1, ← integral_mul_const]
    exact setIntegral_congr_fun measurableSet_Icc fun u _ => h2 u
  simp_rw [hpush]; rw [integral_const_mul]; simp_rw [mul_assoc]; congr 1
  have hm_v : StronglyMeasurable (Function.uncurry fun (p : ℝ × ℝ) (v : ℝ) =>
      ((Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (p.1 - p.2 - v) : ℝ) : ℂ) * eExp ξ p.1) :=
    ((Complex.continuous_ofReal.measurable.comp ((Measurable.indicator measurable_const measurableSet_Icc).comp
      (((measurable_fst.comp measurable_fst).sub (measurable_snd.comp measurable_fst)).sub measurable_snd))).mul
      ((measurable_eExp ξ).comp (measurable_fst.comp measurable_fst))).stronglyMeasurable
  have hint_xu : Integrable (Function.uncurry fun x u => ∫ v in I,
      ((Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (x - u - v) : ℝ) : ℂ) * eExp ξ x)
      ((volume.restrict S).prod (volume.restrict I)) :=
    (integrable_const Δ).mono' (hm_v.integral_prod_right.measurable.comp (measurable_fst.prodMk measurable_snd)).aestronglyMeasurable
      (ae_of_all _ fun ⟨x, u⟩ => (norm_integral_le_integral_norm _).trans (by
        calc ∫ v in I, ‖((Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (x - u - v) : ℝ) : ℂ) * eExp ξ x‖
            ≤ ∫ _v in I, (1 : ℝ) := setIntegral_mono_on (int_bdd ((Complex.continuous_ofReal.measurable.comp
              ((Measurable.indicator measurable_const measurableSet_Icc).comp (measurable_const.sub measurable_id))).mul measurable_const).norm (C := 1)
              fun v => by
                rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul, norm_eExp, mul_one, Complex.norm_real, Real.norm_eq_abs,
                  abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
                by_cases hm : x - u - v ∈ Set.Icc a b <;> [rw [Set.indicator_of_mem hm]; rw [Set.indicator_of_notMem hm]] <;> norm_num)
              (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun v _ => by
                rw [norm_mul, norm_eExp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
                by_cases hm : x - u - v ∈ Set.Icc a b <;> [rw [Set.indicator_of_mem hm]; rw [Set.indicator_of_notMem hm]] <;> norm_num
          _ = Δ := by
              simp only [I, integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply MeasurableSet.univ,
                Set.univ_inter, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith : 0 ≤ Δ / 2 - -Δ / 2)]
              ring))
  rw [integral_integral_swap hint_xu]
  have hinner_u : ∀ u ∈ I, (∫ x in S, ∫ v in I,
      ((Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (x - u - v) : ℝ) : ℂ) * eExp ξ x) =
      eExp ξ u * ∫ v in I, eExp ξ v * ∫ t in Set.Icc a b, eExp ξ t := fun u hu => by
    have hint_xv : Integrable (Function.uncurry fun x v =>
        ((Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (x - u - v) : ℝ) : ℂ) * eExp ξ x)
        ((volume.restrict S).prod (volume.restrict I)) :=
      (integrable_const (1 : ℝ)).mono' ((Complex.continuous_ofReal.measurable.comp ((Measurable.indicator measurable_const measurableSet_Icc).comp
        ((measurable_fst.sub measurable_const).sub measurable_snd))).mul ((measurable_eExp ξ).comp measurable_fst)).aestronglyMeasurable
        (ae_of_all _ fun ⟨x, v⟩ => by
          dsimp only [Function.uncurry]
          rw [norm_mul, norm_eExp, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)]
          by_cases hm : x - u - v ∈ Set.Icc a b <;> [rw [Set.indicator_of_mem hm]; rw [Set.indicator_of_notMem hm]] <;> norm_num)
    rw [integral_integral_swap hint_xv]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (by dsimp only [I]; exact measurableSet_Icc) fun v hv => ?_
    have hxt : ∫ x in S, ((Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (x - u - v) : ℝ) : ℂ) * eExp ξ x =
        ∫ x, ((Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (x - u - v) : ℝ) : ℂ) * eExp ξ x := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
      rw [Set.indicator_of_notMem (fun hm => hx ⟨by linarith [hm.1, hu.1, hv.1], by linarith [hm.2, hu.2, hv.2]⟩)]; simp
    rw [hxt, ← integral_add_right_eq_self _ (u + v)]
    have hsub : (fun t : ℝ => ((Set.indicator (Set.Icc a b) (fun _ => (1 : ℝ)) (t + (u + v) - u - v) : ℝ) : ℂ) * eExp ξ (t + (u + v))) =
        fun t => (eExp ξ u * eExp ξ v) * Set.indicator (Set.Icc a b) (fun t => eExp ξ t) t := by
      ext t; rw [show t + (u + v) - u - v = t by ring]; by_cases ht : t ∈ Set.Icc a b
      · rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht, Complex.ofReal_one, one_mul]; unfold eExp; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem ht, Complex.ofReal_zero, zero_mul, mul_zero]
    rw [hsub, integral_const_mul, integral_indicator measurableSet_Icc]; ring
  rw [setIntegral_congr_fun measurableSet_Icc hinner_u]
  simp_rw [integral_mul_const]
  dsimp only [I]

lemma tentWhat_zero {a b Δ : ℝ} (hab : a ≤ b) (hΔ : 0 < Δ) :
    ∫ x in Set.Icc (a - Δ) (b + Δ), (tentW a b Δ x : ℂ) = ((b - a : ℝ) : ℂ) := by
  have h1 := tentWhat_eq_prod hab hΔ 0
  have he0 : eExp 0 = fun _ => (1 : ℂ) := by ext; simp [eExp]
  simp only [he0, mul_one, integral_const, Measure.real_def, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, Real.volume_Icc] at h1
  rw [show Δ / 2 - -Δ / 2 = Δ by ring] at h1
  simp only [ENNReal.toReal_ofReal (sub_nonneg.mpr hab), ENNReal.toReal_ofReal hΔ.le, Complex.real_smul, mul_one] at h1
  have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  exact h1.trans (by field_simp)

lemma tentWhat_bound {a b Δ : ℝ} (hab : a ≤ b) (hΔ : 0 < Δ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖∫ x in Set.Icc (a - Δ) (b + Δ), (tentW a b Δ x : ℂ) * eExp ξ x‖ ≤
      min (b - a) (1 / (Real.pi ^ 3 * Δ ^ 2 * |ξ| ^ 3)) := by
  rw [tentWhat_eq_prod hab hΔ ξ]
  have hI := integral_Icc_eExp_bound (show -Δ / 2 ≤ Δ / 2 by linarith) hξ; rw [show Δ / 2 - -Δ / 2 = Δ by ring] at hI
  have hJ := integral_Icc_eExp_bound hab hξ
  rw [show ‖((1 / (Δ : ℂ) ^ 2 * (∫ u in Set.Icc (-Δ / 2) (Δ / 2), eExp ξ u) * (∫ v in Set.Icc (-Δ / 2) (Δ / 2), eExp ξ v)) *
    ∫ t in Set.Icc a b, eExp ξ t)‖ = (1 / Δ ^ 2) * ‖∫ u in Set.Icc (-Δ / 2) (Δ / 2), eExp ξ u‖ ^ 2 * ‖∫ t in Set.Icc a b, eExp ξ t‖ from by
      rw [norm_mul, norm_mul, norm_mul, norm_div, norm_one, norm_pow, Complex.norm_real, Real.norm_of_nonneg hΔ.le, sq]; ring]
  refine le_min ((mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hI.trans (min_le_left _ _)) 2) (by positivity))
      (hJ.trans (min_le_left _ _)) (norm_nonneg _) (by positivity)).trans_eq (by field_simp))
    ((mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hI.trans (min_le_right _ _)) 2) (by positivity))
      (hJ.trans (min_le_right _ _)) (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-! ### Section 4: Divisor bound and Pell-class counting bound -/

lemma divisor_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C * (n : ℝ) ^ η := by
  let c : ℝ := (2 : ℝ) ^ η - 1
  have hc : 0 < c := sub_pos.mpr (Real.one_lt_rpow (by norm_num) hη)
  let C₀ : ℝ := max 1 (1 / c)
  have hC₀ : 1 ≤ C₀ := le_max_left _ _
  let P₀ : ℕ := ⌈(2 : ℝ) ^ (1 / η)⌉₊
  refine ⟨C₀ ^ P₀, by positivity, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  rw [Nat.card_divisors hn0, Nat.cast_prod]
  have hprod_n : (n : ℝ) ^ η = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ η) ^ (n.factorization p) := by
    have hfin_prod_rpow : ∀ (s : Finset ℕ) (f : ℕ → ℝ), (∀ p ∈ s, 0 ≤ f p) →
        (∏ p ∈ s, f p) ^ η = ∏ p ∈ s, (f p) ^ η := by
      intro s f hf; induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.mul_rpow (hf a (mem_insert_self a s))
          (Finset.prod_nonneg fun p hp => hf p (mem_insert_of_mem hp)),
          ih (fun p hp => hf p (mem_insert_of_mem hp))]
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn0]
    push_cast
    rw [hfin_prod_rpow _ _ (fun p _ => by positivity)]
    refine prod_congr rfl fun p _ => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
  have hpt : ∀ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) ≤
      (if p < P₀ then C₀ else 1) * ((p : ℝ) ^ η) ^ (n.factorization p) := fun p hp => by
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
    have hpe : (1 + c) ≤ (p : ℝ) ^ η := by
      calc 1 + c = (2 : ℝ) ^ η := by simp [c]
        _ ≤ (p : ℝ) ^ η := Real.rpow_le_rpow (by norm_num) hp2 hη.le
    by_cases hlt : p < P₀
    · rw [if_pos hlt]
      calc ((n.factorization p + 1 : ℕ) : ℝ) = (n.factorization p : ℝ) + 1 := by push_cast; ring
        _ ≤ C₀ * (1 + c) ^ (n.factorization p) := bernoulli_nat_le hc _
        _ ≤ C₀ * ((p : ℝ) ^ η) ^ (n.factorization p) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hpe _) (by positivity)
    · rw [if_neg hlt, one_mul]
      have hpP : (2 : ℝ) ^ (1 / η) ≤ p := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_not_lt hlt)
      have h2le : (2 : ℝ) ≤ (p : ℝ) ^ η := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / η)) ^ η := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hη.ne', Real.rpow_one]
          _ ≤ (p : ℝ) ^ η := Real.rpow_le_rpow (by positivity) hpP hη.le
      have he2 : n.factorization p + 1 ≤ 2 ^ (n.factorization p) := Nat.lt_two_pow_self
      calc ((n.factorization p + 1 : ℕ) : ℝ) ≤ ((2 ^ (n.factorization p) : ℕ) : ℝ) := by exact_mod_cast he2
        _ = (2 : ℝ) ^ (n.factorization p) := by push_cast; rfl
        _ ≤ ((p : ℝ) ^ η) ^ (n.factorization p) := pow_le_pow_left₀ (by norm_num) h2le _
  calc ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ)
      ≤ ∏ p ∈ n.primeFactors, ((if p < P₀ then C₀ else 1) * ((p : ℝ) ^ η) ^ (n.factorization p)) := by
        gcongr with p hp
        exact hpt p hp
    _ = (∏ p ∈ n.primeFactors, if p < P₀ then C₀ else 1) * (n : ℝ) ^ η := by
        rw [prod_mul_distrib, hprod_n]
    _ ≤ C₀ ^ P₀ * (n : ℝ) ^ η := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [prod_ite, prod_const_one, mul_one, prod_const]
        refine pow_le_pow_right₀ hC₀ ?_
        calc (n.primeFactors.filter (· < P₀)).card ≤ (range P₀).card :=
              card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
          _ = P₀ := card_range P₀

lemma zmod_sq_count_prime_pow {p e D₀ : ℕ} [NeZero (p ^ e)] (hp : p.Prime) (he : 1 ≤ e) (hD : Squarefree D₀) :
    (Finset.univ.filter (fun z : ZMod (p ^ e) => z ^ 2 = (D₀ : ZMod (p ^ e)))).card ≤
      (if p = 2 then 2 else 1) * 2 := by
  let S := Finset.univ.filter (fun z : ZMod (p ^ e) => z ^ 2 = (D₀ : ZMod (p ^ e)))
  by_cases hSne : S = ∅
  · have hSc : S.card = 0 := by rw [hSne, card_empty]
    change S.card ≤ _; rw [hSc]; positivity
  obtain ⟨z₀, hz₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
  have hz₀eq : z₀ ^ 2 = (D₀ : ZMod (p ^ e)) := (mem_filter.mp hz₀).2
  have zdvd : ∀ z : ZMod (p ^ e), z ^ 2 = (D₀ : ZMod (p ^ e)) →
      ∀ k ≤ e, (p ^ k : ℤ) ∣ (z.val : ℤ) ^ 2 - (D₀ : ℤ) := fun z hz k hke =>
    dvd_trans (show (p ^ k : ℤ) ∣ ((p ^ e : ℕ) : ℤ) by exact_mod_cast Nat.pow_dvd_pow p hke)
      (by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_natCast,
          Int.cast_natCast, ZMod.natCast_zmod_val, hz, sub_self])
  by_cases hpD : p ∣ D₀
  · have hndvd : ¬ p ^ 2 ∣ D₀ := by rw [sq]; exact Nat.squarefree_iff_prime_squarefree.mp hD p hp
    have hzdvd : p ∣ z₀.val := hp.dvd_of_dvd_pow (by
      have h1 : (p : ℤ) ∣ (z₀.val : ℤ) ^ 2 - (D₀ : ℤ) := by simpa using zdvd z₀ hz₀eq 1 he
      have h2 : (p : ℤ) ∣ (D₀ : ℤ) := by exact_mod_cast hpD
      exact_mod_cast (by simpa using dvd_add h1 h2 : (p : ℤ) ∣ (z₀.val : ℤ) ^ 2))
    by_cases he1 : e = 1
    · have hsub : S ⊆ {0} := fun z hz => mem_singleton.mpr (by
        have hpz : p ∣ z.val := hp.dvd_of_dvd_pow (by
          have h1 : (p : ℤ) ∣ (z.val : ℤ) ^ 2 - (D₀ : ℤ) := by simpa using zdvd z (mem_filter.mp hz).2 1 he
          have h2 : (p : ℤ) ∣ (D₀ : ℤ) := by exact_mod_cast hpD
          exact_mod_cast (by simpa using dvd_add h1 h2 : (p : ℤ) ∣ (z.val : ℤ) ^ 2))
        rw [← ZMod.natCast_zmod_val z, Nat.eq_zero_of_dvd_of_lt hpz (by simpa [he1] using z.val_lt), Nat.cast_zero])
      exact (card_le_card hsub).trans (by rw [card_singleton]; split_ifs <;> norm_num)
    · exfalso
      have hp2_D : (p ^ 2 : ℤ) ∣ (D₀ : ℤ) := by
        simpa using dvd_sub (show (p ^ 2 : ℤ) ∣ (z₀.val : ℤ) ^ 2 from by exact_mod_cast pow_dvd_pow_of_dvd hzdvd 2)
          (zdvd z₀ hz₀eq 2 (by omega))
      exact hndvd (by exact_mod_cast hp2_D)
  · have hpx₀ : ¬ p ∣ z₀.val := fun hd => hpD (by
      have hzp : (p : ℤ) ∣ (z₀.val : ℤ) ^ 2 := by exact_mod_cast dvd_pow hd (by norm_num : 2 ≠ 0)
      have h1 : (p : ℤ) ∣ (z₀.val : ℤ) ^ 2 - (D₀ : ℤ) := by simpa using zdvd z₀ hz₀eq 1 he
      have hpD_Z : (p : ℤ) ∣ (D₀ : ℤ) := by simpa using dvd_sub hzp h1
      exact_mod_cast hpD_Z)
    by_cases hp2 : p = 2
    · by_cases he1 : e = 1
      · have hle : S.card ≤ 2 := by
          have h1 : S.card ≤ Fintype.card (ZMod (p ^ e)) := card_filter_le _ _
          rw [ZMod.card] at h1
          calc S.card ≤ p ^ e := h1
            _ = 2 := by rw [hp2, he1]; norm_num
        rw [if_pos hp2]; change S.card ≤ 2 * 2; omega
      · let w : ZMod (p ^ e) := ((2 ^ (e - 1) : ℕ) : ZMod (p ^ e))
        have hsub : S ⊆ {z₀, z₀ + w, -z₀, -z₀ + w} := fun z hz => by
          have hdvd : ((2 ^ e : ℕ) : ℤ) ∣ ((z.val : ℤ) - z₀.val) * ((z.val : ℤ) + z₀.val) := by
            rw [show ((2 ^ e : ℕ) : ℤ) = ((p ^ e : ℕ) : ℤ) by rw [hp2], ← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast; simp only [ZMod.natCast_zmod_val]
            linear_combination ((mem_filter.mp hz).2).trans hz₀eq.symm
          let u := ((z.val : ℤ) - z₀.val).natAbs; let v := ((z.val : ℤ) + z₀.val).natAbs
          have huv : 2 ^ e ∣ u * v := Int.ofNat_dvd.mp (by simpa [u, v, ← Int.natAbs_mul] using Int.dvd_natAbs.mpr hdvd)
          have hcop_pow : ∀ {a b : ℕ}, ¬ 4 ∣ a → 2 ^ e ∣ a * b → 2 ^ (e - 1) ∣ b := fun {a b} ha4 hab => by
            have hg : Nat.gcd (2 ^ e) a ∣ 2 := by
              obtain ⟨k, _, hkpow⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_left (2 ^ e) a)
              rw [hkpow]; have hk1 : k ≤ 1 := by
                by_contra hk2; exact ha4 ((Nat.pow_dvd_pow 2 (by omega : 2 ≤ k)).trans (hkpow ▸ Nat.gcd_dvd_right (2 ^ e) a))
              exact Nat.pow_dvd_pow 2 hk1
            have hg_pos : 0 < Nat.gcd (2 ^ e) a := Nat.gcd_pos_of_pos_left a (pow_pos (by norm_num) e)
            have hdiv1 : (2 ^ e / Nat.gcd (2 ^ e) a) ∣ b := (Nat.coprime_div_gcd_div_gcd hg_pos).dvd_of_dvd_mul_left
              ((Nat.mul_dvd_mul_iff_left hg_pos).mp (by
                calc Nat.gcd (2 ^ e) a * (2 ^ e / Nat.gcd (2 ^ e) a) = 2 ^ e := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
                  _ ∣ a * b := hab
                  _ = Nat.gcd (2 ^ e) a * (a / Nat.gcd (2 ^ e) a * b) := by rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]))
            exact (Nat.dvd_div_iff_mul_dvd (Nat.gcd_dvd_left _ _) |>.mpr (by
              calc Nat.gcd (2 ^ e) a * 2 ^ (e - 1) ∣ 2 * 2 ^ (e - 1) := Nat.mul_dvd_mul_right hg _
                _ = 2 ^ e := by rw [mul_comm, ← pow_succ, show e - 1 + 1 = e by omega])).trans hdiv1
          have hnotboth : ¬ (4 ∣ u ∧ 4 ∣ v) := fun ⟨h4u, h4v⟩ => hpx₀ (by
            have h4sum : (4 : ℤ) ∣ 2 * (z₀.val : ℤ) := by
              have := dvd_sub (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h4v)) (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h4u))
              convert this using 1; ring
            have h2_dvd : 2 ∣ z₀.val := Int.ofNat_dvd.mp (by omega : (2 : ℤ) ∣ z₀.val)
            exact Nat.dvd_trans (by rw [hp2]) h2_dvd)
          have hor : 2 ^ (e - 1) ∣ u ∨ 2 ^ (e - 1) ∣ v := by
            by_cases hu4 : 4 ∣ u
            · left; exact hcop_pow (a := v) (b := u) (fun hv4 => hnotboth ⟨hu4, hv4⟩) (mul_comm u v ▸ huv)
            · right; exact hcop_pow (a := u) (b := v) hu4 huv
          have hstep : ∀ {c : ZMod (p ^ e)}, 2 ^ (e - 1) ∣ ((z.val : ℤ) - c.val).natAbs → z = c ∨ z = c + w := fun {c} hc => by
            obtain ⟨q, hq⟩ := Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hc)
            have hpe_eq : ((2 ^ (e - 1) : ℕ) : ℤ) * 2 = ((p ^ e : ℕ) : ℤ) := by
              rw [hp2]; exact_mod_cast (by rw [← pow_succ, show e - 1 + 1 = e by omega] : 2 ^ (e - 1) * 2 = 2 ^ e)
            rcases show q % 2 = 0 ∨ q % 2 = 1 by omega with h0 | h1
            · left; obtain ⟨q', hq'⟩ := Int.dvd_of_emod_eq_zero h0
              have hdv : ((p ^ e : ℕ) : ℤ) ∣ (z.val : ℤ) - c.val := ⟨q', by rw [hq, hq', ← hpe_eq]; ring⟩
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdv; push_cast at hdv; simp only [ZMod.natCast_zmod_val] at hdv; exact sub_eq_zero.mp hdv
            · right; obtain ⟨r, hr⟩ := Int.dvd_of_emod_eq_zero (by omega : (q - 1) % 2 = 0)
              have hdv : ((p ^ e : ℕ) : ℤ) ∣ (z.val : ℤ) - ((c.val : ℤ) + ((2 ^ (e - 1) : ℕ) : ℤ)) := ⟨r, by
                rw [show (z.val : ℤ) - ((c.val : ℤ) + ((2 ^ (e - 1) : ℕ) : ℤ)) = ((z.val : ℤ) - c.val) - ((2 ^ (e - 1) : ℕ) : ℤ) by ring, hq,
                  show q = 2 * r + 1 by omega, ← hpe_eq]; ring⟩
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdv; push_cast at hdv; simp only [ZMod.natCast_zmod_val] at hdv
              exact sub_eq_zero.mp (by simpa [w] using hdv)
          rcases hor with hu_d | hv_d
          · rcases hstep (c := z₀) hu_d with rfl | h2
            · simp
            · simp [h2]
          · have hv' : 2 ^ (e - 1) ∣ ((z.val : ℤ) - ((-z₀).val : ℤ)).natAbs := by
              have h2e_dvd : ((2 ^ (e - 1) : ℕ) : ℤ) ∣ ((-z₀).val : ℤ) + z₀.val := dvd_trans
                (show ((2 ^ (e - 1) : ℕ) : ℤ) ∣ ((p ^ e : ℕ) : ℤ) by rw [← hp2]; exact_mod_cast Nat.pow_dvd_pow p (by omega : e - 1 ≤ e))
                (by rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_natCast, Int.cast_natCast,
                    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel])
              exact Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr (by simpa [sub_eq_add_neg] using dvd_sub (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr hv_d)) h2e_dvd))
            rcases hstep (c := -z₀) hv' with h1 | h2
            · simp [h1]
            · simp [h2]
        rw [if_pos hp2]; exact (card_le_card hsub).trans (by
          have := card_insert_le z₀ {z₀ + w, -z₀, -z₀ + w}; have := card_insert_le (z₀ + w) {-z₀, -z₀ + w}
          have := card_le_two (a := -z₀) (b := -z₀ + w); omega)
    · have hsub : S ⊆ {z₀, -z₀} := fun z hz => by
        have hdvd : ((p ^ e : ℕ) : ℤ) ∣ ((z.val : ℤ) - z₀.val) * ((z.val : ℤ) + z₀.val) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp only [ZMod.natCast_zmod_val]
          linear_combination ((mem_filter.mp hz).2).trans hz₀eq.symm
        have hnotboth : ¬ ((p : ℤ) ∣ (z.val : ℤ) - z₀.val ∧ (p : ℤ) ∣ (z.val : ℤ) + z₀.val) := fun ⟨ha, hb⟩ => by
          have hsum : (p : ℤ) ∣ 2 * (z₀.val : ℤ) := by
            have := dvd_sub hb ha
            convert this using 1; ring
          have hp2x : p ∣ 2 * z₀.val := Int.ofNat_dvd.mp hsum
          rcases hp.dvd_mul.mp hp2x with h2 | hx
          · exact hp2 ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)
          · exact hpx₀ hx
        have hdvd_nat : p ^ e ∣ ((z.val : ℤ) - z₀.val).natAbs * ((z.val : ℤ) + z₀.val).natAbs := by
          rw [← Int.natAbs_mul]; exact Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hdvd)
        by_cases hpa : (p : ℤ) ∣ (z.val : ℤ) - z₀.val
        · have h1 : ((p ^ e : ℕ) : ℤ) ∣ (z.val : ℤ) - z₀.val := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (((hp.coprime_iff_not_dvd.mpr
            (fun h => hnotboth ⟨hpa, Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h)⟩)).pow_left e).dvd_of_dvd_mul_right
            hdvd_nat))
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h1; push_cast at h1; simp only [ZMod.natCast_zmod_val] at h1; simp [sub_eq_zero.mp h1]
        · have h1 : ((p ^ e : ℕ) : ℤ) ∣ (z.val : ℤ) + z₀.val := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (((hp.coprime_iff_not_dvd.mpr
            (fun h => hpa (Int.dvd_natAbs.mp (Int.ofNat_dvd.mpr h)))).pow_left e).dvd_of_dvd_mul_left
            hdvd_nat))
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h1; push_cast at h1; simp only [ZMod.natCast_zmod_val] at h1; simp [eq_neg_of_add_eq_zero_left h1]
      rw [if_neg hp2]; exact (card_le_card hsub).trans card_le_two

lemma zmod_sq_count_mul {A B D₀ : ℕ} [NeZero A] [NeZero B] (hcop : A.Coprime B) :
    (Finset.univ.filter (fun z : ZMod (A * B) => z ^ 2 = (D₀ : ZMod (A * B)))).card =
      (Finset.univ.filter (fun z : ZMod A => z ^ 2 = (D₀ : ZMod A))).card *
        (Finset.univ.filter (fun z : ZMod B => z ^ 2 = (D₀ : ZMod B))).card := by
  let e := ZMod.chineseRemainder hcop
  rw [← card_product]
  refine card_bij (fun z _ => e z) (fun z hz => by
    have hz' : e (z ^ 2) = e (D₀ : ZMod (A * B)) := congrArg e (mem_filter.mp hz).2
    simp only [map_pow, map_natCast, Prod.ext_iff] at hz'
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hz'.1⟩, mem_filter.mpr ⟨mem_univ _, hz'.2⟩⟩)
    (fun _ _ _ _ h => e.injective h)
    (fun ⟨za, zb⟩ hab => ⟨e.symm (za, zb), mem_filter.mpr ⟨mem_univ _, e.injective (by
      have ha := (mem_filter.mp (mem_product.mp hab).1).2
      have hb := (mem_filter.mp (mem_product.mp hab).2).2
      simp only [map_pow, map_natCast, e.apply_symm_apply]; exact Prod.ext ha hb)⟩,
      e.apply_symm_apply _⟩)

lemma zmod_sq_count_mul_eq {A B M₀ D₀ : ℕ} [NeZero A] [NeZero B] [NeZero M₀]
    (hAB : A * B = M₀) (hcop : A.Coprime B) :
    (Finset.univ.filter (fun z : ZMod M₀ => z ^ 2 = (D₀ : ZMod M₀))).card =
      (Finset.univ.filter (fun z : ZMod A => z ^ 2 = (D₀ : ZMod A))).card *
        (Finset.univ.filter (fun z : ZMod B => z ^ 2 = (D₀ : ZMod B))).card := by
  subst hAB; exact zmod_sq_count_mul hcop

lemma zmod_sq_count_aux : ∀ M₀ : ℕ, ∀ [NeZero M₀] (D₀ : ℕ), Squarefree D₀ →
    (Finset.univ.filter (fun z : ZMod M₀ => z ^ 2 = (D₀ : ZMod M₀))).card ≤
      (if 2 ∣ M₀ then 2 else 1) * 2 ^ M₀.primeFactors.card := by
  intro M₀
  induction M₀ using Nat.strong_induction_on with
  | ind M₀ ih =>
    intro hM₀_nz D₀ hD
    have hM₀ : 1 ≤ M₀ := Nat.pos_of_ne_zero hM₀_nz.out
    by_cases hM1 : M₀ = 1
    · subst hM1; haveI : Subsingleton (ZMod 1) := inferInstance
      rw [show (1 : ℕ).primeFactors = ∅ from by simp]; simp only [card_empty, pow_zero, mul_one]
      exact (card_le_univ _).trans (by simp)
    · let p := M₀.minFac; have hp : p.Prime := Nat.minFac_prime hM1
      let A := p ^ M₀.factorization p; let B := M₀ / A
      have hM0_ne : M₀ ≠ 0 := by omega
      have hAB : A * B = M₀ := Nat.ordProj_mul_ordCompl_eq_self M₀ p
      have he : 1 ≤ M₀.factorization p := Nat.Prime.factorization_pos_of_dvd hp hM0_ne (Nat.minFac_dvd M₀)
      have hA_gt1 : 1 < A := one_lt_pow₀ hp.one_lt (by omega)
      have hB_pos : 0 < B := Nat.pos_of_ne_zero fun hB0 => by rw [hB0, mul_zero] at hAB; exact hM0_ne hAB.symm
      haveI : NeZero A := ⟨by omega⟩
      haveI : NeZero B := ⟨by omega⟩
      have hB_lt : B < M₀ := by nlinarith
      have hp_ndvd_B : ¬ p ∣ B := Nat.not_dvd_ordCompl hp hM0_ne
      have hcop : A.Coprime B := (hp.coprime_iff_not_dvd.mpr hp_ndvd_B).pow_left _
      have ihB := ih B hB_lt D₀ hD
      have hA_cnt := zmod_sq_count_prime_pow hp he hD
      have hpf : M₀.primeFactors = insert p B.primeFactors := by
        ext q; simp only [Nat.mem_primeFactors, mem_insert, ne_eq, hM0_ne, hB_pos.ne', not_false_eq_true, and_true]
        constructor
        · rintro ⟨hq, hqM⟩; rw [← hAB] at hqM
          rcases hq.dvd_mul.mp hqM with hqA | hqB
          · left; exact (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hqA) |>.resolve_left hq.ne_one
          · right; exact ⟨hq, hqB⟩
        · rintro (rfl | ⟨hq, hqB⟩)
          · exact ⟨hp, Nat.minFac_dvd M₀⟩
          · exact ⟨hq, hqB.trans (hAB ▸ dvd_mul_left _ _)⟩
      have hp_not_B : p ∉ B.primeFactors := fun h => hp_ndvd_B (Nat.dvd_of_mem_primeFactors h)
      have hcard_pf : M₀.primeFactors.card = B.primeFactors.card + 1 := by rw [hpf, card_insert_of_notMem hp_not_B]
      have hdiv2 : (if 2 ∣ M₀ then 2 else 1) = (if p = 2 then 2 else 1) * (if 2 ∣ B then 2 else 1) := by
        by_cases hp2 : p = 2
        · have h2B : ¬ 2 ∣ B := hp2 ▸ hp_ndvd_B
          have hpm : p ∣ M₀ := Nat.minFac_dvd M₀
          have h2M₀ : 2 ∣ M₀ := hp2 ▸ hpm
          rw [if_pos h2M₀, if_pos hp2, if_neg h2B]
        · have h2ndvdA : ¬ 2 ∣ A := fun h => hp2 ((Nat.dvd_prime hp).mp (Nat.prime_two.dvd_of_dvd_pow h) |>.resolve_left Nat.prime_two.ne_one).symm
          have hiff : 2 ∣ M₀ ↔ 2 ∣ B := by
            rw [← hAB]
            exact ⟨fun h => (Nat.prime_two.dvd_mul.mp h).resolve_left h2ndvdA, fun h => h.trans (dvd_mul_left _ _)⟩
          rw [if_neg hp2, one_mul]; by_cases h2B : 2 ∣ B <;> simp [hiff, h2B]
      rw [zmod_sq_count_mul_eq hAB hcop, hcard_pf, pow_succ', hdiv2]
      calc (Finset.univ.filter (fun z : ZMod A => z ^ 2 = (D₀ : ZMod A))).card *
            (Finset.univ.filter (fun z : ZMod B => z ^ 2 = (D₀ : ZMod B))).card
          ≤ ((if p = 2 then 2 else 1) * 2) * ((if 2 ∣ B then 2 else 1) * 2 ^ B.primeFactors.card) :=
            Nat.mul_le_mul hA_cnt ihB
        _ = ((if p = 2 then 2 else 1) * (if 2 ∣ B then 2 else 1)) * (2 * 2 ^ B.primeFactors.card) := by ring

lemma zmod_sq_count {M₀ D₀ : ℕ} [NeZero M₀] (hM₀ : 1 ≤ M₀) (hD : Squarefree D₀) :
    (Finset.univ.filter (fun z : ZMod M₀ => z ^ 2 = (D₀ : ZMod M₀))).card ≤ 2 * M₀.divisors.card := by
  refine (zmod_sq_count_aux M₀ D₀ hD).trans ?_
  have h1 : (if 2 ∣ M₀ then 2 else 1) ≤ 2 := by split_ifs <;> norm_num
  have h2 : 2 ^ M₀.primeFactors.card ≤ M₀.divisors.card := by
    rw [Nat.card_divisors (by omega : M₀ ≠ 0), ← prod_const (s := M₀.primeFactors) 2]
    gcongr with p hp
    exact Nat.succ_le_succ (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp)
      (by omega) (Nat.dvd_of_mem_primeFactors hp))
  exact Nat.mul_le_mul h1 h2

lemma pell_fiber_step {D₀ : ℕ} (hD2 : 2 ≤ D₀) {N' : ℤ} (hN' : N' ≠ 0) {z : ZMod N'.natAbs}
    (hzsq : z ^ 2 = (D₀ : ZMod N'.natAbs))
    {x₁ y₁ x₂ y₂ : ℕ} (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy₁ : 0 < y₁) (hy_lt : y₁ < y₂)
    (heq₁ : (x₁ : ℤ) ^ 2 - (D₀ : ℤ) * (y₁ : ℤ) ^ 2 = N')
    (heq₂ : (x₂ : ℤ) ^ 2 - (D₀ : ℤ) * (y₂ : ℤ) ^ 2 = N')
    (hz₁ : (x₁ : ZMod N'.natAbs) = z * (y₁ : ZMod N'.natAbs))
    (hz₂ : (x₂ : ZMod N'.natAbs) = z * (y₂ : ZMod N'.natAbs)) :
    3 * ((x₁ : ℝ) + (y₁ : ℝ) * Real.sqrt (D₀ : ℝ)) ≤ (x₂ : ℝ) + (y₂ : ℝ) * Real.sqrt (D₀ : ℝ) := by
  let U : ℤ := (x₁ : ℤ) * x₂ - (D₀ : ℤ) * y₁ * y₂
  let V : ℤ := (x₁ : ℤ) * y₂ - (x₂ : ℤ) * y₁
  have hUV_id : U ^ 2 - (D₀ : ℤ) * V ^ 2 = N' ^ 2 := by
    calc U ^ 2 - (D₀ : ℤ) * V ^ 2 = ((x₁ : ℤ) ^ 2 - (D₀ : ℤ) * (y₁ : ℤ) ^ 2) * ((x₂ : ℤ) ^ 2 - (D₀ : ℤ) * (y₂ : ℤ) ^ 2) := by
          simp only [U, V]; ring
      _ = N' ^ 2 := by rw [heq₁, heq₂]; ring
  have hN_dvd_U : N' ∣ U := by
    dsimp only [U]; rw [← Int.natAbs_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hz₁, hz₂]
    calc z * (y₁ : ZMod N'.natAbs) * (z * (y₂ : ZMod N'.natAbs)) - (D₀ : ZMod N'.natAbs) * y₁ * y₂
        = (z ^ 2 - (D₀ : ZMod N'.natAbs)) * (y₁ : ZMod N'.natAbs) * (y₂ : ZMod N'.natAbs) := by ring
      _ = 0 := by rw [hzsq, sub_self, zero_mul, zero_mul]
  have hN_dvd_V : N' ∣ V := by
    dsimp only [V]; rw [← Int.natAbs_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rw [hz₁, hz₂]; ring
  obtain ⟨u, hu⟩ := hN_dvd_U; obtain ⟨v, hv⟩ := hN_dvd_V
  have huv_id : u ^ 2 - (D₀ : ℤ) * v ^ 2 = 1 := by
    have hmul : N' ^ 2 * (u ^ 2 - (D₀ : ℤ) * v ^ 2) = N' ^ 2 * 1 := by
      calc N' ^ 2 * (u ^ 2 - (D₀ : ℤ) * v ^ 2) = (N' * u) ^ 2 - (D₀ : ℤ) * (N' * v) ^ 2 := by ring
        _ = U ^ 2 - (D₀ : ℤ) * V ^ 2 := by rw [← hu, ← hv]
        _ = N' ^ 2 * 1 := by rw [hUV_id, mul_one]
    exact mul_left_cancel₀ (pow_ne_zero 2 hN') hmul
  have hv0 : v ≠ 0 := fun hvz => by
    have hV0 : V = 0 := by rw [hv, hvz, mul_zero]
    have hxy : (x₁ : ℤ) * y₂ = (x₂ : ℤ) * y₁ := sub_eq_zero.mp hV0
    have hsq : N' * ((y₂ : ℤ) ^ 2 - (y₁ : ℤ) ^ 2) = 0 := by
      have hx1 : (x₁ : ℤ) ^ 2 = (D₀ : ℤ) * (y₁ : ℤ) ^ 2 + N' := by linarith
      have hx2 : (x₂ : ℤ) ^ 2 = (D₀ : ℤ) * (y₂ : ℤ) ^ 2 + N' := by linarith
      calc N' * ((y₂ : ℤ) ^ 2 - (y₁ : ℤ) ^ 2) = ((D₀ : ℤ) * (y₁ : ℤ) ^ 2 + N') * (y₂ : ℤ) ^ 2 -
            ((D₀ : ℤ) * (y₂ : ℤ) ^ 2 + N') * (y₁ : ℤ) ^ 2 := by ring
        _ = ((x₁ : ℤ) * y₂) ^ 2 - ((x₂ : ℤ) * y₁) ^ 2 := by rw [← hx1, ← hx2]; ring
        _ = 0 := by rw [hxy, sub_self]
    have hy2eq : (y₂ : ℤ) ^ 2 = (y₁ : ℤ) ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left hN')
    nlinarith [show (y₁ : ℤ) < y₂ from by exact_mod_cast hy_lt, show (0 : ℤ) < y₁ from by exact_mod_cast hy₁]
  have hx_lt : x₁ < x₂ := by
    have hD2Z : (2 : ℤ) ≤ D₀ := by exact_mod_cast hD2
    have hy1Z : (0 : ℤ) < y₁ := by exact_mod_cast hy₁
    have hyltZ : (y₁ : ℤ) < y₂ := by exact_mod_cast hy_lt
    have hy_sq : (y₁ : ℤ) ^ 2 < (y₂ : ℤ) ^ 2 := by nlinarith
    have hD_lt : (D₀ : ℤ) * (y₁ : ℤ) ^ 2 < (D₀ : ℤ) * (y₂ : ℤ) ^ 2 := by nlinarith
    have h1 : (x₁ : ℤ) ^ 2 < (x₂ : ℤ) ^ 2 := by linarith [heq₁, heq₂]
    have hx1Z : (0 : ℤ) < x₁ := by exact_mod_cast hx₁
    have hx2Z : (0 : ℤ) < x₂ := by exact_mod_cast hx₂
    have hltZ : (x₁ : ℤ) < x₂ := by nlinarith
    exact_mod_cast hltZ
  let sD := Real.sqrt (D₀ : ℝ)
  have hsD2 : sD ^ 2 = (D₀ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg D₀)
  have hsD_gt1 : 1 < sD := (Real.lt_sqrt (by norm_num)).mpr (by norm_num; exact_mod_cast (by omega : 1 < D₀))
  let α : ℝ := (x₁ : ℝ) + (y₁ : ℝ) * sD; let β : ℝ := (x₂ : ℝ) + (y₂ : ℝ) * sD
  let γ : ℝ := (u : ℝ) + (v : ℝ) * sD; let γ' : ℝ := (u : ℝ) - (v : ℝ) * sD
  have hα_pos : 0 < α := by positivity
  have hαβ : α < β := by
    have : (x₁ : ℝ) < x₂ := by exact_mod_cast hx_lt
    have : (y₁ : ℝ) < y₂ := by exact_mod_cast hy_lt
    nlinarith [hsD_gt1]
  have hβ_eq : β = α * γ := by
    have hN'R : (N' : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hN'
    have hmul : (N' : ℝ) * β = (N' : ℝ) * (α * γ) := by
      have hN1 : ((x₁ : ℝ) - (y₁ : ℝ) * sD) * α = (N' : ℝ) := by
        calc ((x₁ : ℝ) - (y₁ : ℝ) * sD) * ((x₁ : ℝ) + (y₁ : ℝ) * sD) = (x₁ : ℝ) ^ 2 - (y₁ : ℝ) ^ 2 * sD ^ 2 := by ring
          _ = (x₁ : ℝ) ^ 2 - (D₀ : ℝ) * (y₁ : ℝ) ^ 2 := by rw [hsD2]; ring
          _ = (N' : ℝ) := by exact_mod_cast heq₁
      have hU_R : (U : ℝ) = (N' : ℝ) * (u : ℝ) := by exact_mod_cast hu
      have hV_R : (V : ℝ) = (N' : ℝ) * (v : ℝ) := by exact_mod_cast hv
      have hN2 : β * ((x₁ : ℝ) - (y₁ : ℝ) * sD) = (N' : ℝ) * γ := by
        calc β * ((x₁ : ℝ) - (y₁ : ℝ) * sD) = ((x₁ : ℝ) * x₂ - (y₁ : ℝ) * y₂ * sD ^ 2) +
              ((x₁ : ℝ) * y₂ - (x₂ : ℝ) * y₁) * sD := by simp only [β]; ring
          _ = (U : ℝ) + (V : ℝ) * sD := by rw [hsD2]; simp only [U, V]; push_cast; ring
          _ = (N' : ℝ) * γ := by rw [hU_R, hV_R]; simp only [γ]; ring
      calc (N' : ℝ) * β = β * (((x₁ : ℝ) - (y₁ : ℝ) * sD) * α) := by rw [hN1, mul_comm]
        _ = (β * ((x₁ : ℝ) - (y₁ : ℝ) * sD)) * α := by ring
        _ = (N' : ℝ) * (α * γ) := by rw [hN2]; ring
    exact mul_left_cancel₀ hN'R hmul
  have hγ_gt1 : 1 < γ := by nlinarith [hα_pos, hαβ, hβ_eq]
  have hγγ' : γ * γ' = 1 := by
    calc γ * γ' = (u : ℝ) ^ 2 - (v : ℝ) ^ 2 * sD ^ 2 := by simp only [γ, γ']; ring
      _ = ((u ^ 2 - (D₀ : ℤ) * v ^ 2 : ℤ) : ℝ) := by rw [hsD2]; push_cast; ring
      _ = 1 := by rw [huv_id]; simp
  have hγ'_lt1 : 0 < γ' ∧ γ' < 1 := ⟨by nlinarith, by nlinarith⟩
  have hv_pos : 1 ≤ v := by
    have : (0 : ℝ) < 2 * (v : ℝ) * sD := by linarith [show γ' < γ by linarith, show γ - γ' = 2 * (v : ℝ) * sD by simp [γ, γ']; ring]
    have : 0 < (v : ℝ) := by nlinarith [hsD_gt1]
    exact_mod_cast (show 0 < v from by exact_mod_cast this)
  have hu_ge2 : 2 ≤ u := by
    have hu_pos : 0 < u := by
      have : (0 : ℝ) < 2 * (u : ℝ) := by linarith [show γ + γ' = 2 * (u : ℝ) by simp [γ, γ']; ring, hγ'_lt1.1, hγ_gt1]
      exact_mod_cast (show (0 : ℝ) < u from by linarith)
    have hu_sq : 3 ≤ u ^ 2 := by
      have : 1 ≤ v ^ 2 := by nlinarith
      have : (2 : ℤ) ≤ D₀ := by exact_mod_cast hD2
      nlinarith [huv_id]
    by_contra hlt; have : u = 1 := by omega
    rw [this] at hu_sq; norm_num at hu_sq
  have hγ_ge3 : 3 ≤ γ := by
    have : (2 : ℝ) ≤ u := by exact_mod_cast hu_ge2
    have : (1 : ℝ) ≤ v := by exact_mod_cast hv_pos
    nlinarith [hsD_gt1]
  calc 3 * α ≤ γ * α := mul_le_mul_of_nonneg_right hγ_ge3 hα_pos.le
    _ = β := by rw [hβ_eq, mul_comm]

lemma pell_fiber_card_max {D₀ : ℕ} (hD2 : 2 ≤ D₀) {N' : ℤ} (hN' : N' ≠ 0)
    {z : ZMod N'.natAbs} (hzsq : z ^ 2 = (D₀ : ZMod N'.natAbs)) :
    ∀ n : ℕ, ∀ F : Finset (ℕ × ℕ), F.card = n → F.Nonempty →
      (∀ p ∈ F, 0 < p.1 ∧ 0 < p.2 ∧
        (p.1 : ℤ) ^ 2 - (D₀ : ℤ) * (p.2 : ℤ) ^ 2 = N' ∧
        (p.1 : ZMod N'.natAbs) = z * (p.2 : ZMod N'.natAbs)) →
      ∃ p ∈ F, (3 : ℝ) ^ (n - 1) * 2 ≤ (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt (D₀ : ℝ) := by
  intro n
  induction n with
  | zero => intro F hc hne _; rw [Finset.card_eq_zero.mp hc] at hne; exact absurd hne not_nonempty_empty
  | succ m ih =>
    intro F hc hne hF
    obtain ⟨pMax, hpMax_mem, hpMax_max⟩ := Finset.exists_max_image F Prod.snd hne
    have hpM := hF pMax hpMax_mem
    have hsD_ge1 : 1 ≤ Real.sqrt (D₀ : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ D₀))
    by_cases hm0 : m = 0
    · subst hm0; refine ⟨pMax, hpMax_mem, ?_⟩
      simp only [Nat.add_sub_cancel, pow_zero, one_mul]
      have : (1 : ℝ) ≤ pMax.1 := by exact_mod_cast hpM.1
      have : (1 : ℝ) ≤ pMax.2 := by exact_mod_cast hpM.2.1
      nlinarith
    · let F' := F.erase pMax
      have hF'c : F'.card = m := by rw [card_erase_of_mem hpMax_mem, hc]; omega
      have hF'ne : F'.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨q, hq_mem', hq_bd⟩ := ih F' hF'c hF'ne (fun p hp => hF p (mem_of_mem_erase hp))
      have hq_mem : q ∈ F := mem_of_mem_erase hq_mem'
      have hqM := hF q hq_mem
      have hq_ne_p : q ≠ pMax := ne_of_mem_erase hq_mem'
      have hq_lt_p : q.2 < pMax.2 := by
        have hle := hpMax_max q hq_mem
        by_contra hcon
        have hy_eq : q.2 = pMax.2 := by omega
        have hx_eq2 : (q.1 : ℤ) ^ 2 = (pMax.1 : ℤ) ^ 2 := by
          have hq2_eq : (q.2 : ℤ) = pMax.2 := by exact_mod_cast hy_eq
          have h1 := hqM.2.2.1; rw [hq2_eq] at h1; linarith [h1, hpM.2.2.1]
        have hx_eq : q.1 = pMax.1 := by
          exact_mod_cast (show (q.1 : ℤ) = pMax.1 by nlinarith [show (0 : ℤ) < q.1 from by exact_mod_cast hqM.1, show (0 : ℤ) < pMax.1 from by exact_mod_cast hpM.1])
        exact hq_ne_p (Prod.ext hx_eq hy_eq)
      have hstep := pell_fiber_step hD2 hN' hzsq hqM.1 hpM.1 hqM.2.1 hq_lt_p hqM.2.2.1 hpM.2.2.1 hqM.2.2.2 hpM.2.2.2
      refine ⟨pMax, hpMax_mem, ?_⟩
      rw [Nat.add_sub_cancel, show (3 : ℝ) ^ m * 2 = 3 * ((3 : ℝ) ^ (m - 1) * 2) by
        rw [← mul_assoc, ← pow_succ', show m - 1 + 1 = m by omega]]
      exact (mul_le_mul_of_nonneg_left hq_bd (by norm_num)).trans hstep

set_option maxHeartbeats 800000 in
lemma pell_count_bound (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b R : ℕ, 1 ≤ a → 1 ≤ b → 1 ≤ R → ∀ k : ℤ, k ≠ 0 →
      ((((Icc 1 R) ×ˢ (Icc 1 R)).filter (fun p => (a : ℤ) * (p.2 : ℤ) ^ 2 - (b : ℤ) * (p.1 : ℤ) ^ 2 = k)).card : ℝ) ≤
        C * ((a : ℝ) * b * R * |k|) ^ η := by
  obtain ⟨Cd, hCd, hdiv⟩ := divisor_bound (η / 4) (by linarith)
  let c3 : ℝ := (3 : ℝ) ^ (η / 8) - 1
  have hc3 : 0 < c3 := sub_pos.mpr (Real.one_lt_rpow (by norm_num) (by linarith))
  let C3 : ℝ := max 1 (1 / c3)
  let C := max Cd (2 * Cd ^ 2 * C3 * (2 : ℝ) ^ (η / 8))
  refine ⟨C, by positivity, fun a b R ha hb hR k hk => ?_⟩
  obtain ⟨D₀, s₀, hD₀_pos, hs₀_pos, hsq, hsf⟩ := Nat.sq_mul_squarefree_of_pos (Nat.mul_pos ha hb)
  let S0 := ((Icc 1 R) ×ˢ (Icc 1 R)).filter (fun p => (a : ℤ) * (p.2 : ℤ) ^ 2 - (b : ℤ) * (p.1 : ℤ) ^ 2 = k)
  let Sxy := ((Icc 1 (a * R)) ×ˢ (Icc 1 (s₀ * R))).filter
    (fun q => (q.1 : ℤ) ^ 2 - (D₀ : ℤ) * (q.2 : ℤ) ^ 2 = (a : ℤ) * k)
  have hS0_le : S0.card ≤ Sxy.card := by
    refine card_le_card_of_injOn (fun p => (a * p.2, s₀ * p.1)) (fun p hp => ?_) (fun p1 _ p2 _ heq => ?_)
    · obtain ⟨hp12, hpeq⟩ := mem_filter.mp hp; obtain ⟨hp1, hp2⟩ := mem_product.mp hp12
      obtain ⟨hr1, hr2⟩ := mem_Icc.mp hp1; obtain ⟨hs1, hs2⟩ := mem_Icc.mp hp2
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha hs1, Nat.mul_le_mul_left a hs2⟩,
        mem_Icc.mpr ⟨Nat.mul_pos hs₀_pos hr1, Nat.mul_le_mul_left s₀ hr2⟩⟩, ?_⟩
      calc ((a * p.2 : ℕ) : ℤ) ^ 2 - (D₀ : ℤ) * ((s₀ * p.1 : ℕ) : ℤ) ^ 2
          = (a : ℤ) * ((a : ℤ) * (p.2 : ℤ) ^ 2) - ((s₀ ^ 2 * D₀ : ℕ) : ℤ) * (p.1 : ℤ) ^ 2 := by push_cast; ring
        _ = (a : ℤ) * ((a : ℤ) * (p.2 : ℤ) ^ 2 - (b : ℤ) * (p.1 : ℤ) ^ 2) := by rw [hsq]; push_cast; ring
        _ = (a : ℤ) * k := by rw [hpeq]
    · simp only [Prod.ext_iff] at heq
      exact Prod.ext (Nat.eq_of_mul_eq_mul_left hs₀_pos heq.2) (Nat.eq_of_mul_eq_mul_left ha heq.1)
  have hak_ne : (a : ℤ) * k ≠ 0 := mul_ne_zero (Int.ofNat_ne_zero.mpr (by omega)) hk
  have hak_abs_pos : 1 ≤ ((a : ℤ) * k).natAbs := Int.natAbs_pos.mpr hak_ne
  have hak_abs_R : (((a : ℤ) * k).natAbs : ℝ) = (a : ℝ) * ((|k| : ℤ) : ℝ) := by
    have hk_abs : (k.natAbs : ℝ) = ((|k| : ℤ) : ℝ) := by
      rw [← Int.natCast_natAbs k, Int.cast_natCast]
    rw [Int.natAbs_mul, Nat.cast_mul, Int.natAbs_natCast, hk_abs]
  have habRk_ge1 : (1 : ℝ) ≤ (a : ℝ) * b * R * |k| := by
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have hk_pos : (0 : ℤ) < |k| := abs_pos.mpr hk
    have hk1 : (1 : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ |k|)
    have hab1 : (1 : ℝ) ≤ (a : ℝ) * b := by nlinarith
    have habR1 : (1 : ℝ) ≤ (a : ℝ) * b * R := by nlinarith
    nlinarith
  by_cases hD1 : D₀ = 1
  · have hSxy_div : Sxy.card ≤ ((a : ℤ) * k).natAbs.divisors.card := by
      refine card_le_card_of_injOn (fun q => q.1 + q.2) (fun q hq => ?_) (fun q1 hq1 q2 hq2 heq => ?_)
      · obtain ⟨hq12, hqeq⟩ := mem_filter.mp hq; obtain ⟨hq1, hq2⟩ := mem_product.mp hq12
        refine Nat.mem_divisors.mpr ⟨?_, Nat.ne_of_gt hak_abs_pos⟩
        have hd1 : ((q.1 + q.2 : ℕ) : ℤ) ∣ (a : ℤ) * k := ⟨(q.1 : ℤ) - q.2, by
          rw [← hqeq, hD1]; push_cast; ring⟩
        exact Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr hd1)
      · have h1 := (mem_filter.mp hq1).2; have h2 := (mem_filter.mp hq2).2
        have hd1 : ((q1.1 : ℤ) + q1.2) * ((q1.1 : ℤ) - q1.2) = (a : ℤ) * k := by rw [← h1, hD1]; push_cast; ring
        have hd2 : ((q2.1 : ℤ) + q2.2) * ((q2.1 : ℤ) - q2.2) = (a : ℤ) * k := by rw [← h2, hD1]; push_cast; ring
        have hsumZ : (q1.1 : ℤ) + q1.2 = (q2.1 : ℤ) + q2.2 := by exact_mod_cast heq
        have hpos : (q1.1 : ℤ) + q1.2 ≠ 0 := by
          have := (mem_Icc.mp (mem_product.mp (mem_filter.mp hq1).1).1).1
          have := (mem_Icc.mp (mem_product.mp (mem_filter.mp hq1).1).2).1
          omega
        have hsubZ : (q1.1 : ℤ) - q1.2 = (q2.1 : ℤ) - q2.2 := mul_left_cancel₀ hpos (hd1.trans (hd2.symm.trans (by rw [hsumZ])))
        exact Prod.ext (by omega) (by omega)
    have h1 := hdiv ((a : ℤ) * k).natAbs hak_abs_pos
    calc (S0.card : ℝ) ≤ (Sxy.card : ℝ) := by exact_mod_cast hS0_le
      _ ≤ (((a : ℤ) * k).natAbs.divisors.card : ℝ) := by exact_mod_cast hSxy_div
      _ ≤ Cd * ((a : ℝ) * |k|) ^ (η / 4) := by rwa [hak_abs_R] at h1
      _ ≤ C * ((a : ℝ) * b * R * |k|) ^ η := by
          refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (by positivity)
          calc ((a : ℝ) * |k|) ^ (η / 4) ≤ ((a : ℝ) * b * R * |k|) ^ (η / 4) :=
                Real.rpow_le_rpow (by positivity) (by
                  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
                  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
                  have hbR1 : (1 : ℝ) ≤ (b : ℝ) * R := by nlinarith
                  nlinarith [show (0 : ℝ) ≤ (a : ℝ) * ((|k| : ℤ) : ℝ) by positivity]) (by linarith)
            _ ≤ ((a : ℝ) * b * R * |k|) ^ η := Real.rpow_le_rpow_of_exponent_le habRk_ge1 (by linarith)
  · have hD2 : 2 ≤ D₀ := by omega
    let divs := ((a : ℤ) * k).natAbs.divisors
    have hs₀_le_ab : s₀ ≤ a * b := by nlinarith [show 1 ≤ D₀ from hD₀_pos, show 1 ≤ s₀ from hs₀_pos]
    have hbound_xy : (Sxy.card : ℝ) ≤
        ∑ _g ∈ divs, 2 * Cd * ((a : ℝ) * |k|) ^ (η / 4) * (C3 * (2 : ℝ) ^ (η / 8) * ((a : ℝ) * b * R) ^ (η / 4)) := by
      have hcard_eq : Sxy.card = ∑ g ∈ divs, (Sxy.filter (fun q => Nat.gcd q.1 q.2 = g)).card := by
        rw [← card_biUnion (fun g1 _ g2 _ hne => Finset.disjoint_left.mpr fun q h1 h2 =>
          hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2))]
        congr 1; ext q; simp only [mem_biUnion, mem_filter]
        refine ⟨fun hq => ⟨Nat.gcd q.1 q.2, ?_, hq, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
        obtain ⟨hq12, heq⟩ := mem_filter.mp hq
        have hpos : 0 < Nat.gcd q.1 q.2 := Nat.gcd_pos_of_pos_left q.2 (mem_Icc.mp (mem_product.mp hq12).1).1
        have hdvd2 : ((Nat.gcd q.1 q.2 : ℤ) ^ 2) ∣ (a : ℤ) * k := by
          rw [← heq]; exact dvd_sub (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q.1 q.2)) 2)
            (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q.1 q.2)) 2) _)
        exact Nat.mem_divisors.mpr ⟨Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr ((dvd_pow_self _ (by norm_num : 2 ≠ 0)).trans hdvd2)), Nat.ne_of_gt hak_abs_pos⟩
      rw [hcard_eq, Nat.cast_sum]
      refine sum_le_sum fun g hg => ?_
      have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
      by_cases hg2 : (g : ℤ) ^ 2 ∣ (a : ℤ) * k
      · let N' : ℤ := (a : ℤ) * k / (g : ℤ) ^ 2
        have hN'_eq : (g : ℤ) ^ 2 * N' = (a : ℤ) * k := Int.mul_ediv_cancel' hg2
        have hN'_ne : N' ≠ 0 := fun h0 => hak_ne (by rw [← hN'_eq, h0, mul_zero])
        let M₀ := N'.natAbs
        have hM₀_pos : 1 ≤ M₀ := Int.natAbs_pos.mpr hN'_ne
        have : NeZero M₀ := ⟨by omega⟩
        let Zset := (Finset.univ : Finset (ZMod M₀)).filter (fun z => z ^ 2 = (D₀ : ZMod M₀))
        let red : ℕ × ℕ → ℕ × ℕ := fun q => (q.1 / g, q.2 / g)
        let Sg := Sxy.filter (fun q => Nat.gcd q.1 q.2 = g)
        let F := Sg.image red
        have hSg_F : Sg.card ≤ F.card := card_le_card_of_injOn red (fun _ h => mem_image_of_mem _ h)
          (fun q1 h1 q2 h2 heq => by
            have hg1 := (mem_filter.mp h1).2; have hg2' := (mem_filter.mp h2).2
            simp only [red, Prod.ext_iff] at heq
            have h1L : g ∣ q1.1 := hg1 ▸ Nat.gcd_dvd_left q1.1 q1.2
            have h2L : g ∣ q2.1 := hg2' ▸ Nat.gcd_dvd_left q2.1 q2.2
            have h1R : g ∣ q1.2 := hg1 ▸ Nat.gcd_dvd_right q1.1 q1.2
            have h2R : g ∣ q2.2 := hg2' ▸ Nat.gcd_dvd_right q2.1 q2.2
            exact Prod.ext (by rw [← Nat.div_mul_cancel h1L, heq.1, Nat.div_mul_cancel h2L])
              (by rw [← Nat.div_mul_cancel h1R, heq.2, Nat.div_mul_cancel h2R]))
        have hF_prop : ∀ p ∈ F, 0 < p.1 ∧ p.1 ≤ a * R ∧ 0 < p.2 ∧ p.2 ≤ s₀ * R ∧
            (p.1 : ℤ) ^ 2 - (D₀ : ℤ) * (p.2 : ℤ) ^ 2 = N' ∧ Nat.Coprime p.2 M₀ ∧
            ∃ z ∈ Zset, (p.1 : ZMod M₀) = z * (p.2 : ZMod M₀) := fun p hp => by
          obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
          obtain ⟨hqS, hgq⟩ := mem_filter.mp hq; obtain ⟨hq12, hqeq⟩ := mem_filter.mp hqS
          obtain ⟨hq1, hq2⟩ := mem_product.mp hq12
          have hdL : g ∣ q.1 := hgq ▸ Nat.gcd_dvd_left q.1 q.2
          have hdR : g ∣ q.2 := hgq ▸ Nat.gcd_dvd_right q.1 q.2
          have hp1_pos : 0 < q.1 / g := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hq1).1 hdL) hg_pos
          have hp2_pos : 0 < q.2 / g := Nat.div_pos (Nat.le_of_dvd (mem_Icc.mp hq2).1 hdR) hg_pos
          have hpeq : ((q.1 / g : ℕ) : ℤ) ^ 2 - (D₀ : ℤ) * ((q.2 / g : ℕ) : ℤ) ^ 2 = N' := by
            have hmul : (g : ℤ) ^ 2 * (((q.1 / g : ℕ) : ℤ) ^ 2 - (D₀ : ℤ) * ((q.2 / g : ℕ) : ℤ) ^ 2) = (g : ℤ) ^ 2 * N' := by
              rw [hN'_eq, ← hqeq]; have h1 : (g : ℤ) * (q.1 / g : ℕ) = q.1 := by exact_mod_cast Nat.mul_div_cancel' hdL
              have h2 : (g : ℤ) * (q.2 / g : ℕ) = q.2 := by exact_mod_cast Nat.mul_div_cancel' hdR
              calc _ = ((g : ℤ) * (q.1 / g : ℕ)) ^ 2 - (D₀ : ℤ) * ((g : ℤ) * (q.2 / g : ℕ)) ^ 2 := by ring
                _ = (q.1 : ℤ) ^ 2 - (D₀ : ℤ) * (q.2 : ℤ) ^ 2 := by rw [h1, h2]
            exact mul_left_cancel₀ (pow_ne_zero 2 (Int.ofNat_ne_zero.mpr hg_pos.ne')) hmul
          have hcop_pq : Nat.Coprime (q.1 / g) (q.2 / g) := by
            have hc := Nat.coprime_div_gcd_div_gcd (show 0 < q.1.gcd q.2 by omega); rwa [hgq] at hc
          have hcop_M : Nat.Coprime (q.2 / g) M₀ := Nat.coprime_of_dvd fun r hr hrq hrM => by
            have hr_N : (r : ℤ) ∣ N' := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hrM)
            have hr_q2 : (r : ℤ) ∣ ((q.2 / g : ℕ) : ℤ) ^ 2 := by exact_mod_cast dvd_pow hrq (by norm_num)
            have hr_q1 : (r : ℤ) ∣ ((q.1 / g : ℕ) : ℤ) ^ 2 := by
              have := dvd_add (dvd_mul_of_dvd_right hr_q2 (D₀ : ℤ)) hr_N; simpa [← hpeq] using this
            exact hr.not_dvd_one (hcop_pq.symm ▸ Nat.dvd_gcd hrq (hr.dvd_of_dvd_pow (by exact_mod_cast hr_q1)))
          have hunit : IsUnit ((q.2 / g : ℕ) : ZMod M₀) := (ZMod.isUnit_iff_coprime _ _).mpr hcop_M
          let yinv := hunit.unit⁻¹; let z : ZMod M₀ := ((q.1 / g : ℕ) : ZMod M₀) * (yinv : ZMod M₀)
          have hmul_y : (yinv : ZMod M₀) * ((q.2 / g : ℕ) : ZMod M₀) = 1 := by simp [yinv]
          have hzsq : z ^ 2 = (D₀ : ZMod M₀) := by
            have hmod : (((q.1 / g : ℕ) : ZMod M₀)) ^ 2 = (D₀ : ZMod M₀) * (((q.2 / g : ℕ) : ZMod M₀)) ^ 2 := by
              have hdv : (M₀ : ℤ) ∣ ((q.1 / g : ℕ) : ℤ) ^ 2 - (D₀ : ℤ) * ((q.2 / g : ℕ) : ℤ) ^ 2 := by rw [hpeq]; exact Int.natAbs_dvd.mpr (dvd_refl _)
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_pow, Int.cast_mul, Int.cast_pow,
                Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at hdv
              exact sub_eq_zero.mp hdv
            calc z ^ 2 = (((q.1 / g : ℕ) : ZMod M₀) ^ 2) * (yinv : ZMod M₀) ^ 2 := by simp only [z]; ring
              _ = ((D₀ : ZMod M₀) * (((q.2 / g : ℕ) : ZMod M₀) ^ 2)) * (yinv : ZMod M₀) ^ 2 := by rw [hmod]
              _ = (D₀ : ZMod M₀) * ((yinv : ZMod M₀) * ((q.2 / g : ℕ) : ZMod M₀)) ^ 2 := by ring
              _ = (D₀ : ZMod M₀) := by rw [hmul_y, one_pow, mul_one]
          exact ⟨hp1_pos, (Nat.div_le_self _ _).trans (mem_Icc.mp hq1).2, hp2_pos,
            (Nat.div_le_self _ _).trans (mem_Icc.mp hq2).2, hpeq, hcop_M, z, mem_filter.mpr ⟨mem_univ _, hzsq⟩,
            by simp only [red, z, mul_assoc, hmul_y, mul_one]⟩
        have hF_part : F.card ≤ ∑ z ∈ Zset, (F.filter (fun p => (p.1 : ZMod M₀) = z * (p.2 : ZMod M₀))).card :=
          (card_le_card (s := F) (t := Zset.biUnion fun z => F.filter (fun p => (p.1 : ZMod M₀) = z * (p.2 : ZMod M₀)))
            fun p hp => by obtain ⟨z, hz, heq⟩ := (hF_prop p hp).2.2.2.2.2.2; exact mem_biUnion.mpr ⟨z, hz, mem_filter.mpr ⟨hp, heq⟩⟩).trans card_biUnion_le
        have hF_sum : (F.card : ℝ) ≤ ∑ _z ∈ Zset, C3 * (2 : ℝ) ^ (η / 8) * ((a : ℝ) * b * R) ^ (η / 4) := by
          refine (Nat.cast_le (α := ℝ).mpr hF_part).trans ?_; rw [Nat.cast_sum]; refine sum_le_sum fun z hz => ?_
          let Fz := F.filter (fun p => (p.1 : ZMod M₀) = z * (p.2 : ZMod M₀))
          by_cases hFze : Fz = ∅
          · change (Fz.card : ℝ) ≤ _; rw [hFze, card_empty, Nat.cast_zero]; positivity
          obtain ⟨p0, hp0, hp0_bd⟩ := pell_fiber_card_max hD2 hN'_ne (mem_filter.mp hz).2 Fz.card Fz rfl
            (Finset.nonempty_iff_ne_empty.mpr hFze) fun p hp => by
              have hpF := hF_prop p (mem_filter.mp hp).1; exact ⟨hpF.1, hpF.2.2.1, hpF.2.2.2.2.1, (mem_filter.mp hp).2⟩
          have hp0F := hF_prop p0 (mem_filter.mp hp0).1
          have hp0_le : (p0.1 : ℝ) + (p0.2 : ℝ) * Real.sqrt (D₀ : ℝ) ≤ 2 * ((a : ℝ) * b) ^ 2 * R := by
            have h1 : (p0.1 : ℝ) ≤ a * R := by exact_mod_cast hp0F.2.1
            have h2 : (p0.2 : ℝ) ≤ s₀ * R := by exact_mod_cast hp0F.2.2.2.1
            have hs0R : (s₀ : ℝ) ≤ a * b := by exact_mod_cast hs₀_le_ab
            have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
            have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
            have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
            have hab1 : (1 : ℝ) ≤ (a : ℝ) * b := by nlinarith
            have hDR : Real.sqrt (D₀ : ℝ) ≤ a * b := Real.sqrt_le_iff.mpr ⟨by positivity, by
              have hs0_sq : 1 ≤ s₀ ^ 2 := by nlinarith
              have hD_le : (D₀ : ℝ) ≤ a * b := by exact_mod_cast (by nlinarith [hsq, hs0_sq] : D₀ ≤ a * b)
              nlinarith⟩
            have hp0_1 : (p0.1 : ℝ) ≤ ((a : ℝ) * b) ^ 2 * R := by
              have hab_ge_a : (a : ℝ) ≤ ((a : ℝ) * b) ^ 2 := by nlinarith
              nlinarith
            have hp0_2 : (p0.2 : ℝ) * Real.sqrt (D₀ : ℝ) ≤ ((a : ℝ) * b) ^ 2 * R := by
              have h2' : (p0.2 : ℝ) ≤ (a : ℝ) * b * R := by nlinarith
              have hmul := mul_le_mul h2' hDR (Real.sqrt_nonneg _) (by positivity)
              linarith
            linarith
          have hpow3 : (3 : ℝ) ^ (Fz.card - 1) ≤ ((a : ℝ) * b) ^ 2 * R := by linarith
          have hcard_pos : 1 ≤ Fz.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hFze)
          have hb_c := bernoulli_nat_le hc3 (Fz.card - 1)
          rw [show ((Fz.card - 1 : ℕ) + 1 : ℝ) = Fz.card from by exact_mod_cast Nat.sub_add_cancel hcard_pos] at hb_c
          calc (Fz.card : ℝ) ≤ C3 * (1 + c3) ^ (Fz.card - 1) := hb_c
            _ = C3 * ((3 : ℝ) ^ (Fz.card - 1)) ^ (η / 8) := by
                rw [show 1 + c3 = (3 : ℝ) ^ (η / 8) by simp [c3]]; congr 1
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
            _ ≤ C3 * (((a : ℝ) * b) ^ 2 * R) ^ (η / 8) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hpow3 (by linarith)) (by positivity)
            _ ≤ C3 * (2 : ℝ) ^ (η / 8) * ((a : ℝ) * b * R) ^ (η / 4) := by
                have h2le : (1 : ℝ) ≤ 2 ^ (η / 8) := Real.one_le_rpow (by norm_num) (by linarith)
                have hpow_le : (((a : ℝ) * b) ^ 2 * R) ^ (η / 8) ≤ ((a : ℝ) * b * R) ^ (η / 4) := by
                  have hle1 : ((a : ℝ) * b) ^ 2 * R ≤ ((a : ℝ) * b * R) ^ 2 := by
                    have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
                    nlinarith [show (0 : ℝ) ≤ ((a : ℝ) * b) ^ 2 by positivity]
                  calc _ ≤ (((a : ℝ) * b * R) ^ 2) ^ (η / 8) := Real.rpow_le_rpow (by positivity) hle1 (by linarith)
                    _ = ((a : ℝ) * b * R) ^ (η / 4) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; ring
                calc C3 * (((a : ℝ) * b) ^ 2 * R) ^ (η / 8)
                    ≤ C3 * ((a : ℝ) * b * R) ^ (η / 4) := mul_le_mul_of_nonneg_left hpow_le (by positivity)
                  _ ≤ C3 * ((a : ℝ) * b * R) ^ (η / 4) * (2 : ℝ) ^ (η / 8) := le_mul_of_one_le_right (by positivity) h2le
                  _ = C3 * (2 : ℝ) ^ (η / 8) * ((a : ℝ) * b * R) ^ (η / 4) := by ring
        have hZ_cnt : (Zset.card : ℝ) ≤ 2 * Cd * ((a : ℝ) * |k|) ^ (η / 4) := by
          have hz1 : (Zset.card : ℝ) ≤ 2 * (M₀.divisors.card : ℝ) := by exact_mod_cast zmod_sq_count hM₀_pos hsf
          have hz2 := hdiv M₀ hM₀_pos
          have hM₀_le : (M₀ : ℝ) ≤ (a : ℝ) * |k| := by
            have hd_pos : 1 ≤ (g : ℤ) ^ 2 := by exact_mod_cast (Nat.pow_pos hg_pos : 0 < g ^ 2)
            have h1 : (M₀ : ℤ) ≤ ((a : ℤ) * k).natAbs := by
              have : (M₀ : ℤ) * (g : ℤ) ^ 2 = ((a : ℤ) * k).natAbs := by
                have := congrArg Int.natAbs hN'_eq
                rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_comm] at this
                exact_mod_cast this
              nlinarith
            rw [← hak_abs_R]; exact_mod_cast h1
          calc (Zset.card : ℝ) ≤ 2 * (M₀.divisors.card : ℝ) := hz1
            _ ≤ 2 * (Cd * (M₀ : ℝ) ^ (η / 4)) := mul_le_mul_of_nonneg_left hz2 (by norm_num)
            _ ≤ 2 * Cd * ((a : ℝ) * |k|) ^ (η / 4) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (Nat.cast_nonneg _) hM₀_le (by linarith)) hCd.le) (by norm_num)
        calc (Sg.card : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hSg_F
          _ ≤ (Zset.card : ℝ) * (C3 * (2 : ℝ) ^ (η / 8) * ((a : ℝ) * b * R) ^ (η / 4)) := by
              simpa [sum_const, nsmul_eq_mul] using hF_sum
          _ ≤ 2 * Cd * ((a : ℝ) * |k|) ^ (η / 4) * (C3 * (2 : ℝ) ^ (η / 8) * ((a : ℝ) * b * R) ^ (η / 4)) :=
              mul_le_mul_of_nonneg_right hZ_cnt (by positivity)
      · have hSg0 : (Sxy.filter (fun q => Nat.gcd q.1 q.2 = g)).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; intro q hq hgq
          apply hg2; rw [← (mem_filter.mp hq).2, ← hgq]
          exact dvd_sub (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left q.1 q.2)) 2)
            (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right q.1 q.2)) 2) _)
        rw [hSg0, Nat.cast_zero]; positivity
    have hdiv_ak := hdiv ((a : ℤ) * k).natAbs hak_abs_pos
    rw [hak_abs_R] at hdiv_ak
    calc (S0.card : ℝ) ≤ (Sxy.card : ℝ) := by exact_mod_cast hS0_le
      _ ≤ (divs.card : ℝ) * (2 * Cd * ((a : ℝ) * |k|) ^ (η / 4) * (C3 * (2 : ℝ) ^ (η / 8) * ((a : ℝ) * b * R) ^ (η / 4))) := by
          simpa [sum_const, nsmul_eq_mul] using hbound_xy
      _ ≤ (Cd * ((a : ℝ) * |k|) ^ (η / 4)) * (2 * Cd * ((a : ℝ) * |k|) ^ (η / 4) * (C3 * (2 : ℝ) ^ (η / 8) * ((a : ℝ) * b * R) ^ (η / 4))) :=
          mul_le_mul_of_nonneg_right hdiv_ak (by positivity)
      _ = 2 * Cd ^ 2 * C3 * (2 : ℝ) ^ (η / 8) * (((a : ℝ) * |k|) ^ (η / 4) * ((a : ℝ) * |k|) ^ (η / 4) * ((a : ℝ) * b * R) ^ (η / 4)) := by ring
      _ ≤ C * ((a : ℝ) * b * R * |k|) ^ η := by
          refine mul_le_mul (le_max_right _ _) ?_ (by positivity) (by positivity)
          have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
          have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
          have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
          have hk_pos : (0 : ℤ) < |k| := abs_pos.mpr hk
          have hk1 : (1 : ℝ) ≤ ((|k| : ℤ) : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ |k|)
          have hbR1 : (1 : ℝ) ≤ (b : ℝ) * R := by nlinarith
          have h1 : ((a : ℝ) * |k|) ^ (η / 4) ≤ ((a : ℝ) * b * R * |k|) ^ (η / 4) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith [show (0 : ℝ) ≤ (a : ℝ) * ((|k| : ℤ) : ℝ) by positivity]) (by linarith)
          have h2 : ((a : ℝ) * b * R) ^ (η / 4) ≤ ((a : ℝ) * b * R * |k|) ^ (η / 4) :=
            Real.rpow_le_rpow (by positivity) (by nlinarith [show (0 : ℝ) ≤ (a : ℝ) * b * R by positivity]) (by linarith)
          calc ((a : ℝ) * |k|) ^ (η / 4) * ((a : ℝ) * |k|) ^ (η / 4) * ((a : ℝ) * b * R) ^ (η / 4)
              ≤ ((a : ℝ) * b * R * |k|) ^ (η / 4) * ((a : ℝ) * b * R * |k|) ^ (η / 4) * ((a : ℝ) * b * R * |k|) ^ (η / 4) :=
                mul_le_mul (mul_le_mul h1 h1 (by positivity) (by positivity)) h2 (by positivity) (by positivity)
            _ = ((a : ℝ) * b * R * |k|) ^ (3 * (η / 4)) := by
                rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]; congr 1; ring
            _ ≤ ((a : ℝ) * b * R * |k|) ^ η := Real.rpow_le_rpow_of_exponent_le habRk_ge1 (by linarith)


end
end Conjectures.TriangleLogSaving.Fr4Aux
