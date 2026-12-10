import Mathlib
import Conjectures.TwinPrimes.LeeRatiosPrimeCountEndpoint.FourierWeights

open Complex Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace LeeRatiosPrimeCountEndpoint

/-! ### Explicit polynomial bump `polyW`, its Mellin transform `mellinW`, decay, inversion, and gap separation -/

/-- Explicit compactly supported polynomial bump on `[1, lam]`. -/
def polyW (M : ℕ) (lam u : ℝ) : ℝ :=
  if 1 ≤ u ∧ u ≤ lam then ((u - 1) * (lam - u)) ^ M else 0

/-- Mellin transform of `polyW M lam`. -/
def mellinW (M : ℕ) (lam : ℝ) (s : ℂ) : ℂ :=
  ∫ u in (1 : ℝ)..lam, (u : ℂ) ^ (s - 1) * (polyW M lam u : ℂ)

/-- Base quadratic polynomial `(X - 1)(lam - X)`. -/
def basePoly (lam : ℝ) : Polynomial ℝ :=
  (Polynomial.X - 1) * (Polynomial.C lam - Polynomial.X)

/-- Euler differential operator `p ↦ X * p'`. -/
def eulerStep (p : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.X * Polynomial.derivative p

lemma polyW_nonneg (M : ℕ) (lam u : ℝ) : 0 ≤ polyW M lam u := by
  unfold polyW
  split_ifs with h
  · exact pow_nonneg (mul_nonneg (by linarith [h.1]) (by linarith [h.2])) M
  · exact le_rfl

lemma polyW_sq (M : ℕ) (lam u : ℝ) : (polyW M lam u) ^ 2 = polyW (2 * M) lam u := by
  unfold polyW
  split_ifs
  · rw [← pow_mul, mul_comm M 2]
  · simp

lemma polyW_pos_of_mem (M : ℕ) {lam u : ℝ} (hu1 : 1 < u) (hu2 : u < lam) :
    0 < polyW M lam u := by
  unfold polyW
  rw [ite_eq_left ⟨hu1.le, hu2.le⟩]
  exact pow_pos (mul_pos (by linarith) (by linarith)) M

lemma polyW_eq_zero_of_le_one {M : ℕ} (hM : 1 ≤ M) {lam u : ℝ} (hu : u ≤ 1) :
    polyW M lam u = 0 := by
  unfold polyW
  split_ifs with h
  · have hu1 : u = 1 := le_antisymm hu h.1
    rw [hu1, sub_self, zero_mul, zero_pow (by omega)]
  · rfl

lemma polyW_eq_zero_of_ge_lam {M : ℕ} (hM : 1 ≤ M) {lam u : ℝ} (hu : lam ≤ u) :
    polyW M lam u = 0 := by
  unfold polyW
  split_ifs with h
  · have hul : u = lam := le_antisymm h.2 hu
    rw [hul, sub_self, mul_zero, zero_pow (by omega)]
  · rfl

lemma polyW_eq_zero_of_notMem {M : ℕ} (hM : 1 ≤ M) {lam u : ℝ} (hu : u ∉ Set.Ioo 1 lam) :
    polyW M lam u = 0 := by
  rw [Set.mem_Ioo, not_and_or] at hu
  rcases hu with h1 | h2
  · exact polyW_eq_zero_of_le_one hM (not_lt.mp h1)
  · exact polyW_eq_zero_of_ge_lam hM (not_lt.mp h2)

lemma continuous_polyW {M : ℕ} (hM : 1 ≤ M) {lam : ℝ} (hlam : 1 ≤ lam) :
    Continuous (polyW M lam) := by
  have heq : polyW M lam = fun u => (max 0 ((u - 1) * (lam - u))) ^ M := by
    ext u
    unfold polyW
    split_ifs with h
    · rw [max_eq_right (mul_nonneg (by linarith [h.1]) (by linarith [h.2]))]
    · have hnp : (u - 1) * (lam - u) ≤ 0 := by
        rw [not_and_or] at h
        rcases h with h1 | h2
        · have hu1 : u < 1 := not_le.mp h1
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
        · have hul : lam < u := not_le.mp h2
          exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      rw [max_eq_left hnp, zero_pow (by omega)]
  rw [heq]
  fun_prop

lemma polyW_le_pow (M : ℕ) {lam : ℝ} (hlam : 1 ≤ lam) (u : ℝ) :
    polyW M lam u ≤ (lam - 1) ^ (2 * M) := by
  unfold polyW
  split_ifs with h
  · have h1 : (u - 1) * (lam - u) ≤ (lam - 1) ^ 2 := by
      have ha : 0 ≤ u - 1 := by linarith [h.1]
      have hb : 0 ≤ lam - u := by linarith [h.2]
      have ha2 : u - 1 ≤ lam - 1 := by linarith [h.2]
      have hb2 : lam - u ≤ lam - 1 := by linarith [h.1]
      rw [sq]
      exact mul_le_mul ha2 hb2 hb (by linarith)
    calc ((u - 1) * (lam - u)) ^ M ≤ ((lam - 1) ^ 2) ^ M :=
          pow_le_pow_left₀ (mul_nonneg (by linarith [h.1]) (by linarith [h.2])) h1 M
      _ = (lam - 1) ^ (2 * M) := by rw [← pow_mul]
  · exact pow_nonneg (by linarith) _

/-- Global Lipschitz bound for `polyW M lam` when `1 ≤ M`. -/
lemma polyW_lipschitz {M : ℕ} (hM : 1 ≤ M) {lam : ℝ} (hlam : 1 < lam) :
    ∃ L > 0, ∀ u v : ℝ, |polyW M lam u - polyW M lam v| ≤ L * |u - v| := by
  set L : ℝ := 2 * (M : ℝ) * (lam - 1) ^ (2 * M - 1) + 1
  have hL : 0 < L := by positivity
  refine ⟨L, hL, fun u v => ?_⟩
  let q (t : ℝ) : ℝ := ((t - 1) * (lam - t)) ^ M
  have hq_deriv (t : ℝ) : HasDerivAt q
      ((M : ℝ) * ((t - 1) * (lam - t)) ^ (M - 1) * (lam + 1 - 2 * t)) t := by
    have h1 : HasDerivAt (fun x : ℝ => (x - 1) * (lam - x)) (lam + 1 - 2 * t) t := by
      have ha := (hasDerivAt_id t).sub_const 1
      have hb := (hasDerivAt_id t).const_sub lam
      exact (ha.mul hb).congr_deriv (by simp; ring)
    exact (h1.pow M).congr_deriv (by ring)
  have hq_lip : ∀ a b : ℝ, a ∈ Set.Icc 1 lam → b ∈ Set.Icc 1 lam → |q a - q b| ≤ L * |a - b| := by
    intro a b ha hb
    wlog hab : a ≤ b generalizing a b
    · rw [abs_sub_comm, abs_sub_comm a b]; exact this b a hb ha (le_of_not_ge hab)
    by_cases heq : a = b
    · subst heq; simp
    have hlt : a < b := lt_of_le_of_ne hab heq
    obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope q _ hlt
      (fun t _ => (hq_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => hq_deriv t)
    have hsub : q b - q a =
        ((M : ℝ) * ((c - 1) * (lam - c)) ^ (M - 1) * (lam + 1 - 2 * c)) * (b - a) := by
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hmv
      linarith
    rw [abs_sub_comm a b, abs_sub_comm (q a) (q b), hsub, abs_mul]
    have hc1 : 1 ≤ c := ha.1.trans hc.1.le
    have hcl : c ≤ lam := hc.2.le.trans hb.2
    have hprod : (c - 1) * (lam - c) ≤ (lam - 1) ^ 2 := by
      rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have hlin : |lam + 1 - 2 * c| ≤ lam - 1 := by
      rw [abs_le]; constructor <;> linarith
    have hbd : |(M : ℝ) * ((c - 1) * (lam - c)) ^ (M - 1) * (lam + 1 - 2 * c)| ≤ L := by
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg M),
        abs_of_nonneg (pow_nonneg (mul_nonneg (by linarith) (by linarith)) _)]
      have hp1 : ((c - 1) * (lam - c)) ^ (M - 1) ≤ (lam - 1) ^ (2 * (M - 1)) := by
        calc ((c - 1) * (lam - c)) ^ (M - 1) ≤ ((lam - 1) ^ 2) ^ (M - 1) :=
              pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) hprod (M - 1)
          _ = (lam - 1) ^ (2 * (M - 1)) := by rw [← pow_mul]
      have hp2 : (lam - 1) ^ (2 * (M - 1)) * (lam - 1) = (lam - 1) ^ (2 * M - 1) := by
        rw [← pow_succ]; congr 1; omega
      have hmul : (M : ℝ) * ((c - 1) * (lam - c)) ^ (M - 1) * |lam + 1 - 2 * c| ≤
          (M : ℝ) * (lam - 1) ^ (2 * (M - 1)) * (lam - 1) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg M)) hlin (abs_nonneg _)
          (mul_nonneg (Nat.cast_nonneg M) (pow_nonneg (by linarith) _))
      have hnonneg : 0 ≤ (M : ℝ) * (lam - 1) ^ (2 * M - 1) :=
        mul_nonneg (Nat.cast_nonneg M) (pow_nonneg (by linarith) _)
      calc (M : ℝ) * ((c - 1) * (lam - c)) ^ (M - 1) * |lam + 1 - 2 * c|
          ≤ (M : ℝ) * (lam - 1) ^ (2 * (M - 1)) * (lam - 1) := hmul
        _ = (M : ℝ) * (lam - 1) ^ (2 * M - 1) := by rw [mul_assoc, hp2]
        _ ≤ L := by dsimp only [L]; linarith
    exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
  -- Clamp u, v into [1, lam]: polyW M lam t = q (min lam (max 1 t))!
  let clamp (t : ℝ) : ℝ := min lam (max 1 t)
  have hclamp_mem (t : ℝ) : clamp t ∈ Set.Icc 1 lam := by
    refine ⟨le_min hlam.le (le_max_left _ _), min_le_left _ _⟩
  have hclamp_eq (t : ℝ) : polyW M lam t = q (clamp t) := by
    unfold polyW q clamp
    by_cases ht1 : 1 ≤ t
    · by_cases htl : t ≤ lam
      · rw [ite_eq_left ⟨ht1, htl⟩, max_eq_right ht1, min_eq_right htl]
      · push Not at htl
        rw [ite_eq_right (fun h => not_le.mpr htl h.2), max_eq_right ht1, min_eq_left htl.le,
          sub_self, mul_zero, zero_pow (by omega)]
    · push Not at ht1
      rw [ite_eq_right (fun h => not_le.mpr ht1 h.1), max_eq_left ht1.le, min_eq_right hlam.le,
        sub_self, zero_mul, zero_pow (by omega)]
  have hclamp_lip : |clamp u - clamp v| ≤ |u - v| := by
    unfold clamp
    have hmax : |max (1 : ℝ) u - max 1 v| ≤ |u - v| := by
      rcases le_total (1 : ℝ) u with hu | hu <;> rcases le_total (1 : ℝ) v with hv | hv
      · simp only [max_eq_right hu, max_eq_right hv]; exact le_rfl
      · simp only [max_eq_right hu, max_eq_left hv, abs_of_nonneg (by linarith : 0 ≤ u - 1)]
        exact (by linarith : u - 1 ≤ u - v).trans (le_abs_self _)
      · simp only [max_eq_left hu, max_eq_right hv]
        rw [abs_of_nonpos (by linarith : 1 - v ≤ 0)]
        exact (by linarith : -(1 - v) ≤ -(u - v)).trans (neg_le_abs _)
      · simp only [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
    have hmin : |min lam (max 1 u) - min lam (max 1 v)| ≤ |max 1 u - max 1 v| := by
      rcases le_total lam (max 1 u) with hu | hu <;> rcases le_total lam (max 1 v) with hv | hv
      · simp only [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
      · simp only [min_eq_left hu, min_eq_right hv, abs_of_nonneg (by linarith : 0 ≤ lam - max 1 v)]
        exact (by linarith : lam - max 1 v ≤ max 1 u - max 1 v).trans (le_abs_self _)
      · simp only [min_eq_right hu, min_eq_left hv]
        rw [abs_of_nonpos (by linarith : max 1 u - lam ≤ 0)]
        exact (by linarith : -(max 1 u - lam) ≤ -(max 1 u - max 1 v)).trans (neg_le_abs _)
      · simp only [min_eq_right hu, min_eq_right hv]; exact le_rfl
    exact hmin.trans hmax
  rw [hclamp_eq u, hclamp_eq v]
  exact (hq_lip (clamp u) (clamp v) (hclamp_mem u) (hclamp_mem v)).trans
    (mul_le_mul_of_nonneg_left hclamp_lip hL.le)

/-! #### Mellin transform `mellinW`: equality with Mathlib `mellin`, holomorphy, and `M`-fold decay -/

lemma mellin_polyW_eq {M : ℕ} (hM : 1 ≤ M) {lam : ℝ} (hlam : 1 < lam) (s : ℂ) :
    mellin (fun u : ℝ => (polyW M lam u : ℂ)) s = mellinW M lam s := by
  unfold mellin mellinW
  have hsupp : ∀ u ∈ Set.Ioi (0 : ℝ), u ∉ Set.Ioc 1 lam →
      (u : ℂ) ^ (s - 1) • (polyW M lam u : ℂ) = 0 := by
    intro u _ hu
    have hnot : u ∉ Set.Ioo 1 lam := fun h => hu ⟨h.1, h.2.le⟩
    rw [polyW_eq_zero_of_notMem hM hnot]; simp
  rw [intervalIntegral.integral_of_le hlam.le]
  simp only [smul_eq_mul]
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  congr 1; ext u
  by_cases h1 : u ∈ Set.Ioc (1 : ℝ) lam
  · have h2 : u ∈ Set.Ioi (0 : ℝ) := lt_trans zero_lt_one h1.1
    simp [Set.indicator_of_mem, h1, h2]
  · by_cases h2 : u ∈ Set.Ioi (0 : ℝ)
    · simp only [Set.indicator_of_mem h2, Set.indicator_of_notMem h1]
      simpa only [smul_eq_mul] using hsupp u h2 h1
    · simp [Set.indicator_of_notMem, h1, h2]

lemma mellinConvergent_polyW {M : ℕ} (hM : 1 ≤ M) {lam : ℝ} (hlam : 1 < lam) (σ : ℝ) :
    MellinConvergent (fun u : ℝ => (polyW M lam u : ℂ)) σ := by
  unfold MellinConvergent
  have hsupp : ∀ u ∈ Set.Ioi (0 : ℝ), u ∉ Set.Ioc 1 lam →
      (u : ℂ) ^ ((σ : ℂ) - 1) • (polyW M lam u : ℂ) = 0 := by
    intro u _ hu
    have hnot : u ∉ Set.Ioo 1 lam := fun h => hu ⟨h.1, h.2.le⟩
    rw [polyW_eq_zero_of_notMem hM hnot]; simp
  have hint_Ioc : IntegrableOn (fun u : ℝ => (u : ℂ) ^ ((σ : ℂ) - 1) • (polyW M lam u : ℂ))
      (Set.Ioc 1 lam) volume := by
    have hcont : ContinuousOn (fun u : ℝ => (u : ℂ) ^ ((σ : ℂ) - 1) * (polyW M lam u : ℂ)) (Set.Icc 1 lam) := by
      refine ContinuousOn.mul ?_ (Complex.continuous_ofReal.comp (continuous_polyW hM hlam.le)).continuousOn
      intro u hu
      exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Or.inl (by simp; linarith [hu.1]))).continuousWithinAt
    simpa only [smul_eq_mul] using (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hae : EqOn (fun u : ℝ => (u : ℂ) ^ ((σ : ℂ) - 1) • (polyW M lam u : ℂ))
      ((Set.Ioc 1 lam).indicator (fun u : ℝ => (u : ℂ) ^ ((σ : ℂ) - 1) • (polyW M lam u : ℂ)))
      (Set.Ioi 0) := by
    intro u hu
    by_cases h : u ∈ Set.Ioc 1 lam
    · rw [Set.indicator_of_mem h]
    · dsimp only
      rw [Set.indicator_of_notMem h, hsupp u hu h]
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr hint_Ioc).integrableOn.congr_fun
    (fun u hu => (hae hu).symm) measurableSet_Ioi

lemma differentiable_mellinW {M : ℕ} (hM : 1 ≤ M) {lam : ℝ} (hlam : 1 < lam) :
    Differentiable ℂ (mellinW M lam) := by
  intro s
  have hfn : mellinW M lam = fun z => ∫ u in (1 : ℝ)..lam, (u : ℂ) ^ (z - 1) * (polyW M lam u : ℂ) := rfl
  rw [hfn]
  have hball : Metric.ball s 1 ∈ 𝓝 s := Metric.ball_mem_nhds s zero_lt_one
  have hbound : ∃ C : ℝ, ∀ z ∈ Metric.ball s 1, ∀ u ∈ Set.uIoc (1 : ℝ) lam,
      ‖(u : ℂ) ^ (z - 1) * (Real.log u : ℂ) * (polyW M lam u : ℂ)‖ ≤ C := by
    refine ⟨lam ^ (|s.re| + 2) * Real.log lam * (lam - 1) ^ (2 * M), fun z hz u hu => ?_⟩
    rw [Set.uIoc_of_le hlam.le] at hu
    have hu1 : (1 : ℝ) ≤ u := hu.1.le
    have hu0 : 0 < u := lt_trans zero_lt_one hu.1
    have hzre : z.re - 1 ≤ |s.re| + 2 := by
      have h1 := Complex.abs_re_le_norm (z - s)
      rw [Complex.sub_re] at h1
      have h2 : ‖z - s‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      linarith [(abs_le.mp (h1.trans h2.le)).2, le_abs_self s.re]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re, Complex.one_re,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hu1),
      Real.norm_of_nonneg (polyW_nonneg M lam u)]
    have hpow : u ^ (z.re - 1) ≤ lam ^ (|s.re| + 2) := by
      calc u ^ (z.re - 1) ≤ u ^ (|s.re| + 2) :=
            Real.rpow_le_rpow_of_exponent_le hu1 hzre
        _ ≤ lam ^ (|s.re| + 2) :=
            Real.rpow_le_rpow hu0.le hu.2 (by positivity)
    have hlog : Real.log u ≤ Real.log lam := Real.log_le_log hu0 hu.2
    have hW : polyW M lam u ≤ (lam - 1) ^ (2 * M) := polyW_le_pow M hlam.le u
    have h12 : u ^ (z.re - 1) * Real.log u ≤ lam ^ (|s.re| + 2) * Real.log lam :=
      mul_le_mul hpow hlog (Real.log_nonneg hu1) (by positivity)
    exact mul_le_mul h12 hW (polyW_nonneg M lam u) (mul_nonneg (by positivity) (Real.log_nonneg hlam.le))
  obtain ⟨C, hC⟩ := hbound
  have hcontF (z : ℂ) : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (z - 1) * (polyW M lam u : ℂ)) (Set.Icc 1 lam) := by
    refine ContinuousOn.mul ?_ (Complex.continuous_ofReal.comp (continuous_polyW hM hlam.le)).continuousOn
    intro u hu
    exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
      (Or.inl (by simp; linarith [hu.1]))).continuousWithinAt
  have hcontF' : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (s - 1) * (Real.log u : ℂ) * (polyW M lam u : ℂ))
      (Set.Icc 1 lam) := by
    refine (ContinuousOn.mul ?_ ?_).mul
      (Complex.continuous_ofReal.comp (continuous_polyW hM hlam.le)).continuousOn
    · intro u hu
      exact (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Or.inl (by simp; linarith [hu.1]))).continuousWithinAt
    · intro u hu
      exact (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log (by linarith [hu.1]))).continuousWithinAt
  have hd := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Metric.ball s 1)
    (F := fun z u => (u : ℂ) ^ (z - 1) * (polyW M lam u : ℂ))
    (F' := fun z u => (u : ℂ) ^ (z - 1) * (Real.log u : ℂ) * (polyW M lam u : ℂ))
    (bound := fun _ => C) (x₀ := s) (a := 1) (b := lam) hball
    (Filter.Eventually.of_forall fun z =>
      (hcontF z).aestronglyMeasurable measurableSet_Icc |>.mono_set
        (by rw [Set.uIoc_of_le hlam.le]; exact Set.Ioc_subset_Icc_self))
    ((hcontF s).intervalIntegrable_of_Icc hlam.le)
    (hcontF'.aestronglyMeasurable measurableSet_Icc |>.mono_set
      (by rw [Set.uIoc_of_le hlam.le]; exact Set.Ioc_subset_Icc_self))
    (Filter.Eventually.of_forall fun u hu z hz => hC z hz u hu)
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun u hu z _ => by
      rw [Set.uIoc_of_le hlam.le] at hu
      have hu0 : 0 < u := lt_trans zero_lt_one hu.1
      have h1 : HasDerivAt (fun w : ℂ => (u : ℂ) ^ (w - 1))
          ((u : ℂ) ^ (z - 1) * Complex.log (u : ℂ)) z := by
        have := ((hasDerivAt_id z).sub_const (1 : ℂ)).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hu0.ne'))
        simpa [mul_comm] using this
      rw [← Complex.ofReal_log hu0.le] at h1
      exact h1.mul_const (polyW M lam u : ℂ))
  exact hd.2.differentiableAt

/-! #### Euler-operator `M`-fold integration by parts for `mellinW` -/

lemma basePoly_eval (lam u : ℝ) :
    (basePoly lam).eval u = (u - 1) * (lam - u) := by
  simp [basePoly]

lemma basePoly_eval_one (lam : ℝ) : (basePoly lam).eval 1 = 0 := by
  simp [basePoly]

lemma basePoly_eval_lam (lam : ℝ) : (basePoly lam).eval lam = 0 := by
  simp [basePoly]

lemma basePoly_dvd_eulerStep {lam : ℝ} {r : ℕ} {p : Polynomial ℝ}
    (h : (basePoly lam) ^ (r + 1) ∣ p) :
    (basePoly lam) ^ r ∣ eulerStep p := by
  rcases h with ⟨q, rfl⟩
  unfold eulerStep
  rw [Polynomial.derivative_mul, Polynomial.derivative_pow]
  have h1 : (basePoly lam) ^ r ∣ Polynomial.X *
      (((r + 1 : ℕ) : Polynomial ℝ) * (basePoly lam) ^ r * Polynomial.derivative (basePoly lam) * q) :=
    ⟨Polynomial.X * ((r + 1 : ℕ) : Polynomial ℝ) * Polynomial.derivative (basePoly lam) * q, by ring⟩
  have h2 : (basePoly lam) ^ r ∣ Polynomial.X * ((basePoly lam) ^ (r + 1) * Polynomial.derivative q) := by
    rw [pow_succ]
    exact ⟨Polynomial.X * basePoly lam * Polynomial.derivative q, by ring⟩
  rw [mul_add]
  exact dvd_add h1 h2

lemma basePoly_dvd_eulerStep_iterate (lam : ℝ) (M : ℕ) :
    ∀ k : ℕ, k ≤ M → (basePoly lam) ^ (M - k) ∣ eulerStep^[k] ((basePoly lam) ^ M) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp
  | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply']
      have hk' : k ≤ M := by omega
      have hprev := ih hk'
      rw [show M - k = (M - (k + 1)) + 1 by omega] at hprev
      exact basePoly_dvd_eulerStep hprev

lemma poly_mellin_ibp {lam : ℝ} (hlam : 1 < lam) {p : Polynomial ℝ}
    (hp1 : p.eval 1 = 0) (hpl : p.eval lam = 0) {s : ℂ} (hs : s ≠ 0) :
    ∫ u in (1 : ℝ)..lam, (u : ℂ) ^ (s - 1) * ((p.eval u : ℝ) : ℂ) =
      (-1 / s) * ∫ u in (1 : ℝ)..lam, (u : ℂ) ^ (s - 1) * (((eulerStep p).eval u : ℝ) : ℂ) := by
  let U (u : ℝ) : ℂ := ((p.eval u : ℝ) : ℂ)
  let U' (u : ℝ) : ℂ := (((Polynomial.derivative p).eval u : ℝ) : ℂ)
  let V (u : ℝ) : ℂ := (u : ℂ) ^ s / s
  let V' (u : ℝ) : ℂ := (u : ℂ) ^ (s - 1)
  have hU : ∀ u ∈ Set.uIcc (1 : ℝ) lam, HasDerivAt U (U' u) u := by
    intro u _
    exact (p.hasDerivAt u).ofReal_comp
  have hV : ∀ u ∈ Set.uIcc (1 : ℝ) lam, HasDerivAt V (V' u) u := by
    intro u hu
    rw [Set.uIcc_of_le hlam.le] at hu
    have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    have hslit : (u : ℂ) ∈ Complex.slitPlane := Or.inl (by simp [hu0])
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ s) (s * (u : ℂ) ^ (s - 1)) u := by
      simpa [mul_one] using ((hasDerivAt_id (u : ℂ)).cpow_const hslit).comp_ofReal
    exact (h1.div_const s).congr_deriv (by dsimp only [V']; field_simp [hs])
  have hU'_int : IntervalIntegrable U' volume 1 lam :=
    (Complex.continuous_ofReal.comp (Polynomial.derivative p).continuous).intervalIntegrable _ _
  have hV'_int : IntervalIntegrable V' volume 1 lam := by
    have hcont : ContinuousOn V' (Set.Icc 1 lam) := fun u hu =>
      (Complex.continuous_ofReal.continuousAt.cpow continuousAt_const
        (Or.inl (by simp; linarith [hu.1]))).continuousWithinAt
    exact hcont.intervalIntegrable_of_Icc hlam.le
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hU hV hU'_int hV'_int
  have hbd : U lam * V lam - U 1 * V 1 = 0 := by
    simp [U, hp1, hpl]
  rw [hbd, zero_sub] at hibp
  have hlhs : ∫ u in (1 : ℝ)..lam, (u : ℂ) ^ (s - 1) * ((p.eval u : ℝ) : ℂ) =
      ∫ u in (1 : ℝ)..lam, U u * V' u :=
    intervalIntegral.integral_congr fun u _ => mul_comm _ _
  rw [hlhs, hibp]
  have hrhs : ∫ u in (1 : ℝ)..lam, U' u * V u =
      (1 / s) * ∫ u in (1 : ℝ)..lam, (u : ℂ) ^ (s - 1) * (((eulerStep p).eval u : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hlam.le] at hu
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hu.1])
    simp only [U', V, eulerStep, Polynomial.eval_mul, Polynomial.eval_X, Complex.ofReal_mul]
    have hpow : (u : ℂ) ^ s = (u : ℂ) ^ (s - 1) * (u : ℂ) := by
      conv_lhs => rw [show s = (s - 1) + 1 by ring]
      rw [Complex.cpow_add _ _ hu0, Complex.cpow_one]
    rw [hpow]
    ring
  rw [hrhs]; ring

lemma mellinW_eq_euler_iterate (M : ℕ) {lam : ℝ} (hlam : 1 < lam) {s : ℂ} (hs : s ≠ 0) :
    ∀ k : ℕ, k ≤ M →
      mellinW M lam s = ((-1 : ℂ) ^ k / s ^ k) *
        ∫ u in (1 : ℝ)..lam, (u : ℂ) ^ (s - 1) * (((eulerStep^[k] ((basePoly lam) ^ M)).eval u : ℝ) : ℂ) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [pow_zero, div_one, one_mul, Function.iterate_zero_apply]
      unfold mellinW
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hlam.le] at hu
      congr 1
      unfold polyW
      rw [ite_eq_left ⟨hu.1, hu.2⟩, Polynomial.eval_pow, basePoly_eval]
  | succ k ih =>
      intro hk
      rw [ih (by omega)]
      have hdvd : (basePoly lam) ^ (M - k) ∣ eulerStep^[k] ((basePoly lam) ^ M) :=
        basePoly_dvd_eulerStep_iterate lam M k (by omega)
      have hpos : 1 ≤ M - k := by omega
      have hdvd1 : basePoly lam ∣ eulerStep^[k] ((basePoly lam) ^ M) :=
        (dvd_pow_self (basePoly lam) (by omega : M - k ≠ 0)).trans hdvd
      rcases hdvd1 with ⟨q, hq⟩
      have hev1 : (eulerStep^[k] ((basePoly lam) ^ M)).eval 1 = 0 := by
        rw [hq, Polynomial.eval_mul, basePoly_eval_one, zero_mul]
      have hevl : (eulerStep^[k] ((basePoly lam) ^ M)).eval lam = 0 := by
        rw [hq, Polynomial.eval_mul, basePoly_eval_lam, zero_mul]
      rw [poly_mellin_ibp hlam hev1 hevl hs, Function.iterate_succ_apply']
      have hpow : ((-1 : ℂ) ^ k / s ^ k) * (-1 / s) = (-1 : ℂ) ^ (k + 1) / s ^ (k + 1) := by
        rw [pow_succ, pow_succ]; ring
      rw [← mul_assoc, hpow]

/-- Rapid vertical decay of `mellinW M lam` on every closed vertical strip `a ≤ Re(s) ≤ b`. -/
theorem norm_mellinW_le (M : ℕ) {lam : ℝ} (hlam : 1 < lam) (a b : ℝ) :
    ∃ C > 0, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖mellinW M lam s‖ ≤ C / (1 + |s.im|) ^ M := by
  let pM : Polynomial ℝ := eulerStep^[M] ((basePoly lam) ^ M)
  have hcomp : IsCompact (Set.Icc (1 : ℝ) lam) := isCompact_Icc
  obtain ⟨K_M, hKM⟩ := hcomp.exists_bound_of_continuousOn pM.continuous.continuousOn
  set K_M' : ℝ := max K_M 1
  set R_ab : ℝ := max 1 (lam ^ (b - 1))
  have hRab_pos : 0 < R_ab := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKM'_pos : 0 < K_M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hpow_le : ∀ {s : ℂ} {u : ℝ}, a ≤ s.re → s.re ≤ b → 1 ≤ u → u ≤ lam →
      u ^ (s.re - 1) ≤ R_ab := by
    intro s u _ hsb hu1 hul
    by_cases h1 : 0 ≤ s.re - 1
    · calc u ^ (s.re - 1) ≤ lam ^ (s.re - 1) := Real.rpow_le_rpow (by linarith) hul h1
        _ ≤ lam ^ (b - 1) := Real.rpow_le_rpow_of_exponent_le hlam.le (by linarith)
        _ ≤ R_ab := le_max_right _ _
    · push Not at h1
      calc u ^ (s.re - 1) ≤ 1 ^ (s.re - 1) := Real.rpow_le_rpow_of_nonpos zero_lt_one hu1 h1.le
        _ = 1 := Real.one_rpow _
        _ ≤ R_ab := le_max_left _ _
  set C₀ : ℝ := (lam - 1) * R_ab * (lam - 1) ^ (2 * M)
  set C₁ : ℝ := (lam - 1) * R_ab * K_M'
  set C : ℝ := 2 ^ M * (C₀ + C₁ + 1)
  have hC0_nn : 0 ≤ C₀ := by positivity
  have hC1_nn : 0 ≤ C₁ := by positivity
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun s hsa hsb => ?_⟩
  by_cases him : |s.im| < 1
  · have hbound0 : ‖mellinW M lam s‖ ≤ C₀ := by
      unfold mellinW
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := R_ab * (lam - 1) ^ (2 * M))
        (a := 1) (b := lam) (f := fun u : ℝ => (u : ℂ) ^ (s - 1) * (polyW M lam u : ℂ))
        (fun u hu => by
          rw [Set.uIoc_of_le hlam.le] at hu
          have hu1 : 1 ≤ u := hu.1.le
          have hu0 : 0 < u := lt_trans zero_lt_one hu.1
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re, Complex.one_re,
            Complex.norm_real, Real.norm_of_nonneg (polyW_nonneg M lam u)]
          exact mul_le_mul (hpow_le hsa hsb hu1 hu.2) (polyW_le_pow M hlam.le u)
            (polyW_nonneg M lam u) hRab_pos.le)
      rw [abs_of_pos (sub_pos.mpr hlam)] at hle
      simpa [C₀, mul_assoc, mul_left_comm, mul_comm] using hle
    have h12 : (1 + |s.im|) ^ M ≤ 2 ^ M :=
      pow_le_pow_left₀ (by positivity) (by linarith) M
    rw [le_div_iff₀ (by positivity)]
    calc ‖mellinW M lam s‖ * (1 + |s.im|) ^ M
        ≤ C₀ * 2 ^ M := mul_le_mul hbound0 h12 (by positivity) hC0_nn
      _ ≤ C := by dsimp only [C]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) M]
  · push Not at him
    have hsne : s ≠ 0 := by
      intro h0; rw [h0, Complex.zero_im, abs_zero] at him; linarith
    rw [mellinW_eq_euler_iterate M hlam hsne M le_rfl]
    rw [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_pow]
    have hint_le : ‖∫ u in (1 : ℝ)..lam, (u : ℂ) ^ (s - 1) * ((pM.eval u : ℝ) : ℂ)‖ ≤ C₁ := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := R_ab * K_M')
        (a := 1) (b := lam) (f := fun u : ℝ => (u : ℂ) ^ (s - 1) * ((pM.eval u : ℝ) : ℂ))
        (fun u hu => by
          rw [Set.uIoc_of_le hlam.le] at hu
          have hu1 : 1 ≤ u := hu.1.le
          have hu0 : 0 < u := lt_trans zero_lt_one hu.1
          rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.sub_re, Complex.one_re,
            Complex.norm_real]
          have hp : ‖pM.eval u‖ ≤ K_M' := (hKM u ⟨hu1, hu.2⟩).trans (le_max_left _ _)
          exact mul_le_mul (hpow_le hsa hsb hu1 hu.2) hp (norm_nonneg _) hRab_pos.le)
      rw [abs_of_pos (sub_pos.mpr hlam)] at hle
      simpa [C₁, mul_assoc, mul_left_comm, mul_comm] using hle
    have hsnorm : 1 + |s.im| ≤ 2 * ‖s‖ := by
      have h1 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
      linarith
    have hpow_sn : (1 + |s.im|) ^ M ≤ 2 ^ M * ‖s‖ ^ M := by
      calc (1 + |s.im|) ^ M ≤ (2 * ‖s‖) ^ M := pow_le_pow_left₀ (by positivity) hsnorm M
        _ = 2 ^ M * ‖s‖ ^ M := mul_pow 2 ‖s‖ M
    have hinv_le : 1 / ‖s‖ ^ M ≤ 2 ^ M / (1 + |s.im|) ^ M := by
      rw [div_le_div_iff₀ (pow_pos (norm_pos_iff.mpr hsne) M) (by positivity)]
      linarith
    calc (1 / ‖s‖ ^ M) * ‖∫ u in (1 : ℝ)..lam, (u : ℂ) ^ (s - 1) * ((pM.eval u : ℝ) : ℂ)‖
        ≤ (2 ^ M / (1 + |s.im|) ^ M) * C₁ :=
          mul_le_mul hinv_le hint_le (norm_nonneg _) (by positivity)
      _ = (2 ^ M * C₁) / (1 + |s.im|) ^ M := by ring
      _ ≤ C / (1 + |s.im|) ^ M := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          dsimp only [C]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) M]

lemma verticalIntegrable_mellinW {M : ℕ} (hM : 2 ≤ M) {lam : ℝ} (hlam : 1 < lam) (σ : ℝ) :
    VerticalIntegrable (mellin (fun u : ℝ => (polyW M lam u : ℂ))) σ := by
  have hM1 : 1 ≤ M := by omega
  obtain ⟨C, hC, hbd⟩ := norm_mellinW_le M hlam σ σ
  have h1 : Integrable (fun τ : ℝ => (2 * C) * (1 + τ ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul (2 * C)
  have hmeas : AEStronglyMeasurable
      (fun τ : ℝ => mellin (fun u : ℝ => (polyW M lam u : ℂ)) ((σ : ℂ) + (τ : ℂ) * I)) volume := by
    have heq : (fun τ : ℝ => mellin (fun u : ℝ => (polyW M lam u : ℂ)) ((σ : ℂ) + (τ : ℂ) * I)) =
        fun τ : ℝ => mellinW M lam ((σ : ℂ) + (τ : ℂ) * I) := by
      ext τ; exact mellin_polyW_eq hM1 hlam _
    rw [heq]
    exact ((differentiable_mellinW hM1 hlam).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).aestronglyMeasurable
  refine h1.mono' hmeas (Filter.Eventually.of_forall fun τ => ?_)
  rw [mellin_polyW_eq hM1 hlam]
  have hle := hbd ((σ : ℂ) + (τ : ℂ) * I) (by simp) (by simp)
  have him : ((σ : ℂ) + (τ : ℂ) * I).im = τ := by simp
  rw [him] at hle
  have hsq : 1 + τ ^ 2 ≤ 2 * (1 + |τ|) ^ M := by
    have h2 : (1 + |τ|) ^ 2 ≤ (1 + |τ|) ^ M :=
      pow_le_pow_right₀ (by linarith [abs_nonneg τ]) hM
    have h3 : 1 + τ ^ 2 ≤ 2 * (1 + |τ|) ^ 2 := by
      rw [← sq_abs τ]; nlinarith [abs_nonneg τ]
    linarith
  have hdiv : C / (1 + |τ|) ^ M ≤ 2 * C * (1 + τ ^ 2)⁻¹ := by
    rw [div_le_iff₀ (by positivity)]
    have hratio : (1 : ℝ) ≤ (2 * (1 + |τ|) ^ M) / (1 + τ ^ 2) :=
      (one_le_div (by positivity)).mpr hsq
    calc C = C * 1 := (mul_one C).symm
      _ ≤ C * ((2 * (1 + |τ|) ^ M) / (1 + τ ^ 2)) := mul_le_mul_of_nonneg_left hratio hC.le
      _ = 2 * C * (1 + τ ^ 2)⁻¹ * (1 + |τ|) ^ M := by rw [div_eq_mul_inv]; ring
  exact hle.trans hdiv

/-- Mellin inversion for `polyW M lam` (`2 ≤ M`). -/
theorem mellinW_inversion {M : ℕ} (hM : 2 ≤ M) {lam : ℝ} (hlam : 1 < lam) (σ : ℝ) {u : ℝ} (hu : 0 < u) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ τ : ℝ, mellinW M lam ((σ : ℂ) + (τ : ℂ) * I) * (u : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I)) =
      (polyW M lam u : ℂ) := by
  have hM1 : 1 ≤ M := by omega
  have hinv := mellinInv_mellin_eq σ (fun v : ℝ => (polyW M lam v : ℂ)) hu
    (mellinConvergent_polyW hM1 hlam σ)
    (verticalIntegrable_mellinW hM hlam σ)
    (Complex.continuous_ofReal.comp (continuous_polyW hM1 hlam.le)).continuousAt
  rw [← hinv]
  unfold mellinInv
  rw [Complex.real_smul, ← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  dsimp only
  rw [mellin_polyW_eq hM1 hlam, smul_eq_mul]
  push_cast; ring

/-- Mellin convolution identity: `(1/(2π)) ∫ mellinW(σ + iτ) mellinW(z - σ - iτ) dτ = mellinW(2M)(z)`. -/
theorem mellinW_convolution {M : ℕ} (hM : 2 ≤ M) {lam : ℝ} (hlam : 1 < lam) (σ : ℝ) (z : ℂ) :
    (1 / (2 * Real.pi : ℂ)) *
      ∫ τ : ℝ, mellinW M lam ((σ : ℂ) + (τ : ℂ) * I) *
        mellinW M lam (z - ((σ : ℂ) + (τ : ℂ) * I)) =
      mellinW (2 * M) lam z := by
  have hM1 : 1 ≤ M := by omega
  have hFub : ∫ τ : ℝ, mellinW M lam ((σ : ℂ) + (τ : ℂ) * I) *
      (∫ u in (1 : ℝ)..lam, (u : ℂ) ^ (z - ((σ : ℂ) + (τ : ℂ) * I) - 1) * (polyW M lam u : ℂ)) =
      ∫ u in (1 : ℝ)..lam, ∫ τ : ℝ, mellinW M lam ((σ : ℂ) + (τ : ℂ) * I) *
        ((u : ℂ) ^ (z - ((σ : ℂ) + (τ : ℂ) * I) - 1) * (polyW M lam u : ℂ)) := by
    simp_rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hlam.le]
    have hint_prod : Integrable (Function.uncurry fun τ u : ℝ =>
        mellinW M lam ((σ : ℂ) + (τ : ℂ) * I) *
          ((u : ℂ) ^ (z - ((σ : ℂ) + (τ : ℂ) * I) - 1) * (polyW M lam u : ℂ)))
        (volume.prod (volume.restrict (Set.Ioc (1 : ℝ) lam))) := by
      have hcont : ContinuousOn (fun p : ℝ × ℝ =>
          mellinW M lam ((σ : ℂ) + (p.1 : ℂ) * I) *
            ((p.2 : ℂ) ^ (z - ((σ : ℂ) + (p.1 : ℂ) * I) - 1) * (polyW M lam p.2 : ℂ)))
          ((Set.univ : Set ℝ) ×ˢ Set.Ioc (1 : ℝ) lam) := by
        refine ContinuousOn.mul ?_ (ContinuousOn.mul ?_ ?_)
        · exact ((differentiable_mellinW hM1 hlam).continuous.comp
            (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))).continuousOn
        · intro p hp
          have hu0 : 0 < p.2 := lt_trans zero_lt_one hp.2.1
          have h1 : ContinuousAt (fun q : ℝ × ℝ => (q.2 : ℂ)) p :=
            Complex.continuous_ofReal.continuousAt.comp continuous_snd.continuousAt
          have h2 : ContinuousAt (fun q : ℝ × ℝ => z - ((σ : ℂ) + (q.1 : ℂ) * I) - 1) p :=
            ((continuous_const.sub (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))).sub continuous_const).continuousAt
          exact (h1.cpow h2 (Or.inl (by simp [hu0]))).continuousWithinAt
        · exact (Complex.continuous_ofReal.comp ((continuous_polyW hM1 hlam.le).comp continuous_snd)).continuousOn
      have hB : ∃ B > 0, ∀ τ : ℝ, ∀ u ∈ Set.Ioc (1 : ℝ) lam,
          ‖(u : ℂ) ^ (z - ((σ : ℂ) + (τ : ℂ) * I) - 1) * (polyW M lam u : ℂ)‖ ≤ B := by
        refine ⟨max 1 (lam ^ (z.re - σ - 1)) * (lam - 1) ^ (2 * M) + 1, by positivity, fun τ u hu => ?_⟩
        have hu1 : 1 ≤ u := hu.1.le
        have hu0 : 0 < u := lt_trans zero_lt_one hu.1
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.norm_real,
          Real.norm_of_nonneg (polyW_nonneg M lam u)]
        have hre : (z - ((σ : ℂ) + (τ : ℂ) * I) - 1).re = z.re - σ - 1 := by simp
        rw [hre]
        have hpow : u ^ (z.re - σ - 1) ≤ max 1 (lam ^ (z.re - σ - 1)) := by
          by_cases h0 : 0 ≤ z.re - σ - 1
          · exact (Real.rpow_le_rpow hu0.le hu.2 h0).trans (le_max_right _ _)
          · push Not at h0
            exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hu1 h0.le).trans_eq (Real.one_rpow _)
              |>.trans (le_max_left _ _)
        have hm := mul_le_mul hpow (polyW_le_pow M hlam.le u) (polyW_nonneg M lam u) (by positivity)
        linarith
      obtain ⟨B, hBpos, hB⟩ := hB
      have hm_int : Integrable (fun τ : ℝ => ‖mellinW M lam ((σ : ℂ) + (τ : ℂ) * I)‖) volume := by
        have hv := verticalIntegrable_mellinW hM hlam σ
        have heq : (fun τ : ℝ => ‖mellin (fun u : ℝ => (polyW M lam u : ℂ)) ((σ : ℂ) + (τ : ℂ) * I)‖) =
            fun τ : ℝ => ‖mellinW M lam ((σ : ℂ) + (τ : ℂ) * I)‖ := by
          ext τ; rw [mellin_polyW_eq hM1 hlam]
        rw [← heq]; exact hv.norm
      have hdom : Integrable (fun p : ℝ × ℝ => ‖mellinW M lam ((σ : ℂ) + (p.1 : ℂ) * I)‖ * B)
          (volume.prod (volume.restrict (Set.Ioc (1 : ℝ) lam))) :=
        hm_int.mul_prod (integrable_const B)
      have hs : MeasurableSet ((Set.univ : Set ℝ) ×ˢ Set.Ioc (1 : ℝ) lam) :=
        MeasurableSet.univ.prod measurableSet_Ioc
      have hmeas_eq : (volume.prod (volume.restrict (Set.Ioc (1 : ℝ) lam))) =
          (volume.prod volume).restrict ((Set.univ : Set ℝ) ×ˢ Set.Ioc (1 : ℝ) lam) := by
        rw [← MeasureTheory.Measure.prod_restrict, MeasureTheory.Measure.restrict_univ]
      refine hdom.mono' ?_ ?_
      · rw [hmeas_eq]
        exact hcont.aestronglyMeasurable (μ := volume.prod volume) hs
      · rw [hmeas_eq]
        filter_upwards [ae_restrict_mem hs] with p hp
        change ‖mellinW M lam ((σ : ℂ) + (p.1 : ℂ) * I) *
          ((p.2 : ℂ) ^ (z - ((σ : ℂ) + (p.1 : ℂ) * I) - 1) * (polyW M lam p.2 : ℂ))‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hB p.1 p.2 hp.2) (norm_nonneg _)
    exact MeasureTheory.integral_integral_swap hint_prod
  change (1 / (2 * Real.pi : ℂ)) *
    ∫ τ : ℝ, mellinW M lam ((σ : ℂ) + (τ : ℂ) * I) *
      (∫ u in (1 : ℝ)..lam, (u : ℂ) ^ (z - ((σ : ℂ) + (τ : ℂ) * I) - 1) * (polyW M lam u : ℂ)) = _
  rw [hFub, ← intervalIntegral.integral_const_mul]
  conv_rhs => unfold mellinW
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [Set.uIcc_of_le hlam.le] at hu
  have hu0 : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
  have hfactor : (fun τ : ℝ => mellinW M lam ((σ : ℂ) + (τ : ℂ) * I) *
      ((u : ℂ) ^ (z - ((σ : ℂ) + (τ : ℂ) * I) - 1) * (polyW M lam u : ℂ))) =
      fun τ : ℝ => (mellinW M lam ((σ : ℂ) + (τ : ℂ) * I) * (u : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I))) *
        ((u : ℂ) ^ (z - 1) * (polyW M lam u : ℂ)) := by
    ext τ
    have hcp : (u : ℂ) ^ (z - ((σ : ℂ) + (τ : ℂ) * I) - 1) =
        (u : ℂ) ^ (-((σ : ℂ) + (τ : ℂ) * I)) * (u : ℂ) ^ (z - 1) := by
      rw [← Complex.cpow_add _ _ huC]
      congr 1; ring
    rw [hcp]; ring
  rw [hfactor, integral_mul_const, ← mul_assoc, mellinW_inversion hM hlam σ hu0]
  have hsq : (polyW M lam u : ℂ) * (polyW M lam u : ℂ) = (polyW (2 * M) lam u : ℂ) := by
    rw [← sq, ← Complex.ofReal_pow, polyW_sq]
  calc (polyW M lam u : ℂ) * ((u : ℂ) ^ (z - 1) * (polyW M lam u : ℂ))
      = (u : ℂ) ^ (z - 1) * ((polyW M lam u : ℂ) * (polyW M lam u : ℂ)) := by ring
    _ = (u : ℂ) ^ (z - 1) * (polyW (2 * M) lam u : ℂ) := by rw [hsq]

/-! #### Lemma 3.1: Arithmetic moment identity `I_±(x) = D_x + sgn * T * J_W(x)` -/

/-- Prime polynomial `P_x(t)` with weight `polyW M lam`. -/
def Pfun (M : ℕ) (lam x t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊lam * x⌋₊,
    ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I) *
      (polyW M lam ((n : ℝ) / x) : ℂ)

/-- Weighted moment `I_±(x) = ∫_0^∞ g_±(t / (2πx)) |P_x(t)|² dt`. -/
def Ifun (h M : ℕ) (lam sgn x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), gFun h sgn (t / (2 * Real.pi * x)) * ‖Pfun M lam x t‖ ^ 2

/-- Diagonal term `D_x = (π x) H(0) ∑ Λ(n)² / n · W(n/x)²`. -/
def Dfun (M : ℕ) (lam x : ℝ) : ℝ :=
  (Real.pi * x) * HFun 0 *
    ∑ n ∈ Finset.Icc 1 ⌊lam * x⌋₊,
      (ArithmeticFunction.vonMangoldt n) ^ 2 / (n : ℝ) * (polyW M lam ((n : ℝ) / x)) ^ 2

/-- Off-diagonal shift-`h` sum `J_W(x)`. -/
def Jfun (h M : ℕ) (lam x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 ⌊lam * x⌋₊,
    ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (n + h) /
      Real.sqrt ((n : ℝ) * ((n + h : ℕ) : ℝ)) *
      polyW M lam ((n : ℝ) / x) * polyW M lam (((n + h : ℕ) : ℝ) / x) *
      HFun (x * Real.log (1 + (h : ℝ) / (n : ℝ)) - (h : ℝ))

private lemma Pfun_norm_sq (M : ℕ) (lam x t : ℝ) :
    ‖Pfun M lam x t‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 ⌊lam * x⌋₊, ∑ m ∈ Finset.Icc 1 ⌊lam * x⌋₊,
        (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * polyW M lam ((n : ℝ) / x)) *
          (ArithmeticFunction.vonMangoldt m / Real.sqrt (m : ℝ) * polyW M lam ((m : ℝ) / x)) *
          Real.cos (t * Real.log ((m : ℝ) / (n : ℝ))) := by
  set S : Finset ℕ := Finset.Icc 1 ⌊lam * x⌋₊
  let c (n : ℕ) : ℝ :=
    ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * polyW M lam ((n : ℝ) / x)
  have hP_eq : Pfun M lam x t = ∑ n ∈ S, (c n : ℂ) * (n : ℂ) ^ (-(t : ℂ) * I) := by
    unfold Pfun
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I) =
        ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) * (n : ℂ) ^ (-(t : ℂ) * I) := by
      have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hnC]
      congr 1
      · rw [Complex.cpow_neg, hhalf, ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0.le,
          ← Real.sqrt_eq_rpow]
        push_cast; simp [one_div]
      · congr 1; ring
    rw [hpow]; simp only [c]; push_cast; ring
  have h1 : (((‖Pfun M lam x t‖ ^ 2 : ℝ)) : ℂ) = Pfun M lam x t * starRingEnd ℂ (Pfun M lam x t) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre := congrArg Complex.re h1
  rw [Complex.ofReal_re] at hre
  rw [hre, hP_eq, map_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hconj_pow : starRingEnd ℂ ((m : ℂ) ^ (-(t : ℂ) * I)) = (m : ℂ) ^ ((t : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hmC, Complex.cpow_def_of_ne_zero hmC,
      ← Complex.exp_conj, map_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_log hm0.le,
      Complex.conj_ofReal, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    congr 1; ring
  have hconj : starRingEnd ℂ ((c m : ℂ) * (m : ℂ) ^ (-(t : ℂ) * I)) =
      (c m : ℂ) * (m : ℂ) ^ ((t : ℂ) * I) := by
    rw [map_mul, Complex.conj_ofReal, hconj_pow]
  rw [hconj]
  have hphase : (n : ℂ) ^ (-(t : ℂ) * I) * (m : ℂ) ^ ((t : ℂ) * I) =
      Complex.exp (((t * Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hmC,
      ← Complex.exp_add, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hn0.le, ← Complex.ofReal_log hm0.le, Real.log_div hm0.ne' hn0.ne']
    congr 1; push_cast; ring
  have hmul : ((c n : ℂ) * (n : ℂ) ^ (-(t : ℂ) * I)) * ((c m : ℂ) * (m : ℂ) ^ ((t : ℂ) * I)) =
      ((c n * c m : ℝ) : ℂ) * Complex.exp (((t * Real.log ((m : ℝ) / (n : ℝ)) : ℝ) : ℂ) * I) := by
    rw [← hphase]; push_cast; ring
  rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_add, Complex.add_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, sub_zero, zero_mul, add_zero, mul_one]
  rfl

/-- Exact gap-separation identity (Lemma 3.1 of Lee v2) for `polyW M lam`. -/
theorem separate_gap {h M : ℕ} (hh : 0 < h) (hM : 1 ≤ M) {lam : ℝ} (hlam1 : 1 < lam)
    (hlam2 : lam < kappaH h) {sgn : ℝ} (hsgn : |sgn| ≤ 1) :
    ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      Ifun h M lam sgn x = Dfun M lam x + sgn * (2 * Real.pi * x) * Jfun h M lam x := by
  obtain ⟨X₀, hX₀2, hsep⟩ := phiFun_log_ratio_eq hh sgn
  refine ⟨X₀, hX₀2, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set T : ℝ := 2 * Real.pi * x
  have hT0 : 0 < T := by positivity
  set S : Finset ℕ := Finset.Icc 1 ⌊lam * x⌋₊
  let c (n : ℕ) : ℝ :=
    ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * polyW M lam ((n : ℝ) / x)
  have hnorm_sq (t : ℝ) : ‖Pfun M lam x t‖ ^ 2 =
      ∑ n ∈ S, ∑ m ∈ S, c n * c m * Real.cos (t * Real.log ((m : ℝ) / (n : ℝ))) :=
    Pfun_norm_sq M lam x t
  have hint_pair (n m : ℕ) : IntegrableOn
      (fun t : ℝ => gFun h sgn (t / T) * (c n * c m * Real.cos (t * Real.log ((m : ℝ) / (n : ℝ)))))
      (Set.Ioi 0) volume := by
    have hgT : Integrable (fun t : ℝ => gFun h sgn (t / T)) volume := by
      have := (integrable_gFun (h := h) hsgn).comp_mul_left' (inv_ne_zero hT0.ne')
      simpa [div_eq_inv_mul] using this
    have hcosC : Continuous (fun t : ℝ => c n * c m * Real.cos (t * Real.log ((m : ℝ) / (n : ℝ)))) :=
      continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))
    refine (hgT.const_mul |c n * c m|).integrableOn.mono'
      (((continuous_gFun h sgn |>.comp (continuous_id.div_const T)).mul hcosC).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gFun_nonneg hsgn _), abs_mul]
    calc gFun h sgn (t / T) * (|c n * c m| * |Real.cos (t * Real.log ((m : ℝ) / (n : ℝ)))|)
        ≤ gFun h sgn (t / T) * (|c n * c m| * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _))
            (gFun_nonneg hsgn _)
      _ = |c n * c m| * gFun h sgn (t / T) := by ring
  unfold Ifun
  simp_rw [hnorm_sq, Finset.mul_sum]
  rw [integral_finsetSum _ (fun n _ =>
    integrable_finsetSum _ fun m _ => hint_pair n m)]
  have hinner : ∀ n ∈ S,
      ∫ t in Set.Ioi (0 : ℝ), ∑ m ∈ S, gFun h sgn (t / T) * (c n * c m * Real.cos (t * Real.log ((m : ℝ) / (n : ℝ)))) =
      ∑ m ∈ S, (c n * c m) * ((T / 2) * phiFun h sgn (x * Real.log ((m : ℝ) / (n : ℝ)))) := by
    intro n _
    rw [integral_finsetSum _ (fun m _ => hint_pair n m)]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hrearr : (fun t : ℝ => gFun h sgn (t / T) * (c n * c m * Real.cos (t * Real.log ((m : ℝ) / (n : ℝ))))) =
        fun t : ℝ => (c n * c m) * (gFun h sgn (t / T) *
          Real.cos (2 * Real.pi * (x * Real.log ((m : ℝ) / (n : ℝ))) * (t / T))) := by
      ext t
      have harg : 2 * Real.pi * (x * Real.log ((m : ℝ) / (n : ℝ))) * (t / T) =
          t * Real.log ((m : ℝ) / (n : ℝ)) := by
        simp only [T]; field_simp [Real.pi_ne_zero, hx0.ne']
      rw [harg]; ring
    rw [hrearr, integral_const_mul, integral_Ioi_gFun_scaled_cos hsgn hT0]
  rw [Finset.sum_congr rfl hinner]
  -- Split double sum into diagonal (n = m), upper (n < m), and lower (m < n)
  have hdiag_split : ∀ n ∈ S,
      ∑ m ∈ S, c n * c m * (T / 2 * phiFun h sgn (x * Real.log ((m : ℝ) / (n : ℝ)))) =
      c n * c n * (T / 2 * HFun 0) +
      ∑ m ∈ S.filter (fun m => n < m), c n * c m * (T / 2 * phiFun h sgn (x * Real.log ((m : ℝ) / (n : ℝ)))) +
      ∑ m ∈ S.filter (fun m => m < n), c n * c m * (T / 2 * phiFun h sgn (x * Real.log ((m : ℝ) / (n : ℝ)))) := by
    intro n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hpart : S = insert n ((S.filter (fun m => n < m)) ∪ (S.filter (fun m => m < n))) := by
      ext m
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hm
        rcases lt_trichotomy m n with hlt | rfl | hgt
        · right; right; exact ⟨hm, hlt⟩
        · left; rfl
        · right; left; exact ⟨hm, hgt⟩
      · rintro (rfl | ⟨hm, _⟩ | ⟨hm, _⟩) <;> assumption
    have hnotmem : n ∉ (S.filter (fun m => n < m)) ∪ (S.filter (fun m => m < n)) := by
      simp
    have hdisj : Disjoint (S.filter (fun m => n < m)) (S.filter (fun m => m < n)) := by
      rw [Finset.disjoint_filter]
      intro m _ h1 h2; omega
    conv_lhs => rw [hpart]
    rw [Finset.sum_insert hnotmem, Finset.sum_union hdisj]
    have hdiag : phiFun h sgn (x * Real.log ((n : ℝ) / (n : ℝ))) = HFun 0 := by
      rw [div_self hn0.ne', Real.log_one, mul_zero, phiFun_zero hh]
    rw [hdiag]; ring
  rw [Finset.sum_congr rfl hdiag_split, Finset.sum_add_distrib, Finset.sum_add_distrib]
  -- Symmetry: lower sum = upper sum!
  have hsymm : (∑ n ∈ S, ∑ m ∈ S.filter (fun m => m < n),
        c n * c m * (T / 2 * phiFun h sgn (x * Real.log ((m : ℝ) / (n : ℝ))))) =
      ∑ n ∈ S, ∑ m ∈ S.filter (fun m => n < m),
        c n * c m * (T / 2 * phiFun h sgn (x * Real.log ((m : ℝ) / (n : ℝ)))) := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun m hm => ?_
    split_ifs with hlt
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      have hlog : x * Real.log ((n : ℝ) / (m : ℝ)) = -(x * Real.log ((m : ℝ) / (n : ℝ))) := by
        rw [Real.log_div hn0.ne' hm0.ne', Real.log_div hm0.ne' hn0.ne']; ring
      rw [hlog, phiFun_even]; ring
    · rfl
  rw [hsymm]
  -- Evaluate diagonal sum = Dfun
  have hD : (∑ n ∈ S, c n * c n * (T / 2 * HFun 0)) = Dfun M lam x := by
    unfold Dfun
    rw [← Finset.sum_mul, show T / 2 = Real.pi * x by simp [T]; ring]
    rw [mul_comm (Real.pi * x * HFun 0)]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    simp only [c]
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0.le
    calc (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * polyW M lam ((n : ℝ) / x)) *
          (ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ) * polyW M lam ((n : ℝ) / x))
        = (ArithmeticFunction.vonMangoldt n) ^ 2 / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) *
            (polyW M lam ((n : ℝ) / x)) ^ 2 := by ring
      _ = (ArithmeticFunction.vonMangoldt n) ^ 2 / (n : ℝ) * (polyW M lam ((n : ℝ) / x)) ^ 2 := by
          rw [hsq]
  -- Evaluate upper sum = (sgn / 2) * T * Jfun
  have hU : (∑ n ∈ S, ∑ m ∈ S.filter (fun m => n < m),
        c n * c m * (T / 2 * phiFun h sgn (x * Real.log ((m : ℝ) / (n : ℝ))))) =
      (sgn / 2) * T * Jfun h M lam x := by
    have hrow : ∀ n ∈ S,
        ∑ m ∈ S.filter (fun m => n < m),
          c n * c m * (T / 2 * phiFun h sgn (x * Real.log ((m : ℝ) / (n : ℝ)))) =
        c n * c (n + h) * (T / 2 * ((sgn / 2) * HFun (x * Real.log (1 + (h : ℝ) / (n : ℝ)) - (h : ℝ)))) := by
      intro n hn
      by_cases hcn : polyW M lam ((n : ℝ) / x) = 0
      · have hcz : c n = 0 := by simp [c, hcn]
        simp [hcz]
      · have hn_mem : (n : ℝ) / x ∈ Set.Ioo 1 lam := by
          by_contra hnot; exact hcn (polyW_eq_zero_of_notMem hM hnot)
        have hn1 : x < (n : ℝ) := (one_lt_div hx0).mp hn_mem.1
        have hn2 : (n : ℝ) < kappaH h * x :=
          ((div_lt_iff₀ hx0).mp hn_mem.2).trans (mul_lt_mul_of_pos_right hlam2 hx0)
        have hterm : ∀ m ∈ S.filter (fun m => n < m),
            c n * c m * (T / 2 * phiFun h sgn (x * Real.log ((m : ℝ) / (n : ℝ)))) =
            if m = n + h then
              c n * c (n + h) * (T / 2 * ((sgn / 2) * HFun (x * Real.log (1 + (h : ℝ) / (n : ℝ)) - (h : ℝ))))
            else 0 := by
          intro m hm
          have hnm : n < m := (Finset.mem_filter.mp hm).2
          by_cases hcm : polyW M lam ((m : ℝ) / x) = 0
          · have hcmz : c m = 0 := by simp [c, hcm]
            split_ifs with heq
            · subst heq; simp [hcmz]
            · simp [hcmz]
          · have hm_mem : (m : ℝ) / x ∈ Set.Ioo 1 lam := by
              by_contra hnot; exact hcm (polyW_eq_zero_of_notMem hM hnot)
            have hm1 : x < (m : ℝ) := (one_lt_div hx0).mp hm_mem.1
            have hm2 : (m : ℝ) < kappaH h * x :=
              ((div_lt_iff₀ hx0).mp hm_mem.2).trans (mul_lt_mul_of_pos_right hlam2 hx0)
            rw [hsep x hx n m hn1 hn2 hm1 hm2 hnm]
            split_ifs with heq
            · subst heq; rfl
            · ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs with hmem
        · rfl
        · -- n + h ∉ S.filter (n < ·) means either n + h > ⌊lam * x⌋₊, so polyW ((n+h)/x) = 0!
          have hnh_gt : lam * x < ((n + h : ℕ) : ℝ) := by
            by_contra hle
            push Not at hle
            have hfl : n + h ≤ ⌊lam * x⌋₊ := Nat.le_floor hle
            have hmem' : n + h ∈ S.filter (fun m => n < m) := by
              rw [Finset.mem_filter, Finset.mem_Icc]
              exact ⟨⟨by omega, hfl⟩, by omega⟩
            exact hmem hmem'
          have hcz : polyW M lam (((n + h : ℕ) : ℝ) / x) = 0 :=
            polyW_eq_zero_of_ge_lam hM ((le_div_iff₀ hx0).mpr hnh_gt.le)
          have hcz' : c (n + h) = 0 := by dsimp only [c]; rw [hcz, mul_zero]
          rw [hcz']; ring
    rw [Finset.sum_congr rfl hrow]
    unfold Jfun
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hnh0 : (0 : ℝ) ≤ ((n + h : ℕ) : ℝ) := Nat.cast_nonneg _
    simp only [c]
    rw [Real.sqrt_mul hn0]
    ring
  rw [hD, hU]
  ring

end LeeRatiosPrimeCountEndpoint

