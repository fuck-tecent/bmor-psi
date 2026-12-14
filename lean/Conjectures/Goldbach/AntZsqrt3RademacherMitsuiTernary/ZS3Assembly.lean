import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Torus
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Shared
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3MajorArcs
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3MinorArcs

/-!
# ZS3Assembly: conditional assembly for Z[sqrt 3] (port of QGold5Assembly)

Namespace `ZS3Mitsui`. Reused from the template (field free, namespace `QGold5Mitsui`, selective
`open` only): `e1`, `majorUnion`. So `majorUnion` below is `QGold5Mitsui.majorUnion`; `circleQ`,
`circleDelta`, `primeExpSum`, `e2`, `BoxSiegelWalfiszProp`, `measurableSet_majorUnion` are the
ZS3 ones.

## PUBLIC DECLARATION (exact statement)

* `theorem mitsui_ternary_of_box_siegel_walfisz (hSW : BoxSiegelWalfiszProp) :
      ∃ N : ℕ, ∀ z : Zsqrtd 3,
        0 < z.re → 0 < z.norm → (z.re + z.im) % 2 ≠ 0 → (N : ℤ) ≤ z.norm →
        ∃ p q r : Zsqrtd 3,
          Prime p ∧ Prime q ∧ Prime r ∧
          0 < p.re ∧ 0 < p.norm ∧ 0 < q.re ∧ 0 < q.norm ∧ 0 < r.re ∧ 0 < r.norm ∧
          p + q + r = z`

The conclusion is syntactically the frozen proposition (it is the conclusion of
`main_of_primary_targets` of ZS3Arithmetic), so the entry file closes its goal with
`exact ZS3Mitsui.mitsui_ternary_of_box_siegel_walfisz ZS3Mitsui.box_siegel_walfisz`.

## Differences from the template

* The parity hypothesis `(z.re + z.im) % 2 ≠ 0` is threaded from `main_of_primary_targets` into
  `major_arcs_lower_bound` (which takes it before the size hypothesis); `minor_arcs_upper_bound`
  and `exists_tp_primes_of_circle_lower` (constant 200) do not use it.
* The private lemma `circle_integral_split_major_minor` is a mechanical copy of the template one
  (type `ZS3`). All thresholds and the two limit arguments are unchanged.
-/

namespace ZS3Mitsui

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter Topology
open QGold5Mitsui (e1 majorUnion)

/-- Split the 2D circle integral into major arcs and minor arcs. -/
private lemma circle_integral_split_major_minor (z : ZS3) :
    (∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1,
      (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z) =
    (∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1,
      if (t1, t2) ∈ majorUnion (circleQ z) (circleDelta z) then
        (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z
      else 0) +
    (∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1,
      if (t1, t2) ∈ majorUnion (circleQ z) (circleDelta z) then 0
      else (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z) := by
  set M := majorUnion (circleQ z) (circleDelta z)
  set f : ℝ → ℝ → ℂ := fun t1 t2 => (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z
  have hf_cont : Continuous (fun p : ℝ × ℝ => f p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × ℝ => primeExpSum z p.1 p.2) := continuous_primeExpSum z
    have h2 : Continuous (fun p : ℝ × ℝ => e2 (-p.1) (-p.2) z) := by
      unfold e2 e1; fun_prop
    exact (h1.pow 3).mul h2
  have hM_meas : MeasurableSet M :=
    measurableSet_majorUnion (circleQ z) (circleDelta z)
  -- Bound f uniformly on [0, 1]^2
  have hB : ∃ K : ℝ, 0 ≤ K ∧ ∀ t1 t2 : ℝ, ‖f t1 t2‖ ≤ K := by
    refine ⟨(∑ x ∈ primeBox z, qLambda x) ^ 3, by
      apply pow_nonneg
      exact Finset.sum_nonneg fun x _ => qLambda_nonneg x, fun t1 t2 => ?_⟩
    dsimp [f]
    rw [norm_mul, norm_pow, norm_e2, mul_one]
    have hS : ‖primeExpSum z t1 t2‖ ≤ ∑ x ∈ primeBox z, qLambda x := by
      unfold primeExpSum
      calc ‖∑ x ∈ primeBox z, (qLambda x : ℂ) * e2 t1 t2 x‖
          ≤ ∑ x ∈ primeBox z, ‖(qLambda x : ℂ) * e2 t1 t2 x‖ := norm_sum_le _ _
        _ = ∑ x ∈ primeBox z, qLambda x := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (qLambda_nonneg x), norm_e2, mul_one]
    exact pow_le_pow_left₀ (norm_nonneg _) hS 3
  rcases hB with ⟨K, hK0, hK⟩
  have hmeas_slice : ∀ t1 : ℝ, MeasurableSet {t2 : ℝ | (t1, t2) ∈ M} := by
    intro t1
    exact hM_meas.preimage (measurable_const.prodMk measurable_id)
  have hint_maj_in : ∀ t1 : ℝ,
      IntervalIntegrable (fun t2 => if (t1, t2) ∈ M then f t1 t2 else 0) volume 0 1 := by
    intro t1
    have hmeas_f : Measurable (fun t2 => f t1 t2) :=
      (hf_cont.comp (continuous_const.prodMk continuous_id)).measurable
    have hmeas_g : AEStronglyMeasurable (fun t2 => if (t1, t2) ∈ M then f t1 t2 else 0)
        (volume.restrict (Set.uIoc 0 1)) := by
      have hm : Measurable (fun t2 => if (t1, t2) ∈ M then f t1 t2 else 0) :=
        Measurable.ite (hmeas_slice t1) hmeas_f measurable_const
      exact hm.aestronglyMeasurable
    have hdom : ∀ᵐ t2 ∂(volume.restrict (Set.uIoc 0 1)),
        ‖if (t1, t2) ∈ M then f t1 t2 else 0‖ ≤ K := Filter.Eventually.of_forall fun t2 => by
      split_ifs
      · exact hK t1 t2
      · simpa using hK0
    exact (intervalIntegrable_const (c := K)).mono_fun' hmeas_g hdom
  have hint_min_in : ∀ t1 : ℝ,
      IntervalIntegrable (fun t2 => if (t1, t2) ∈ M then 0 else f t1 t2) volume 0 1 := by
    intro t1
    have hmeas_f : Measurable (fun t2 => f t1 t2) :=
      (hf_cont.comp (continuous_const.prodMk continuous_id)).measurable
    have hmeas_g : AEStronglyMeasurable (fun t2 => if (t1, t2) ∈ M then 0 else f t1 t2)
        (volume.restrict (Set.uIoc 0 1)) := by
      have hm : Measurable (fun t2 => if (t1, t2) ∈ M then 0 else f t1 t2) :=
        Measurable.ite (hmeas_slice t1) measurable_const hmeas_f
      exact hm.aestronglyMeasurable
    have hdom : ∀ᵐ t2 ∂(volume.restrict (Set.uIoc 0 1)),
        ‖if (t1, t2) ∈ M then 0 else f t1 t2‖ ≤ K := Filter.Eventually.of_forall fun t2 => by
      split_ifs
      · simpa using hK0
      · exact hK t1 t2
    exact (intervalIntegrable_const (c := K)).mono_fun' hmeas_g hdom
  have hinner : ∀ t1 : ℝ,
      (∫ t2 in (0 : ℝ)..1, f t1 t2) =
      (∫ t2 in (0 : ℝ)..1, if (t1, t2) ∈ M then f t1 t2 else 0) +
      (∫ t2 in (0 : ℝ)..1, if (t1, t2) ∈ M then 0 else f t1 t2) := by
    intro t1
    rw [← intervalIntegral.integral_add (hint_maj_in t1) (hint_min_in t1)]
    refine intervalIntegral.integral_congr fun t2 _ => ?_
    split_ifs <;> simp
  change (∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, f t1 t2) =
    (∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, if (t1, t2) ∈ M then f t1 t2 else 0) +
    (∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1, if (t1, t2) ∈ M then 0 else f t1 t2)
  simp_rw [hinner]
  have hint_maj_out :
      IntervalIntegrable (fun t1 => ∫ t2 in (0 : ℝ)..1, if (t1, t2) ∈ M then f t1 t2 else 0) volume 0 1 := by
    have hmeas2 : StronglyMeasurable (fun p : ℝ × ℝ => if p ∈ M then f p.1 p.2 else 0) :=
      (Measurable.ite hM_meas hf_cont.measurable measurable_const).stronglyMeasurable
    have hmeas_out : StronglyMeasurable
        (fun t1 => ∫ t2 in (0 : ℝ)..1, if (t1, t2) ∈ M then f t1 t2 else 0) := by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hmeas2.integral_prod_right'
    have hdom : ∀ᵐ t1 ∂(volume.restrict (Set.uIoc 0 1)),
        ‖∫ t2 in (0 : ℝ)..1, if (t1, t2) ∈ M then f t1 t2 else 0‖ ≤ K :=
      Filter.Eventually.of_forall fun t1 => by
        calc ‖∫ t2 in (0 : ℝ)..1, if (t1, t2) ∈ M then f t1 t2 else 0‖
            ≤ K * |(1 : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t2 _ => by
              split_ifs
              · exact hK t1 t2
              · simpa using hK0
          _ = K := by norm_num
    exact (intervalIntegrable_const (c := K)).mono_fun' hmeas_out.aestronglyMeasurable hdom
  have hint_min_out :
      IntervalIntegrable (fun t1 => ∫ t2 in (0 : ℝ)..1, if (t1, t2) ∈ M then 0 else f t1 t2) volume 0 1 := by
    have hmeas2 : StronglyMeasurable (fun p : ℝ × ℝ => if p ∈ M then 0 else f p.1 p.2) :=
      (Measurable.ite hM_meas measurable_const hf_cont.measurable).stronglyMeasurable
    have hmeas_out : StronglyMeasurable
        (fun t1 => ∫ t2 in (0 : ℝ)..1, if (t1, t2) ∈ M then 0 else f t1 t2) := by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact hmeas2.integral_prod_right'
    have hdom : ∀ᵐ t1 ∂(volume.restrict (Set.uIoc 0 1)),
        ‖∫ t2 in (0 : ℝ)..1, if (t1, t2) ∈ M then 0 else f t1 t2‖ ≤ K :=
      Filter.Eventually.of_forall fun t1 => by
        calc ‖∫ t2 in (0 : ℝ)..1, if (t1, t2) ∈ M then 0 else f t1 t2‖
            ≤ K * |(1 : ℝ) - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t2 _ => by
              split_ifs
              · simpa using hK0
              · exact hK t1 t2
          _ = K := by norm_num
    exact (intervalIntegrable_const (c := K)).mono_fun' hmeas_out.aestronglyMeasurable hdom
  exact intervalIntegral.integral_add hint_maj_out hint_min_out
/-- Conditional assembly: `BoxSiegelWalfiszProp` implies the ternary Goldbach theorem for
totally positive elements of `Zsqrtd 3` with odd coordinate sum and large norm. -/
theorem mitsui_ternary_of_box_siegel_walfisz (hSW : BoxSiegelWalfiszProp) :
    ∃ N : ℕ, ∀ z : Zsqrtd 3,
      0 < z.re → 0 < z.norm → (z.re + z.im) % 2 ≠ 0 → (N : ℤ) ≤ z.norm →
      ∃ p q r : Zsqrtd 3,
        Prime p ∧ Prime q ∧ Prime r ∧
        0 < p.re ∧ 0 < p.norm ∧ 0 < q.re ∧ 0 < q.norm ∧ 0 < r.re ∧ 0 < r.norm ∧
        p + q + r = z := by
  apply main_of_primary_targets
  obtain ⟨c_maj, hc_maj, N_maj, hNmaj, hmaj⟩ := major_arcs_lower_bound hSW
  obtain ⟨C_min, hC_min, N_min, hNmin, hmin⟩ := minor_arcs_upper_bound
  -- Choose N0 large enough that:
  -- (1) C_min / log N < c_maj / 2
  -- (2) 200 * (log N + 1)^4 / sqrt N < c_maj / 2
  have hev1 : ∀ᶠ x : ℝ in atTop, C_min / Real.log x < c_maj / 2 := by
    have ht : Tendsto (fun x : ℝ => C_min / Real.log x) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    exact ht.eventually (gt_mem_nhds (by positivity))
  have hev2 : ∀ᶠ x : ℝ in atTop, 200 * (Real.log x + 1) ^ 4 / Real.sqrt x < c_maj / 2 := by
    have ht1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 8 : ℝ)) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).tendsto_div_nhds_zero
    have ht2 : Tendsto (fun x : ℝ => 1 / x ^ (1 / 8 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
    have ht3 : Tendsto (fun x : ℝ => (Real.log x + 1) / x ^ (1 / 8 : ℝ)) atTop (nhds 0) := by
      have := ht1.add ht2
      simpa [add_div] using this
    have ht4 : Tendsto (fun x : ℝ => 200 * ((Real.log x + 1) / x ^ (1 / 8 : ℝ)) ^ 4) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.mul (ht3.pow 4))
    have hfin : ∀ᶠ x : ℝ in atTop, 200 * ((Real.log x + 1) / x ^ (1 / 8 : ℝ)) ^ 4 < c_maj / 2 :=
      ht4.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hfin, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hxpos : 0 < x := by linarith
    have hpow : (x ^ (1 / 8 : ℝ)) ^ 4 = Real.sqrt x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxpos.le, Real.sqrt_eq_rpow]
      congr 1; norm_num
    rw [div_pow, hpow, ← mul_div_assoc] at hx
    exact hx
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp hev1
  obtain ⟨X2, hX2⟩ := Filter.eventually_atTop.mp hev2
  let N0 : ℕ := max (max N_maj N_min) (max 10000 (max (Nat.ceil X1) (Nat.ceil X2)))
  refine ⟨N0, fun z hz hpar hN => ?_⟩
  have hN_maj : N_maj ≤ qnorm z := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN_min : N_min ≤ qnorm z := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN_10000 : 10000 ≤ qnorm z := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN_X1 : X1 ≤ (qnorm z : ℝ) := by
    have h1 : Nat.ceil X1 ≤ qnorm z :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
    exact (Nat.le_ceil X1).trans (by exact_mod_cast h1)
  have hN_X2 : X2 ≤ (qnorm z : ℝ) := by
    have h1 : Nat.ceil X2 ≤ qnorm z :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hN
    exact (Nat.le_ceil X2).trans (by exact_mod_cast h1)
  have hmaj_z := hmaj z hz hpar hN_maj
  have hmin_z := hmin z hz hN_min
  have h1 := hX1 (qnorm z : ℝ) hN_X1
  have h2 := hX2 (qnorm z : ℝ) hN_X2
  apply exists_tp_primes_of_circle_lower hz hN_10000
  rw [circle_integral_split_major_minor, Complex.add_re]
  have hmin_re : -(C_min * (qnorm z : ℝ) ^ 2 / Real.log (qnorm z : ℝ)) ≤
      (∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1,
        if (t1, t2) ∈ majorUnion (circleQ z) (circleDelta z) then 0
        else (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z).re := by
    have hre_le : |(∫ t1 in (0 : ℝ)..1, ∫ t2 in (0 : ℝ)..1,
        if (t1, t2) ∈ majorUnion (circleQ z) (circleDelta z) then 0
        else (primeExpSum z t1 t2) ^ 3 * e2 (-t1) (-t2) z).re| ≤
        C_min * (qnorm z : ℝ) ^ 2 / Real.log (qnorm z : ℝ) :=
      (Complex.abs_re_le_norm _).trans hmin_z
    exact (abs_le.mp hre_le).1
  have hNpos : (0 : ℝ) < (qnorm z : ℝ) := by exact_mod_cast (by omega : 0 < qnorm z)
  have hNsq_pos : (0 : ℝ) < (qnorm z : ℝ) ^ 2 := sq_pos_of_pos hNpos
  have hterm1 : C_min * (qnorm z : ℝ) ^ 2 / Real.log (qnorm z : ℝ) <
      (c_maj / 2) * (qnorm z : ℝ) ^ 2 := by
    have := mul_lt_mul_of_pos_right h1 hNsq_pos
    linarith [show C_min / Real.log (qnorm z : ℝ) * (qnorm z : ℝ) ^ 2 =
      C_min * (qnorm z : ℝ) ^ 2 / Real.log (qnorm z : ℝ) by ring]
  have hterm2 : 200 * Real.sqrt (qnorm z : ℝ) ^ 3 * (Real.log (qnorm z : ℝ) + 1) ^ 4 <
      (c_maj / 2) * (qnorm z : ℝ) ^ 2 := by
    have := mul_lt_mul_of_pos_right h2 hNsq_pos
    have hsr_pos : 0 < Real.sqrt (qnorm z : ℝ) := Real.sqrt_pos.mpr hNpos
    have hsr4 : Real.sqrt (qnorm z : ℝ) ^ 4 = (qnorm z : ℝ) ^ 2 := by
      calc Real.sqrt (qnorm z : ℝ) ^ 4 = (Real.sqrt (qnorm z : ℝ) ^ 2) ^ 2 := by ring
        _ = (qnorm z : ℝ) ^ 2 := by rw [Real.sq_sqrt hNpos.le]
    have heq : 200 * (Real.log (qnorm z : ℝ) + 1) ^ 4 / Real.sqrt (qnorm z : ℝ) * (qnorm z : ℝ) ^ 2 =
        200 * Real.sqrt (qnorm z : ℝ) ^ 3 * (Real.log (qnorm z : ℝ) + 1) ^ 4 := by
      rw [← hsr4]
      field_simp [hsr_pos.ne']
    linarith
  linarith
end ZS3Mitsui
