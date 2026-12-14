import Conjectures.Goldbach.Ogp12FiPrimes.TypeIHigh
import Conjectures.Goldbach.Ogp12FiPrimes.Integral

namespace Conjectures.Goldbach.Ogp12FiPrimes_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter MeasureTheory
noncomputable section

def li2 (t : ℝ) : ℝ := if 2 ≤ t then ∫ s in (2 : ℝ)..t, 1 / Real.log s else 0

lemma li2_nonneg (t : ℝ) : 0 ≤ li2 t := by
  unfold li2
  split
  next h =>
    refine intervalIntegral.integral_nonneg h fun s hs => ?_
    have hs1 : 1 < s := by linarith [hs.1]
    exact div_nonneg zero_le_one (Real.log_pos hs1).le
  next => exact le_rfl

lemma li2_mono : Monotone li2 := by
  intro a b hab
  unfold li2
  by_cases ha : 2 ≤ a
  · have hb : 2 ≤ b := ha.trans hab
    rw [ite_eq_left ha, ite_eq_left hb]
    have hcont : ContinuousOn (fun s : ℝ => 1 / Real.log s) (Set.Icc 2 b) := by
      intro s hs
      have hs1 : 1 < s := by linarith [hs.1]
      exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
        (Real.log_pos hs1).ne').continuousWithinAt
    have hi1 : IntervalIntegrable (fun s : ℝ => 1 / Real.log s) volume 2 a :=
      (hcont.mono (by rw [Set.uIcc_of_le ha]; exact Set.Icc_subset_Icc_right hab)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s : ℝ => 1 / Real.log s) volume a b :=
      (hcont.mono (by rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc_left ha)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hab fun s hs =>
      div_nonneg zero_le_one (Real.log_pos (by linarith [hs.1])).le)
  · rw [ite_eq_right ha]
    split
    next hb =>
      exact intervalIntegral.integral_nonneg hb fun s hs =>
        div_nonneg zero_le_one (Real.log_pos (by linarith [hs.1])).le
    next => exact le_rfl

lemma li2_ibp {t : ℝ} (ht : 2 ≤ t) :
    li2 t = t / Real.log t - 2 / Real.log 2 + ∫ s in (2 : ℝ)..t, 1 / Real.log s ^ 2 := by
  rw [li2, ite_eq_left ht]
  have hd : ∀ s ∈ Set.uIcc (2 : ℝ) t,
      HasDerivAt (fun x => x / Real.log x) (1 / Real.log s - 1 / Real.log s ^ 2) s := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    have hs1 : 1 < s := by linarith [hs.1]
    have hs0 : s ≠ 0 := by linarith
    have hl0 : Real.log s ≠ 0 := (Real.log_pos hs1).ne'
    have h1 := (hasDerivAt_id s).div (Real.hasDerivAt_log hs0) hl0
    convert h1 using 1
    · ext x; rfl
    · simp only [id]; field_simp
  have hc1 : ContinuousOn (fun s : ℝ => 1 / Real.log s) (Set.uIcc (2 : ℝ) t) := by
    rw [Set.uIcc_of_le ht]
    intro s hs
    have hs1 : 1 < s := by linarith [hs.1]
    exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
      (Real.log_pos hs1).ne').continuousWithinAt
  have hc2 : ContinuousOn (fun s : ℝ => 1 / Real.log s ^ 2) (Set.uIcc (2 : ℝ) t) := by
    rw [Set.uIcc_of_le ht]
    intro s hs
    have hs1 : 1 < s := by linarith [hs.1]
    exact (continuousAt_const.div ((Real.continuousAt_log (by linarith)).pow 2)
      (pow_ne_zero 2 (Real.log_pos hs1).ne')).continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc1.sub hc2).intervalIntegrable
  rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable] at hint
  linarith

lemma typeIPrimes_filter_le {X s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (q u : ℕ) :
    (typeIPrimes X t q u).filter (fun n : ℕ => (n : ℝ) ≤ s) = typeIPrimes X s q u := by
  ext n
  rw [mem_filter, typeIPrimes_mem (hs.trans hst), typeIPrimes_mem hs]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hst, h.2⟩, h.1⟩⟩

lemma typeIPrimes_abel {X t : ℝ} (ht : 2 ≤ t) (q u : ℕ) :
    ((typeIPrimes X t q u).card : ℝ) =
      (∑ n ∈ typeIPrimes X t q u, Real.log n) / Real.log t +
        ∫ s in (2 : ℝ)..t, (∑ n ∈ typeIPrimes X s q u, Real.log n) / (s * Real.log s ^ 2) := by
  let S := typeIPrimes X t q u
  have hterm (n : ℕ) (hn : n ∈ S) :
      (1 : ℝ) = Real.log n / Real.log t +
        ∫ s in (2 : ℝ)..t, (if (n : ℝ) ≤ s then Real.log n / (s * Real.log s ^ 2) else 0) := by
    obtain ⟨hnt, _, hp, _⟩ := (typeIPrimes_mem (by linarith : (0 : ℝ) ≤ t)).mp hn
    have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hp.two_le
    have hln : Real.log n ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hind := indicator_inv_log_integral (by norm_num : (1 : ℝ) < 2) hn2 hnt
    have hmul : ∫ s in (2 : ℝ)..t, (if (n : ℝ) ≤ s then Real.log n / (s * Real.log s ^ 2) else 0) =
        Real.log n * ∫ s in (2 : ℝ)..t, (if (n : ℝ) ≤ s then 1 / (s * Real.log s ^ 2) else 0) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      split
      · ring
      · ring
    rw [hmul, hind]
    field_simp
    ring
  have hi (n : ℕ) (hn : n ∈ S) :
      IntervalIntegrable (fun s : ℝ => if (n : ℝ) ≤ s then Real.log n / (s * Real.log s ^ 2) else 0)
        volume 2 t := by
    obtain ⟨hnt, _, hp, _⟩ := (typeIPrimes_mem (by linarith : (0 : ℝ) ≤ t)).mp hn
    have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hp.two_le
    have hcont : ContinuousOn (fun s : ℝ => Real.log n / (s * Real.log s ^ 2)) (Set.Icc 2 t) := by
      intro s hs
      have hs1 : 1 < s := by linarith [hs.1]
      exact (continuousAt_const.div
        (continuousAt_id.mul ((Real.continuousAt_log (by linarith)).pow 2))
        (mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos hs1).ne'))).continuousWithinAt
    have h1 : IntervalIntegrable
        (fun s : ℝ => if (n : ℝ) ≤ s then Real.log n / (s * Real.log s ^ 2) else 0) volume 2 n := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      have hne : ∀ᵐ s ∂volume, s ≠ (n : ℝ) := by rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hne] with s hmem hs
      rw [Set.uIoc_of_le hn2] at hmem
      simp [not_le.mpr (lt_of_le_of_ne hmem.2 hs)]
    have h2 : IntervalIntegrable
        (fun s : ℝ => if (n : ℝ) ≤ s then Real.log n / (s * Real.log s ^ 2) else 0) volume n t := by
      have hg : IntervalIntegrable (fun s : ℝ => Real.log n / (s * Real.log s ^ 2)) volume n t :=
        (hcont.mono (by rw [Set.uIcc_of_le hnt]; exact Set.Icc_subset_Icc_left hn2)).intervalIntegrable
      refine hg.congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hmem
      rw [Set.uIoc_of_le hnt] at hmem
      simp [hmem.1.le]
    exact h1.trans h2
  have hsum : (S.card : ℝ) = (∑ n ∈ S, Real.log n) / Real.log t +
      ∫ s in (2 : ℝ)..t, ∑ n ∈ S, (if (n : ℝ) ≤ s then Real.log n / (s * Real.log s ^ 2) else 0) := by
    rw [show (S.card : ℝ) = ∑ _n ∈ S, (1 : ℝ) by simp, sum_congr rfl hterm, sum_add_distrib, ← sum_div,
      intervalIntegral.integral_finsetSum hi]
  rw [hsum]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [Set.uIcc_of_le ht] at hs
  have h0 : 0 ≤ s := by linarith [hs.1]
  rw [← sum_filter, ← sum_div, typeIPrimes_filter_le h0 hs.2 q u]

set_option maxHeartbeats 600000 in
theorem typeIPrime_count_bound : ∃ A1 : ℝ, 0 < A1 ∧ ∀ {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
    ∀ {q u : ℕ}, (q : ℝ) ≤ X → u < q → u.Coprime q → ∀ t : ℝ, 0 ≤ t → t ≤ Real.sqrt X →
      |((typeIPrimes X t q u).card : ℝ) - li2 t / q.totient| ≤
        A1 * Real.log X ^ 2 * X ^ (3 / 8 : ℝ) := by
  obtain ⟨A, hA, happ⟩ := typeIPrime_bound
  refine ⟨4 * A + 4, by positivity, ?_⟩
  intro X hx hl q u hq hu hcop t ht ht'
  have hx1 : 1 ≤ X := by linarith
  have hq' : 1 ≤ q := by omega
  have hφ : 1 ≤ (q.totient : ℝ) := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq')
  have hφ0 : 0 < (q.totient : ℝ) := by linarith
  have hr : 1 ≤ X ^ (3 / 8 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hprod : 1 ≤ Real.log X ^ 2 * X ^ (3 / 8 : ℝ) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) hr
  by_cases h2 : 2 ≤ t
  · rw [typeIPrimes_abel h2 q u, li2_ibp h2]
    have hlogt : (1 / 2 : ℝ) ≤ Real.log t :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) h2)
    have hsub_int :
        (∫ s in (2 : ℝ)..t, (∑ n ∈ typeIPrimes X s q u, Real.log n) / (s * Real.log s ^ 2)) -
          (∫ s in (2 : ℝ)..t, 1 / Real.log s ^ 2) / q.totient =
        ∫ s in (2 : ℝ)..t, ((∑ n ∈ typeIPrimes X s q u, Real.log n) - s / q.totient) /
          (s * Real.log s ^ 2) := by
      have hi1 : IntervalIntegrable
          (fun s : ℝ => (∑ n ∈ typeIPrimes X s q u, Real.log n) / (s * Real.log s ^ 2)) volume 2 t := by
        have hmono : MonotoneOn (fun s : ℝ => ∑ n ∈ typeIPrimes X s q u, Real.log n) (Set.uIcc 2 t) := by
          intro a ha b hb hab
          rw [Set.uIcc_of_le h2] at ha hb
          have hsub : typeIPrimes X a q u ⊆ typeIPrimes X b q u := by
            intro n hn
            rw [typeIPrimes_mem (by linarith [ha.1])] at hn
            rw [typeIPrimes_mem (by linarith [hb.1])]
            exact ⟨hn.1.trans hab, hn.2⟩
          exact sum_le_sum_of_subset_of_nonneg hsub fun n hn _ =>
            Real.log_nonneg (Nat.one_le_cast.mpr (mem_filter.mp hn).2.2.1.pos)
        have hcont : ContinuousOn (fun s : ℝ => (s * Real.log s ^ 2)⁻¹) (Set.uIcc 2 t) := by
          rw [Set.uIcc_of_le h2]
          intro s hs
          have hs1 : 1 < s := by linarith [hs.1]
          exact (continuousAt_id.mul ((Real.continuousAt_log (by linarith)).pow 2)).inv₀
            (mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos hs1).ne')) |>.continuousWithinAt
        have hbdd : IntervalIntegrable (fun s : ℝ => ∑ n ∈ typeIPrimes X s q u, Real.log n) volume 2 t :=
          hmono.intervalIntegrable
        simpa only [div_eq_mul_inv] using hbdd.mul_continuousOn hcont
      have hi2 : IntervalIntegrable (fun s : ℝ => (1 / Real.log s ^ 2) / q.totient) volume 2 t := by
        have hcont : ContinuousOn (fun s : ℝ => (1 / Real.log s ^ 2) / q.totient) (Set.uIcc 2 t) := by
          rw [Set.uIcc_of_le h2]
          intro s hs
          have hs1 : 1 < s := by linarith [hs.1]
          exact ((continuousAt_const.div ((Real.continuousAt_log (by linarith)).pow 2)
            (pow_ne_zero 2 (Real.log_pos hs1).ne')).div_const _).continuousWithinAt
        exact hcont.intervalIntegrable
      rw [← intervalIntegral.integral_div, ← intervalIntegral.integral_sub hi1 hi2]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le h2] at hs
      have hs0 : s ≠ 0 := by linarith [hs.1]
      field_simp
    have hsplit :
        (∑ n ∈ typeIPrimes X t q u, Real.log n) / Real.log t +
          (∫ s in (2 : ℝ)..t, (∑ n ∈ typeIPrimes X s q u, Real.log n) / (s * Real.log s ^ 2)) -
          (t / Real.log t - 2 / Real.log 2 + ∫ s in (2 : ℝ)..t, 1 / Real.log s ^ 2) / q.totient =
        ((∑ n ∈ typeIPrimes X t q u, Real.log n) - t / q.totient) / Real.log t +
          (∫ s in (2 : ℝ)..t, ((∑ n ∈ typeIPrimes X s q u, Real.log n) - s / q.totient) /
            (s * Real.log s ^ 2)) + (2 / Real.log 2) / q.totient := by
      rw [← hsub_int]; ring
    rw [hsplit]
    have hB : 0 ≤ A * Real.log X ^ 2 * X ^ (3 / 8 : ℝ) := by positivity
    have h1 : |((∑ n ∈ typeIPrimes X t q u, Real.log n) - t / q.totient) / Real.log t| ≤
        2 * A * Real.log X ^ 2 * X ^ (3 / 8 : ℝ) := by
      have hlogt_pos : 0 < Real.log t := by linarith
      rw [abs_div, abs_of_pos hlogt_pos]
      have hh := happ hx hl hq hu hcop t ht ht'
      rw [div_le_iff₀ hlogt_pos]
      nlinarith [hh, hlogt]
    have h2' : |∫ s in (2 : ℝ)..t, ((∑ n ∈ typeIPrimes X s q u, Real.log n) - s / q.totient) /
          (s * Real.log s ^ 2)| ≤ 2 * A * Real.log X ^ 2 * X ^ (3 / 8 : ℝ) := by
      have hgint : IntervalIntegrable
          (fun s : ℝ => (A * Real.log X ^ 2 * X ^ (3 / 8 : ℝ)) * (1 / (s * Real.log s ^ 2)))
          volume 2 t := by
        have hcont : ContinuousOn (fun s : ℝ => 1 / (s * Real.log s ^ 2)) (Set.uIcc 2 t) := by
          rw [Set.uIcc_of_le h2]
          intro s hs
          have hs1 : 1 < s := by linarith [hs.1]
          exact (continuousAt_const.div
            (continuousAt_id.mul ((Real.continuousAt_log (by linarith)).pow 2))
            (mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos hs1).ne'))).continuousWithinAt
        exact hcont.intervalIntegrable.const_mul _
      rw [← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le h2 ?_ hgint).trans ?_
      · filter_upwards with s hs
        rw [Real.norm_eq_abs, abs_div]
        have hs2 : 2 ≤ s := hs.1.le
        have hst : s ≤ Real.sqrt X := hs.2.trans ht'
        have hden : 0 < s * Real.log s ^ 2 := by
          have : 0 < Real.log s := Real.log_pos (by linarith)
          positivity
        rw [abs_of_pos hden, mul_one_div]
        exact div_le_div_of_nonneg_right (happ hx hl hq hu hcop s (by linarith) hst) hden.le
      · rw [intervalIntegral.integral_const_mul]
        have hint := (integral_inv_t_log_sq_le le_rfl h2).trans inv_log_two_le_two
        nlinarith [mul_le_mul_of_nonneg_left hint hB]
    have h3 : |(2 / Real.log 2) / q.totient| ≤ 4 * Real.log X ^ 2 * X ^ (3 / 8 : ℝ) := by
      have hpos : 0 < Real.log 2 := by linarith [half_le_log_two]
      rw [abs_of_nonneg (by positivity)]
      have hle4 : (2 / Real.log 2) / q.totient ≤ 4 := by
        refine (div_le_self (by positivity) hφ).trans ?_
        rw [div_le_iff₀ hpos]
        linarith [half_le_log_two]
      nlinarith [hprod]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith [h1, h2', h3]
  · have hempty : typeIPrimes X t q u = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn => by
      obtain ⟨hnt, _, hp, _⟩ := (typeIPrimes_mem ht).mp hn
      have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hp.two_le
      linarith
    rw [hempty, card_empty, Nat.cast_zero, li2, ite_eq_right h2, zero_div, sub_zero, abs_zero]
    positivity

lemma integral_li2_arcHeight {X : ℝ} (hX : 4 ≤ X) :
    ∫ v in (0 : ℝ)..Real.sqrt X, li2 (arcHeight X v) = unweightedIntegral X / 2 := by
  have hx0 : 0 ≤ X := by linarith
  let R := Real.sqrt X
  have h2R : 2 ≤ R := (Real.le_sqrt (by norm_num) hx0).mpr (by linarith)
  have h0R : 0 ≤ R := by linarith
  let μ := volume.restrict (Set.Ioc (0 : ℝ) R)
  let ν := volume.restrict (Set.Ioc (2 : ℝ) R)
  let K : ℝ → ℝ → ℝ := fun v u => if u ≤ arcHeight X v then 1 / Real.log u else 0
  have hKmeas : Measurable (Function.uncurry K) := by
    unfold Function.uncurry K
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le measurable_snd
        (Real.continuous_sqrt.measurable.comp (measurable_const.sub (measurable_fst.pow_const 2)))
    · exact measurable_const.div (Real.measurable_log.comp measurable_snd)
  have hKint : Integrable (Function.uncurry K) (μ.prod ν) := by
    have hfin : (μ.prod ν) Set.univ < ⊤ := by
      rw [← Set.univ_prod_univ, Measure.prod_prod]
      dsimp only [μ, ν]
      rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
    have hdom : Integrable (fun _ : ℝ × ℝ => (2 : ℝ)) (μ.prod ν) := by
      have : IsFiniteMeasure (μ.prod ν) := ⟨hfin⟩
      exact integrable_const 2
    refine hdom.mono' hKmeas.aestronglyMeasurable ?_
    have hae : ∀ᵐ p ∂(μ.prod ν), p.2 ∈ Set.Ioc (2 : ℝ) R :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    change ‖K p.1 p.2‖ ≤ 2
    unfold K
    split
    · have hl : (1 / 2 : ℝ) ≤ Real.log p.2 :=
        half_le_log_two.trans (Real.log_le_log (by norm_num) hp.1.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by linarith)]
      linarith
    · simp
  have hswap := MeasureTheory.integral_integral_swap hKint
  have hlhs : (∫ v, (∫ u, K v u ∂ν) ∂μ) = ∫ v in (0 : ℝ)..R, li2 (arcHeight X v) := by
    rw [intervalIntegral.integral_of_le h0R]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
    unfold li2 K
    by_cases h2 : 2 ≤ arcHeight X v
    · rw [ite_eq_left h2, intervalIntegral.integral_of_le h2]
      have hleR : arcHeight X v ≤ R := (arcHeight_bounds X v).2
      have hrew : ∀ u ∈ Set.Ioc (2 : ℝ) R,
          (if u ≤ arcHeight X v then 1 / Real.log u else 0) =
          (Set.Ioc (2 : ℝ) (arcHeight X v)).indicator (fun u => 1 / Real.log u) u := by
        intro u hu
        by_cases h : u ≤ arcHeight X v
        · rw [ite_eq_left h, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hu.1, h⟩)]
        · rw [ite_eq_right h, Set.indicator_of_notMem (fun hm => h (Set.mem_Ioc.mp hm).2)]
      rw [setIntegral_congr_fun measurableSet_Ioc hrew, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_right hleR)]
    · rw [ite_eq_right h2]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      have hgt : ¬ (u ≤ arcHeight X v) := by linarith [hu.1]
      simp [hgt]
  have hrhs : (∫ u, (∫ v, K v u ∂μ) ∂ν) = unweightedIntegral X / 2 := by
    rw [unweightedIntegral_eq_intervalIntegral hX, mul_div_cancel_left₀ _ (by norm_num),
      intervalIntegral.integral_of_le h2R]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hu_icc : u ∈ Set.Icc (0 : ℝ) R := ⟨by linarith [hu.1], hu.2⟩
    have hrew : ∀ v ∈ Set.Ioc (0 : ℝ) R,
        K v u = (Set.Ioc (0 : ℝ) (arcHeight X u)).indicator (fun _ => 1 / Real.log u) v := by
      intro v hv
      unfold K
      have hv_icc : v ∈ Set.Icc (0 : ℝ) R := ⟨hv.1.le, hv.2⟩
      have hsw := arcHeight_swap hx0 hu_icc hv_icc
      by_cases h : u ≤ arcHeight X v
      · rw [ite_eq_left h, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hv.1, hsw.mp h⟩)]
      · rw [ite_eq_right h, Set.indicator_of_notMem (fun hm => h (hsw.mpr (Set.mem_Ioc.mp hm).2))]
    rw [setIntegral_congr_fun measurableSet_Ioc hrew, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_right (arcHeight_bounds X u).2),
      setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (arcHeight_bounds X u).1]
    ring
  linarith [hswap, hlhs, hrhs]

def arcMass1 (X : ℝ) (q u : ℕ) : ℝ :=
  ∑ n ∈ typeIPrimes X (Real.sqrt X) q u, arcHeight X n

set_option maxHeartbeats 500000 in
theorem arcMass1_estimate : ∃ A1 : ℝ, 0 < A1 ∧ ∀ {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
    ∀ {q u : ℕ}, (q : ℝ) ≤ X → u < q → u.Coprime q →
      |arcMass1 X q u - unweightedIntegral X / 2 / q.totient| ≤
        A1 * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) := by
  obtain ⟨A1, hA1, happ⟩ := typeIPrime_count_bound
  refine ⟨A1, hA1, ?_⟩
  intro X hx hl q u hq hu hcop
  have hx0 : 0 < X := by linarith
  let R := Real.sqrt X
  let S := typeIPrimes X R q u
  let layer (n : ℕ) := Set.indicator {t : ℝ | t ≤ arcHeight X n} fun _ => (1 : ℝ)
  have hanti (n : ℕ) : Antitone (layer n) := by
    intro t w htw
    simp only [layer, Set.indicator, Set.mem_ofPred_eq]
    by_cases h1 : w ≤ arcHeight X n
    · have h2 : t ≤ arcHeight X n := htw.trans h1
      simp [h1, h2]
    · by_cases h2 : t ≤ arcHeight X n <;> simp [h1, h2]
  have hsum : Antitone (fun t => ∑ n ∈ S, layer n t) :=
    fun _ _ h => sum_le_sum fun n _ => hanti n h
  have hid : arcMass1 X q u = ∫ t in (0 : ℝ)..R, ∑ n ∈ S, layer n t := by
    rw [intervalIntegral.integral_finsetSum (fun n _ => (hanti n).intervalIntegrable)]
    refine sum_congr rfl fun n _ => ?_
    unfold layer
    rw [intervalIntegral.integral_indicator (show arcHeight X n ∈ Set.Icc 0 R from
      arcHeight_bounds X n), intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hli_anti : AntitoneOn (fun t => li2 (arcHeight X t) / q.totient) (Set.uIcc 0 R) := by
    rw [Set.uIcc_of_le (Real.sqrt_nonneg X)]
    intro a ha b hb hab
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply li2_mono
    unfold arcHeight
    exact Real.sqrt_le_sqrt (by nlinarith [ha.1, hb.1, hab])
  rw [hid, ← integral_li2_arcHeight hx, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub hsum.intervalIntegrable hli_anti.intervalIntegrable,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := A1 * Real.log X ^ 2 * X ^ (3 / 8 : ℝ)) ?_).trans_eq ?_
  · intro t ht
    rw [Set.uIoc_of_le (Real.sqrt_nonneg _)] at ht
    have ht' : t ∈ Set.Icc 0 R := ⟨ht.1.le, ht.2⟩
    have he : S.filter (fun n : ℕ => t ≤ arcHeight X n) = typeIPrimes X (arcHeight X t) q u := by
      ext n
      rw [mem_filter, typeIPrimes_mem (Real.sqrt_nonneg _), typeIPrimes_mem (arcHeight_bounds X t).1]
      have ha (hn : (n : ℝ) ≤ R) := arcHeight_swap hx0.le ht' ⟨Nat.cast_nonneg n, hn⟩
      exact ⟨fun h => ⟨(ha h.1.1).mp h.2, h.1.2⟩, fun h =>
        let hn := h.1.trans (arcHeight_bounds X t).2
        ⟨⟨hn, h.2⟩, (ha hn).mpr h.1⟩⟩
    simp only [Real.norm_eq_abs, layer, Set.indicator, Set.mem_ofPred_eq, ← sum_filter, he,
      sum_const, nsmul_eq_mul, mul_one]
    exact happ hx hl hq hu hcop _ (arcHeight_bounds X t).1 (arcHeight_bounds X t).2
  · rw [sub_zero, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, mul_assoc,
      ← Real.rpow_add hx0]; norm_num

def lineMass1 (X : ℝ) (q : ℕ) (r : ℕ × ℕ) : ℝ :=
  ∑ n ∈ typeIPrimes X (Real.sqrt X) q r.1, ((typeILine X q r.2 n).card : ℝ)

theorem axisSum1_fibers {X : ℝ} (hx : 0 ≤ X) (hx' : 2 ≤ X ^ (3 / 8 : ℝ))
    {q c : ℕ} (hq : 1 ≤ q) (hq' : (q : ℝ) ≤ X ^ (3 / 8 : ℝ)) (hc : c.Coprime q) :
    axisSum1 X q c = ∑ r ∈ typeIConic q c, lineMass1 X q r := by
  rw [axisSum1, ← sum_fiberwise_of_maps_to (fun _ hz => primitiveCode hq hq' hz)]
  refine sum_congr rfl fun r hr => ?_
  have he (z : ℕ × ℤ) := primitiveCode_iff hx hx' hq hc hr z.1 z.2
  rw [lineMass1, ← sum_fiberwise_of_maps_to (fun z hz => ((he z).mp (mem_filter.mp hz)).1)]
  refine sum_congr rfl fun n hn => ?_
  rw [show ((typeILine X q r.2 n).card : ℝ) = ∑ _m ∈ typeILine X q r.2 n, (1 : ℝ) by simp]
  symm
  refine sum_bij' (fun m _ => (n, m)) (fun z _ => z.2) ?_ ?_ ?_ ?_ ?_
  · exact fun m hm => mem_filter.mpr ⟨mem_filter.mpr ((he (n, m)).mpr ⟨hn, hm⟩), rfl⟩
  · intro z hz
    obtain ⟨hz, h⟩ := mem_filter.mp hz
    rw [← h]; exact ((he z).mp (mem_filter.mp hz)).2
  · exact fun _ _ => rfl
  · exact fun z hz => Prod.ext (mem_filter.mp hz).2.symm rfl
  · exact fun _ _ => rfl

lemma lineMass1_error {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) {q : ℕ} (hq : 1 ≤ q)
    (hqX : (q : ℝ) ≤ X ^ (1 / 4 : ℝ)) (r : ℕ × ℕ) :
    |lineMass1 X q r - rowScale q * arcMass1 X q r.1| ≤
      12 * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) / q := by
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let S := typeIPrimes X (Real.sqrt X) q r.1
  have hcard : (S.card : ℝ) ≤ 2 * Real.sqrt X := by
    have hs : S ⊆ range (⌊Real.sqrt X⌋₊ + 1) := filter_subset _ _
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [card_range, Nat.cast_add, Nat.cast_one]
    linarith [(sqrt_bounds hx).1, Nat.floor_le (Real.sqrt_nonneg X)]
  rw [lineMass1, arcMass1, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _n ∈ S, (6 * X ^ (1 / 8 : ℝ)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
      obtain ⟨_, _, hp, hcut⟩ := (typeIPrimes_mem (Real.sqrt_nonneg _)).mp hn
      rw [rowScale, div_mul_eq_mul_div]
      exact typeILine_bound hx1 hq r.2 hp hcut
    _ ≤ 2 * Real.sqrt X * (6 * X ^ (1 / 8 : ℝ)) := by
      rw [sum_const, nsmul_eq_mul]; gcongr
    _ ≤ _ := by
      rw [le_div_iff₀ hqr, Real.sqrt_eq_rpow]
      have he : X ^ (7 / 8 : ℝ) = X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ) * X ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
      rw [he]
      have hm := mul_le_mul (one_le_pow₀ hl (n := 2)) hqX hqr.le (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hm (by positivity :
        0 ≤ 12 * X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ))]

lemma axis1_normalization {q c : ℕ} (hq : 1 ≤ q) (hc : c.Coprime q) (X : ℝ) :
    unweightedMain X q c =
      (∑ _r ∈ typeIConic q c, rowScale q * (unweightedIntegral X / 2 / q.totient)) *
        normalizer q := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  rw [unweightedMain, density, ite_eq_left hc, sum_const, nsmul_eq_mul,
    show (typeIConic q c).card = conic q c from rfl, rowScale, parityScale, normalizer]
  split <;> push_cast <;> field_simp

theorem axis1_discrepancy : ∃ B : ℝ, 0 < B ∧ ∀ {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
    2 ≤ X ^ (3 / 8 : ℝ) → ∀ {q c : ℕ}, 1 ≤ q → (q : ℝ) ≤ X ^ (1 / 4 : ℝ) → c.Coprime q →
    |axisSum1 X q c * normalizer q - unweightedMain X q c| ≤
      B * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) * tau q ^ 3 := by
  obtain ⟨A1, hA1, ha⟩ := arcMass1_estimate
  have hp := psi_one.1
  refine ⟨(12 + 2 * A1) * (2 * psi 1), by positivity, ?_⟩
  intro X hx hl hx' q c hq hqX hc
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqX' := hqX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 4 : ℝ) ≤ 3 / 8))
  have hqX'' := hqX.trans ((Real.rpow_le_rpow_of_exponent_le hx1
    (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hrow : 0 ≤ rowScale q ∧ rowScale q ≤ 2 / q := by
    rw [rowScale]
    refine ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) hqr ?_⟩
    exact le_mul_of_one_le_left hqr.le (Nat.one_le_cast.mpr (parityScale_pos q))
  let E := (12 + 2 * A1) * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) / q
  have hone (r : ℕ × ℕ) (hr : r ∈ typeIConic q c) :
      |lineMass1 X q r - rowScale q * (unweightedIntegral X / 2 / q.totient)| ≤ E := by
    obtain ⟨hr, hu, _⟩ := mem_filter.mp hr
    refine (abs_sub_le _ (rowScale q * arcMass1 X q r.1) _).trans
      ((add_le_add (lineMass1_error hx hl hq hqX r)
        (show _ ≤ 2 / (q : ℝ) * (A1 * Real.log X ^ 2 * X ^ (7 / 8 : ℝ)) from ?_)).trans_eq ?_)
    · rw [← mul_sub, abs_mul, abs_of_nonneg hrow.1]
      exact mul_le_mul hrow.2 (ha hx hl hqX'' (mem_range.mp (mem_product.mp hr).1) hu)
        (abs_nonneg _) (by positivity)
    · unfold E; ring
  have hs : |axisSum1 X q c - ∑ _r ∈ typeIConic q c,
      rowScale q * (unweightedIntegral X / 2 / q.totient)| ≤ tau q * q * E := by
    rw [axisSum1_fibers hx0.le hx' hq hqX' hc, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hone).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold E; positivity)
    unfold tau; exact_mod_cast conic_le hq hc
  rw [axis1_normalization hq hc, ← sub_mul, abs_mul, abs_of_nonneg (normalizer_bounds hq).1]
  refine (mul_le_mul hs (normalizer_bounds hq).2 (normalizer_bounds hq).1
    ((abs_nonneg _).trans hs)).trans_eq ?_
  unfold E; field_simp

theorem typeI_axis_saving1 {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    UnitEstimate θ fun X q c => axisSum1 X q c * normalizer q - unweightedMain X q c := by
  obtain ⟨B, hB, hb⟩ := axis1_discrepancy
  intro j
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).eventually
    (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop 4, log_large 1, hlarge,
    power_saving (by linarith : 7 / 8 + θ < 1) (B * 2 ^ 8) 10 j] with X hx hl hx' he
  intro c
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl' : 0 < Real.log X := by linarith
  let N := ⌊X ^ θ⌋₊
  obtain ⟨hN, hNX⟩ := modulus_range hx1 hθ (by linarith)
  have hmass : ∑ q ∈ unitModuli X θ c, tau q ^ 3 ≤ X ^ θ * (2 * Real.log X) ^ 8 := by
    calc
      _ ≤ ∑ q ∈ unitModuli X θ c, X ^ θ * (tau q ^ 3 / q) := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hq, hq'⟩ := (mem_moduli hx1).mp (mem_filter.mp hq).1
        have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
        rw [← mul_div_assoc, le_div_iff₀ hqr, mul_comm]
        exact mul_le_mul_of_nonneg_right hq' (by unfold tau; positivity)
      _ ≤ ∑ q ∈ Icc 1 N, X ^ θ * (tau q ^ 3 / q) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by unfold tau; positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ((harmonic_majorant hN 3).trans ?_) (by positivity)
        have hn : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
        have hlog := Real.log_nonneg hn
        have he' : Real.log N ≤ Real.log X := Real.log_le_log (zero_lt_one.trans_le hn) hNX
        exact pow_le_pow_left₀ (by positivity) (by linarith) 8
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hmass (by positivity :
    0 ≤ B * Real.log X ^ 2 * X ^ (7 / 8 : ℝ))).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq, hc⟩ := mem_filter.mp hq
    obtain ⟨hq, hqX⟩ := (mem_moduli hx1).mp hq
    exact hb hx hl hx' hq (hqX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))) hc
  · rw [Real.rpow_add hx0] at he
    exact le_trans (le_of_eq (by ring)) he

theorem typeI_estimate1 {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    UnitEstimate θ fun X q c => firstSum1 X θ q c - unweightedMain X q c := by
  intro j
  filter_upwards [eventually_ge_atTop 1, log_large 3, typeI_high_saving1 hθ hθ' (j + 1),
    scalar_estimate1 hθ hθ' (j + 1), typeI_axis_saving1 hθ hθ' (j + 1)] with X hx hl hh' hs' ha'
  intro c
  have hl' : 0 < Real.log X := by linarith
  have hx' : 0 < X := by linarith
  refine le_trans ?_ ((add_le_add (hh' c) (add_le_add (hs' c) (ha' c))).trans ?_)
  · rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [firstSum1_modes hx hθ' (mem_filter.mp hq).2]
    refine le_trans ?_ ((abs_add_le (highSum1 X θ q (c q))
      (scalarError1 X θ q (c q) + (axisSum1 X q (c q) * normalizer q - unweightedMain X q (c q)))).trans
      (add_le_add_right (abs_add_le _ _) _))
    unfold scalarError1; exact le_of_eq (congrArg abs (by ring))
  · rw [pow_succ]; field_simp; linarith

end
end Conjectures.Goldbach.Ogp12FiPrimes_aux
