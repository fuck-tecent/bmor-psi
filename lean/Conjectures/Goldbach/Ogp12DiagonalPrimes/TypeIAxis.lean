import Conjectures.Goldbach.Ogp12DiagonalPrimes.TypeIHigh
import Conjectures.Goldbach.Ogp12DiagonalPrimes.Integral

namespace Conjectures.Goldbach.Ogp12DiagonalPrimes_aux

open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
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
  intro x y hxy
  unfold li2
  by_cases hx : 2 ≤ x
  · have hy : 2 ≤ y := hx.trans hxy
    rw [ite_eq_left hx, ite_eq_left hy]
    have hcont : ContinuousOn (fun s : ℝ => 1 / Real.log s) (Set.Icc 2 y) := by
      intro s hs
      have hs1 : 1 < s := by linarith [hs.1]
      exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
        (Real.log_pos hs1).ne').continuousWithinAt
    have hi1 : IntervalIntegrable (fun s : ℝ => 1 / Real.log s) volume 2 x :=
      (hcont.mono (by rw [Set.uIcc_of_le hx]; exact Set.Icc_subset_Icc_right hxy)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun s : ℝ => 1 / Real.log s) volume x y :=
      (hcont.mono (by rw [Set.uIcc_of_le hxy]; exact Set.Icc_subset_Icc_left hx)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hxy fun s hs =>
      div_nonneg zero_le_one (Real.log_pos (by linarith [hs.1])).le)
  · rw [ite_eq_right hx]
    split
    next hy =>
      exact intervalIntegral.integral_nonneg hy fun s hs =>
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
          intro x hx' y hy' hxy
          rw [Set.uIcc_of_le h2] at hx' hy'
          have hsub : typeIPrimes X x q u ⊆ typeIPrimes X y q u := by
            intro n hn
            rw [typeIPrimes_mem (by linarith [hx'.1])] at hn
            rw [typeIPrimes_mem (by linarith [hy'.1])]
            exact ⟨hn.1.trans hxy, hn.2⟩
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

lemma integral_li2_arcHeight {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ} (hX : 4 * (a : ℝ) ≤ X) :
    ∫ v in (0 : ℝ)..Real.sqrt (X / (b : ℝ)), li2 (arcHeight b a X v) =
      unweightedIntegral a b X / 2 := by
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hx0 : 0 ≤ X := by linarith
  let Ra := Real.sqrt (X / (a : ℝ))
  let Rb := Real.sqrt (X / (b : ℝ))
  have h2Ra : 2 ≤ Ra :=
    (Real.le_sqrt (by norm_num) (div_nonneg hx0 ha'.le)).mpr ((le_div_iff₀ ha').mpr (by linarith))
  have h0Rb : 0 ≤ Rb := Real.sqrt_nonneg _
  let μ := volume.restrict (Set.Ioc (0 : ℝ) Rb)
  let ν := volume.restrict (Set.Ioc (2 : ℝ) Ra)
  let K : ℝ → ℝ → ℝ := fun v u => if u ≤ arcHeight b a X v then 1 / Real.log u else 0
  have hKmeas : Measurable (Function.uncurry K) := by
    unfold Function.uncurry K
    have harc : Continuous fun p : ℝ × ℝ => arcHeight b a X p.1 := by unfold arcHeight; fun_prop
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le measurable_snd harc.measurable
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
    have hae : ∀ᵐ p ∂(μ.prod ν), p.2 ∈ Set.Ioc (2 : ℝ) Ra :=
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
  have hlhs : (∫ v, (∫ u, K v u ∂ν) ∂μ) = ∫ v in (0 : ℝ)..Rb, li2 (arcHeight b a X v) := by
    rw [intervalIntegral.integral_of_le h0Rb]
    refine setIntegral_congr_fun measurableSet_Ioc fun v _ => ?_
    unfold li2 K
    by_cases h2 : 2 ≤ arcHeight b a X v
    · rw [ite_eq_left h2, intervalIntegral.integral_of_le h2]
      have hleRa : arcHeight b a X v ≤ Ra := (arcHeight_bounds (a := b) ha X v).2
      have hrew : ∀ u ∈ Set.Ioc (2 : ℝ) Ra,
          (if u ≤ arcHeight b a X v then 1 / Real.log u else 0) =
          (Set.Ioc (2 : ℝ) (arcHeight b a X v)).indicator (fun u => 1 / Real.log u) u := by
        intro u hu
        by_cases h : u ≤ arcHeight b a X v
        · rw [ite_eq_left h, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hu.1, h⟩)]
        · rw [ite_eq_right h, Set.indicator_of_notMem (fun hm => h (Set.mem_Ioc.mp hm).2)]
      rw [setIntegral_congr_fun measurableSet_Ioc hrew, setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_right hleRa)]
    · rw [ite_eq_right h2]
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      have hgt : ¬ (u ≤ arcHeight b a X v) := by linarith [hu.1]
      simp [hgt]
  have hrhs : (∫ u, (∫ v, K v u ∂μ) ∂ν) = unweightedIntegral a b X / 2 := by
    rw [unweightedIntegral_eq_intervalIntegral ha hb hX, mul_div_cancel_left₀ _ (by norm_num),
      intervalIntegral.integral_of_le h2Ra]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hu_icc : u ∈ Set.Icc (0 : ℝ) Ra := ⟨by linarith [hu.1], hu.2⟩
    have hrew : ∀ v ∈ Set.Ioc (0 : ℝ) Rb,
        K v u = (Set.Ioc (0 : ℝ) (arcHeight a b X u)).indicator (fun _ => 1 / Real.log u) v := by
      intro v hv
      unfold K
      have hv_icc : v ∈ Set.Icc (0 : ℝ) Rb := ⟨hv.1.le, hv.2⟩
      have hsw := arcHeight_swap ha hb hx0 hv_icc hu_icc
      by_cases h : u ≤ arcHeight b a X v
      · rw [ite_eq_left h, Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hv.1, hsw.mpr h⟩)]
      · rw [ite_eq_right h, Set.indicator_of_notMem (fun hm => h (hsw.mp (Set.mem_Ioc.mp hm).2))]
    rw [setIntegral_congr_fun measurableSet_Ioc hrew, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right (Set.Ioc_subset_Ioc_right (arcHeight_bounds (a := a) hb X u).2),
      setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (arcHeight_bounds (a := a) hb X u).1]
    ring
  linarith [hswap, hlhs, hrhs]

def arcMass1 (a b : ℕ) (X : ℝ) (q u : ℕ) : ℝ :=
  ∑ n ∈ typeIPrimes X (Real.sqrt (X / (a : ℝ))) q u, arcHeight a b X n

set_option maxHeartbeats 500000 in
theorem arcMass1_estimate {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ A1 : ℝ, 0 < A1 ∧ ∀ {X : ℝ}, 4 * (a : ℝ) ≤ X → 1 ≤ Real.log X →
      ∀ {q u : ℕ}, (q : ℝ) ≤ X → u < q → u.Coprime q →
        |arcMass1 a b X q u - unweightedIntegral a b X / 2 / q.totient| ≤
          A1 * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) := by
  obtain ⟨A1, hA1, happ⟩ := typeIPrime_count_bound
  refine ⟨A1, hA1, ?_⟩
  intro X hx hl q u hq hu hcop
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  have hx4 : 4 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  let Ra := Real.sqrt (X / (a : ℝ))
  let Rb := Real.sqrt (X / (b : ℝ))
  let S := typeIPrimes X Ra q u
  let layer (n : ℕ) := Set.indicator {t : ℝ | t ≤ arcHeight a b X n} fun _ => (1 : ℝ)
  have hanti (n : ℕ) : Antitone (layer n) := by
    intro t w htw
    simp only [layer, Set.indicator, Set.mem_ofPred_eq]
    by_cases h1 : w ≤ arcHeight a b X n
    · have h2 : t ≤ arcHeight a b X n := htw.trans h1
      simp [h1, h2]
    · by_cases h2 : t ≤ arcHeight a b X n <;> simp [h1, h2]
  have hsum : Antitone (fun t => ∑ n ∈ S, layer n t) :=
    fun _ _ h => sum_le_sum fun n _ => hanti n h
  have hid : arcMass1 a b X q u = ∫ t in (0 : ℝ)..Rb, ∑ n ∈ S, layer n t := by
    rw [intervalIntegral.integral_finsetSum (fun n _ => (hanti n).intervalIntegrable)]
    refine sum_congr rfl fun n _ => ?_
    unfold layer
    rw [intervalIntegral.integral_indicator (show arcHeight a b X n ∈ Set.Icc 0 Rb from
      arcHeight_bounds (a := a) hb X n), intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hli_anti : AntitoneOn (fun t => li2 (arcHeight b a X t) / q.totient) (Set.uIcc 0 Rb) := by
    rw [Set.uIcc_of_le (Real.sqrt_nonneg _)]
    intro x hx' y hy' hxy
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply li2_mono
    unfold arcHeight
    have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith [hx'.1, hy'.1, hxy]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by nlinarith [hb0, hsq]) (Nat.cast_nonneg a))
  rw [hid, ← integral_li2_arcHeight ha hb hx, ← intervalIntegral.integral_div,
    ← intervalIntegral.integral_sub hsum.intervalIntegrable hli_anti.intervalIntegrable,
    ← Real.norm_eq_abs]
  have hRb_le : Rb ≤ Real.sqrt X := Real.sqrt_le_sqrt (div_le_self hx0.le (Nat.one_le_cast.mpr hb))
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := A1 * Real.log X ^ 2 * X ^ (3 / 8 : ℝ)) ?_).trans ?_
  · intro t ht
    rw [Set.uIoc_of_le (Real.sqrt_nonneg _)] at ht
    have ht' : t ∈ Set.Icc 0 Rb := ⟨ht.1.le, ht.2⟩
    have he : S.filter (fun n : ℕ => t ≤ arcHeight a b X n) =
        typeIPrimes X (arcHeight b a X t) q u := by
      ext n
      rw [mem_filter, typeIPrimes_mem (Real.sqrt_nonneg _),
        typeIPrimes_mem (arcHeight_bounds (a := b) ha X t).1]
      have hsw (hn : (n : ℝ) ≤ Ra) := arcHeight_swap ha hb hx0.le ht' ⟨Nat.cast_nonneg n, hn⟩
      exact ⟨fun h => ⟨(hsw h.1.1).mp h.2, h.1.2⟩, fun h =>
        let hn := h.1.trans (arcHeight_bounds (a := b) ha X t).2
        ⟨⟨hn, h.2⟩, (hsw hn).mpr h.1⟩⟩
    simp only [Real.norm_eq_abs, layer, Set.indicator, Set.mem_ofPred_eq, ← sum_filter, he,
      sum_const, nsmul_eq_mul, mul_one]
    exact happ hx4 hl hq hu hcop _ (arcHeight_bounds (a := b) ha X t).1
      (arcHeight_le_sqrt (a := b) ha hx0.le t)
  · rw [sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc
      A1 * Real.log X ^ 2 * X ^ (3 / 8 : ℝ) * Rb
        ≤ A1 * Real.log X ^ 2 * X ^ (3 / 8 : ℝ) * Real.sqrt X :=
          mul_le_mul_of_nonneg_left hRb_le (by positivity)
      _ = A1 * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) := by
          rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hx0]; norm_num

def lineMass1 (a b : ℕ) (X : ℝ) (q : ℕ) (r : ℕ × ℕ) : ℝ :=
  ∑ n ∈ typeIPrimes X (Real.sqrt (X / (a : ℝ))) q r.1, ((typeILine a b X q r.2 n).card : ℝ)

theorem axisSum1_fibers {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {X : ℝ} (hx : 0 ≤ X) (hx' : (2 * a * b : ℝ) ≤ X ^ (3 / 8 : ℝ))
    {q c : ℕ} (hq : 1 ≤ q) (hq' : (q : ℝ) ≤ X ^ (3 / 8 : ℝ)) (hc : c.Coprime q) :
    axisSum1 a b X q c = ∑ r ∈ typeIConic a b q c, lineMass1 a b X q r := by
  rw [axisSum1, ← sum_fiberwise_of_maps_to (fun _ hz => primitiveCode hq hq' hz)]
  refine sum_congr rfl fun r hr => ?_
  have he (z : ℕ × ℤ) := primitiveCode_iff ha hb hab hx hx' hq hc hr z.1 z.2
  rw [lineMass1, ← sum_fiberwise_of_maps_to (fun z hz => ((he z).mp (mem_filter.mp hz)).1)]
  refine sum_congr rfl fun n hn => ?_
  rw [show ((typeILine a b X q r.2 n).card : ℝ) = ∑ _m ∈ typeILine a b X q r.2 n, (1 : ℝ) by simp]
  symm
  refine sum_bij' (fun m _ => (n, m)) (fun z _ => z.2) ?_ ?_ ?_ ?_ ?_
  · exact fun m hm => mem_filter.mpr ⟨mem_filter.mpr ((he (n, m)).mpr ⟨hn, hm⟩), rfl⟩
  · intro z hz
    obtain ⟨hz, h⟩ := mem_filter.mp hz
    rw [← h]; exact ((he z).mp (mem_filter.mp hz)).2
  · exact fun _ _ => rfl
  · exact fun z hz => Prod.ext (mem_filter.mp hz).2.symm rfl
  · exact fun _ _ => rfl

lemma lineMass1_error {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ} (hx : 4 ≤ X)
    (hl : 1 ≤ Real.log X) {q : ℕ} (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ X ^ (1 / 4 : ℝ)) (r : ℕ × ℕ) :
    |lineMass1 a b X q r - rowScale a b q * arcMass1 a b X q r.1| ≤
      2 * (4 * (a : ℝ) + 4) * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) / (q : ℝ) := by
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  let S := typeIPrimes X (Real.sqrt (X / (a : ℝ))) q r.1
  have hRa_le : Real.sqrt (X / (a : ℝ)) ≤ Real.sqrt X :=
    Real.sqrt_le_sqrt (div_le_self hx0.le ha1)
  have hcard : (S.card : ℝ) ≤ 2 * Real.sqrt X := by
    have hs : S ⊆ range (⌊Real.sqrt (X / (a : ℝ))⌋₊ + 1) := filter_subset _ _
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [card_range, Nat.cast_add, Nat.cast_one]
    linarith [(sqrt_bounds hx).1, Nat.floor_le (Real.sqrt_nonneg (X / (a : ℝ))), hRa_le]
  rw [lineMass1, arcMass1, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _n ∈ S, ((4 * (a : ℝ) + 4) * X ^ (1 / 8 : ℝ)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
      obtain ⟨_, _, hp, hcut⟩ := (typeIPrimes_mem (Real.sqrt_nonneg _)).mp hn
      have hscale : rowScale a b q * arcHeight a b X n =
          2 * arcHeight a b X n * extraDensity a b q / (q : ℝ) := by
        unfold rowScale; ring
      rw [hscale]
      exact typeILine_bound ha hb hx1 hq r.2 hp hcut
    _ ≤ 2 * Real.sqrt X * ((4 * (a : ℝ) + 4) * X ^ (1 / 8 : ℝ)) := by
      rw [sum_const, nsmul_eq_mul]; gcongr
    _ ≤ _ := by
      rw [le_div_iff₀ hqr, Real.sqrt_eq_rpow]
      have he : X ^ (7 / 8 : ℝ) = X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ) * X ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
      rw [he]
      have hm := mul_le_mul (one_le_pow₀ hl (n := 2)) hqX hqr.le (sq_nonneg _)
      have hc : 0 ≤ 2 * (4 * (a : ℝ) + 4) * X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ) := by positivity
      linarith only [mul_le_mul_of_nonneg_left hm hc]

lemma axis1_normalization {a b q c : ℕ} (hq : 1 ≤ q) (hc : c.Coprime q) (X : ℝ) :
    unweightedMain a b X q c =
      (∑ _r ∈ typeIConic a b q c,
        rowScale a b q * (unweightedIntegral a b X / 2 / (q.totient : ℝ))) *
      normalizer a b q := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hd : 0 < extraDensity a b q := extraDensity_pos a b q
  rw [unweightedMain, density, ite_eq_left hc, sum_const, nsmul_eq_mul,
    show (typeIConic a b q c).card = conic a b q c from rfl, rowScale, normalizer]
  field_simp

theorem axis1_discrepancy {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    ∃ B : ℝ, 0 < B ∧ ∀ {X : ℝ}, 4 * (a : ℝ) ≤ X → 1 ≤ Real.log X →
      (2 * a * b : ℝ) ≤ X ^ (3 / 8 : ℝ) →
      ∀ {q c : ℕ}, 1 ≤ q → (q : ℝ) ≤ X ^ (1 / 4 : ℝ) → c.Coprime q →
        |axisSum1 a b X q c * normalizer a b q - unweightedMain a b X q c| ≤
          B * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) * tau q ^ 3 := by
  obtain ⟨A1, hA1, ha_est⟩ := arcMass1_estimate ha hb
  have hp := (psi_one ha hb hab).1
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  refine ⟨(2 * (4 * (a : ℝ) + 4) + 2 * A1) * (2 * (a : ℝ) * psi a b 1), by positivity, ?_⟩
  intro X hx hl hx' q c hq hqX hc
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  have hx4 : 4 ≤ X := by linarith
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqX' := hqX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 4 : ℝ) ≤ 3 / 8))
  have hqX'' := hqX.trans ((Real.rpow_le_rpow_of_exponent_le hx1
    (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hrow : 0 ≤ rowScale a b q ∧ rowScale a b q ≤ 2 / (q : ℝ) := by
    rw [rowScale]
    refine ⟨div_nonneg (mul_nonneg (by norm_num) (extraDensity_pos a b q).le) hqr.le,
      div_le_div_of_nonneg_right ?_ hqr.le⟩
    linarith [extraDensity_le_one a b q]
  let E := (2 * (4 * (a : ℝ) + 4) + 2 * A1) * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) / (q : ℝ)
  have hone (r : ℕ × ℕ) (hr : r ∈ typeIConic a b q c) :
      |lineMass1 a b X q r -
        rowScale a b q * (unweightedIntegral a b X / 2 / (q.totient : ℝ))| ≤ E := by
    obtain ⟨hr, hu, _⟩ := mem_filter.mp hr
    refine (abs_sub_le _ (rowScale a b q * arcMass1 a b X q r.1) _).trans
      ((add_le_add (lineMass1_error ha hb hx4 hl hq hqX r)
        (show _ ≤ 2 / (q : ℝ) * (A1 * Real.log X ^ 2 * X ^ (7 / 8 : ℝ)) from ?_)).trans_eq ?_)
    · rw [← mul_sub, abs_mul, abs_of_nonneg hrow.1]
      exact mul_le_mul hrow.2 (ha_est hx hl hqX'' (mem_range.mp (mem_product.mp hr).1) hu)
        (abs_nonneg _) (by positivity)
    · unfold E; ring
  have hs : |axisSum1 a b X q c - ∑ _r ∈ typeIConic a b q c,
      rowScale a b q * (unweightedIntegral a b X / 2 / (q.totient : ℝ))| ≤
        tau q * (q : ℝ) * E := by
    rw [axisSum1_fibers ha hb hab hx0.le hx' hq hqX' hc, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hone).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold E; positivity)
    unfold tau; exact_mod_cast conic_le ha hb hab hq hc
  have hnb := normalizer_bounds ha hb hab hq
  rw [axis1_normalization hq hc, ← sub_mul, abs_mul, abs_of_nonneg hnb.1]
  refine (mul_le_mul hs hnb.2 hnb.1 ((abs_nonneg _).trans hs)).trans_eq ?_
  unfold E; field_simp

theorem typeI_axis_saving1 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
      ∑ q ∈ unitModuli X θ c, |axisSum1 a b X q (c q) * normalizer a b q - unweightedMain a b X q (c q)| ≤
        X / Real.log X ^ j := by
  obtain ⟨B, hB, hb_est⟩ := axis1_discrepancy ha hb hab
  intro j
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).eventually
    (eventually_ge_atTop (2 * a * b : ℝ))
  filter_upwards [eventually_ge_atTop (4 * (a : ℝ)), log_large 1, hlarge,
    power_saving (by linarith : 7 / 8 + θ < 1) (B * 2 ^ 8) 10 j] with X hx hl hx' he
  intro c
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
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
    exact hb_est hx hl hx' hq (hqX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))) hc
  · rw [Real.rpow_add hx0] at he
    exact le_trans (le_of_eq (by ring)) he

theorem typeI_estimate1 {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
      ∑ q ∈ unitModuli X θ c, |firstSum1 a b X θ q (c q) - unweightedMain a b X q (c q)| ≤
        X / Real.log X ^ j := by
  intro j
  filter_upwards [eventually_ge_atTop 1, log_large 3, typeI_high_saving1 ha hb hab hθ hθ' (j + 1),
    scalar_estimate1 ha hb hab hθ hθ' (j + 1), typeI_axis_saving1 ha hb hab hθ hθ' (j + 1)]
    with X hx hl hh' hs' ha'
  intro c
  have hl' : 0 < Real.log X := by linarith
  have hx' : 0 < X := by linarith
  refine le_trans ?_ ((add_le_add (hh' c) (add_le_add (hs' c) (ha' c))).trans ?_)
  · rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [firstSum1_modes ha hx hθ' (mem_filter.mp hq).2]
    refine le_trans ?_ ((abs_add_le (highSum1 a b X θ q (c q))
      (scalarError1 a b X θ q (c q) +
        (axisSum1 a b X q (c q) * normalizer a b q - unweightedMain a b X q (c q)))).trans
      (add_le_add_right (abs_add_le _ _) _))
    unfold scalarError1; exact le_of_eq (congrArg abs (by ring))
  · rw [pow_succ]; field_simp; linarith

end
end Conjectures.Goldbach.Ogp12DiagonalPrimes_aux
