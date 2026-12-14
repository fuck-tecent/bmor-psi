import Conjectures.Goldbach.Ogp12SmallPrimes.Sieve
import Conjectures.Goldbach.Ogp12SmallPrimes.Disk

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Gaussian

open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open Finset Filter ArithmeticFunction
noncomputable section

def invLogStep (k : ℕ) : ℝ := 1 / Real.log k - 1 / Real.log (k + 1 : ℕ)

lemma invLogStep_nonneg {k : ℕ} (hk : 2 ≤ k) : 0 ≤ invLogStep k := by
  unfold invLogStep
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hl : 0 < Real.log k := Real.log_pos hk1
  have hle : Real.log k ≤ Real.log (k + 1 : ℕ) :=
    Real.log_le_log (by linarith) (Nat.cast_le.mpr (Nat.le_succ k))
  exact sub_nonneg.mpr (one_div_le_one_div_of_le hl hle)

lemma invLogStep_sum {n Y : ℕ} (hnY : n ≤ Y) :
    ∑ k ∈ Ico n Y, invLogStep k = 1 / Real.log n - 1 / Real.log Y := by
  have h : ∑ k ∈ Ico n Y, (-(1 / Real.log (k + 1 : ℕ)) - (-(1 / Real.log k))) =
      -(1 / Real.log Y) - -(1 / Real.log n) :=
    sum_Ico_sub (fun k : ℕ => -(1 / Real.log k)) hnY
  have heq : ∑ k ∈ Ico n Y, invLogStep k =
      ∑ k ∈ Ico n Y, (-(1 / Real.log (k + 1 : ℕ)) - (-(1 / Real.log k))) :=
    sum_congr rfl fun k _ => by unfold invLogStep; ring
  rw [heq, h]; ring

lemma inv_log_telescope {n Y : ℕ} (hn : 2 ≤ n) (hnY : n ≤ Y) :
    1 / Real.log n = 1 / Real.log Y + ∑ k ∈ Ico 2 Y, if n ≤ k then invLogStep k else 0 := by
  have hfilt : (Ico 2 Y).filter (fun k => n ≤ k) = Ico n Y := by
    ext k; simp only [mem_filter, mem_Ico]; omega
  rw [← sum_filter, hfilt, invLogStep_sum hnY]; ring

open MeasureTheory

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

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Gaussian
