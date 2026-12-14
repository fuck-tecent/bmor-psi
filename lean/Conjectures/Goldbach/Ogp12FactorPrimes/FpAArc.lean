import Conjectures.Goldbach.Ogp12FactorWeighted.FwAArc
import Conjectures.Goldbach.Ogp12FiPrimes.TypeIAxis

/- Adapted from Ogp12FiPrimes and Ogp12FactorWeighted (TypeIAxis, FwAArc),
   following OurGoldbachProofs/fouvry-iwaniec-bv-and-artin. -/
namespace Conjectures.Goldbach.Ogp12FactorPrimes_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Conjectures.Goldbach.Ogp12FiPrimes_aux
open Finset Filter MeasureTheory
noncomputable section

lemma fpPrimes_filter_le {X s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (q u : ℕ) :
    (fwPrimes X t q u).filter (fun n : ℕ => (n : ℝ) ≤ s) = fwPrimes X s q u := by
  ext n
  rw [mem_filter, fwPrimes_mem (hs.trans hst), fwPrimes_mem hs]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans hst, h.2⟩, h.1⟩⟩

lemma fpPrimes_abel {X t : ℝ} (ht : 2 ≤ t) (q u : ℕ) :
    ((fwPrimes X t q u).card : ℝ) =
      (∑ n ∈ fwPrimes X t q u, Real.log n) / Real.log t +
        ∫ s in (2 : ℝ)..t, (∑ n ∈ fwPrimes X s q u, Real.log n) / (s * Real.log s ^ 2) := by
  let S := fwPrimes X t q u
  have hterm (n : ℕ) (hn : n ∈ S) :
      (1 : ℝ) = Real.log n / Real.log t +
        ∫ s in (2 : ℝ)..t, (if (n : ℝ) ≤ s then Real.log n / (s * Real.log s ^ 2) else 0) := by
    obtain ⟨hnt, _, hp, _⟩ := (fwPrimes_mem (by linarith : (0 : ℝ) ≤ t)).mp hn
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
    obtain ⟨hnt, _, hp, _⟩ := (fwPrimes_mem (by linarith : (0 : ℝ) ≤ t)).mp hn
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
  rw [← sum_filter, ← sum_div, fpPrimes_filter_le h0 hs.2 q u]

set_option maxHeartbeats 600000 in
theorem fpPrime_count_bound : ∃ A1 : ℝ, 0 < A1 ∧ ∀ {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
    ∀ {q u : ℕ}, (q : ℝ) ≤ X ^ (5 / 32 : ℝ) → u < q → u.Coprime q → ∀ t : ℝ, 0 ≤ t → t ≤ Real.sqrt X →
      |((fwPrimes X t q u).card : ℝ) - li2 t / q.totient| ≤
        A1 * Real.log X ^ 2 * (X ^ (7 / 16 : ℝ) / q) := by
  obtain ⟨A, hA, happ⟩ := fwPrime_bound
  refine ⟨4 * A + 4, by positivity, ?_⟩
  intro X hx hl q u hq hu hcop t ht ht'
  have hx1 : 1 ≤ X := by linarith
  have hq' : 1 ≤ q := by omega
  have hφ : 1 ≤ (q.totient : ℝ) := Nat.one_le_cast.mpr (Nat.totient_pos.mpr hq')
  have hφ0 : 0 < (q.totient : ℝ) := by linarith
  have hr := (Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1 / 4)).trans (fwQuarter_le hx1 hq' hq)
  have hprod : 1 ≤ Real.log X ^ 2 * (X ^ (7 / 16 : ℝ) / q) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl) hr
  by_cases h2 : 2 ≤ t
  · rw [fpPrimes_abel h2 q u, li2_ibp h2]
    have hlogt : (1 / 2 : ℝ) ≤ Real.log t :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) h2)
    have hsub_int :
        (∫ s in (2 : ℝ)..t, (∑ n ∈ fwPrimes X s q u, Real.log n) / (s * Real.log s ^ 2)) -
          (∫ s in (2 : ℝ)..t, 1 / Real.log s ^ 2) / q.totient =
        ∫ s in (2 : ℝ)..t, ((∑ n ∈ fwPrimes X s q u, Real.log n) - s / q.totient) /
          (s * Real.log s ^ 2) := by
      have hi1 : IntervalIntegrable
          (fun s : ℝ => (∑ n ∈ fwPrimes X s q u, Real.log n) / (s * Real.log s ^ 2)) volume 2 t := by
        have hmono : MonotoneOn (fun s : ℝ => ∑ n ∈ fwPrimes X s q u, Real.log n) (Set.uIcc 2 t) := by
          intro a ha b hb hab
          rw [Set.uIcc_of_le h2] at ha hb
          have hsub : fwPrimes X a q u ⊆ fwPrimes X b q u := by
            intro n hn
            rw [fwPrimes_mem (by linarith [ha.1])] at hn
            rw [fwPrimes_mem (by linarith [hb.1])]
            exact ⟨hn.1.trans hab, hn.2⟩
          exact sum_le_sum_of_subset_of_nonneg hsub fun n hn _ =>
            Real.log_nonneg (Nat.one_le_cast.mpr (mem_filter.mp hn).2.2.1.pos)
        have hcont : ContinuousOn (fun s : ℝ => (s * Real.log s ^ 2)⁻¹) (Set.uIcc 2 t) := by
          rw [Set.uIcc_of_le h2]
          intro s hs
          have hs1 : 1 < s := by linarith [hs.1]
          exact (continuousAt_id.mul ((Real.continuousAt_log (by linarith)).pow 2)).inv₀
            (mul_ne_zero (by linarith) (pow_ne_zero 2 (Real.log_pos hs1).ne')) |>.continuousWithinAt
        have hbdd : IntervalIntegrable (fun s : ℝ => ∑ n ∈ fwPrimes X s q u, Real.log n) volume 2 t :=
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
        (∑ n ∈ fwPrimes X t q u, Real.log n) / Real.log t +
          (∫ s in (2 : ℝ)..t, (∑ n ∈ fwPrimes X s q u, Real.log n) / (s * Real.log s ^ 2)) -
          (t / Real.log t - 2 / Real.log 2 + ∫ s in (2 : ℝ)..t, 1 / Real.log s ^ 2) / q.totient =
        ((∑ n ∈ fwPrimes X t q u, Real.log n) - t / q.totient) / Real.log t +
          (∫ s in (2 : ℝ)..t, ((∑ n ∈ fwPrimes X s q u, Real.log n) - s / q.totient) /
            (s * Real.log s ^ 2)) + (2 / Real.log 2) / q.totient := by
      rw [← hsub_int]; ring
    rw [hsplit]
    have hB : 0 ≤ A * Real.log X ^ 2 * (X ^ (7 / 16 : ℝ) / q) := by positivity
    have h1 : |((∑ n ∈ fwPrimes X t q u, Real.log n) - t / q.totient) / Real.log t| ≤
        2 * A * Real.log X ^ 2 * (X ^ (7 / 16 : ℝ) / q) := by
      have hlogt_pos : 0 < Real.log t := by linarith
      rw [abs_div, abs_of_pos hlogt_pos]
      have hh := happ hx hl hq hu hcop t ht ht'
      rw [div_le_iff₀ hlogt_pos]
      nlinarith [hh, hlogt]
    have h2' : |∫ s in (2 : ℝ)..t, ((∑ n ∈ fwPrimes X s q u, Real.log n) - s / q.totient) /
          (s * Real.log s ^ 2)| ≤ 2 * A * Real.log X ^ 2 * (X ^ (7 / 16 : ℝ) / q) := by
      have hgint : IntervalIntegrable
          (fun s : ℝ => (A * Real.log X ^ 2 * (X ^ (7 / 16 : ℝ) / q)) * (1 / (s * Real.log s ^ 2)))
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
    have h3 : |(2 / Real.log 2) / q.totient| ≤ 4 * Real.log X ^ 2 * (X ^ (7 / 16 : ℝ) / q) := by
      have hpos : 0 < Real.log 2 := by linarith [half_le_log_two]
      rw [abs_of_nonneg (by positivity)]
      have hle4 : (2 / Real.log 2) / q.totient ≤ 4 := by
        refine (div_le_self (by positivity) hφ).trans ?_
        rw [div_le_iff₀ hpos]
        linarith [half_le_log_two]
      nlinarith [hprod]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith [h1, h2', h3]
  · have hempty : fwPrimes X t q u = ∅ := eq_empty_iff_forall_notMem.mpr fun n hn => by
      obtain ⟨hnt, _, hp, _⟩ := (fwPrimes_mem ht).mp hn
      have hn2 : (2 : ℝ) ≤ n := Nat.cast_le.mpr hp.two_le
      linarith
    rw [hempty, card_empty, Nat.cast_zero, li2, ite_eq_right h2, zero_div, sub_zero, abs_zero]
    positivity

def fpArcMass (X : ℝ) (q u : ℕ) : ℝ :=
  ∑ n ∈ fwPrimes X (Real.sqrt X) q u, arcHeight X n

set_option maxHeartbeats 500000 in
theorem fpArcMass_estimate : ∃ A1 : ℝ, 0 < A1 ∧ ∀ {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
    ∀ {q u : ℕ}, (q : ℝ) ≤ X ^ (5 / 32 : ℝ) → u < q → u.Coprime q →
      |fpArcMass X q u - unweightedIntegral X / 2 / q.totient| ≤
        A1 * Real.log X ^ 2 * (X ^ (15 / 16 : ℝ) / q) := by
  obtain ⟨A1, hA1, happ⟩ := fpPrime_count_bound
  refine ⟨A1, hA1, ?_⟩
  intro X hx hl q u hq hu hcop
  have hx0 : 0 < X := by linarith
  let R := Real.sqrt X
  let S := fwPrimes X R q u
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
  have hid : fpArcMass X q u = ∫ t in (0 : ℝ)..R, ∑ n ∈ S, layer n t := by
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
    (C := A1 * Real.log X ^ 2 * (X ^ (7 / 16 : ℝ) / q)) ?_).trans_eq ?_
  · intro t ht
    rw [Set.uIoc_of_le (Real.sqrt_nonneg _)] at ht
    have ht' : t ∈ Set.Icc 0 R := ⟨ht.1.le, ht.2⟩
    have he : S.filter (fun n : ℕ => t ≤ arcHeight X n) = fwPrimes X (arcHeight X t) q u := by
      ext n
      rw [mem_filter, fwPrimes_mem (Real.sqrt_nonneg _), fwPrimes_mem (arcHeight_bounds X t).1]
      have ha (hn : (n : ℝ) ≤ R) := arcHeight_swap hx0.le ht' ⟨Nat.cast_nonneg n, hn⟩
      exact ⟨fun h => ⟨(ha h.1.1).mp h.2, h.1.2⟩, fun h =>
        let hn := h.1.trans (arcHeight_bounds X t).2
        ⟨⟨hn, h.2⟩, (ha hn).mpr h.1⟩⟩
    simp only [Real.norm_eq_abs, layer, Set.indicator, Set.mem_ofPred_eq, ← sum_filter, he,
      sum_const, nsmul_eq_mul, mul_one]
    exact happ hx hl hq hu hcop _ (arcHeight_bounds X t).1 (arcHeight_bounds X t).2
  · rw [sub_zero, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, mul_assoc,
      div_mul_eq_mul_div, ← Real.rpow_add hx0]
    norm_num

end
end Conjectures.Goldbach.Ogp12FactorPrimes_aux
