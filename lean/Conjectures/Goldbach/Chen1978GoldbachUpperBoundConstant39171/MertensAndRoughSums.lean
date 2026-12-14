import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Mertens
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirectAux
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.Defs
import Conjectures.Goldbach.Chen1978GoldbachUpperBoundConstant39171.MertensAndRoughAux

/-!
# Uniform 1D Prime-Sum-to-Integral Asymptotics on Arbitrary Scale `Y`

Provides `primeBinY` and uniform 1D prime-sum asymptotics over `[Y^a, Y^b)` for continuous
kernels (`prime_weighted_sum_asymp`, `prime_weighted_sum_asymp_inv_p`) and antitone/monotone
bounded functions (`prime_weighted_sum_asymp_antitone`, `prime_sum_antitone_upper`,
`prime_sum_antitone_lower`, `prime_weighted_sum_asymp_monotone`).
-/

namespace Chen1978

open Filter MeasureTheory Topology Finset
open scoped BigOperators Classical

/-! ### 1. Prime Bins on Arbitrary Scale `Y` and Uniform 1D Prime Sums -/

/-- Primes `p` in the exponential bin `[Y^a, Y^b)`. -/
noncomputable def primeBinY (Y a b : ℝ) : Finset ℕ :=
  (Finset.Ico (Nat.ceil (Y ^ a)) (Nat.ceil (Y ^ b))).filter Nat.Prime

lemma mem_primeBinY_iff {Y a b : ℝ} {p : ℕ} :
    p ∈ primeBinY Y a b ↔ p.Prime ∧ Y ^ a ≤ (p : ℝ) ∧ (p : ℝ) < Y ^ b := by
  unfold primeBinY
  simp only [Finset.mem_filter, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil]
  tauto

lemma log_div_log_mem_Ico_of_mem_primeBinY {Y a b : ℝ} {p : ℕ} (hY : 1 < Y)
    (hp : p ∈ primeBinY Y a b) :
    a ≤ Real.log (p : ℝ) / Real.log Y ∧ Real.log (p : ℝ) / Real.log Y < b := by
  rcases mem_primeBinY_iff.mp hp with ⟨hpp, hlo, hhi⟩
  have hYpos : 0 < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpp.pos
  constructor
  · rw [le_div_iff₀ hlogY]
    calc a * Real.log Y = Real.log (Y ^ a) := (Real.log_rpow hYpos a).symm
      _ ≤ Real.log (p : ℝ) := Real.log_le_log (Real.rpow_pos_of_pos hYpos a) hlo
  · rw [div_lt_iff₀ hlogY]
    calc Real.log (p : ℝ) < Real.log (Y ^ b) := Real.log_lt_log hp_pos hhi
      _ = b * Real.log Y := Real.log_rpow hYpos b

lemma integral_one_div_eq_log_div_1978 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in a..b, (1 : ℝ) / x = Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt Real.log ((1 : ℝ) / x) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    simpa [one_div] using Real.hasDerivAt_log (by linarith [hx.1] : x ≠ 0)
  have hint : IntervalIntegrable (fun x : ℝ => (1 : ℝ) / x) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact continuousOn_const.div continuousOn_id fun x hx => by linarith [hx.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.log_div hb.ne' ha.ne']

private lemma sum_Ico_recip_sub_two_le {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico a b, (1 / ((n : ℝ) - 2) - 1 / (n : ℝ)) ≤ 2 / ((a : ℝ) - 2) := by
  have hstep : ∑ n ∈ Finset.Ico a b, (1 / ((n : ℝ) - 2) - 1 / (n : ℝ)) ≤
      ∑ n ∈ Finset.Ico a b, 2 * (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha.trans (Finset.mem_Ico.mp hn).1
    have h1 : 1 / ((n : ℝ) - 2) - 1 / (n : ℝ) = 2 / ((n : ℝ) * ((n : ℝ) - 2)) := by
      field_simp [show (n : ℝ) ≠ 0 by linarith, show (n : ℝ) - 2 ≠ 0 by linarith]; ring
    have h2 : 2 * (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) = 2 / (((n : ℝ) - 1) * ((n : ℝ) - 2)) := by
      field_simp [show (n : ℝ) - 1 ≠ 0 by linarith, show (n : ℝ) - 2 ≠ 0 by linarith]; ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_left (by norm_num) (by nlinarith) (by nlinarith)
  have htele : ∑ n ∈ Finset.Ico a b, (1 / ((n : ℝ) - 2) - 1 / ((n : ℝ) - 1)) =
      1 / ((a : ℝ) - 2) - 1 / ((b : ℝ) - 2) := by
    clear hstep
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      push_cast
      ring
  rw [← Finset.mul_sum, htele] at hstep
  have hb3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast ha.trans hab
  have hnn : 0 ≤ 1 / ((b : ℝ) - 2) := one_div_nonneg.mpr (by linarith)
  linarith [show 2 * (1 / ((a : ℝ) - 2)) = 2 / ((a : ℝ) - 2) by ring]

lemma primeBinY_recip_sub_log_bound {Y a b : ℝ}
    (hY : 1 < Y) (ha : 0 < a) (hab : a ≤ b) (hYa : 2 ≤ Y ^ a) :
    |(∑ p ∈ primeBinY Y a b, (1 : ℝ) / (p : ℝ)) - Real.log (b / a)| ≤
      2 * (ChenMertens.mertensC + 1) / (a * Real.log Y) := by
  have hYpos : 0 < Y := by linarith
  have hlogY : 0 < Real.log Y := Real.log_pos hY
  have hpow_le : Y ^ a ≤ Y ^ b := Real.rpow_le_rpow_of_exponent_le hY.le hab
  have hYb : 2 ≤ Y ^ b := hYa.trans hpow_le
  have hsum_sub : ∑ p ∈ primeBinY Y a b, (1 : ℝ) / (p : ℝ) =
      ChenMertens.primeRecipSumLt (Y ^ b) - ChenMertens.primeRecipSumLt (Y ^ a) := by
    unfold primeBinY ChenMertens.primeRecipSumLt
    simp only [Finset.sum_filter]
    exact Finset.sum_Ico_eq_sub (fun p => if p.Prime then (1 : ℝ) / (p : ℝ) else 0)
      (Nat.ceil_mono hpow_le)
  have hlog_Ya : Real.log (Y ^ a) = a * Real.log Y := Real.log_rpow hYpos a
  have hlog_Yb : Real.log (Y ^ b) = b * Real.log Y := Real.log_rpow hYpos b
  have hll_sub : Real.log (Real.log (Y ^ b)) - Real.log (Real.log (Y ^ a)) =
      Real.log (b / a) := by
    have hb : 0 < b := lt_of_lt_of_le ha hab
    rw [hlog_Ya, hlog_Yb, Real.log_mul hb.ne' hlogY.ne', Real.log_mul ha.ne' hlogY.ne',
      Real.log_div hb.ne' ha.ne']
    ring
  have hma := ChenMertens.mertens_reciprocal_sum_lt hYa
  have hmb := ChenMertens.mertens_reciprocal_sum_lt hYb
  rw [hlog_Ya] at hma
  rw [hlog_Yb] at hmb
  have hdiff : (∑ p ∈ primeBinY Y a b, (1 : ℝ) / (p : ℝ)) - Real.log (b / a) =
      (ChenMertens.primeRecipSumLt (Y ^ b) - (Real.log (Real.log (Y ^ b)) + ChenMertens.mertensM)) -
      (ChenMertens.primeRecipSumLt (Y ^ a) - (Real.log (Real.log (Y ^ a)) + ChenMertens.mertensM)) := by
    rw [hsum_sub, ← hll_sub]; ring
  rw [hdiff, hlog_Ya, hlog_Yb]
  have htri :
      |(ChenMertens.primeRecipSumLt (Y ^ b) - (Real.log (b * Real.log Y) + ChenMertens.mertensM)) -
        (ChenMertens.primeRecipSumLt (Y ^ a) - (Real.log (a * Real.log Y) + ChenMertens.mertensM))| ≤
      |ChenMertens.primeRecipSumLt (Y ^ b) - (Real.log (b * Real.log Y) + ChenMertens.mertensM)| +
      |ChenMertens.primeRecipSumLt (Y ^ a) - (Real.log (a * Real.log Y) + ChenMertens.mertensM)| := by
    have h := abs_add_le
      (ChenMertens.primeRecipSumLt (Y ^ b) - (Real.log (b * Real.log Y) + ChenMertens.mertensM))
      (-(ChenMertens.primeRecipSumLt (Y ^ a) - (Real.log (a * Real.log Y) + ChenMertens.mertensM)))
    rwa [← sub_eq_add_neg, abs_neg] at h
  have hC1 : 0 ≤ ChenMertens.mertensC + 1 := by linarith [ChenMertens.mertensC_pos]
  have hba : (ChenMertens.mertensC + 1) / (b * Real.log Y) ≤
      (ChenMertens.mertensC + 1) / (a * Real.log Y) :=
    div_le_div_of_nonneg_left hC1 (mul_pos ha hlogY) (mul_le_mul_of_nonneg_right hab hlogY.le)
  have h2eq : 2 * (ChenMertens.mertensC + 1) / (a * Real.log Y) =
      (ChenMertens.mertensC + 1) / (a * Real.log Y) + (ChenMertens.mertensC + 1) / (a * Real.log Y) := by ring
  linarith

private lemma primeBinY_weight_sub_log_bound {Y a b : ℝ} {w : ℕ → ℝ}
    (hY : 1 < Y) (ha : 0 < a) (hab : a ≤ b) (hYa : 3 ≤ Y ^ a)
    (hw : ∀ p : ℕ, 3 ≤ p → (1 : ℝ) / (p : ℝ) ≤ w p ∧ w p ≤ (1 : ℝ) / ((p : ℝ) - 2)) :
    |(∑ p ∈ primeBinY Y a b, w p) - Real.log (b / a)| ≤
      2 * (ChenMertens.mertensC + 1) / (a * Real.log Y) + 2 / (Y ^ a - 2) := by
  have hpow_le : Y ^ a ≤ Y ^ b := Real.rpow_le_rpow_of_exponent_le hY.le hab
  have h1 := primeBinY_recip_sub_log_bound hY ha hab (by linarith)
  have hdiff_nn : 0 ≤ (∑ p ∈ primeBinY Y a b, w p) - ∑ p ∈ primeBinY Y a b, (1 : ℝ) / (p : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun p hp => ?_
    have hp3 : 3 ≤ p := by exact_mod_cast hYa.trans (mem_primeBinY_iff.mp hp).2.1
    linarith [(hw p hp3).1]
  have hdiff_le : (∑ p ∈ primeBinY Y a b, w p) - ∑ p ∈ primeBinY Y a b, (1 : ℝ) / (p : ℝ) ≤
      2 / (Y ^ a - 2) := by
    rw [← Finset.sum_sub_distrib]
    have hca3 : 3 ≤ Nat.ceil (Y ^ a) := by exact_mod_cast hYa.trans (Nat.le_ceil _)
    have h1_le : ∑ p ∈ primeBinY Y a b, (w p - (1 : ℝ) / (p : ℝ)) ≤
        ∑ p ∈ primeBinY Y a b, (1 / ((p : ℝ) - 2) - 1 / (p : ℝ)) :=
      Finset.sum_le_sum fun p hp => by
        have hp3 : 3 ≤ p := by exact_mod_cast hYa.trans (mem_primeBinY_iff.mp hp).2.1
        linarith [(hw p hp3).2]
    have h2_le : ∑ p ∈ primeBinY Y a b, (1 / ((p : ℝ) - 2) - 1 / (p : ℝ)) ≤
        ∑ n ∈ Finset.Ico (Nat.ceil (Y ^ a)) (Nat.ceil (Y ^ b)),
          (1 / ((n : ℝ) - 2) - 1 / (n : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n hn _ => by
        have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hca3.trans (Finset.mem_Ico.mp hn).1
        have : 1 / (n : ℝ) ≤ 1 / ((n : ℝ) - 2) := one_div_le_one_div_of_le (by linarith) (by linarith)
        linarith
    have h3_le := sum_Ico_recip_sub_two_le hca3 (Nat.ceil_mono hpow_le)
    have h4_le : 2 / ((Nat.ceil (Y ^ a) : ℝ) - 2) ≤ 2 / (Y ^ a - 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith [Nat.le_ceil (Y ^ a)])
    exact h1_le.trans (h2_le.trans (h3_le.trans h4_le))
  have hrew : (∑ p ∈ primeBinY Y a b, w p) - Real.log (b / a) =
      ((∑ p ∈ primeBinY Y a b, (1 : ℝ) / (p : ℝ)) - Real.log (b / a)) +
      ((∑ p ∈ primeBinY Y a b, w p) - ∑ p ∈ primeBinY Y a b, (1 : ℝ) / (p : ℝ)) := by ring
  rw [hrew]
  have htri := abs_add_le ((∑ p ∈ primeBinY Y a b, (1 : ℝ) / (p : ℝ)) - Real.log (b / a))
    ((∑ p ∈ primeBinY Y a b, w p) - ∑ p ∈ primeBinY Y a b, (1 : ℝ) / (p : ℝ))
  rw [abs_of_nonneg hdiff_nn] at htri
  linarith

lemma primeBinY_sum_partition {Y : ℝ} (hY : 1 < Y) {t : ℕ → ℝ}
    (ht : ∀ j : ℕ, t j ≤ t (j + 1)) (f : ℕ → ℝ) (k : ℕ) :
    ∑ p ∈ primeBinY Y (t 0) (t k), f p =
      ∑ j ∈ Finset.range k, ∑ p ∈ primeBinY Y (t j) (t (j + 1)), f p := by
  have ht_mono : Monotone t := monotone_nat_of_le_succ ht
  induction k with
  | zero => unfold primeBinY; simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h0m : Nat.ceil (Y ^ t 0) ≤ Nat.ceil (Y ^ t m) :=
      Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hY.le (ht_mono (Nat.zero_le m)))
    have hm1 : Nat.ceil (Y ^ t m) ≤ Nat.ceil (Y ^ t (m + 1)) :=
      Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le hY.le (ht m))
    have hunion : primeBinY Y (t 0) (t (m + 1)) =
        primeBinY Y (t 0) (t m) ∪ primeBinY Y (t m) (t (m + 1)) := by
      unfold primeBinY
      rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico h0m hm1]
    have hdisj : Disjoint (primeBinY Y (t 0) (t m)) (primeBinY Y (t m) (t (m + 1))) := by
      unfold primeBinY
      exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        (Finset.Ico_disjoint_Ico_consecutive _ _ _)
    rw [hunion, Finset.sum_union hdisj]

lemma intervalIntegral_sum_partition_1978 {t : ℕ → ℝ} {g : ℝ → ℝ} (k : ℕ)
    (hcont : ∀ j < k, IntervalIntegrable g volume (t j) (t (j + 1))) :
    ∫ x in (t 0)..(t k), g x = ∑ j ∈ Finset.range k, ∫ x in (t j)..(t (j + 1)), g x := by
  have haux : ∀ m ≤ k,
      IntervalIntegrable g volume (t 0) (t m) ∧
        ∫ x in (t 0)..(t m), g x = ∑ j ∈ Finset.range m, ∫ x in (t j)..(t (j + 1)), g x := by
    intro m hm
    induction m with
    | zero => exact ⟨IntervalIntegrable.refl, by simp⟩
    | succ r ih =>
      rcases ih (Nat.le_of_succ_le hm) with ⟨hi_r, heq_r⟩
      have hstep := hcont r hm
      exact ⟨hi_r.trans hstep, by
        rw [Finset.sum_range_succ, ← heq_r, intervalIntegral.integral_add_adjacent_intervals hi_r hstep]⟩
  exact (haux k le_rfl).2

private lemma siftPrimes_filter_ge_eq {N d : ℕ} {Y a b : ℝ} (hYa : 3 ≤ Y ^ a) :
    (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)) =
      (primeBinY Y a b).filter (fun p => ¬ p ∣ N * d) := by
  ext p
  simp only [ChenCore.siftPrimes, primeBinY, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico,
    Nat.ceil_le, Nat.lt_ceil]
  constructor
  · rintro ⟨⟨hpb, hpp, _, hndvd⟩, hpa⟩
    exact ⟨⟨⟨hpa, hpb⟩, hpp⟩, hndvd⟩
  · rintro ⟨⟨⟨hpa, hpb⟩, hpp⟩, hndvd⟩
    have hp2 : 2 < p := by
      have : (2 : ℝ) < (p : ℝ) := by linarith
      exact_mod_cast this
    exact ⟨⟨hpb, hpp, hp2, hndvd⟩, hpa⟩

private lemma primeBinY_omitted_sum_le {N d : ℕ} {Y α a b : ℝ} {w : ℕ → ℝ}
    (hN : 2 ≤ N) (hd1 : 1 ≤ d) (hdN : d ≤ N) (hα : 0 < α) (ha : 0 < a)
    (hY : (N : ℝ) ^ α ≤ Y) (hYa : 3 ≤ (N : ℝ) ^ (α * a))
    (hw : ∀ p : ℕ, 3 ≤ p → w p ≤ (1 : ℝ) / ((p : ℝ) - 2)) :
    ∑ p ∈ (primeBinY Y a b).filter (fun p => p ∣ N * d), w p ≤
      (Nat.floor (2 / (α * a)) : ℝ) / ((N : ℝ) ^ (α * a) - 2) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_pow_le : (N : ℝ) ^ (α * a) ≤ Y ^ a := by
    rw [Real.rpow_mul hNpos.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hNpos.le _) hY ha.le
  set Bad := (primeBinY Y a b).filter (fun p => p ∣ N * d)
  set Dge := ((N * d).primeFactors).filter (fun p : ℕ => (N : ℝ) ^ (α * a) ≤ (p : ℝ))
  have hsub : Bad ⊆ Dge := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpb, hpdvd⟩
    rcases mem_primeBinY_iff.mp hpb with ⟨hpp, hlo, _⟩
    exact Finset.mem_filter.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpdvd, Nat.mul_ne_zero (by omega) (by omega)⟩,
        hN_pow_le.trans hlo⟩
  have hcard : Bad.card ≤ Nat.floor (2 / (α * a)) :=
    (Finset.card_le_card hsub).trans
      (card_primeFactors_ge_rpow_le_of_le hN hd1 hdN (mul_pos hα ha) le_rfl)
  calc ∑ p ∈ Bad, w p
      ≤ ∑ _p ∈ Bad, (1 : ℝ) / ((N : ℝ) ^ (α * a) - 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hlo : (N : ℝ) ^ (α * a) ≤ (p : ℝ) :=
          hN_pow_le.trans (mem_primeBinY_iff.mp (Finset.mem_filter.mp hp).1).2.1
        have hp3 : 3 ≤ p := by exact_mod_cast hYa.trans hlo
        exact (hw p hp3).trans (one_div_le_one_div_of_le (by linarith) (by linarith))
    _ = (Bad.card : ℝ) / ((N : ℝ) ^ (α * a) - 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ (Nat.floor (2 / (α * a)) : ℝ) / ((N : ℝ) ^ (α * a) - 2) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by linarith)

private lemma prime_weighted_sum_asymp_core {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a < b)
    {K : Set ℝ} (hK : IsCompact K) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (K ×ˢ Set.Icc a b))
    {w : ℕ → ℝ} (hw : ∀ p : ℕ, 3 ≤ p → (1 : ℝ) / (p : ℝ) ≤ w p ∧ w p ≤ (1 : ℝ) / ((p : ℝ) - 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d : ℕ, ∀ Y : ℝ, ∀ r ∈ K,
      N₀ ≤ N → 1 ≤ d → d ≤ N → (N : ℝ) ^ α ≤ Y →
      |(∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
          G r (Real.log (p : ℝ) / Real.log Y) * w p) -
        ∫ t in a..b, G r t / t| ≤ ε := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨4, le_rfl, fun _ _ _ _ hr => False.elim hr⟩
  have hcomp : IsCompact (K ×ˢ Set.Icc a b) := hK.prod isCompact_Icc
  obtain ⟨B₀, hB₀⟩ := hcomp.exists_bound_of_continuousOn hG
  set B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hG_bd : ∀ r ∈ K, ∀ x ∈ Set.Icc a b, |G r x| ≤ B := fun r hr x hx => by
    have h1 := hB₀ (r, x) ⟨hr, hx⟩
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  have huc : UniformContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (K ×ˢ Set.Icc a b) :=
    hcomp.uniformContinuousOn_of_continuous hG
  have hlog_ba_pos : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).mpr hab)
  set ε₁ : ℝ := ε / (6 * (Real.log (b / a) + 2))
  have hε₁ : 0 < ε₁ := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε₁ hε₁
  set M : ℕ := max 1 (Nat.ceil ((b - a) / δ) + 1)
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  set h : ℝ := (b - a) / (M : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) hM_posR
  have hh_lt_δ : h < δ := by
    have hMgt : (b - a) / δ < (M : ℝ) := by
      have h1 : Nat.ceil ((b - a) / δ) + 1 ≤ M := le_max_right _ _
      have h2 : (b - a) / δ ≤ (Nat.ceil ((b - a) / δ) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil ((b - a) / δ) : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast h1
      linarith
    have h4 : b - a < (M : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hMgt
    exact (div_lt_iff₀ hM_posR).mpr (by linarith)
  let t : ℕ → ℝ := fun j => a + (j : ℝ) * h
  have ht0 : t 0 = a := by simp [t]
  have htM : t M = b := by dsimp only [t, h]; field_simp [hM_posR.ne']; ring
  have ht_step : ∀ j : ℕ, t j ≤ t (j + 1) := fun j => by dsimp only [t]; push_cast; linarith
  have ht_mem : ∀ j : ℕ, j ≤ M → t j ∈ Set.Icc a b := fun j hj => by
    have hjR : (j : ℝ) ≤ (M : ℝ) := by exact_mod_cast hj
    exact ⟨by dsimp only [t]; nlinarith, by rw [← htM]; dsimp only [t]; nlinarith⟩
  have ht_ge_a : ∀ j : ℕ, a ≤ t j := fun j => by dsimp only [t]; exact le_add_of_nonneg_right (by positivity)
  set η_bin : ℝ := min (1 / 2) (ε / (6 * (M : ℝ) * B))
  have hη_bin : 0 < η_bin := lt_min (by norm_num) (by positivity)
  have hαa : 0 < α * a := mul_pos hα ha
  set N_na : ℕ := max 4 (Nat.ceil ((3 : ℝ) ^ ((α * a)⁻¹)))
  set N_log : ℕ := Nat.ceil (Real.exp (4 * (ChenMertens.mertensC + 1) / (α * a * η_bin) + 1))
  set N_pow1 : ℕ := Nat.ceil ((4 / η_bin + 3) ^ ((α * a)⁻¹))
  set N_omit : ℕ := Nat.ceil ((3 * B * ((Nat.floor (2 / (α * a)) : ℝ) + 1) / ε + 3) ^ ((α * a)⁻¹))
  set N₀ : ℕ := max N_na (max N_log (max N_pow1 N_omit))
  refine ⟨N₀, le_trans (le_max_left 4 _) (le_max_left _ _), fun N d Y r hr hN hd1 hdN hY => ?_⟩
  have hN4 : 4 ≤ N := (le_max_left 4 _).trans ((le_max_left _ _).trans hN)
  have hN2 : 2 ≤ N := by omega
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hY_gt1 : 1 < Y := lt_of_lt_of_le (Real.one_lt_rpow hN_gt1 hα) hY
  have hlogY_ge : α * Real.log (N : ℝ) ≤ Real.log Y := by
    calc α * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ α) := (Real.log_rpow hN_pos α).symm
      _ ≤ Real.log Y := Real.log_le_log (Real.rpow_pos_of_pos hN_pos α) hY
  have hlogY : 0 < Real.log Y := lt_of_lt_of_le (mul_pos hα hlogN) hlogY_ge
  have hNαa3 : 3 ≤ (N : ℝ) ^ (α * a) := by
    have h1 : (3 : ℝ) ^ ((α * a)⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hN))
    calc (3 : ℝ) = ((3 : ℝ) ^ ((α * a)⁻¹)) ^ (α * a) := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hαa.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ (α * a) := Real.rpow_le_rpow (by positivity) h1 hαa.le
  have hYa_ge_Nαa : (N : ℝ) ^ (α * a) ≤ Y ^ a := by
    rw [Real.rpow_mul hN_pos.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hN_pos.le _) hY ha.le
  have hYa3 : 3 ≤ Y ^ a := hNαa3.trans hYa_ge_Nαa
  have hbin_err : 2 * (ChenMertens.mertensC + 1) / (a * Real.log Y) + 2 / (Y ^ a - 2) ≤ η_bin := by
    have hterm1 : 2 * (ChenMertens.mertensC + 1) / (a * Real.log Y) ≤ η_bin / 2 := by
      have hNge : Real.exp (4 * (ChenMertens.mertensC + 1) / (α * a * η_bin) + 1) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hN))
      have hlog_ge : 4 * (ChenMertens.mertensC + 1) / (α * a * η_bin) + 1 ≤ Real.log (N : ℝ) := by
        calc _ = Real.log (Real.exp _) := (Real.log_exp _).symm
          _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hNge
      have haY_ge : α * a * Real.log (N : ℝ) ≤ a * Real.log Y := by nlinarith
      rw [div_le_iff₀ (mul_pos ha hlogY)]
      have h1 : 4 * (ChenMertens.mertensC + 1) / (α * a * η_bin) * (α * a * (η_bin / 2)) =
          2 * (ChenMertens.mertensC + 1) := by field_simp [hα.ne', ha.ne', hη_bin.ne']; ring
      have hpos : 0 < α * a * (η_bin / 2) := by positivity
      nlinarith
    have hterm2 : 2 / (Y ^ a - 2) ≤ η_bin / 2 := by
      have hbase_pos : 0 < 4 / η_bin + 3 := by positivity
      have hNge : (4 / η_bin + 3) ^ ((α * a)⁻¹) ≤ (N : ℝ) := by
        have hle : N_pow1 ≤ N :=
          (le_max_left N_pow1 N_omit).trans
            ((le_max_right N_log (max N_pow1 N_omit)).trans ((le_max_right N_na _).trans hN))
        exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
      have hYa_ge : 4 / η_bin + 3 ≤ Y ^ a := by
        calc 4 / η_bin + 3 = ((4 / η_bin + 3) ^ ((α * a)⁻¹)) ^ (α * a) := by
              rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ hαa.ne', Real.rpow_one]
          _ ≤ (N : ℝ) ^ (α * a) := Real.rpow_le_rpow (by positivity) hNge hαa.le
          _ ≤ Y ^ a := hYa_ge_Nαa
      rw [div_le_iff₀ (by linarith)]
      have h1 : (4 / η_bin) * (η_bin / 2) = 2 := by field_simp [hη_bin.ne']; ring
      nlinarith
    linarith
  have hη_le_half : η_bin ≤ 1 / 2 := min_le_left _ _
  have hη_le_eps : η_bin ≤ ε / (6 * (M : ℝ) * B) := min_le_right _ _
  have hosc : ∀ j < M, ∀ x ∈ Set.Icc (t j) (t (j + 1)), |G r x - G r (t j)| ≤ ε₁ := by
    intro j hj x hx
    have htj_mem : t j ∈ Set.Icc a b := ht_mem j (Nat.le_of_lt hj)
    have htj1_mem : t (j + 1) ∈ Set.Icc a b := ht_mem (j + 1) hj
    have hx_mem : x ∈ Set.Icc a b := ⟨htj_mem.1.trans hx.1, hx.2.trans htj1_mem.2⟩
    have hdist : dist (r, x) (r, t j) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr hx.1)]
      have hsub : t (j + 1) - t j = h := by dsimp only [t]; push_cast; ring
      linarith [hx.2]
    exact (Real.dist_eq _ _ ▸ hδ (r, x) ⟨hr, hx_mem⟩ (r, t j) ⟨hr, htj_mem⟩ hdist).le
  set R : ℝ := ∑ j ∈ Finset.range M, G r (t j) * Real.log (t (j + 1) / t j)
  set S_mid : ℝ := ∑ j ∈ Finset.range M,
    G r (t j) * ∑ p ∈ primeBinY Y (t j) (t (j + 1)), w p
  have hInt_err : |(∫ x in a..b, G r x / x) - R| ≤ ε / 6 := by
    have hG_cont_x : ContinuousOn (fun x : ℝ => G r x / x) (Set.Icc a b) := by
      have h1 : ContinuousOn (fun x : ℝ => G r x) (Set.Icc a b) :=
        hG.comp (continuousOn_const.prodMk continuousOn_id) fun x hx => ⟨hr, hx⟩
      exact h1.div continuousOn_id fun x hx => (lt_of_lt_of_le ha hx.1).ne'
    have hpart := intervalIntegral_sum_partition_1978 (t := t) (g := fun x : ℝ => G r x / x) M
      (fun j hj => by
        refine (hG_cont_x.mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le (ht_step j)]
        exact Set.Icc_subset_Icc (ht_mem j (Nat.le_of_lt hj)).1 (ht_mem (j + 1) hj).2)
    rw [ht0, htM] at hpart
    rw [hpart]
    dsimp only [R]
    rw [← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range M,
            ((∫ x in (t j)..(t (j + 1)), G r x / x) - G r (t j) * Real.log (t (j + 1) / t j))|
        ≤ ∑ j ∈ Finset.range M,
            |(∫ x in (t j)..(t (j + 1)), G r x / x) - G r (t j) * Real.log (t (j + 1) / t j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range M, ε₁ * Real.log (t (j + 1) / t j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjM : j < M := Finset.mem_range.mp hj
          have htj_pos : 0 < t j := lt_of_lt_of_le ha (ht_ge_a j)
          have hlog_int := integral_one_div_eq_log_div_1978 htj_pos (ht_step j)
          have hconst_int : G r (t j) * Real.log (t (j + 1) / t j) =
              ∫ x in (t j)..(t (j + 1)), G r (t j) / x := by
            rw [← hlog_int, ← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun x _ => by ring
          have hi1 : IntervalIntegrable (fun x : ℝ => G r x / x) volume (t j) (t (j + 1)) := by
            refine (hG_cont_x.mono ?_).intervalIntegrable
            rw [Set.uIcc_of_le (ht_step j)]
            exact Set.Icc_subset_Icc (ht_mem j (Nat.le_of_lt hjM)).1 (ht_mem (j + 1) hjM).2
          have hi2 : IntervalIntegrable (fun x : ℝ => G r (t j) / x) volume (t j) (t (j + 1)) := by
            refine (continuousOn_const.div continuousOn_id fun x hx => ?_).intervalIntegrable
            rw [Set.uIcc_of_le (ht_step j)] at hx
            exact (lt_of_lt_of_le htj_pos hx.1).ne'
          have hi3 : IntervalIntegrable (fun x : ℝ => ε₁ * ((1 : ℝ) / x)) volume (t j) (t (j + 1)) := by
            refine (continuousOn_const.mul (continuousOn_const.div continuousOn_id fun x hx => ?_)).intervalIntegrable
            rw [Set.uIcc_of_le (ht_step j)] at hx
            exact (lt_of_lt_of_le htj_pos hx.1).ne'
          rw [hconst_int, ← intervalIntegral.integral_sub hi1 hi2]
          calc |∫ x in (t j)..(t (j + 1)), (G r x / x - G r (t j) / x)|
              ≤ ∫ x in (t j)..(t (j + 1)), |G r x / x - G r (t j) / x| :=
                intervalIntegral.abs_integral_le_integral_abs (ht_step j)
            _ ≤ ∫ x in (t j)..(t (j + 1)), ε₁ * ((1 : ℝ) / x) := by
                refine intervalIntegral.integral_mono_on (ht_step j) (hi1.sub hi2).abs hi3 fun x hx => ?_
                have hx_pos : 0 < x := lt_of_lt_of_le htj_pos hx.1
                rw [← sub_div, abs_div, abs_of_pos hx_pos, mul_one_div]
                exact div_le_div_of_nonneg_right (hosc j hjM x hx) hx_pos.le
            _ = ε₁ * Real.log (t (j + 1) / t j) := by
                rw [intervalIntegral.integral_const_mul, hlog_int]
      _ = ε₁ * ∑ j ∈ Finset.range M, Real.log (t (j + 1) / t j) := (Finset.mul_sum _ _ _).symm
      _ = ε₁ * Real.log (b / a) := by
          congr 1
          have hlog_sum : ∀ k : ℕ,
              ∑ j ∈ Finset.range k, Real.log (t (j + 1) / t j) = Real.log (t k / t 0) := by
            intro k
            induction k with
            | zero => simp
            | succ q ihq =>
              rw [Finset.sum_range_succ, ihq]
              have h0 : 0 < t 0 := lt_of_lt_of_le ha (ht_ge_a 0)
              have hq : 0 < t q := lt_of_lt_of_le ha (ht_ge_a q)
              have hq1 : 0 < t (q + 1) := lt_of_lt_of_le ha (ht_ge_a (q + 1))
              rw [← Real.log_mul (div_pos hq h0).ne' (div_pos hq1 hq).ne']
              congr 1; field_simp [h0.ne', hq.ne']
          rw [hlog_sum M, ht0, htM]
      _ ≤ ε / 6 := by
          dsimp only [ε₁]
          have h1 : Real.log (b / a) ≤ Real.log (b / a) + 2 := by linarith
          have h2 : ε / (6 * (Real.log (b / a) + 2)) * Real.log (b / a) ≤
              ε / (6 * (Real.log (b / a) + 2)) * (Real.log (b / a) + 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          refine h2.trans_eq ?_
          field_simp [show (Real.log (b / a) + 2) ≠ 0 by linarith]
  have hDisc_osc :
      |(∑ p ∈ primeBinY Y a b, G r (Real.log (p : ℝ) / Real.log Y) * w p) - S_mid| ≤ ε / 6 := by
    have hpart := primeBinY_sum_partition hY_gt1 ht_step
      (fun p => G r (Real.log (p : ℝ) / Real.log Y) * w p) M
    rw [ht0, htM] at hpart
    rw [hpart]
    dsimp only [S_mid]
    rw [← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range M,
            ((∑ p ∈ primeBinY Y (t j) (t (j + 1)), G r (Real.log (p : ℝ) / Real.log Y) * w p) -
              G r (t j) * ∑ p ∈ primeBinY Y (t j) (t (j + 1)), w p)|
        ≤ ∑ j ∈ Finset.range M,
            |(∑ p ∈ primeBinY Y (t j) (t (j + 1)), G r (Real.log (p : ℝ) / Real.log Y) * w p) -
              G r (t j) * ∑ p ∈ primeBinY Y (t j) (t (j + 1)), w p| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range M, ε₁ * ∑ p ∈ primeBinY Y (t j) (t (j + 1)), w p := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjM : j < M := Finset.mem_range.mp hj
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          have hp3 : 3 ≤ p := by
            have hlo := (mem_primeBinY_iff.mp hp).2.1
            have hpow : Y ^ a ≤ Y ^ t j := Real.rpow_le_rpow_of_exponent_le hY_gt1.le (ht_ge_a j)
            exact_mod_cast (hYa3.trans (hpow.trans hlo))
          have hw_pos : 0 < w p := lt_of_lt_of_le (by positivity) (hw p hp3).1
          have hlogp := log_div_log_mem_Ico_of_mem_primeBinY hY_gt1 hp
          have hsub : G r (Real.log (p : ℝ) / Real.log Y) * w p - G r (t j) * w p =
              (G r (Real.log (p : ℝ) / Real.log Y) - G r (t j)) * w p := by ring
          rw [hsub, abs_mul, abs_of_pos hw_pos]
          exact mul_le_mul_of_nonneg_right (hosc j hjM _ ⟨hlogp.1, hlogp.2.le⟩) hw_pos.le
      _ = ε₁ * ∑ p ∈ primeBinY Y a b, w p := by
          rw [← Finset.mul_sum, ← primeBinY_sum_partition hY_gt1 ht_step w M, ht0, htM]
      _ ≤ ε₁ * (Real.log (b / a) + 2) := by
          have hbd := primeBinY_weight_sub_log_bound hY_gt1 ha hab.le hYa3 hw
          have hle := (abs_le.mp hbd).2
          exact mul_le_mul_of_nonneg_left (by linarith) hε₁.le
      _ = ε / 6 := by
          dsimp only [ε₁]
          field_simp [show (Real.log (b / a) + 2) ≠ 0 by linarith]
  have hMid_err : |S_mid - R| ≤ ε / 6 := by
    dsimp only [S_mid, R]
    rw [← Finset.sum_sub_distrib]
    calc |∑ j ∈ Finset.range M,
            ((G r (t j) * ∑ p ∈ primeBinY Y (t j) (t (j + 1)), w p) -
              G r (t j) * Real.log (t (j + 1) / t j))|
        ≤ ∑ j ∈ Finset.range M,
            |(G r (t j) * ∑ p ∈ primeBinY Y (t j) (t (j + 1)), w p) -
              G r (t j) * Real.log (t (j + 1) / t j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range M, B * η_bin := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hjM : j < M := Finset.mem_range.mp hj
          have htj_pos : 0 < t j := lt_of_lt_of_le ha (ht_ge_a j)
          have hYtj : 3 ≤ Y ^ t j := hYa3.trans (Real.rpow_le_rpow_of_exponent_le hY_gt1.le (ht_ge_a j))
          have hbd := primeBinY_weight_sub_log_bound hY_gt1 htj_pos (ht_step j) hYtj hw
          have hmono1 : 2 * (ChenMertens.mertensC + 1) / (t j * Real.log Y) ≤
              2 * (ChenMertens.mertensC + 1) / (a * Real.log Y) :=
            div_le_div_of_nonneg_left (by linarith [ChenMertens.mertensC_pos]) (mul_pos ha hlogY)
              (mul_le_mul_of_nonneg_right (ht_ge_a j) hlogY.le)
          have hmono2 : 2 / (Y ^ t j - 2) ≤ 2 / (Y ^ a - 2) :=
            div_le_div_of_nonneg_left (by norm_num) (by linarith)
              (by linarith [Real.rpow_le_rpow_of_exponent_le hY_gt1.le (ht_ge_a j)])
          rw [← mul_sub, abs_mul]
          exact mul_le_mul (hG_bd r hr (t j) (ht_mem j (Nat.le_of_lt hjM)))
            (hbd.trans (by linarith)) (abs_nonneg _) hB_pos.le
      _ = (M : ℝ) * (B * η_bin) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ε / 6 := by
          have h1 : (M : ℝ) * (B * η_bin) ≤ (M : ℝ) * (B * (ε / (6 * (M : ℝ) * B))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hη_le_eps hB_pos.le) hM_posR.le
          refine h1.trans_eq ?_
          field_simp [hM_posR.ne', hB_pos.ne']
  have hFull_err :
      |(∑ p ∈ primeBinY Y a b, G r (Real.log (p : ℝ) / Real.log Y) * w p) -
          ∫ x in a..b, G r x / x| ≤ ε / 2 := by
    have hsplit : (∑ p ∈ primeBinY Y a b, G r (Real.log (p : ℝ) / Real.log Y) * w p) -
        (∫ x in a..b, G r x / x) =
        ((∑ p ∈ primeBinY Y a b, G r (Real.log (p : ℝ) / Real.log Y) * w p) - S_mid) +
        (S_mid - R) - ((∫ x in a..b, G r x / x) - R) := by ring
    rw [hsplit]
    have ht1 : |(((∑ p ∈ primeBinY Y a b, G r (Real.log (p : ℝ) / Real.log Y) * w p) - S_mid) +
        (S_mid - R)) - ((∫ x in a..b, G r x / x) - R)| ≤
        |((∑ p ∈ primeBinY Y a b, G r (Real.log (p : ℝ) / Real.log Y) * w p) - S_mid) + (S_mid - R)| +
        |(∫ x in a..b, G r x / x) - R| := by
      have h := abs_add_le
        (((∑ p ∈ primeBinY Y a b, G r (Real.log (p : ℝ) / Real.log Y) * w p) - S_mid) + (S_mid - R))
        (-((∫ x in a..b, G r x / x) - R))
      rwa [← sub_eq_add_neg, abs_neg] at h
    have ht2 := abs_add_le
      ((∑ p ∈ primeBinY Y a b, G r (Real.log (p : ℝ) / Real.log Y) * w p) - S_mid) (S_mid - R)
    linarith
  rw [siftPrimes_filter_ge_eq hYa3]
  set Good := (primeBinY Y a b).filter (fun p => ¬ p ∣ N * d)
  set Bad := (primeBinY Y a b).filter (fun p => p ∣ N * d)
  have hOmit_err :
      |(∑ p ∈ primeBinY Y a b, G r (Real.log (p : ℝ) / Real.log Y) * w p) -
        (∑ p ∈ Good, G r (Real.log (p : ℝ) / Real.log Y) * w p)| ≤ ε / 2 := by
    have hunion : primeBinY Y a b = Good ∪ Bad := by
      ext p; simp only [Good, Bad, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Good, Bad, Finset.mem_filter] at h1 h2; tauto
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    calc |∑ p ∈ Bad, G r (Real.log (p : ℝ) / Real.log Y) * w p|
        ≤ ∑ p ∈ Bad, |G r (Real.log (p : ℝ) / Real.log Y) * w p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Bad, B * w p := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpb := (Finset.mem_filter.mp hp).1
          have hp3 : 3 ≤ p := by exact_mod_cast hYa3.trans (mem_primeBinY_iff.mp hpb).2.1
          have hw_pos : 0 < w p := lt_of_lt_of_le (by positivity) (hw p hp3).1
          have hlogp := log_div_log_mem_Ico_of_mem_primeBinY hY_gt1 hpb
          rw [abs_mul, abs_of_pos hw_pos]
          exact mul_le_mul_of_nonneg_right (hG_bd r hr _ ⟨hlogp.1, hlogp.2.le⟩) hw_pos.le
      _ = B * ∑ p ∈ Bad, w p := (Finset.mul_sum _ _ _).symm
      _ ≤ B * ((Nat.floor (2 / (α * a)) : ℝ) / ((N : ℝ) ^ (α * a) - 2)) :=
          mul_le_mul_of_nonneg_left
            (primeBinY_omitted_sum_le hN2 hd1 hdN hα ha hY hNαa3 fun p hp3 => (hw p hp3).2) hB_pos.le
      _ ≤ B * (((Nat.floor (2 / (α * a)) : ℝ) + 1) / ((N : ℝ) ^ (α * a) - 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by linarith)) hB_pos.le
      _ ≤ ε / 2 := by
          set C_om : ℝ := (Nat.floor (2 / (α * a)) : ℝ) + 1
          have hbase_pos : 0 < 3 * B * C_om / ε + 3 := by positivity
          have hNge : (3 * B * C_om / ε + 3) ^ ((α * a)⁻¹) ≤ (N : ℝ) := by
            have hle : N_omit ≤ N :=
              (le_max_right N_pow1 N_omit).trans
                ((le_max_right N_log (max N_pow1 N_omit)).trans ((le_max_right N_na _).trans hN))
            exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
          have hNa_ge : 3 * B * C_om / ε + 3 ≤ (N : ℝ) ^ (α * a) := by
            calc 3 * B * C_om / ε + 3 = ((3 * B * C_om / ε + 3) ^ ((α * a)⁻¹)) ^ (α * a) := by
                  rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ hαa.ne', Real.rpow_one]
              _ ≤ (N : ℝ) ^ (α * a) := Real.rpow_le_rpow (by positivity) hNge hαa.le
          rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
          have h1 : (3 * B * C_om / ε) * (ε / 2) = (3 / 2) * (B * C_om) := by field_simp [hε.ne']
          nlinarith
  have hsub :
      (∑ p ∈ Good, G r (Real.log (p : ℝ) / Real.log Y) * w p) - (∫ x in a..b, G r x / x) =
      ((∑ p ∈ primeBinY Y a b, G r (Real.log (p : ℝ) / Real.log Y) * w p) - (∫ x in a..b, G r x / x)) -
      ((∑ p ∈ primeBinY Y a b, G r (Real.log (p : ℝ) / Real.log Y) * w p) -
        (∑ p ∈ Good, G r (Real.log (p : ℝ) / Real.log Y) * w p)) := by ring
  rw [hsub]
  have htri :
      |((∑ p ∈ primeBinY Y a b, G r (Real.log (p : ℝ) / Real.log Y) * w p) - (∫ x in a..b, G r x / x)) -
       ((∑ p ∈ primeBinY Y a b, G r (Real.log (p : ℝ) / Real.log Y) * w p) -
        (∑ p ∈ Good, G r (Real.log (p : ℝ) / Real.log Y) * w p))| ≤
      |(∑ p ∈ primeBinY Y a b, G r (Real.log (p : ℝ) / Real.log Y) * w p) - (∫ x in a..b, G r x / x)| +
      |(∑ p ∈ primeBinY Y a b, G r (Real.log (p : ℝ) / Real.log Y) * w p) -
        (∑ p ∈ Good, G r (Real.log (p : ℝ) / Real.log Y) * w p)| := by
    have h := abs_add_le
      ((∑ p ∈ primeBinY Y a b, G r (Real.log (p : ℝ) / Real.log Y) * w p) - (∫ x in a..b, G r x / x))
      (-((∑ p ∈ primeBinY Y a b, G r (Real.log (p : ℝ) / Real.log Y) * w p) -
        (∑ p ∈ Good, G r (Real.log (p : ℝ) / Real.log Y) * w p)))
    rwa [← sub_eq_add_neg, abs_neg] at h
  linarith

/-- Required Theorem 3a: Uniform 1D continuous weighted prime sum over `[Y^a, Y^b)` with `1/(p-2)`. -/
theorem prime_weighted_sum_asymp {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a < b) (_hb : b ≤ 1)
    {K : Set ℝ} (hK : IsCompact K) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (K ×ˢ Set.Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d : ℕ, ∀ Y : ℝ, ∀ r ∈ K,
      N₀ ≤ N → 1 ≤ d → d ≤ N → (N : ℝ) ^ α ≤ Y → Y ≤ (N : ℝ) →
      |(∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
          G r (Real.log (p : ℝ) / Real.log Y) / ((p : ℝ) - 2)) -
        ∫ t in a..b, G r t / t| ≤ ε := by
  have hw : ∀ p : ℕ, 3 ≤ p → (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / ((p : ℝ) - 2) ∧
      (1 : ℝ) / ((p : ℝ) - 2) ≤ (1 : ℝ) / ((p : ℝ) - 2) := fun p hp => by
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact ⟨one_div_le_one_div_of_le (by linarith) (by linarith), le_rfl⟩
  obtain ⟨N₀, hN₀4, hcore⟩ := prime_weighted_sum_asymp_core hα ha hab hK hG hw hε
  refine ⟨N₀, hN₀4, fun N d Y r hr hN hd1 hdN hY _ => ?_⟩
  simpa [div_eq_mul_inv] using hcore N d Y r hr hN hd1 hdN hY

/-- Required Theorem 3b: Uniform 1D continuous weighted prime sum over `[Y^a, Y^b)` with `1/p`. -/
theorem prime_weighted_sum_asymp_inv_p {α a b : ℝ} (hα : 0 < α) (ha : 0 < a) (hab : a < b) (_hb : b ≤ 1)
    {K : Set ℝ} (hK : IsCompact K) {G : ℝ → ℝ → ℝ}
    (hG : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) (K ×ˢ Set.Icc a b))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d : ℕ, ∀ Y : ℝ, ∀ r ∈ K,
      N₀ ≤ N → 1 ≤ d → d ≤ N → (N : ℝ) ^ α ≤ Y → Y ≤ (N : ℝ) →
      |(∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
          G r (Real.log (p : ℝ) / Real.log Y) / (p : ℝ)) -
        ∫ t in a..b, G r t / t| ≤ ε := by
  have hw : ∀ p : ℕ, 3 ≤ p → (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / (p : ℝ) ∧
      (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / ((p : ℝ) - 2) := fun p hp => by
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact ⟨le_rfl, one_div_le_one_div_of_le (by linarith) (by linarith)⟩
  obtain ⟨N₀, hN₀4, hcore⟩ := prime_weighted_sum_asymp_core hα ha hab hK hG hw hε
  refine ⟨N₀, hN₀4, fun N d Y r hr hN hd1 hdN hY _ => ?_⟩
  simpa [div_eq_mul_inv] using hcore N d Y r hr hN hd1 hdN hY

private lemma intervalIntegrable_antitone_div {a b M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : AntitoneOn f (Set.Icc a b)) (hbd : ∀ x ∈ Set.Icc a b, |f x| ≤ M) :
    IntervalIntegrable (fun x : ℝ => f x / x) volume a b := by
  have h1 : AntitoneOn (fun x : ℝ => (f x + M) / x) (Set.Icc a b) := by
    intro x hx y hy hxy
    have hfy_nn : 0 ≤ f y + M := by linarith [(abs_le.mp (hbd y hy)).1]
    have hfx_ge : f y + M ≤ f x + M := by linarith [hf hx hy hxy]
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
    exact div_le_div₀ (hfy_nn.trans hfx_ge) hfx_ge hx_pos hxy
  have h2 : AntitoneOn (fun x : ℝ => M / x) (Set.Icc a b) := by
    intro x hx y hy hxy
    have hM_nn : 0 ≤ M := (abs_nonneg (f a)).trans (hbd a ⟨le_rfl, hab⟩)
    exact div_le_div_of_nonneg_left hM_nn (lt_of_lt_of_le ha hx.1) hxy
  have hi1 : IntervalIntegrable (fun x : ℝ => (f x + M) / x) volume a b := by
    rw [← Set.uIcc_of_le hab] at h1
    exact h1.intervalIntegrable
  have hi2 : IntervalIntegrable (fun x : ℝ => M / x) volume a b := by
    rw [← Set.uIcc_of_le hab] at h2
    exact h2.intervalIntegrable
  exact (hi1.sub hi2).congr fun x _ => by ring

private lemma prime_weighted_sum_asymp_antitone_core {α a b M ε : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hab : a < b) (hM : 0 ≤ M) (hε : 0 < ε)
    {w : ℕ → ℝ} (hw : ∀ p : ℕ, 3 ≤ p → (1 : ℝ) / (p : ℝ) ≤ w p ∧ w p ≤ (1 : ℝ) / ((p : ℝ) - 2)) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d : ℕ, ∀ Y : ℝ, ∀ f : ℝ → ℝ,
      N₀ ≤ N → 1 ≤ d → d ≤ N → (N : ℝ) ^ α ≤ Y →
      AntitoneOn f (Set.Icc a b) → (∀ t ∈ Set.Icc a b, |f t| ≤ M) →
      |(∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
          f (Real.log (p : ℝ) / Real.log Y) * w p) -
        ∫ t in a..b, f t / t| ≤ ε := by
  set B : ℝ := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set L : ℕ := max 1 (Nat.ceil (12 * B * (b - a) / (a * ε)) + 1)
  have hL_pos : 0 < L := Nat.lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  set h : ℝ := (b - a) / (L : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) hL_posR
  let t : ℕ → ℝ := fun j => a + (j : ℝ) * h
  have ht0 : t 0 = a := by simp [t]
  have htL : t L = b := by dsimp only [t, h]; field_simp [hL_posR.ne']; ring
  have ht_step : ∀ j : ℕ, t j ≤ t (j + 1) := fun j => by dsimp only [t]; push_cast; linarith
  have ht_mem : ∀ j : ℕ, j ≤ L → t j ∈ Set.Icc a b := fun j hj => by
    have hjR : (j : ℝ) ≤ (L : ℝ) := by exact_mod_cast hj
    exact ⟨by dsimp only [t]; nlinarith, by rw [← htL]; dsimp only [t]; nlinarith⟩
  have ht_ge_a : ∀ j : ℕ, a ≤ t j := fun j => by dsimp only [t]; exact le_add_of_nonneg_right (by positivity)
  have hgap_bd : 2 * B * (h / a) ≤ ε / 6 := by
    have hLgt : 12 * B * (b - a) / (a * ε) < (L : ℝ) := by
      have h1 : Nat.ceil (12 * B * (b - a) / (a * ε)) + 1 ≤ L := le_max_right _ _
      have h2 := Nat.le_ceil (12 * B * (b - a) / (a * ε))
      have h3 : (Nat.ceil (12 * B * (b - a) / (a * ε)) : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : 12 * B * (b - a) < (L : ℝ) * (a * ε) := (div_lt_iff₀ (mul_pos ha hε)).mp hLgt
    dsimp only [h]
    rw [div_div, ← mul_div_assoc, div_le_div_iff₀ (mul_pos hL_posR ha) (by norm_num : (0 : ℝ) < 6)]
    linarith
  set η_bin : ℝ := ε / (6 * (L : ℝ) * B)
  have hη_bin : 0 < η_bin := by positivity
  have hαa : 0 < α * a := mul_pos hα ha
  set N_na : ℕ := max 4 (Nat.ceil ((3 : ℝ) ^ ((α * a)⁻¹)))
  set N_log : ℕ := Nat.ceil (Real.exp (4 * (ChenMertens.mertensC + 1) / (α * a * η_bin) + 1))
  set N_pow1 : ℕ := Nat.ceil ((4 / η_bin + 3) ^ ((α * a)⁻¹))
  set N_omit : ℕ := Nat.ceil ((3 * B * ((Nat.floor (2 / (α * a)) : ℝ) + 1) / ε + 3) ^ ((α * a)⁻¹))
  set N₀ : ℕ := max N_na (max N_log (max N_pow1 N_omit))
  refine ⟨N₀, le_trans (le_max_left 4 _) (le_max_left _ _), fun N d Y f hN hd1 hdN hY hf hbd => ?_⟩
  have hfB : ∀ x ∈ Set.Icc a b, |f x| ≤ B := fun x hx => (hbd x hx).trans (le_max_left M 1)
  have hN4 : 4 ≤ N := (le_max_left 4 _).trans ((le_max_left _ _).trans hN)
  have hN2 : 2 ≤ N := by omega
  have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos hN_gt1
  have hY_gt1 : 1 < Y := lt_of_lt_of_le (Real.one_lt_rpow hN_gt1 hα) hY
  have hlogY_ge : α * Real.log (N : ℝ) ≤ Real.log Y := by
    calc α * Real.log (N : ℝ) = Real.log ((N : ℝ) ^ α) := (Real.log_rpow hN_pos α).symm
      _ ≤ Real.log Y := Real.log_le_log (Real.rpow_pos_of_pos hN_pos α) hY
  have hlogY : 0 < Real.log Y := lt_of_lt_of_le (mul_pos hα hlogN) hlogY_ge
  have hNαa3 : 3 ≤ (N : ℝ) ^ (α * a) := by
    have h1 : (3 : ℝ) ^ ((α * a)⁻¹) ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans ((le_max_left _ _).trans hN))
    calc (3 : ℝ) = ((3 : ℝ) ^ ((α * a)⁻¹)) ^ (α * a) := by
          rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hαa.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ (α * a) := Real.rpow_le_rpow (by positivity) h1 hαa.le
  have hYa_ge_Nαa : (N : ℝ) ^ (α * a) ≤ Y ^ a := by
    rw [Real.rpow_mul hN_pos.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hN_pos.le _) hY ha.le
  have hYa3 : 3 ≤ Y ^ a := hNαa3.trans hYa_ge_Nαa
  have hbin_err : 2 * (ChenMertens.mertensC + 1) / (a * Real.log Y) + 2 / (Y ^ a - 2) ≤ η_bin := by
    have hterm1 : 2 * (ChenMertens.mertensC + 1) / (a * Real.log Y) ≤ η_bin / 2 := by
      have hNge : Real.exp (4 * (ChenMertens.mertensC + 1) / (α * a * η_bin) + 1) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hN))
      have hlog_ge : 4 * (ChenMertens.mertensC + 1) / (α * a * η_bin) + 1 ≤ Real.log (N : ℝ) := by
        calc _ = Real.log (Real.exp _) := (Real.log_exp _).symm
          _ ≤ Real.log (N : ℝ) := Real.log_le_log (Real.exp_pos _) hNge
      have haY_ge : α * a * Real.log (N : ℝ) ≤ a * Real.log Y := by nlinarith
      rw [div_le_iff₀ (mul_pos ha hlogY)]
      have h1 : 4 * (ChenMertens.mertensC + 1) / (α * a * η_bin) * (α * a * (η_bin / 2)) =
          2 * (ChenMertens.mertensC + 1) := by field_simp [hα.ne', ha.ne', hη_bin.ne']; ring
      have hpos : 0 < α * a * (η_bin / 2) := by positivity
      nlinarith
    have hterm2 : 2 / (Y ^ a - 2) ≤ η_bin / 2 := by
      have hbase_pos : 0 < 4 / η_bin + 3 := by positivity
      have hNge : (4 / η_bin + 3) ^ ((α * a)⁻¹) ≤ (N : ℝ) := by
        have hle : N_pow1 ≤ N :=
          (le_max_left N_pow1 N_omit).trans
            ((le_max_right N_log (max N_pow1 N_omit)).trans ((le_max_right N_na _).trans hN))
        exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
      have hYa_ge : 4 / η_bin + 3 ≤ Y ^ a := by
        calc 4 / η_bin + 3 = ((4 / η_bin + 3) ^ ((α * a)⁻¹)) ^ (α * a) := by
              rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ hαa.ne', Real.rpow_one]
          _ ≤ (N : ℝ) ^ (α * a) := Real.rpow_le_rpow (by positivity) hNge hαa.le
          _ ≤ Y ^ a := hYa_ge_Nαa
      rw [div_le_iff₀ (by linarith)]
      have h1 : (4 / η_bin) * (η_bin / 2) = 2 := by field_simp [hη_bin.ne']; ring
      nlinarith
    linarith
  set U : ℝ := ∑ j ∈ Finset.range L, f (t j) * Real.log (t (j + 1) / t j)
  set D : ℝ := ∑ j ∈ Finset.range L, f (t (j + 1)) * Real.log (t (j + 1) / t j)
  have hUD : 0 ≤ U - D ∧ U - D ≤ ε / 6 := by
    dsimp only [U, D]
    rw [← Finset.sum_sub_distrib]
    constructor
    · refine Finset.sum_nonneg fun j hj => ?_
      have hjL : j < L := Finset.mem_range.mp hj
      have htj_pos : 0 < t j := lt_of_lt_of_le ha (ht_ge_a j)
      have hlog_nn : 0 ≤ Real.log (t (j + 1) / t j) :=
        Real.log_nonneg ((one_le_div htj_pos).mpr (ht_step j))
      have hf_ge : f (t (j + 1)) ≤ f (t j) := hf (ht_mem j (Nat.le_of_lt hjL)) (ht_mem (j + 1) hjL) (ht_step j)
      have heq : f (t j) * Real.log (t (j + 1) / t j) - f (t (j + 1)) * Real.log (t (j + 1) / t j) =
          (f (t j) - f (t (j + 1))) * Real.log (t (j + 1) / t j) := by ring
      rw [heq]; exact mul_nonneg (by linarith) hlog_nn
    · calc ∑ j ∈ Finset.range L,
              (f (t j) * Real.log (t (j + 1) / t j) - f (t (j + 1)) * Real.log (t (j + 1) / t j))
          ≤ ∑ j ∈ Finset.range L, (f (t j) - f (t (j + 1))) * (h / a) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hjL : j < L := Finset.mem_range.mp hj
            have htj_pos : 0 < t j := lt_of_lt_of_le ha (ht_ge_a j)
            have hf_ge : f (t (j + 1)) ≤ f (t j) := hf (ht_mem j (Nat.le_of_lt hjL)) (ht_mem (j + 1) hjL) (ht_step j)
            have hlog_le : Real.log (t (j + 1) / t j) ≤ h / a := by
              have h1 := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le htj_pos (ht_step j)) htj_pos)
              have h2 : t (j + 1) / t j - 1 = h / t j := by
                have hdiff : t (j + 1) - t j = h := by dsimp only [t]; push_cast; ring
                field_simp [htj_pos.ne']; linarith
              have h3 : h / t j ≤ h / a := div_le_div_of_nonneg_left hh_pos.le ha (ht_ge_a j)
              linarith
            have heq : f (t j) * Real.log (t (j + 1) / t j) - f (t (j + 1)) * Real.log (t (j + 1) / t j) =
                (f (t j) - f (t (j + 1))) * Real.log (t (j + 1) / t j) := by ring
            rw [heq]; exact mul_le_mul_of_nonneg_left hlog_le (by linarith)
        _ = (∑ j ∈ Finset.range L, (f (t j) - f (t (j + 1)))) * (h / a) := (Finset.sum_mul _ _ _).symm
        _ = (f a - f b) * (h / a) := by
            rw [Finset.sum_range_sub' (fun j => f (t j)) L, ht0, htL]
        _ ≤ (2 * B) * (h / a) := by
            have hfa := (abs_le.mp (hfB a ⟨le_rfl, hab.le⟩)).2
            have hfb := (abs_le.mp (hfB b ⟨hab.le, le_rfl⟩)).1
            exact mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hh_pos.le ha.le)
        _ ≤ ε / 6 := hgap_bd
  have hI_bounds : D ≤ (∫ x in a..b, f x / x) ∧ (∫ x in a..b, f x / x) ≤ U := by
    have hpart := intervalIntegral_sum_partition_1978 (t := t) (g := fun x : ℝ => f x / x) L
      (fun j hj => by
        have hsub : Set.Icc (t j) (t (j + 1)) ⊆ Set.Icc a b :=
          Set.Icc_subset_Icc (ht_mem j (Nat.le_of_lt hj)).1 (ht_mem (j + 1) hj).2
        exact intervalIntegrable_antitone_div (lt_of_lt_of_le ha (ht_ge_a j)) (ht_step j)
          (hf.mono hsub) (fun x hx => hbd x (hsub hx)))
    rw [ht0, htL] at hpart
    rw [hpart]
    constructor
    · refine Finset.sum_le_sum fun j hj => ?_
      have hjL : j < L := Finset.mem_range.mp hj
      have htj_pos : 0 < t j := lt_of_lt_of_le ha (ht_ge_a j)
      have hsub : Set.Icc (t j) (t (j + 1)) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (ht_mem j (Nat.le_of_lt hjL)).1 (ht_mem (j + 1) hjL).2
      have hi1 : IntervalIntegrable (fun x : ℝ => f (t (j + 1)) * ((1 : ℝ) / x)) volume (t j) (t (j + 1)) := by
        refine (continuousOn_const.mul (continuousOn_const.div continuousOn_id fun x hx => ?_)).intervalIntegrable
        rw [Set.uIcc_of_le (ht_step j)] at hx; exact (lt_of_lt_of_le htj_pos hx.1).ne'
      have hi2 := intervalIntegrable_antitone_div htj_pos (ht_step j) (hf.mono hsub) (fun x hx => hbd x (hsub hx))
      have hle : ∫ x in (t j)..(t (j + 1)), f (t (j + 1)) * ((1 : ℝ) / x) ≤
          ∫ x in (t j)..(t (j + 1)), f x / x :=
        intervalIntegral.integral_mono_on (ht_step j) hi1 hi2 fun x hx => by
          have hx_pos : 0 < x := lt_of_lt_of_le htj_pos hx.1
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (hf (hsub hx) (ht_mem (j + 1) hjL) hx.2) hx_pos.le
      rwa [intervalIntegral.integral_const_mul, integral_one_div_eq_log_div_1978 htj_pos (ht_step j)] at hle
    · refine Finset.sum_le_sum fun j hj => ?_
      have hjL : j < L := Finset.mem_range.mp hj
      have htj_pos : 0 < t j := lt_of_lt_of_le ha (ht_ge_a j)
      have hsub : Set.Icc (t j) (t (j + 1)) ⊆ Set.Icc a b :=
        Set.Icc_subset_Icc (ht_mem j (Nat.le_of_lt hjL)).1 (ht_mem (j + 1) hjL).2
      have hi1 := intervalIntegrable_antitone_div htj_pos (ht_step j) (hf.mono hsub) (fun x hx => hbd x (hsub hx))
      have hi2 : IntervalIntegrable (fun x : ℝ => f (t j) * ((1 : ℝ) / x)) volume (t j) (t (j + 1)) := by
        refine (continuousOn_const.mul (continuousOn_const.div continuousOn_id fun x hx => ?_)).intervalIntegrable
        rw [Set.uIcc_of_le (ht_step j)] at hx; exact (lt_of_lt_of_le htj_pos hx.1).ne'
      have hle : ∫ x in (t j)..(t (j + 1)), f x / x ≤
          ∫ x in (t j)..(t (j + 1)), f (t j) * ((1 : ℝ) / x) :=
        intervalIntegral.integral_mono_on (ht_step j) hi1 hi2 fun x hx => by
          have hx_pos : 0 < x := lt_of_lt_of_le htj_pos hx.1
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (hf (ht_mem j (Nat.le_of_lt hjL)) (hsub hx) hx.1) hx_pos.le
      rwa [intervalIntegral.integral_const_mul, integral_one_div_eq_log_div_1978 htj_pos (ht_step j)] at hle
  set S_full : ℝ := ∑ p ∈ primeBinY Y a b, f (Real.log (p : ℝ) / Real.log Y) * w p
  have hS_bounds : D - ε / 6 ≤ S_full ∧ S_full ≤ U + ε / 6 := by
    have hpart := primeBinY_sum_partition hY_gt1 ht_step (fun p => f (Real.log (p : ℝ) / Real.log Y) * w p) L
    rw [ht0, htL] at hpart
    have hbin_close : ∀ j < L,
        |(∑ p ∈ primeBinY Y (t j) (t (j + 1)), w p) - Real.log (t (j + 1) / t j)| ≤ η_bin := by
      intro j _
      have htj_pos : 0 < t j := lt_of_lt_of_le ha (ht_ge_a j)
      have hYtj : 3 ≤ Y ^ t j := hYa3.trans (Real.rpow_le_rpow_of_exponent_le hY_gt1.le (ht_ge_a j))
      have hbd_j := primeBinY_weight_sub_log_bound hY_gt1 htj_pos (ht_step j) hYtj hw
      have h1 : 2 * (ChenMertens.mertensC + 1) / (t j * Real.log Y) ≤
          2 * (ChenMertens.mertensC + 1) / (a * Real.log Y) :=
        div_le_div_of_nonneg_left (by linarith [ChenMertens.mertensC_pos]) (mul_pos ha hlogY)
          (mul_le_mul_of_nonneg_right (ht_ge_a j) hlogY.le)
      have h2 : 2 / (Y ^ t j - 2) ≤ 2 / (Y ^ a - 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith)
          (by linarith [Real.rpow_le_rpow_of_exponent_le hY_gt1.le (ht_ge_a j)])
      exact hbd_j.trans (by linarith)
    have hLBη : (L : ℝ) * (B * η_bin) = ε / 6 := by
      dsimp only [η_bin]; field_simp [hL_posR.ne', hB_pos.ne']
    constructor
    · have h1 : ∑ j ∈ Finset.range L, (f (t (j + 1)) * Real.log (t (j + 1) / t j) - B * η_bin) ≤ S_full := by
        dsimp only [S_full]; rw [hpart]
        refine Finset.sum_le_sum fun j hj => ?_
        have hjL : j < L := Finset.mem_range.mp hj
        have hstep1 : f (t (j + 1)) * ∑ p ∈ primeBinY Y (t j) (t (j + 1)), w p ≤
            ∑ p ∈ primeBinY Y (t j) (t (j + 1)), f (Real.log (p : ℝ) / Real.log Y) * w p := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p hp => ?_
          have hp3 : 3 ≤ p := by
            have hlo := (mem_primeBinY_iff.mp hp).2.1
            have hpow : Y ^ a ≤ Y ^ t j := Real.rpow_le_rpow_of_exponent_le hY_gt1.le (ht_ge_a j)
            exact_mod_cast (hYa3.trans (hpow.trans hlo))
          have hw_pos : 0 < w p := lt_of_lt_of_le (by positivity) (hw p hp3).1
          have hlogp := log_div_log_mem_Ico_of_mem_primeBinY hY_gt1 hp
          have hmem : Real.log (p : ℝ) / Real.log Y ∈ Set.Icc a b :=
            ⟨(ht_mem j (Nat.le_of_lt hjL)).1.trans hlogp.1, hlogp.2.le.trans (ht_mem (j + 1) hjL).2⟩
          exact mul_le_mul_of_nonneg_right (hf hmem (ht_mem (j + 1) hjL) hlogp.2.le) hw_pos.le
        have hstep2 : |f (t (j + 1)) * ((∑ p ∈ primeBinY Y (t j) (t (j + 1)), w p) -
            Real.log (t (j + 1) / t j))| ≤ B * η_bin := by
          rw [abs_mul]
          exact mul_le_mul (hfB _ (ht_mem (j + 1) hjL)) (hbin_close j hjL) (abs_nonneg _) hB_pos.le
        linarith [(abs_le.mp hstep2).1]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hLBη] at h1
      exact h1
    · have h1 : S_full ≤ ∑ j ∈ Finset.range L, (f (t j) * Real.log (t (j + 1) / t j) + B * η_bin) := by
        dsimp only [S_full]; rw [hpart]
        refine Finset.sum_le_sum fun j hj => ?_
        have hjL : j < L := Finset.mem_range.mp hj
        have hstep1 : ∑ p ∈ primeBinY Y (t j) (t (j + 1)), f (Real.log (p : ℝ) / Real.log Y) * w p ≤
            f (t j) * ∑ p ∈ primeBinY Y (t j) (t (j + 1)), w p := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun p hp => ?_
          have hp3 : 3 ≤ p := by
            have hlo := (mem_primeBinY_iff.mp hp).2.1
            have hpow : Y ^ a ≤ Y ^ t j := Real.rpow_le_rpow_of_exponent_le hY_gt1.le (ht_ge_a j)
            exact_mod_cast (hYa3.trans (hpow.trans hlo))
          have hw_pos : 0 < w p := lt_of_lt_of_le (by positivity) (hw p hp3).1
          have hlogp := log_div_log_mem_Ico_of_mem_primeBinY hY_gt1 hp
          have hmem : Real.log (p : ℝ) / Real.log Y ∈ Set.Icc a b :=
            ⟨(ht_mem j (Nat.le_of_lt hjL)).1.trans hlogp.1, hlogp.2.le.trans (ht_mem (j + 1) hjL).2⟩
          exact mul_le_mul_of_nonneg_right (hf (ht_mem j (Nat.le_of_lt hjL)) hmem hlogp.1) hw_pos.le
        have hstep2 : |f (t j) * ((∑ p ∈ primeBinY Y (t j) (t (j + 1)), w p) -
            Real.log (t (j + 1) / t j))| ≤ B * η_bin := by
          rw [abs_mul]
          exact mul_le_mul (hfB _ (ht_mem j (Nat.le_of_lt hjL))) (hbin_close j hjL) (abs_nonneg _) hB_pos.le
        linarith [(abs_le.mp hstep2).2]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hLBη] at h1
      exact h1
  have hFull_err : |S_full - ∫ x in a..b, f x / x| ≤ ε / 2 := by
    rw [abs_le]; constructor <;> linarith [hUD.2, hI_bounds.1, hI_bounds.2, hS_bounds.1, hS_bounds.2]
  rw [siftPrimes_filter_ge_eq hYa3]
  set Good := (primeBinY Y a b).filter (fun p => ¬ p ∣ N * d)
  set Bad := (primeBinY Y a b).filter (fun p => p ∣ N * d)
  have hOmit_err : |S_full - ∑ p ∈ Good, f (Real.log (p : ℝ) / Real.log Y) * w p| ≤ ε / 2 := by
    have hunion : primeBinY Y a b = Good ∪ Bad := by
      ext p; simp only [Good, Bad, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Good, Bad, Finset.mem_filter] at h1 h2; tauto
    dsimp only [S_full]
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    calc |∑ p ∈ Bad, f (Real.log (p : ℝ) / Real.log Y) * w p|
        ≤ ∑ p ∈ Bad, |f (Real.log (p : ℝ) / Real.log Y) * w p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p ∈ Bad, B * w p := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpb := (Finset.mem_filter.mp hp).1
          have hp3 : 3 ≤ p := by exact_mod_cast hYa3.trans (mem_primeBinY_iff.mp hpb).2.1
          have hw_pos : 0 < w p := lt_of_lt_of_le (by positivity) (hw p hp3).1
          have hlogp := log_div_log_mem_Ico_of_mem_primeBinY hY_gt1 hpb
          rw [abs_mul, abs_of_pos hw_pos]
          exact mul_le_mul_of_nonneg_right (hfB _ ⟨hlogp.1, hlogp.2.le⟩) hw_pos.le
      _ = B * ∑ p ∈ Bad, w p := (Finset.mul_sum _ _ _).symm
      _ ≤ B * ((Nat.floor (2 / (α * a)) : ℝ) / ((N : ℝ) ^ (α * a) - 2)) :=
          mul_le_mul_of_nonneg_left
            (primeBinY_omitted_sum_le hN2 hd1 hdN hα ha hY hNαa3 fun p hp3 => (hw p hp3).2) hB_pos.le
      _ ≤ B * (((Nat.floor (2 / (α * a)) : ℝ) + 1) / ((N : ℝ) ^ (α * a) - 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by linarith)) hB_pos.le
      _ ≤ ε / 2 := by
          set C_om : ℝ := (Nat.floor (2 / (α * a)) : ℝ) + 1
          have hbase_pos : 0 < 3 * B * C_om / ε + 3 := by positivity
          have hNge : (3 * B * C_om / ε + 3) ^ ((α * a)⁻¹) ≤ (N : ℝ) := by
            have hle : N_omit ≤ N :=
              (le_max_right N_pow1 N_omit).trans
                ((le_max_right N_log (max N_pow1 N_omit)).trans ((le_max_right N_na _).trans hN))
            exact (Nat.le_ceil _).trans (by exact_mod_cast hle)
          have hNa_ge : 3 * B * C_om / ε + 3 ≤ (N : ℝ) ^ (α * a) := by
            calc 3 * B * C_om / ε + 3 = ((3 * B * C_om / ε + 3) ^ ((α * a)⁻¹)) ^ (α * a) := by
                  rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ hαa.ne', Real.rpow_one]
              _ ≤ (N : ℝ) ^ (α * a) := Real.rpow_le_rpow (by positivity) hNge hαa.le
          rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
          have h1 : (3 * B * C_om / ε) * (ε / 2) = (3 / 2) * (B * C_om) := by field_simp [hε.ne']
          nlinarith
  have hsub : (∑ p ∈ Good, f (Real.log (p : ℝ) / Real.log Y) * w p) - (∫ x in a..b, f x / x) =
      (S_full - ∫ x in a..b, f x / x) - (S_full - ∑ p ∈ Good, f (Real.log (p : ℝ) / Real.log Y) * w p) := by ring
  rw [hsub]
  have htri : |(S_full - ∫ x in a..b, f x / x) - (S_full - ∑ p ∈ Good, f (Real.log (p : ℝ) / Real.log Y) * w p)| ≤
      |S_full - ∫ x in a..b, f x / x| + |S_full - ∑ p ∈ Good, f (Real.log (p : ℝ) / Real.log Y) * w p| := by
    have h := abs_add_le
      (S_full - ∫ x in a..b, f x / x) (-(S_full - ∑ p ∈ Good, f (Real.log (p : ℝ) / Real.log Y) * w p))
    rwa [← sub_eq_add_neg, abs_neg] at h
  linarith

/-- Required Theorem 3c: Uniform 1D prime-sum asymptotic for ANY antitone bounded `f` with `1/(p-2)`. -/
theorem prime_weighted_sum_asymp_antitone {α a b M ε : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hab : a < b) (_hb : b ≤ 1) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d : ℕ, ∀ Y : ℝ, ∀ f : ℝ → ℝ,
      N₀ ≤ N → 1 ≤ d → d ≤ N → (N : ℝ) ^ α ≤ Y → Y ≤ (N : ℝ) →
      AntitoneOn f (Set.Icc a b) → (∀ t ∈ Set.Icc a b, |f t| ≤ M) →
      |(∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
          f (Real.log (p : ℝ) / Real.log Y) / ((p : ℝ) - 2)) -
        ∫ t in a..b, f t / t| ≤ ε := by
  have hw : ∀ p : ℕ, 3 ≤ p → (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / ((p : ℝ) - 2) ∧
      (1 : ℝ) / ((p : ℝ) - 2) ≤ (1 : ℝ) / ((p : ℝ) - 2) := fun p hp => by
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact ⟨one_div_le_one_div_of_le (by linarith) (by linarith), le_rfl⟩
  obtain ⟨N₀, hN₀4, hcore⟩ := prime_weighted_sum_asymp_antitone_core hα ha hab hM hε hw
  refine ⟨N₀, hN₀4, fun N d Y f hN hd1 hdN hY _ hf hbd => ?_⟩
  simpa [div_eq_mul_inv] using hcore N d Y f hN hd1 hdN hY hf hbd

/-- Uniform 1D prime-sum asymptotic for ANY antitone bounded `f` with `1/p`. -/
theorem prime_weighted_sum_asymp_antitone_inv_p {α a b M ε : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hab : a < b) (_hb : b ≤ 1) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d : ℕ, ∀ Y : ℝ, ∀ f : ℝ → ℝ,
      N₀ ≤ N → 1 ≤ d → d ≤ N → (N : ℝ) ^ α ≤ Y → Y ≤ (N : ℝ) →
      AntitoneOn f (Set.Icc a b) → (∀ t ∈ Set.Icc a b, |f t| ≤ M) →
      |(∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
          f (Real.log (p : ℝ) / Real.log Y) / (p : ℝ)) -
        ∫ t in a..b, f t / t| ≤ ε := by
  have hw : ∀ p : ℕ, 3 ≤ p → (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / (p : ℝ) ∧
      (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / ((p : ℝ) - 2) := fun p hp => by
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    exact ⟨le_rfl, one_div_le_one_div_of_le (by linarith) (by linarith)⟩
  obtain ⟨N₀, hN₀4, hcore⟩ := prime_weighted_sum_asymp_antitone_core hα ha hab hM hε hw
  refine ⟨N₀, hN₀4, fun N d Y f hN hd1 hdN hY _ hf hbd => ?_⟩
  simpa [div_eq_mul_inv] using hcore N d Y f hN hd1 hdN hY hf hbd

/-- One-sided upper form of `prime_weighted_sum_asymp_antitone`. -/
theorem prime_sum_antitone_upper {α a b M ε : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d : ℕ, ∀ Y : ℝ, ∀ f : ℝ → ℝ,
      N₀ ≤ N → 1 ≤ d → d ≤ N → (N : ℝ) ^ α ≤ Y → Y ≤ (N : ℝ) →
      AntitoneOn f (Set.Icc a b) → (∀ t ∈ Set.Icc a b, |f t| ≤ M) →
      (∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
          f (Real.log (p : ℝ) / Real.log Y) / ((p : ℝ) - 2)) ≤
        (∫ t in a..b, f t / t) + ε := by
  obtain ⟨N₀, hN₀4, h⟩ := prime_weighted_sum_asymp_antitone hα ha hab hb hM hε
  refine ⟨N₀, hN₀4, fun N d Y f hN hd1 hdN hY hYN hf hbd => ?_⟩
  linarith [(abs_le.mp (h N d Y f hN hd1 hdN hY hYN hf hbd)).2]

/-- One-sided lower form of `prime_weighted_sum_asymp_antitone`. -/
theorem prime_sum_antitone_lower {α a b M ε : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d : ℕ, ∀ Y : ℝ, ∀ f : ℝ → ℝ,
      N₀ ≤ N → 1 ≤ d → d ≤ N → (N : ℝ) ^ α ≤ Y → Y ≤ (N : ℝ) →
      AntitoneOn f (Set.Icc a b) → (∀ t ∈ Set.Icc a b, |f t| ≤ M) →
      (∫ t in a..b, f t / t) - ε ≤
        (∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
          f (Real.log (p : ℝ) / Real.log Y) / ((p : ℝ) - 2)) := by
  obtain ⟨N₀, hN₀4, h⟩ := prime_weighted_sum_asymp_antitone hα ha hab hb hM hε
  refine ⟨N₀, hN₀4, fun N d Y f hN hd1 hdN hY hYN hf hbd => ?_⟩
  linarith [(abs_le.mp (h N d Y f hN hd1 hdN hY hYN hf hbd)).1]

/-- Uniform 1D prime-sum asymptotic for ANY monotone bounded `f` with `1/(p-2)`. -/
theorem prime_weighted_sum_asymp_monotone {α a b M ε : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d : ℕ, ∀ Y : ℝ, ∀ f : ℝ → ℝ,
      N₀ ≤ N → 1 ≤ d → d ≤ N → (N : ℝ) ^ α ≤ Y → Y ≤ (N : ℝ) →
      MonotoneOn f (Set.Icc a b) → (∀ t ∈ Set.Icc a b, |f t| ≤ M) →
      |(∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
          f (Real.log (p : ℝ) / Real.log Y) / ((p : ℝ) - 2)) -
        ∫ t in a..b, f t / t| ≤ ε := by
  obtain ⟨N₀, hN₀4, h⟩ := prime_weighted_sum_asymp_antitone hα ha hab hb hM hε
  refine ⟨N₀, hN₀4, fun N d Y f hN hd1 hdN hY hYN hf hbd => ?_⟩
  have hanti : AntitoneOn (fun t => -f t) (Set.Icc a b) := fun x hx y hy hxy => neg_le_neg (hf hx hy hxy)
  have hbd' : ∀ t ∈ Set.Icc a b, |-f t| ≤ M := fun t ht => by rw [abs_neg]; exact hbd t ht
  have h1 := h N d Y (fun t => -f t) hN hd1 hdN hY hYN hanti hbd'
  have hs : (∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
      -f (Real.log (p : ℝ) / Real.log Y) / ((p : ℝ) - 2)) =
      -(∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
        f (Real.log (p : ℝ) / Real.log Y) / ((p : ℝ) - 2)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hi : (∫ t in a..b, -f t / t) = -(∫ t in a..b, f t / t) := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun _ _ => by ring
  rw [hs, hi] at h1
  have hneg : -(∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
      f (Real.log (p : ℝ) / Real.log Y) / ((p : ℝ) - 2)) - -(∫ t in a..b, f t / t) =
      -((∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
        f (Real.log (p : ℝ) / Real.log Y) / ((p : ℝ) - 2)) - ∫ t in a..b, f t / t) := by ring
  rwa [hneg, abs_neg] at h1

/-- Uniform 1D prime-sum asymptotic for ANY monotone bounded `f` with `1/p`. -/
theorem prime_weighted_sum_asymp_monotone_inv_p {α a b M ε : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N d : ℕ, ∀ Y : ℝ, ∀ f : ℝ → ℝ,
      N₀ ≤ N → 1 ≤ d → d ≤ N → (N : ℝ) ^ α ≤ Y → Y ≤ (N : ℝ) →
      MonotoneOn f (Set.Icc a b) → (∀ t ∈ Set.Icc a b, |f t| ≤ M) →
      |(∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
          f (Real.log (p : ℝ) / Real.log Y) / (p : ℝ)) -
        ∫ t in a..b, f t / t| ≤ ε := by
  obtain ⟨N₀, hN₀4, h⟩ := prime_weighted_sum_asymp_antitone_inv_p hα ha hab hb hM hε
  refine ⟨N₀, hN₀4, fun N d Y f hN hd1 hdN hY hYN hf hbd => ?_⟩
  have hanti : AntitoneOn (fun t => -f t) (Set.Icc a b) := fun x hx y hy hxy => neg_le_neg (hf hx hy hxy)
  have hbd' : ∀ t ∈ Set.Icc a b, |-f t| ≤ M := fun t ht => by rw [abs_neg]; exact hbd t ht
  have h1 := h N d Y (fun t => -f t) hN hd1 hdN hY hYN hanti hbd'
  have hs : (∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
      -f (Real.log (p : ℝ) / Real.log Y) / (p : ℝ)) =
      -(∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
        f (Real.log (p : ℝ) / Real.log Y) / (p : ℝ)) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun _ _ => by ring
  have hi : (∫ t in a..b, -f t / t) = -(∫ t in a..b, f t / t) := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun _ _ => by ring
  rw [hs, hi] at h1
  have hneg : -(∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
      f (Real.log (p : ℝ) / Real.log Y) / (p : ℝ)) - -(∫ t in a..b, f t / t) =
      -((∑ p ∈ (ChenCore.siftPrimes N d (Y ^ b)).filter (fun p : ℕ => Y ^ a ≤ (p : ℝ)),
        f (Real.log (p : ℝ) / Real.log Y) / (p : ℝ)) - ∫ t in a..b, f t / t) := by ring
  rwa [hneg, abs_neg] at h1


end Chen1978
