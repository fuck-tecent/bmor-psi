import Mathlib
import Conjectures.TriangleLogSaving.Lc1.BuchstabNumeric

namespace Conjectures.TriangleLogSaving.Lc1Aux

open Filter Finset MeasureTheory Set
open scoped Topology

noncomputable section

/-! ### Part 1: Prime counting and prime reciprocal sums from Mathlib's WeakPNT -/

def primeBand (Y Z : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊).filter Nat.Prime

lemma mem_primeBand {Y Z : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z) {p : ℕ} :
    p ∈ primeBand Y Z ↔ p.Prime ∧ Y < (p : ℝ) ∧ (p : ℝ) ≤ Z := by
  simp only [primeBand, Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt hY, Nat.le_floor_iff hZ]
  tauto

lemma card_primeBand_eq {Y Z : ℝ} (_hY : 0 ≤ Y) (hYZ : Y ≤ Z) :
    ((primeBand Y Z).card : ℝ) = (Nat.primeCounting ⌊Z⌋₊ : ℝ) - (Nat.primeCounting ⌊Y⌋₊ : ℝ) := by
  have hfl : ⌊Y⌋₊ ≤ ⌊Z⌋₊ := Nat.floor_mono hYZ
  have hsub : (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => ¬ ⌊Y⌋₊ < p) = Nat.primesLE ⌊Y⌋₊ := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, not_lt]
    exact ⟨fun ⟨⟨_, hp⟩, hle⟩ => ⟨hle, hp⟩, fun ⟨hle, hp⟩ => ⟨⟨hle.trans hfl, hp⟩, hle⟩⟩
  have hband : (Nat.primesLE ⌊Z⌋₊).filter (fun p : ℕ => ⌊Y⌋₊ < p) = primeBand Y Z := by
    ext p
    simp only [primeBand, Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc]
    tauto
  have hcnt := Finset.card_filter_add_card_filter_not (s := Nat.primesLE ⌊Z⌋₊)
    (fun p : ℕ => ⌊Y⌋₊ < p)
  rw [hband, hsub, Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hcnt
  have hreal : ((primeBand Y Z).card : ℝ) + (Nat.primeCounting ⌊Y⌋₊ : ℝ) =
      (Nat.primeCounting ⌊Z⌋₊ : ℝ) := by exact_mod_cast hcnt
  linarith

lemma primeCounting_scaled_tendsto (c : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊c * x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 c) := by
  have ht : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
  have hne : ∀ᶠ x : ℝ in atTop, x / Real.log x ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'
  have hp : Tendsto (fun x : ℝ =>
      (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / (c * x / Real.log (c * x))) atTop (𝓝 1) :=
    ((Asymptotics.isEquivalent_iff_tendsto_one (v := fun x : ℝ => x / Real.log x)
      hne).mp Nat.isEquivalent_primeCounting).comp ht
  have hs : Tendsto (fun x : ℝ => Real.log c / Real.log (c * x)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp ht)
  have h := (hp.mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hs)).mul_const c
  rw [sub_zero, mul_one, one_mul] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 1, eventually_gt_atTop (0 : ℝ)] with x hcx hx
  have hL := (Real.log_pos hcx).ne'
  change (Nat.primeCounting ⌊c * x⌋₊ : ℝ) / (c * x / Real.log (c * x)) *
    (1 - Real.log c / Real.log (c * x)) * c = _
  rw [div_div_eq_mul_div, ← div_self hL, ← sub_div,
      show Real.log (c * x) - Real.log c = Real.log x by rw [Real.log_mul hc.ne' hx.ne']; ring]
  field_simp

lemma primeCounting_ratio_tendsto :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x)) atTop (𝓝 1) := by
  have h := primeCounting_scaled_tendsto 1 zero_lt_one
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hL : Real.log x ≠ 0 := (Real.log_pos hx).ne'
  simp only [one_mul, div_div_eq_mul_div]

lemma primeBand_half_tendsto :
    Tendsto (fun x : ℝ => ((primeBand (x / 2) x).card : ℝ) / (x / (2 * Real.log x)))
      atTop (𝓝 1) := by
  have h1 := primeCounting_scaled_tendsto 1 zero_lt_one
  have h2 := primeCounting_scaled_tendsto (1 / 2) (by norm_num)
  have h := (h1.sub h2).const_mul 2
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  rw [card_primeBand_eq (by linarith) (by linarith)]
  have hhalf : (1 / 2 : ℝ) * x = x / 2 := by ring
  rw [hhalf]
  field_simp [hL.ne', (by linarith : x ≠ 0)]

lemma primeCounting_upper_eventually :
    ∃ X₁ : ℝ, 16 ≤ X₁ ∧ ∀ x : ℝ, X₁ ≤ x → (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ 2 * x / Real.log x := by
  have h := (primeCounting_ratio_tendsto.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  rw [Filter.eventually_atTop] at h
  obtain ⟨X₁, hX₁⟩ := h
  refine ⟨max 16 X₁, le_max_left _ _, fun x hx => ?_⟩
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hlt : (Nat.primeCounting ⌊x⌋₊ : ℝ) / (x / Real.log x) < 2 := hX₁ x ((le_max_right _ _).trans hx)
  have h1 := (div_lt_iff₀ (div_pos (by linarith) hL)).mp hlt
  have heq : 2 * (x / Real.log x) = 2 * x / Real.log x := by ring
  linarith

private lemma integral_inv_sq_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (1 : ℝ) / t ^ 2) = 1 / a - 1 / b := by
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun x : ℝ => -(1 / x)) ((1 : ℝ) / t ^ 2) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have htpos : 0 < t := lt_of_lt_of_le ha ht.1
    have h1 : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv htpos.ne'
    have h2 : HasDerivAt (fun x : ℝ => -x⁻¹) (-(-(t ^ 2)⁻¹)) t := h1.neg
    convert h2 using 1
    · ext x; simp [one_div]
    · simp [one_div]
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t ^ 2) volume a b := by
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Icc a b) :=
      continuousOn_const.div (continuousOn_id.pow 2) fun t ht =>
        pow_ne_zero 2 (lt_of_lt_of_le ha ht.1).ne'
    exact hcont.intervalIntegrable_of_Icc hab
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

private lemma integral_inv_mul_log_eq {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    (∫ t in a..b, (1 : ℝ) / (t * Real.log t)) = Real.log (Real.log b) - Real.log (Real.log a) := by
  have hderiv : ∀ t ∈ uIcc a b, HasDerivAt (fun x : ℝ => Real.log (Real.log x))
      ((1 : ℝ) / (t * Real.log t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht2 : 2 ≤ t := le_trans ha ht.1
    have hL : 0 < Real.log t := Real.log_pos (by linarith)
    have h1 := (Real.hasDerivAt_log hL.ne').comp t (Real.hasDerivAt_log (by linarith : t ≠ 0))
    have hderiv_eq : (Real.log t)⁻¹ * t⁻¹ = (1 : ℝ) / (t * Real.log t) := by
      rw [one_div, mul_inv_rev]
    exact hderiv_eq ▸ h1
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (t * Real.log t)) volume a b := by
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t * Real.log t)) (Icc a b) := by
      refine continuousOn_const.div (continuousOn_id.mul (Real.continuousOn_log.mono ?_)) ?_
      · intro t ht; exact ne_of_gt (by linarith [ha.trans ht.1])
      · intro t ht
        have ht2 : 2 ≤ t := ha.trans ht.1
        exact mul_ne_zero (by linarith) (Real.log_pos (by linarith)).ne'
    exact hcont.intervalIntegrable_of_Icc hab
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma ae_ne_singleton (c : ℝ) : ∀ᵐ t : ℝ ∂volume, t ≠ c := by
  have hset : {t : ℝ | ¬ t ≠ c} = {c} := by ext t; simp
  rw [MeasureTheory.ae_iff, hset]
  exact MeasureTheory.measure_singleton c

private lemma intervalIntegrable_ite_inv_sq {Y Z c : ℝ} (hY : 1 ≤ Y) (hYc : Y < c) (hcZ : c ≤ Z) :
    IntervalIntegrable (fun t : ℝ => if c ≤ t then (1 : ℝ) / t ^ 2 else 0) volume Y Z := by
  have h1 : IntervalIntegrable (fun t : ℝ => if c ≤ t then (1 : ℝ) / t ^ 2 else 0) volume Y c := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
      MeasureTheory.ae_restrict_of_ae (ae_ne_singleton c)] with t ht hne
    rw [Set.uIoc_of_le hYc.le] at ht
    simp [not_le_of_gt (lt_of_le_of_ne ht.2 hne)]
  have h2 : IntervalIntegrable (fun t : ℝ => if c ≤ t then (1 : ℝ) / t ^ 2 else 0) volume c Z := by
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Icc c Z) :=
      continuousOn_const.div (continuousOn_id.pow 2) fun t ht =>
        pow_ne_zero 2 (by linarith [ht.1] : t ≠ 0)
    refine (hcont.intervalIntegrable_of_Icc hcZ).congr_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
    rw [Set.uIoc_of_le hcZ] at ht
    simp [ht.1.le]
  exact h1.trans h2

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun t : ℝ => ∑ i ∈ s, f i t) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hadd := h1.add h2
    refine hadd.congr_ae ?_
    filter_upwards with t
    simp [Finset.sum_insert hx]

private lemma intervalIntegral_finset_sum_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∑ i ∈ s, ∫ t in a..b, f i t) = ∫ t in a..b, ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    have h1 := hf x (Finset.mem_insert_self x s)
    have h2 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hint_s := intervalIntegrable_finset_sum s f a b h2
    rw [Finset.sum_insert hx, ih h2, ← intervalIntegral.integral_add h1 hint_s]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp [Finset.sum_insert hx]

private lemma sum_inv_primes_eq_integral {Y Z : ℝ} (hY : 1 ≤ Y) (hYZ : Y ≤ Z) :
    ∑ p ∈ primeBand Y Z, (1 : ℝ) / (p : ℝ) =
      ((primeBand Y Z).card : ℝ) / Z +
      ∫ t in Y..Z, ((primeBand Y t).card : ℝ) / t ^ 2 := by
  have hterm : ∀ p ∈ primeBand Y Z,
      (1 : ℝ) / (p : ℝ) - 1 / Z =
        ∫ t in Y..Z, if (p : ℝ) ≤ t then (1 : ℝ) / t ^ 2 else 0 := by
    intro p hp
    obtain ⟨_, hYp, hpZ⟩ := (mem_primeBand (by linarith) (by linarith)).mp hp
    have hint1 : IntervalIntegrable (fun t : ℝ => if (p : ℝ) ≤ t then (1 : ℝ) / t ^ 2 else 0) volume Y (p : ℝ) := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc,
        MeasureTheory.ae_restrict_of_ae (ae_ne_singleton (p : ℝ))] with t ht hne
      rw [Set.uIoc_of_le hYp.le] at ht
      simp [not_le_of_gt (lt_of_le_of_ne ht.2 hne)]
    have hint2 : IntervalIntegrable (fun t : ℝ => if (p : ℝ) ≤ t then (1 : ℝ) / t ^ 2 else 0) volume (p : ℝ) Z := by
      have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Icc (p : ℝ) Z) :=
        continuousOn_const.div (continuousOn_id.pow 2) fun t ht =>
          pow_ne_zero 2 (by linarith [ht.1] : t ≠ 0)
      refine (hcont.intervalIntegrable_of_Icc hpZ).congr_ae ?_
      filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hpZ] at ht
      simp [ht.1.le]
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hI1 : (∫ t in Y..(p : ℝ), if (p : ℝ) ≤ t then (1 : ℝ) / t ^ 2 else 0) = 0 := by
      rw [← intervalIntegral.integral_zero (a := Y) (b := (p : ℝ)) (μ := volume)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_ne_singleton (p : ℝ)] with t hne ht
      rw [Set.uIoc_of_le hYp.le] at ht
      simp [not_le_of_gt (lt_of_le_of_ne ht.2 hne)]
    have hI2 : (∫ t in (p : ℝ)..Z, if (p : ℝ) ≤ t then (1 : ℝ) / t ^ 2 else 0) =
        ∫ t in (p : ℝ)..Z, (1 : ℝ) / t ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hpZ] at ht
      simp [ht.1]
    rw [hI1, zero_add, hI2, integral_inv_sq_eq (by linarith) hpZ]
  have hint_p : ∀ p ∈ primeBand Y Z,
      IntervalIntegrable (fun t : ℝ => if (p : ℝ) ≤ t then (1 : ℝ) / t ^ 2 else 0) volume Y Z := by
    intro p hp
    obtain ⟨_, hYp, hpZ⟩ := (mem_primeBand (by linarith) (by linarith)).mp hp
    exact intervalIntegrable_ite_inv_sq hY hYp hpZ
  have hsum_eq :
      (∑ p ∈ primeBand Y Z, ((1 : ℝ) / (p : ℝ) - 1 / Z)) =
      ∫ t in Y..Z, ∑ p ∈ primeBand Y Z, (if (p : ℝ) ≤ t then (1 : ℝ) / t ^ 2 else 0) := by
    rw [Finset.sum_congr rfl hterm, intervalIntegral_finset_sum_eq _ _ Y Z hint_p]
  have hpt : ∀ t ∈ uIcc Y Z,
      (∑ p ∈ primeBand Y Z, if (p : ℝ) ≤ t then (1 : ℝ) / t ^ 2 else 0) =
      ((primeBand Y t).card : ℝ) / t ^ 2 := by
    intro t ht
    rw [Set.uIcc_of_le hYZ] at ht
    have hflt : (primeBand Y Z).filter (fun p : ℕ => (p : ℝ) ≤ t) = primeBand Y t := by
      ext p
      rw [Finset.mem_filter, mem_primeBand (by linarith) (by linarith),
        mem_primeBand (by linarith) (by linarith [ht.1])]
      exact ⟨fun ⟨⟨hp, h1, _⟩, h2⟩ => ⟨hp, h1, h2⟩, fun ⟨hp, h1, h2⟩ => ⟨⟨hp, h1, h2.trans ht.2⟩, h2⟩⟩
    rw [← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one_div,
      intervalIntegral.integral_congr hpt] at hsum_eq
  linarith

lemma sum_inv_primes_pow_tendsto {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    Tendsto (fun X : ℝ => ∑ p ∈ primeBand (X ^ α) (X ^ β), (1 : ℝ) / (p : ℝ))
      atTop (𝓝 (Real.log (β / α))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlog_pos : 0 < Real.log (β / α) := Real.log_pos ((one_lt_div hα).mpr hαβ)
  let δ : ℝ := min (1 / 2) (ε / (4 * Real.log (β / α)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hPnt := (primeCounting_ratio_tendsto.eventually
    (Metric.ball_mem_nhds (1 : ℝ) hδ_pos))
  rw [Filter.eventually_atTop] at hPnt
  obtain ⟨T0, hT0⟩ := hPnt
  let T1 : ℝ := max 4 (max T0 (Real.exp (16 / ε)))
  let X0 : ℝ := max 16 (T1 ^ (1 / α))
  refine ⟨X0, fun X hX => ?_⟩
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  have hT1_le : T1 ≤ X ^ α := by
    have h1 : T1 ^ (1 / α) ≤ X := (le_max_right _ _).trans hX
    have h2 := Real.rpow_le_rpow (by positivity) h1 hα.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one] at h2
    exact h2
  set Y := X ^ α
  set Z := X ^ β
  have hY4 : 4 ≤ Y := (le_max_left _ _).trans hT1_le
  have hYZ : Y ≤ Z := Real.rpow_le_rpow_of_exponent_le (by linarith) hαβ.le
  have hYT0 : T0 ≤ Y := ((le_max_left _ _).trans (le_max_right _ _)).trans hT1_le
  have hYexp : Real.exp (16 / ε) ≤ Y := ((le_max_right _ _).trans (le_max_right _ _)).trans hT1_le
  have hlogY : 16 / ε ≤ Real.log Y := (Real.le_log_iff_exp_le (by linarith)).mpr hYexp
  have hlogZ : 16 / ε ≤ Real.log Z := hlogY.trans (Real.log_le_log (by linarith) hYZ)
  have hpi_bd : ∀ t : ℝ, Y ≤ t →
      (1 - δ) * (t / Real.log t) ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ (1 + δ) * (t / Real.log t) := by
    intro t ht
    have hball := hT0 t (hYT0.trans ht)
    rw [Real.dist_eq, abs_lt] at hball
    have htlog : 0 < t / Real.log t := div_pos (by linarith) (Real.log_pos (by linarith))
    constructor
    · have := (lt_div_iff₀ htlog).mp (by linarith [hball.1] : 1 - δ < (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t / Real.log t))
      linarith
    · have := (div_lt_iff₀ htlog).mp (by linarith [hball.2] : (Nat.primeCounting ⌊t⌋₊ : ℝ) / (t / Real.log t) < 1 + δ)
      linarith
  have hpiY_ub : (Nat.primeCounting ⌊Y⌋₊ : ℝ) / Y ≤ ε / 8 := by
    have h1 := (hpi_bd Y le_rfl).2
    have hδ1 : 1 + δ ≤ 2 := by linarith [min_le_left (1 / 2 : ℝ) (ε / (4 * Real.log (β / α)))]
    have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
    have h2 : (Nat.primeCounting ⌊Y⌋₊ : ℝ) ≤ 2 * (Y / Real.log Y) :=
      h1.trans (mul_le_mul_of_nonneg_right hδ1 (by positivity))
    have h3 : (Nat.primeCounting ⌊Y⌋₊ : ℝ) / Y ≤ 2 / Real.log Y := by
      rw [div_le_iff₀ (by linarith)]
      linarith [show 2 / Real.log Y * Y = 2 * (Y / Real.log Y) by ring]
    have h4 : 2 / Real.log Y ≤ ε / 8 := by
      rw [div_le_div_iff₀ hlogY_pos (by norm_num)]
      have := (div_le_iff₀ hε).mp hlogY
      linarith
    exact h3.trans h4
  have hpiZ_ub : (Nat.primeCounting ⌊Z⌋₊ : ℝ) / Z ≤ ε / 8 := by
    have h1 := (hpi_bd Z hYZ).2
    have hδ1 : 1 + δ ≤ 2 := by linarith [min_le_left (1 / 2 : ℝ) (ε / (4 * Real.log (β / α)))]
    have hlogZ_pos : 0 < Real.log Z := Real.log_pos (by linarith)
    have h2 : (Nat.primeCounting ⌊Z⌋₊ : ℝ) ≤ 2 * (Z / Real.log Z) :=
      h1.trans (mul_le_mul_of_nonneg_right hδ1 (by positivity))
    have h3 : (Nat.primeCounting ⌊Z⌋₊ : ℝ) / Z ≤ 2 / Real.log Z := by
      rw [div_le_iff₀ (by linarith)]
      linarith [show 2 / Real.log Z * Z = 2 * (Z / Real.log Z) by ring]
    have h4 : 2 / Real.log Z ≤ ε / 8 := by
      rw [div_le_div_iff₀ hlogZ_pos (by norm_num)]
      have := (div_le_iff₀ hε).mp hlogZ
      linarith
    exact h3.trans h4
  have hlog_eq : Real.log (Real.log Z) - Real.log (Real.log Y) = Real.log (β / α) := by
    have h1 : Real.log Z = β * Real.log X := Real.log_rpow hXpos β
    have h2 : Real.log Y = α * Real.log X := Real.log_rpow hXpos α
    rw [h1, h2, Real.log_mul (by linarith) hlogX.ne', Real.log_mul hα.ne' hlogX.ne',
        Real.log_div (by linarith) hα.ne']
    ring
  have hint_main : (∫ t in Y..Z, (1 : ℝ) / (t * Real.log t)) = Real.log (β / α) := by
    rw [integral_inv_mul_log_eq (by linarith) hYZ, hlog_eq]
  have hint_band : IntervalIntegrable (fun t : ℝ => ((primeBand Y t).card : ℝ) / t ^ 2) volume Y Z := by
    have hrew : ∀ t ∈ uIcc Y Z,
        ((primeBand Y t).card : ℝ) / t ^ 2 =
          ∑ p ∈ primeBand Y Z, if (p : ℝ) ≤ t then (1 : ℝ) / t ^ 2 else 0 := by
      intro t ht
      rw [Set.uIcc_of_le hYZ] at ht
      have hflt : (primeBand Y Z).filter (fun p : ℕ => (p : ℝ) ≤ t) = primeBand Y t := by
        ext p
        rw [Finset.mem_filter, mem_primeBand (by linarith) (by linarith),
          mem_primeBand (by linarith) (by linarith [ht.1])]
        exact ⟨fun ⟨⟨hp, h1, _⟩, h2⟩ => ⟨hp, h1, h2⟩, fun ⟨hp, h1, h2⟩ => ⟨⟨hp, h1, h2.trans ht.2⟩, h2⟩⟩
      rw [← Finset.sum_filter, hflt, Finset.sum_const, nsmul_eq_mul, mul_one_div]
    have hint_sum : IntervalIntegrable
        (fun t : ℝ => ∑ p ∈ primeBand Y Z, if (p : ℝ) ≤ t then (1 : ℝ) / t ^ 2 else 0) volume Y Z :=
      intervalIntegrable_finset_sum (primeBand Y Z) _ Y Z fun p hp => by
        obtain ⟨_, hYp, hpZ⟩ := (mem_primeBand (by linarith) (by linarith)).mp hp
        exact intervalIntegrable_ite_inv_sq (by linarith) hYp hpZ
    refine hint_sum.congr_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
    exact (hrew t (Set.uIoc_subset_uIcc ht)).symm
  have hint_log : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / (t * Real.log t)) volume Y Z := by
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / (t * Real.log t)) (Icc Y Z) := by
      refine continuousOn_const.div (continuousOn_id.mul (Real.continuousOn_log.mono ?_)) ?_
      · intro t ht; exact ne_of_gt (by linarith [ht.1])
      · intro t ht; exact mul_ne_zero (by linarith [ht.1]) (Real.log_pos (by linarith [ht.1])).ne'
    exact hcont.intervalIntegrable_of_Icc hYZ
  have hint_sq : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t ^ 2) volume Y Z := by
    have hcont : ContinuousOn (fun t : ℝ => (1 : ℝ) / t ^ 2) (Icc Y Z) :=
      continuousOn_const.div (continuousOn_id.pow 2) fun t ht =>
        pow_ne_zero 2 (by linarith [ht.1] : t ≠ 0)
    exact hcont.intervalIntegrable_of_Icc hYZ
  have hI_lo : (1 - δ) * Real.log (β / α) - ε / 8 ≤ ∫ t in Y..Z, ((primeBand Y t).card : ℝ) / t ^ 2 := by
    have hpt : ∀ t ∈ Icc Y Z,
        (1 - δ) * ((1 : ℝ) / (t * Real.log t)) - (Nat.primeCounting ⌊Y⌋₊ : ℝ) * ((1 : ℝ) / t ^ 2) ≤
          ((primeBand Y t).card : ℝ) / t ^ 2 := by
      intro t ht
      rw [card_primeBand_eq (by linarith) ht.1, sub_div]
      have h1 := (hpi_bd t ht.1).1
      have hdiv := div_le_div_of_nonneg_right h1 (sq_nonneg t)
      have heq1 : (1 - δ) * (t / Real.log t) / t ^ 2 = (1 - δ) * ((1 : ℝ) / (t * Real.log t)) := by
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1] : 1 < t)).ne'
        field_simp [ht0, hlt]
      have heq2 : (Nat.primeCounting ⌊Y⌋₊ : ℝ) / t ^ 2 = (Nat.primeCounting ⌊Y⌋₊ : ℝ) * ((1 : ℝ) / t ^ 2) := by ring
      linarith
    have hm := intervalIntegral.integral_mono_on hYZ
      ((hint_log.const_mul _).sub (hint_sq.const_mul _)) hint_band hpt
    rw [intervalIntegral.integral_sub (hint_log.const_mul _) (hint_sq.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        hint_main, integral_inv_sq_eq (by linarith) hYZ] at hm
    have htail : (Nat.primeCounting ⌊Y⌋₊ : ℝ) * (1 / Y - 1 / Z) ≤ ε / 8 := by
      have h1 : (Nat.primeCounting ⌊Y⌋₊ : ℝ) * (1 / Y - 1 / Z) ≤ (Nat.primeCounting ⌊Y⌋₊ : ℝ) / Y := by
        have : 0 ≤ (Nat.primeCounting ⌊Y⌋₊ : ℝ) / Z := by positivity
        linarith [show (Nat.primeCounting ⌊Y⌋₊ : ℝ) * (1 / Y - 1 / Z) =
          (Nat.primeCounting ⌊Y⌋₊ : ℝ) / Y - (Nat.primeCounting ⌊Y⌋₊ : ℝ) / Z by ring]
      exact h1.trans hpiY_ub
    linarith
  have hI_hi : (∫ t in Y..Z, ((primeBand Y t).card : ℝ) / t ^ 2) ≤ (1 + δ) * Real.log (β / α) := by
    have hpt : ∀ t ∈ Icc Y Z,
        ((primeBand Y t).card : ℝ) / t ^ 2 ≤ (1 + δ) * ((1 : ℝ) / (t * Real.log t)) := by
      intro t ht
      rw [card_primeBand_eq (by linarith) ht.1]
      have h1 : (Nat.primeCounting ⌊t⌋₊ : ℝ) - (Nat.primeCounting ⌊Y⌋₊ : ℝ) ≤ (1 + δ) * (t / Real.log t) := by
        linarith [(hpi_bd t ht.1).2, Nat.cast_nonneg (α := ℝ) (Nat.primeCounting ⌊Y⌋₊)]
      have hdiv := div_le_div_of_nonneg_right h1 (sq_nonneg t)
      have heq1 : (1 + δ) * (t / Real.log t) / t ^ 2 = (1 + δ) * ((1 : ℝ) / (t * Real.log t)) := by
        have ht0 : t ≠ 0 := by linarith [ht.1]
        have hlt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1] : 1 < t)).ne'
        field_simp [ht0, hlt]
      linarith
    have hm := intervalIntegral.integral_mono_on hYZ hint_band (hint_log.const_mul _) hpt
    rw [intervalIntegral.integral_const_mul, hint_main] at hm
    exact hm
  have hδL : δ * Real.log (β / α) ≤ ε / 4 := by
    have h1 : δ ≤ ε / (4 * Real.log (β / α)) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hlog_pos.le
    have h3 : ε / (4 * Real.log (β / α)) * Real.log (β / α) = ε / 4 := by
      field_simp [hlog_pos.ne']
    linarith
  have hbd_end : 0 ≤ ((primeBand Y Z).card : ℝ) / Z ∧ ((primeBand Y Z).card : ℝ) / Z ≤ ε / 8 := by
    refine ⟨by positivity, ?_⟩
    rw [card_primeBand_eq (by linarith) hYZ]
    have h1 : ((Nat.primeCounting ⌊Z⌋₊ : ℝ) - (Nat.primeCounting ⌊Y⌋₊ : ℝ)) / Z ≤
        (Nat.primeCounting ⌊Z⌋₊ : ℝ) / Z :=
      div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) (Nat.primeCounting ⌊Y⌋₊)]) (by linarith)
    exact h1.trans hpiZ_ub
  rw [Real.dist_eq, sum_inv_primes_eq_integral (by linarith) hYZ, abs_lt]
  constructor <;> linarith

/-! ### Part 2: Odd rough numbers and exact Buchstab recursion -/

def oddRough (X u : ℝ) : Finset ℕ :=
  (Finset.Ioc ⌊X / 2⌋₊ ⌊X⌋₊).filter fun k => Odd k ∧ X ^ (1 / u) < (k.minFac : ℝ)

def PhiOdd (X u : ℝ) : ℕ := (oddRough X u).card

lemma mem_oddRough {X u : ℝ} (hX : 0 ≤ X) {k : ℕ} :
    k ∈ oddRough X u ↔ X / 2 < (k : ℝ) ∧ (k : ℝ) ≤ X ∧ Odd k ∧ X ^ (1 / u) < (k.minFac : ℝ) := by
  simp only [oddRough, Finset.mem_filter, Finset.mem_Ioc, Nat.floor_lt (by linarith : 0 ≤ X / 2),
    Nat.le_floor_iff hX]
  tauto

private lemma minFac_mul_of_prime_le {p m : ℕ} (hp : p.Prime) (hm : 1 < m) (hle : p ≤ m.minFac) :
    (p * m).minFac = p := by
  have hpm1 : p * m ≠ 1 := by
    have := hp.two_le; nlinarith
  have hq := Nat.minFac_prime hpm1
  have hqdvd : (p * m).minFac ∣ p * m := Nat.minFac_dvd (p * m)
  have hle_p : (p * m).minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p m)
  rcases hq.dvd_mul.mp hqdvd with hdp | hdm
  · exact (hp.eq_one_or_self_of_dvd _ hdp).resolve_left hq.ne_one
  · have h1 : m.minFac ≤ (p * m).minFac := Nat.minFac_le_of_dvd hq.two_le hdm
    omega

lemma oddRough_eq_primeBand_of_le_two {X u : ℝ} (hX : 16 ≤ X) (hu1 : 1 < u) (hu2 : u ≤ 2)
    (hcut : X ^ (1 / u) ≤ X / 2) :
    oddRough X u = primeBand (X / 2) X := by
  ext k
  rw [mem_oddRough (by linarith), mem_primeBand (by linarith) (by linarith)]
  constructor
  · rintro ⟨hlo, hhi, _, hmf⟩
    refine ⟨?_, hlo, hhi⟩
    have hhalf : (1 / 2 : ℝ) ≤ 1 / u := one_div_le_one_div_of_le (by linarith) hu2
    have hsqX : X ^ (1 / 2 : ℝ) ≤ X ^ (1 / u) := Real.rpow_le_rpow_of_exponent_le (by linarith) hhalf
    have hmf_gt : X ^ (1 / 2 : ℝ) < (k.minFac : ℝ) := lt_of_le_of_lt hsqX hmf
    have hsq_gt : X < (k.minFac : ℝ) ^ 2 := by
      have h1 := pow_lt_pow_left₀ hmf_gt (by positivity) (by norm_num : 2 ≠ 0)
      have h2 : (X ^ (1 / 2 : ℝ)) ^ 2 = X := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      linarith
    by_contra hnp
    have hk2 : 2 ≤ k := by
      have : (8 : ℝ) < (k : ℝ) := by linarith
      exact_mod_cast (by linarith : (2 : ℝ) < (k : ℝ)) |>.le
    have hle : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
    have hleR : (k.minFac : ℝ) ^ 2 ≤ (k : ℝ) := by exact_mod_cast hle
    linarith
  · rintro ⟨hp, hlo, hhi⟩
    refine ⟨hlo, hhi, ?_, ?_⟩
    · rcases hp.eq_two_or_odd with rfl | hodd
      · norm_num at hlo; linarith
      · exact Nat.odd_iff.mpr hodd
    · rw [hp.minFac_eq]; linarith

lemma PhiOdd_base_case (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X → ∀ u : ℝ,
      1 + δ ≤ u → u ≤ 2 →
        |(PhiOdd X u : ℝ) / (X / (2 * Real.log X)) - Fbuch u| ≤ ε := by
  have ht := (Metric.tendsto_atTop.mp primeBand_half_tendsto) ε hε
  obtain ⟨X₁, hX₁⟩ := ht
  let X₂ : ℝ := 2 ^ ((1 + δ) / δ)
  refine ⟨max 16 (max X₁ X₂), le_max_left _ _, fun X hX u hu1 hu2 => ?_⟩
  have hX16 : 16 ≤ X := (le_max_left _ _).trans hX
  have hX_X1 : X₁ ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX_X2 : X₂ ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hcut : X ^ (1 / u) ≤ X / 2 := by
    have hexp : 1 / u ≤ 1 / (1 + δ) := one_div_le_one_div_of_le (by linarith) hu1
    have h1 : X ^ (1 / u) ≤ X ^ (1 / (1 + δ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
    have h2 : (2 : ℝ) ≤ X ^ (δ / (1 + δ)) := by
      have hp := Real.rpow_le_rpow (by positivity) hX_X2 (by positivity : 0 ≤ δ / (1 + δ))
      dsimp only [X₂] at hp
      rw [← Real.rpow_mul (by norm_num)] at hp
      have hmul : (1 + δ) / δ * (δ / (1 + δ)) = 1 := by field_simp [hδ.ne', (by linarith : 1 + δ ≠ 0)]
      rw [hmul, Real.rpow_one] at hp
      exact hp
    have hprod : X ^ (1 / (1 + δ)) * X ^ (δ / (1 + δ)) = X := by
      rw [← Real.rpow_add (by linarith)]
      have hsum : 1 / (1 + δ) + δ / (1 + δ) = 1 := by field_simp [(by linarith : 1 + δ ≠ 0)]
      rw [hsum, Real.rpow_one]
    have hmul2 : X ^ (1 / (1 + δ)) * 2 ≤ X := by
      calc
        X ^ (1 / (1 + δ)) * 2 ≤ X ^ (1 / (1 + δ)) * X ^ (δ / (1 + δ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = X := hprod
    linarith
  have heq : PhiOdd X u = (primeBand (X / 2) X).card := by
    unfold PhiOdd; rw [oddRough_eq_primeBand_of_le_two hX16 (by linarith) hu2 hcut]
  rw [heq, Fbuch_of_le_two hu2]
  have hdist := hX₁ X hX_X1
  rw [Real.dist_eq] at hdist
  exact hdist.le

lemma sum_inv_sq_primeBand_le {Y Z : ℝ} (hY : 2 ≤ Y) (hYZ : Y ≤ Z) :
    ∑ p ∈ primeBand Y Z, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 2 / Y := by
  have hsub : primeBand Y Z ⊆ Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊ := Finset.filter_subset _ _
  have hflY : 2 ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY)
  have hfl : ⌊Y⌋₊ ≤ ⌊Z⌋₊ := Nat.floor_mono hYZ
  have hterm : ∀ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊,
      (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
    intro n hn
    have hn1 : ⌊Y⌋₊ < n := (Finset.mem_Ioc.mp hn).1
    have hn2 : 2 ≤ n := by omega
    have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hnm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hsub_eq : 1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
      rw [hcast]
      field_simp [(by linarith : (n : ℝ) - 1 ≠ 0), hnr.ne']
      ring
    rw [hsub_eq]
    refine div_le_div_of_nonneg_left zero_le_one (mul_pos (by linarith) hnr) ?_
    nlinarith
  have htelesc : ∀ a b : ℕ, 1 ≤ a → a ≤ b →
      ∑ n ∈ Finset.Ioc a b, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) = 1 / (a : ℝ) - 1 / (b : ℝ) := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b h ih =>
      have hsplit : Finset.Ioc a (b + 1) = insert (b + 1) (Finset.Ioc a b) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : b + 1 ∉ Finset.Ioc a b := by simp
      rw [hsplit, Finset.sum_insert hnot, ih, Nat.add_sub_cancel]
      ring
  have h1 : (∑ p ∈ primeBand Y Z, (1 : ℝ) / (p : ℝ) ^ 2) ≤ 1 / (⌊Y⌋₊ : ℝ) := by
    calc
      ∑ p ∈ primeBand Y Z, (1 : ℝ) / (p : ℝ) ^ 2
        ≤ ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊, (1 : ℝ) / (n : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ n ∈ Finset.Ioc ⌊Y⌋₊ ⌊Z⌋₊, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 1 / (⌊Y⌋₊ : ℝ) - 1 / (⌊Z⌋₊ : ℝ) := htelesc ⌊Y⌋₊ ⌊Z⌋₊ (by omega) hfl
      _ ≤ 1 / (⌊Y⌋₊ : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (⌊Z⌋₊ : ℝ) by positivity]
  have h2 : 1 / (⌊Y⌋₊ : ℝ) ≤ 2 / Y := by
    have hfl_pos : (0 : ℝ) < (⌊Y⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊Y⌋₊)
    have hY_le : Y ≤ 2 * (⌊Y⌋₊ : ℝ) := by
      have hlt : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
      have hge1 : (1 : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ⌊Y⌋₊)
      linarith
    rw [div_le_div_iff₀ hfl_pos (by linarith)]
    linarith
  exact h1.trans h2

lemma PhiOdd_buchstab_bounds {X u : ℝ} (hX : 16 ≤ X) (_hu : 2 < u)
    (hcut_lo : 2 ≤ X ^ (1 / u)) (hcut_hi : X ^ (1 / u) ≤ X / 2) :
    ((primeBand (X / 2) X).card : ℝ) +
      ∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / 2 : ℝ)),
        (PhiOdd (X / (p : ℝ)) (Real.log (X / (p : ℝ)) / Real.log (p : ℝ)) : ℝ)
    ≤ (PhiOdd X u : ℝ) ∧
    (PhiOdd X u : ℝ) ≤
      ((primeBand (X / 2) X).card : ℝ) +
      ∑ p ∈ primeBand (X ^ (1 / u)) (X ^ (1 / 2 : ℝ)),
        ((PhiOdd (X / (p : ℝ)) (Real.log (X / (p : ℝ)) / Real.log (p : ℝ)) : ℝ) +
          X / (p : ℝ) ^ 2) := by
  let Pset := (oddRough X u).filter Nat.Prime
  let Cset := (oddRough X u).filter (fun k => ¬ k.Prime)
  have hP_eq : Pset = primeBand (X / 2) X := by
    ext k
    dsimp only [Pset]
    rw [Finset.mem_filter, mem_oddRough (by linarith), mem_primeBand (by linarith) (by linarith)]
    constructor
    · rintro ⟨⟨hlo, hhi, _, _⟩, hp⟩; exact ⟨hp, hlo, hhi⟩
    · rintro ⟨hp, hlo, hhi⟩
      refine ⟨⟨hlo, hhi, ?_, ?_⟩, hp⟩
      · rcases hp.eq_two_or_odd with rfl | hodd
        · norm_num at hlo; linarith
        · exact Nat.odd_iff.mpr hodd
      · rw [hp.minFac_eq]; linarith
  have hsplit_card : PhiOdd X u = (primeBand (X / 2) X).card + Cset.card := by
    unfold PhiOdd
    rw [← hP_eq]
    exact (Finset.card_filter_add_card_filter_not (s := oddRough X u) Nat.Prime).symm
  let B := primeBand (X ^ (1 / u)) (X ^ (1 / 2 : ℝ))
  let fib : ℕ → Finset ℕ := fun p => Cset.filter (fun k => k.minFac = p)
  have hC_biUnion : Cset = B.biUnion fib := by
    ext k
    simp only [B, fib, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · intro hk
      obtain ⟨hko, hnp⟩ := Finset.mem_filter.mp hk
      obtain ⟨hlo, hhi, hodd, hmf⟩ := (mem_oddRough (by linarith)).mp hko
      have hk2 : 2 ≤ k := by
        have : (8 : ℝ) < (k : ℝ) := by linarith
        exact_mod_cast (by linarith : (2 : ℝ) < (k : ℝ)) |>.le
      have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
      have hsq : k.minFac ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
      have hle_sqrt : (k.minFac : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
        have h1 : (k.minFac : ℝ) ^ 2 ≤ X := (by exact_mod_cast hsq : (k.minFac : ℝ) ^ 2 ≤ (k : ℝ)).trans hhi
        have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
        norm_num at h2
        exact h2
      refine ⟨k.minFac, (mem_primeBand (by positivity) (by positivity)).mpr ⟨hp, hmf, hle_sqrt⟩,
        hk, rfl⟩
    · rintro ⟨_, _, hk, _⟩; exact hk
  have hdisj : Set.PairwiseDisjoint (B : Set ℕ) fib := by
    intro p1 _ p2 _ hne
    refine Finset.disjoint_left.mpr fun k hk1 hk2 => hne ?_
    rw [← (Finset.mem_filter.mp hk1).2, (Finset.mem_filter.mp hk2).2]
  have hC_card : Cset.card = ∑ p ∈ B, (fib p).card := by
    rw [hC_biUnion, Finset.card_biUnion hdisj]
  have hp_rpow : ∀ p ∈ B,
      (X / (p : ℝ)) ^ (1 / (Real.log (X / (p : ℝ)) / Real.log (p : ℝ))) = (p : ℝ) := by
    intro p hpB
    obtain ⟨hp, hplo, hphi⟩ := (mem_primeBand (by positivity) (by positivity)).mp hpB
    have hp2 : (2 : ℝ) < (p : ℝ) := lt_of_le_of_lt hcut_lo hplo
    have hXp_ge : 4 ≤ X / (p : ℝ) := by
      have hsq : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have h4le : (4 : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by norm_num) hX (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h2 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    have hlogXp : 0 < Real.log (X / (p : ℝ)) := Real.log_pos (by linarith)
    rw [Real.rpow_def_of_pos (by linarith), one_div_div,
        mul_div_cancel₀ _ hlogXp.ne', Real.exp_log (by linarith)]
  have hfib_lo : ∀ p ∈ B,
      PhiOdd (X / (p : ℝ)) (Real.log (X / (p : ℝ)) / Real.log (p : ℝ)) ≤ (fib p).card := by
    intro p hpB
    obtain ⟨hp, hplo, hphi⟩ := (mem_primeBand (by positivity) (by positivity)).mp hpB
    have hp2 : (2 : ℝ) < (p : ℝ) := lt_of_le_of_lt hcut_lo hplo
    have hpOdd : Odd p := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · norm_num at hp2
      · exact Nat.odd_iff.mpr hodd
    have hrp := hp_rpow p hpB
    have hXp_ge4 : 4 ≤ X / (p : ℝ) := by
      have hsq : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
        rw [← Real.rpow_add (by linarith)]; norm_num
      have h4le : (4 : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
        have h1 := Real.rpow_le_rpow (by norm_num) hX (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h2 : (16 : ℝ) ^ (1 / 2 : ℝ) = 4 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      rw [le_div_iff₀ (by linarith)]; nlinarith
    unfold PhiOdd
    refine Finset.card_le_card_of_injOn (fun m => p * m) ?_ ?_
    · intro m hm
      rw [Finset.mem_coe, mem_oddRough (by linarith), hrp] at hm
      obtain ⟨hmlo, hmhi, hmOdd, hmf⟩ := hm
      have hm1 : 1 < m := by
        have : (2 : ℝ) < (m : ℝ) := by linarith
        exact_mod_cast (by linarith : (1 : ℝ) < (m : ℝ))
      have hpm_mf : (p * m).minFac = p :=
        minFac_mul_of_prime_le hp hm1 (by exact_mod_cast hmf.le)
      have hnp : ¬ (p * m).Prime := Nat.not_prime_mul hp.ne_one (by omega)
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, mem_oddRough (by linarith)]
      refine ⟨⟨⟨?_, ?_, hpOdd.mul hmOdd, ?_⟩, hnp⟩, hpm_mf⟩
      · have hlo' : (X / 2) / (p : ℝ) < (m : ℝ) := by
          linarith [show X / (p : ℝ) / 2 = (X / 2) / (p : ℝ) by ring]
        have h1 := (div_lt_iff₀ (by linarith : (0 : ℝ) < (p : ℝ))).mp hlo'
        rw [Nat.cast_mul]; linarith
      · have h1 := (le_div_iff₀ (by linarith : (0 : ℝ) < (p : ℝ))).mp hmhi
        rw [Nat.cast_mul]; linarith
      · rw [hpm_mf]; exact hplo
    · intro m1 _ m2 _ heq
      exact Nat.eq_of_mul_eq_mul_left hp.pos heq
  have hfib_hi : ∀ p ∈ B,
      ((fib p).card : ℝ) ≤
        (PhiOdd (X / (p : ℝ)) (Real.log (X / (p : ℝ)) / Real.log (p : ℝ)) : ℝ) + X / (p : ℝ) ^ 2 := by
    intro p hpB
    obtain ⟨hp, hplo, hphi⟩ := (mem_primeBand (by positivity) (by positivity)).mp hpB
    have hp2 : (2 : ℝ) < (p : ℝ) := lt_of_le_of_lt hcut_lo hplo
    have hrp := hp_rpow p hpB
    let t := Real.log (X / (p : ℝ)) / Real.log (p : ℝ)
    let M1 := oddRough (X / (p : ℝ)) t
    let M2 := Finset.Icc 1 ⌊X / (p : ℝ) ^ 2⌋₊
    have hinj : (fib p).card ≤ M1.card + M2.card := by
      have h1 : (fib p).card = ((fib p).filter (fun k => p < (k / p).minFac)).card +
          ((fib p).filter (fun k => ¬ p < (k / p).minFac)).card :=
        (Finset.card_filter_add_card_filter_not (s := fib p) (fun k => p < (k / p).minFac)).symm
      rw [h1]
      refine add_le_add ?_ ?_
      · refine Finset.card_le_card_of_injOn (fun k => k / p) ?_ ?_
        · intro k hk
          rw [Finset.mem_coe, Finset.mem_filter] at hk
          obtain ⟨hkf, hgt⟩ := hk
          obtain ⟨hkC, hkmf⟩ := Finset.mem_filter.mp hkf
          obtain ⟨hko, _⟩ := Finset.mem_filter.mp hkC
          obtain ⟨hlo, hhi, hodd, _⟩ := (mem_oddRough (by linarith)).mp hko
          have hpdvd : p ∣ k := hkmf ▸ Nat.minFac_dvd k
          have hmul : p * (k / p) = k := Nat.mul_div_cancel' hpdvd
          have hcast : (p : ℝ) * ((k / p : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hmul
          rw [Finset.mem_coe, mem_oddRough (by positivity), hrp]
          refine ⟨?_, ?_, ?_, by exact_mod_cast hgt⟩
          · rw [show X / (p : ℝ) / 2 = (X / 2) / (p : ℝ) by ring, div_lt_iff₀ (by linarith)]
            linarith
          · rw [le_div_iff₀ (by linarith)]; linarith
          · rcases hodd with ⟨r, hr⟩
            by_contra hev
            rw [Nat.not_odd_iff_even] at hev
            rcases hev with ⟨s, hs⟩
            dsimp only at hs
            have : k = 2 * (p * s) := by rw [← hmul, hs]; ring
            omega
        · intro k1 hk1 k2 hk2 heq
          dsimp only at heq
          have hd1 : p ∣ k1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk1).1).2 ▸ Nat.minFac_dvd k1
          have hd2 : p ∣ k2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hk2).1).2 ▸ Nat.minFac_dvd k2
          rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, heq]
      · have get_dvd : ∀ k ∈ (fib p).filter (fun k => ¬ p < (k / p).minFac), p ^ 2 ∣ k := by
          intro k hk
          obtain ⟨hkf, hnot⟩ := Finset.mem_filter.mp hk
          obtain ⟨hkC, hkmf⟩ := Finset.mem_filter.mp hkf
          obtain ⟨hko, hnp⟩ := Finset.mem_filter.mp hkC
          obtain ⟨hlo, _, _, _⟩ := (mem_oddRough (by linarith)).mp hko
          have hpdvd : p ∣ k := hkmf ▸ Nat.minFac_dvd k
          have hmul : p * (k / p) = k := Nat.mul_div_cancel' hpdvd
          have hkp_gt1 : 1 < k / p := by
            by_contra hle1
            rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.le_of_not_lt hle1) with h0 | h1
            · rw [h0, mul_zero] at hmul; subst hmul; norm_num at hlo; linarith
            · rw [h1, mul_one] at hmul; subst hmul; exact hnp hp
          have hge_p : p ≤ (k / p).minFac := by
            have hq := Nat.minFac_prime (by omega : k / p ≠ 1)
            have hqdvd : (k / p).minFac ∣ k := (Nat.minFac_dvd (k / p)).trans (Nat.div_dvd_of_dvd hpdvd)
            calc
              p = k.minFac := hkmf.symm
              _ ≤ (k / p).minFac := Nat.minFac_le_of_dvd hq.two_le hqdvd
          have heq_p : (k / p).minFac = p := by omega
          have h1 : p ∣ k / p := by
            have hdvd := Nat.minFac_dvd (k / p)
            rwa [heq_p] at hdvd
          rcases h1 with ⟨r, hr⟩
          exact ⟨r, by rw [← hmul, hr]; ring⟩
        refine Finset.card_le_card_of_injOn (fun k => k / (p ^ 2)) ?_ ?_
        · intro k hk
          have hk' : k ∈ (fib p).filter (fun k => ¬ p < (k / p).minFac) := Finset.mem_coe.mp hk
          have hp2dvd : p ^ 2 ∣ k := get_dvd k hk'
          obtain ⟨hkf, _⟩ := Finset.mem_filter.mp hk'
          obtain ⟨hkC, _⟩ := Finset.mem_filter.mp hkf
          obtain ⟨hko, _⟩ := Finset.mem_filter.mp hkC
          obtain ⟨hlo, hhi, _, _⟩ := (mem_oddRough (by linarith)).mp hko
          have hr_pos : 1 ≤ k / p ^ 2 := by
            have h2 : p ^ 2 * (k / p ^ 2) = k := Nat.mul_div_cancel' hp2dvd
            by_contra h0
            have hq0 : k / p ^ 2 = 0 := Nat.eq_zero_of_not_pos (by omega)
            rw [hq0, mul_zero] at h2; subst h2; norm_num at hlo; linarith
          have hr_le : k / p ^ 2 ≤ ⌊X / (p : ℝ) ^ 2⌋₊ := by
            rw [Nat.le_floor_iff (by positivity), le_div_iff₀ (by positivity)]
            have h2 : (k / p ^ 2 : ℕ) * p ^ 2 = k := by
              rw [mul_comm]; exact Nat.mul_div_cancel' hp2dvd
            have h2R : ((k / p ^ 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 = (k : ℝ) := by exact_mod_cast h2
            linarith
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩)
        · intro k1 hk1 k2 hk2 heq
          dsimp only at heq
          rw [← Nat.mul_div_cancel' (get_dvd k1 (Finset.mem_coe.mp hk1)),
              ← Nat.mul_div_cancel' (get_dvd k2 (Finset.mem_coe.mp hk2)), heq]
    have hM2 : (M2.card : ℝ) ≤ X / (p : ℝ) ^ 2 := by
      dsimp only [M2]
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le (by positivity)
    have hcast : ((fib p).card : ℝ) ≤ (M1.card : ℝ) + (M2.card : ℝ) := by exact_mod_cast hinj
    dsimp only [PhiOdd, M1, t] at hcast ⊢
    linarith
  rw [hsplit_card, hC_card, Nat.cast_add, Nat.cast_sum]
  constructor
  · exact add_le_add le_rfl (Finset.sum_le_sum fun p hp => Nat.cast_le.mpr (hfib_lo p hp))
  · exact add_le_add le_rfl (Finset.sum_le_sum hfib_hi)

end

end Conjectures.TriangleLogSaving.Lc1Aux
