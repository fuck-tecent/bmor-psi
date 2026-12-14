import Conjectures.Tfc.Tf078.TrialAndLog
import Mathlib.NumberTheory.ZetaValues

open MeasureTheory Real Set Filter Topology
open scoped ENNReal

namespace Tf078Helpers

/-! ### Section 0: Small Measurability and Finset Helpers -/

lemma measurable_log_ratio : Measurable (fun r : ℝ => Real.log ((1 + r) / (1 - r))) :=
  Real.measurable_log.comp ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id))

lemma measurable_log_abs_ratio_prod :
    Measurable (fun p : ℝ × ℝ => Real.log (|(p.1 + p.2) / (p.1 - p.2)|)) :=
  Real.measurable_log.comp (continuous_abs.measurable.comp
    ((measurable_fst.add measurable_snd).div (measurable_fst.sub measurable_snd)))

lemma continuousOn_finset_sum_aux {ι : Type*} {f : ι → ℝ → ℝ} {s : Set ℝ} (t : Finset ι)
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i ∈ t, f i x) s := by
  classical
  induction t using Finset.induction with
  | empty => simp [continuousOn_const]
  | insert a t ha ih =>
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma intervalIntegrable_finset_sum_aux {ι : Type*} {f : ι → ℝ → ℝ} {a b : ℝ} (t : Finset ι)
    (hf : ∀ i ∈ t, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert c s hc ih =>
    have heq : (fun x => ∑ i ∈ insert c s, f i x) = fun x => f c x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert hc
    rw [heq]
    exact (hf c (Finset.mem_insert_self c s)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma intervalIntegral_finset_sum_aux {ι : Type*} {f : ι → ℝ → ℝ} {a b : ℝ} (t : Finset ι)
    (hf : ∀ i ∈ t, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ t, f i x = ∑ i ∈ t, ∫ x in a..b, f i x := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert c t hc ih =>
    have heq : (fun x => ∑ i ∈ insert c t, f i x) = fun x => f c x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hc
    have hrest : IntervalIntegrable (fun x => ∑ i ∈ t, f i x) volume a b :=
      intervalIntegrable_finset_sum_aux t (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [heq, intervalIntegral.integral_add (hf c (Finset.mem_insert_self c t)) hrest,
      Finset.sum_insert hc, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma tendsto_finset_sum_aux {ι α : Type*} {l : Filter α} {f : ι → α → ℝ} {b : ι → ℝ} (t : Finset ι)
    (hf : ∀ i ∈ t, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x => ∑ i ∈ t, f i x) l (𝓝 (∑ i ∈ t, b i)) := by
  classical
  induction t using Finset.induction with
  | empty => simp [tendsto_const_nhds]
  | insert a t ha ih =>
    have heq : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-! ### Section 1: Exact log^2 Integrals and Hilbert-Schmidt Norm (||T||_HS^2 = 1/3) -/

lemma tendsto_mul_log_sq_nhdsGT_zero :
    Tendsto (fun x : ℝ => x * (Real.log x) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Real.sqrt_pos.mpr hx
  have hcomp := tendsto_mul_log_nhdsGT_zero.comp hsqrt
  have hsq : Tendsto (fun x : ℝ => 4 * (Real.sqrt x * Real.log (Real.sqrt x)) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 := (hcomp.pow 2).const_mul (4 : ℝ)
    simpa using h1
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hpos : 0 < x := hx
  rw [Real.log_sqrt hpos.le, mul_pow, Real.sq_sqrt hpos.le]
  ring

lemma integrableOn_log_sq : IntegrableOn (fun t : ℝ => (Real.log t) ^ 2) (Ioo (0 : ℝ) 1) := by
  have hpow : IntegrableOn (fun t : ℝ => 16 * t ^ (-(1 / 2 : ℝ))) (Ioo (0 : ℝ) 1) := by
    have hi : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume (0 : ℝ) 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hi).const_mul 16
  refine hpow.mono' (Real.measurable_log.pow_const 2).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Filter.Eventually.of_forall (fun t ht => ?_)
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  set s : ℝ := Real.sqrt (Real.sqrt t)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ht0)
  have hs1 : s < 1 := by
    have h1 : Real.sqrt t < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    rw [Real.sqrt_lt' (by norm_num)]; linarith
  have hs2 : s ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg t)
  have hs4 : s ^ 4 = t := by
    have : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [this, hs2, Real.sq_sqrt ht0.le]
  have hlog_eq : Real.log t = 4 * Real.log s := by
    rw [← hs4, Real.log_pow]; norm_num
  have hlog_neg : -Real.log s ≤ s⁻¹ := by
    have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hs0)
    rw [Real.log_inv] at hinv
    linarith
  have hlog_nn : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs0.le hs1.le)
  have hsq : (Real.log t) ^ 2 ≤ 16 * (s ^ 2)⁻¹ := by
    rw [hlog_eq]
    have h1 : (-Real.log s) ^ 2 ≤ (s⁻¹) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_neg 2
    rw [inv_pow] at h1
    nlinarith
  have hrpow : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
  rw [hrpow, ← hs2]
  exact hsq

lemma integrableOn_log_ratio_sq :
    IntegrableOn (fun r : ℝ => (Real.log ((1 + r) / (1 - r))) ^ 2) (Ioo (0 : ℝ) 1) := by
  have hsub : IntegrableOn (fun r : ℝ => (Real.log (1 - r)) ^ 2) (Ioo (0 : ℝ) 1) := by
    have hi : IntervalIntegrable (fun t : ℝ => (Real.log t) ^ 2) volume (0 : ℝ) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr integrableOn_log_sq
    have hcomp := (hi.comp_sub_left (1 : ℝ)).symm
    simp only [sub_zero, sub_self] at hcomp
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hcomp
  have hdom : IntegrableOn (fun r : ℝ => 2 * (Real.log 2) ^ 2 + 2 * (Real.log (1 - r)) ^ 2) (Ioo (0 : ℝ) 1) :=
    (integrableOn_const (C := 2 * (Real.log 2) ^ 2) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)).add
      (hsub.const_mul 2)
  refine hdom.mono' (measurable_log_ratio.pow_const 2).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Filter.Eventually.of_forall (fun r hr => ?_)
  have h1r : 0 < 1 - r := by linarith [hr.2]
  have h1pr : 0 < 1 + r := by linarith [hr.1]
  have hlog : Real.log ((1 + r) / (1 - r)) = Real.log (1 + r) - Real.log (1 - r) :=
    Real.log_div h1pr.ne' h1r.ne'
  have h1 : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith [hr.1])
  have h2 : Real.log (1 + r) ≤ Real.log 2 := Real.log_le_log h1pr (by linarith [hr.2])
  have h4 : (Real.log (1 + r) - Real.log (1 - r)) ^ 2 ≤ 2 * (Real.log (1 + r)) ^ 2 + 2 * (Real.log (1 - r)) ^ 2 := by
    nlinarith [sq_nonneg (Real.log (1 + r) + Real.log (1 - r))]
  have h5 : (Real.log (1 + r)) ^ 2 ≤ (Real.log 2) ^ 2 := pow_le_pow_left₀ h1 h2 2
  rw [hlog, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  linarith

lemma integrableOn_neg_log_mul_pow (n : ℕ) :
    IntegrableOn (fun t : ℝ => (-Real.log t) * t ^ n) (Ioo (0 : ℝ) 1) := by
  have hlog : IntegrableOn (fun t : ℝ => -Real.log t) (Ioo (0 : ℝ) 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
      intervalIntegral.intervalIntegrable_log').neg
  have hmul := hlog.bdd_mul (c := (1 : ℝ)) (continuous_pow n).aestronglyMeasurable (by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall (fun t ht => by
      change ‖t ^ n‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht.1.le n)]
      exact pow_le_one₀ ht.1.le ht.2.le))
  exact hmul.congr (Filter.Eventually.of_forall (fun t => by ring))

private lemma tendsto_intervalIntegral_left_zero {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (0 : ℝ) 1) :
    Tendsto (fun a : ℝ => ∫ t in a..1, f t) (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..1, f t)) := by
  have hprim : Tendsto (fun a : ℝ => ∫ t in (0 : ℝ)..a, f t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc := (intervalIntegral.continuousOn_primitive_interval' hf Set.left_mem_uIcc).continuousWithinAt
      Set.left_mem_uIcc
    have ht := hc.tendsto
    have h0 : ∫ t in (0 : ℝ)..0, f t = 0 := intervalIntegral.integral_same
    rw [h0] at ht
    refine ht.mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with a ha
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact ⟨ha.1.le, ha.2.le⟩
  have hsub : Tendsto (fun a : ℝ => (∫ t in (0 : ℝ)..1, f t) - (∫ t in (0 : ℝ)..a, f t))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ t in (0 : ℝ)..1, f t)) := by
    simpa using tendsto_const_nhds.sub hprim
  refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with a ha
  have h1 : IntervalIntegrable f volume 0 a := hf.mono_set (Set.uIcc_subset_uIcc_left ⟨ha.1.le, ha.2.le⟩)
  have h2 : IntervalIntegrable f volume a 1 := hf.mono_set (Set.uIcc_subset_uIcc_right ⟨ha.1.le, ha.2.le⟩)
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  linarith

lemma integral_neg_log_mul_pow (n : ℕ) :
    ∫ t in Ioo (0 : ℝ) 1, (-Real.log t) * t ^ n = 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hint : IntervalIntegrable (fun t : ℝ => (-Real.log t) * t ^ n) volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr (integrableOn_neg_log_mul_pow n)
  let F : ℝ → ℝ := fun t => -(t ^ (n + 1) / ((n : ℝ) + 1)) * Real.log t + t ^ (n + 1) / ((n : ℝ) + 1) ^ 2
  have hEq : ∀ a ∈ Ioo (0 : ℝ) 1,
      ∫ t in a..1, (-Real.log t) * t ^ n = 1 / ((n : ℝ) + 1) ^ 2 - F a := by
    intro a ha
    have hderiv : ∀ t ∈ Set.uIcc a (1 : ℝ), HasDerivAt F ((-Real.log t) * t ^ n) t := by
      intro t ht
      rw [Set.uIcc_of_le ha.2.le] at ht
      have ht0 : 0 < t := lt_of_lt_of_le ha.1 ht.1
      have hpow : HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n : ℝ) + 1) * t ^ n) t := by
        simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (n + 1) t
      have h1 : HasDerivAt (fun x : ℝ => -(x ^ (n + 1) / ((n : ℝ) + 1))) (-(t ^ n)) t := by
        have h := (hpow.div_const ((n : ℝ) + 1)).neg
        refine h.congr_deriv ?_
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
      have h2 : HasDerivAt (fun x : ℝ => x ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (t ^ n / ((n : ℝ) + 1)) t := by
        have h := hpow.div_const (((n : ℝ) + 1) ^ 2)
        refine h.congr_deriv ?_
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hne]
      have hprod := (h1.mul (Real.hasDerivAt_log ht0.ne')).add h2
      refine hprod.congr_deriv ?_
      have hne : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne, ht0.ne']
      ring
    have hcont : ContinuousOn (fun t : ℝ => (-Real.log t) * t ^ n) (Set.uIcc a (1 : ℝ)) := by
      rw [Set.uIcc_of_le ha.2.le]
      exact (ContinuousOn.log continuousOn_id (fun t (ht : t ∈ Icc a 1) => (lt_of_lt_of_le ha.1 ht.1).ne')).neg.mul
        (continuousOn_id.pow n)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    dsimp only [F]
    rw [Real.log_one, mul_zero, zero_add, one_pow]
  have hTend_int := tendsto_intervalIntegral_left_zero hint
  have hTend_F : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (-(t ^ n / ((n : ℝ) + 1))) * (t * Real.log t)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => -(t ^ n / ((n : ℝ) + 1))) := by fun_prop
      have h := ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).mul tendsto_mul_log_nhdsGT_zero
      simpa using h
    have h2 : Tendsto (fun t : ℝ => t ^ (n + 1) / ((n : ℝ) + 1) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => t ^ (n + 1) / ((n : ℝ) + 1) ^ 2) := by fun_prop
      simpa [zero_pow (Nat.succ_ne_zero n)] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hadd := h1.add h2
    rw [add_zero] at hadd
    refine hadd.congr (fun t => ?_)
    dsimp only [F]; rw [pow_succ]; ring
  have hTend_rhs : Tendsto (fun a : ℝ => 1 / ((n : ℝ) + 1) ^ 2 - F a) (𝓝[>] (0 : ℝ))
      (𝓝 (1 / ((n : ℝ) + 1) ^ 2)) := by
    simpa using tendsto_const_nhds.sub hTend_F
  have hTend_eq : Tendsto (fun a : ℝ => 1 / ((n : ℝ) + 1) ^ 2 - F a) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ t in (0 : ℝ)..1, (-Real.log t) * t ^ n)) := by
    refine hTend_int.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with a ha
    exact hEq a ha
  exact tendsto_nhds_unique hTend_eq hTend_rhs

private lemma alt_zeta_partial_sum (N : ℕ) :
    ∑ n ∈ Finset.range (2 * N), (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2 =
      (∑ k ∈ Finset.range (2 * N + 1), (1 : ℝ) / (k : ℝ) ^ 2) -
      (1 / 2 : ℝ) * (∑ m ∈ Finset.range (N + 1), (1 : ℝ) / (m : ℝ) ^ 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hR1 : 2 * (N + 1) + 1 = (2 * N + 1) + 2 := by omega
    have hL : 2 * (N + 1) = (2 * N) + 2 := by omega
    have h1 : ∑ n ∈ Finset.range (2 * N + 2), (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2 =
        (∑ n ∈ Finset.range (2 * N), (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) +
        (-1 : ℝ) ^ (2 * N) / ((2 * N : ℕ) + 1 : ℝ) ^ 2 +
        (-1 : ℝ) ^ (2 * N + 1) / ((2 * N + 1 : ℕ) + 1 : ℝ) ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h2 : ∑ k ∈ Finset.range ((2 * N + 1) + 2), (1 : ℝ) / (k : ℝ) ^ 2 =
        (∑ k ∈ Finset.range (2 * N + 1), (1 : ℝ) / (k : ℝ) ^ 2) +
        (1 : ℝ) / ((2 * N + 1 : ℕ) : ℝ) ^ 2 + (1 : ℝ) / ((2 * N + 2 : ℕ) : ℝ) ^ 2 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h3 : ∑ m ∈ Finset.range (N + 1 + 1), (1 : ℝ) / (m : ℝ) ^ 2 =
        (∑ m ∈ Finset.range (N + 1), (1 : ℝ) / (m : ℝ) ^ 2) + (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 :=
      Finset.sum_range_succ _ _
    rw [hR1, hL, h1, h2, h3, ih]
    have hpow1 : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
    have hpow2 : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, hpow1]; norm_num
    rw [hpow1, hpow2]
    push_cast
    have hne : (N : ℝ) + 1 ≠ 0 := by positivity
    have h2eq : (1 : ℝ) / (2 * (N : ℝ) + 1 + 1) ^ 2 = (1 / 4 : ℝ) / ((N : ℝ) + 1) ^ 2 := by
      field_simp [hne]; ring
    have h2eq' : (1 : ℝ) / (2 * (N : ℝ) + 2) ^ 2 = (1 / 4 : ℝ) / ((N : ℝ) + 1) ^ 2 := by
      field_simp [hne]; ring
    have h2neg : (-1 : ℝ) / (2 * (N : ℝ) + 1 + 1) ^ 2 = -((1 / 4 : ℝ) / ((N : ℝ) + 1) ^ 2) := by
      field_simp [hne]; ring
    rw [h2neg, h2eq']
    ring

lemma integral_neg_log_div_one_add :
    ∫ t in Ioo (0 : ℝ) 1, (-Real.log t) / (1 + t) = Real.pi ^ 2 / 12 := by
  set I : ℝ := ∫ t in Ioo (0 : ℝ) 1, (-Real.log t) / (1 + t)
  have hlog : IntegrableOn (fun t : ℝ => -Real.log t) (Ioo (0 : ℝ) 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
      intervalIntegral.intervalIntegrable_log').neg
  have hinv_c : ContinuousOn (fun t : ℝ => (1 + t)⁻¹) (Icc 0 1) :=
    (continuousOn_const.add continuousOn_id).inv₀ (fun t ht => by change 1 + t ≠ 0; linarith [ht.1])
  have hdiff_bound : ∀ N : ℕ,
      |I - ∑ n ∈ Finset.range (2 * N), (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2| ≤ 1 / ((2 * (N : ℝ)) + 1) ^ 2 := by
    intro N
    have hgeom : ∀ t ∈ Ioo (0 : ℝ) 1,
        (-Real.log t) / (1 + t) =
          (∑ n ∈ Finset.range (2 * N), (-1 : ℝ) ^ n * ((-Real.log t) * t ^ n)) +
          ((-Real.log t) * t ^ (2 * N)) / (1 + t) := by
      intro t ht
      have h1t : 1 + t ≠ 0 := by linarith [ht.1]
      have hgs : (1 + t) * ∑ n ∈ Finset.range (2 * N), (-t) ^ n = 1 - t ^ (2 * N) := by
        have h := geom_sum_mul (-t) (2 * N)
        have heven : (-t) ^ (2 * N) = t ^ (2 * N) := by rw [pow_mul, neg_sq, ← pow_mul]
        rw [heven] at h
        have h1 : (∑ n ∈ Finset.range (2 * N), (-t) ^ n) * (-t - 1) = -((1 + t) * ∑ n ∈ Finset.range (2 * N), (-t) ^ n) := by ring
        linarith
      have hsum_eq : ∑ n ∈ Finset.range (2 * N), (-1 : ℝ) ^ n * ((-Real.log t) * t ^ n) =
          (-Real.log t) * ∑ n ∈ Finset.range (2 * N), (-t) ^ n := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [show (-t) ^ n = (-1 : ℝ) ^ n * t ^ n by rw [← mul_pow]; ring]
        ring
      rw [hsum_eq]
      field_simp [h1t]
      linear_combination Real.log t * hgs
    have hterm_int : ∀ n ∈ Finset.range (2 * N),
        IntegrableOn (fun t : ℝ => (-1 : ℝ) ^ n * ((-Real.log t) * t ^ n)) (Ioo (0 : ℝ) 1) :=
      fun n _ => (integrableOn_neg_log_mul_pow n).const_mul _
    have hrem_int : IntegrableOn (fun t : ℝ => ((-Real.log t) * t ^ (2 * N)) / (1 + t)) (Ioo (0 : ℝ) 1) := by
      refine ((integrableOn_neg_log_mul_pow (2 * N)).bdd_mul (c := (1 : ℝ))
        (hinv_c.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioo_subset_Icc_self) ?_).congr
        (Filter.Eventually.of_forall (fun t => by ring))
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall (fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith [ht.1]))]
        exact inv_le_one_of_one_le₀ (by linarith [ht.1]))
    have hI_eq : I = (∑ n ∈ Finset.range (2 * N), (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) +
        ∫ t in Ioo (0 : ℝ) 1, ((-Real.log t) * t ^ (2 * N)) / (1 + t) := by
      dsimp only [I]
      rw [setIntegral_congr_fun measurableSet_Ioo hgeom,
        integral_add (integrable_finset_sum_aux (Finset.range (2 * N)) hterm_int) hrem_int,
        integral_finset_sum_aux (Finset.range (2 * N)) hterm_int]
      congr 1
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [integral_const_mul, integral_neg_log_mul_pow n]; ring
    have hrem_nn : 0 ≤ ∫ t in Ioo (0 : ℝ) 1, ((-Real.log t) * t ^ (2 * N)) / (1 + t) := by
      refine setIntegral_nonneg measurableSet_Ioo (fun t ht => ?_)
      have hnl : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
      have h1t : 0 ≤ 1 + t := by linarith [ht.1]
      exact div_nonneg (mul_nonneg hnl (pow_nonneg ht.1.le _)) h1t
    have hrem_le : ∫ t in Ioo (0 : ℝ) 1, ((-Real.log t) * t ^ (2 * N)) / (1 + t) ≤ 1 / ((2 * (N : ℝ)) + 1) ^ 2 := by
      have hm := setIntegral_mono_on hrem_int (integrableOn_neg_log_mul_pow (2 * N)) measurableSet_Ioo (fun t ht => by
        have hnl : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
        exact div_le_self (mul_nonneg hnl (pow_nonneg ht.1.le _)) (by linarith [ht.1]))
      rw [integral_neg_log_mul_pow (2 * N)] at hm
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hm
    rw [show I - ∑ n ∈ Finset.range (2 * N), (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2 =
        ∫ t in Ioo (0 : ℝ) 1, ((-Real.log t) * t ^ (2 * N)) / (1 + t) by linarith,
      abs_of_nonneg hrem_nn]
    exact hrem_le
  have hTend_I : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N), (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) atTop (𝓝 I) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun N : ℕ => 1 / (2 * (N : ℝ) + 1) ^ 2) (fun _ => norm_nonneg _) (fun N => ?_) ?_
    · rw [Real.norm_eq_abs, abs_sub_comm]; exact hdiff_bound N
    · have h1 : Tendsto (fun N : ℕ => (2 * (N : ℝ) + 1) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp
          (((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2))).atTop_add tendsto_const_nhds)
      exact (tendsto_inv_atTop_zero.comp h1).congr (fun N => by simp [one_div])
  have hZ : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, (1 : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 (Real.pi ^ 2 / 6)) :=
    hasSum_zeta_two.tendsto_sum_nat
  have hZ1 : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N + 1), (1 : ℝ) / (k : ℝ) ^ 2) atTop (𝓝 (Real.pi ^ 2 / 6)) :=
    hZ.comp ((tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ 2 * N + 1)) tendsto_id)
  have hZ2 : Tendsto (fun N : ℕ => ∑ m ∈ Finset.range (N + 1), (1 : ℝ) / (m : ℝ) ^ 2) atTop (𝓝 (Real.pi ^ 2 / 6)) :=
    hZ.comp ((tendsto_atTop_mono (fun N => by omega : ∀ N, N ≤ N + 1)) tendsto_id)
  have hTend_pi : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N), (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2)
      atTop (𝓝 (Real.pi ^ 2 / 12)) := by
    have hsub := hZ1.sub (hZ2.const_mul (1 / 2 : ℝ))
    have hval : Real.pi ^ 2 / 6 - (1 / 2 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 12 := by ring
    rw [hval] at hsub
    exact hsub.congr (fun N => (alt_zeta_partial_sum N).symm)
  exact tendsto_nhds_unique hTend_I hTend_pi

lemma integral_log_ratio_sq :
    ∫ r in Ioo (0 : ℝ) 1, (Real.log ((1 + r) / (1 - r))) ^ 2 = Real.pi ^ 2 / 3 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hint_L : IntervalIntegrable (fun r : ℝ => (Real.log ((1 + r) / (1 - r))) ^ 2) volume (0 : ℝ) 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr integrableOn_log_ratio_sq
  have hint_R : IntervalIntegrable (fun t : ℝ => (-Real.log t) / (1 + t)) volume (0 : ℝ) 1 := by
    have hlog : IntegrableOn (fun t : ℝ => -Real.log t) (Ioo (0 : ℝ) 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp
        intervalIntegral.intervalIntegrable_log').neg
    have hc : ContinuousOn (fun t : ℝ => (1 + t)⁻¹) (Icc 0 1) :=
      (continuousOn_const.add continuousOn_id).inv₀ (fun t ht => by change 1 + t ≠ 0; linarith [ht.1])
    have hi : IntegrableOn (fun t : ℝ => (-Real.log t) / (1 + t)) (Ioo (0 : ℝ) 1) :=
      (hlog.bdd_mul (c := (1 : ℝ)) (hc.aestronglyMeasurable measurableSet_Icc |>.mono_set Ioo_subset_Icc_self) (by
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall (fun t ht => by
          rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith [ht.1]))]
          exact inv_le_one_of_one_le₀ (by linarith [ht.1])))).congr (Filter.Eventually.of_forall (fun t => by ring))
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hi
  have hEq : ∀ a ∈ Ioo (0 : ℝ) 1,
      ∫ r in (0 : ℝ)..((1 - a) / (1 + a)), (Real.log ((1 + r) / (1 - r))) ^ 2 =
        -(2 * a / (1 + a)) * (Real.log a) ^ 2 + 4 * ∫ t in a..1, (-Real.log t) / (1 + t) := by
    intro a ha
    let φ : ℝ → ℝ := fun t => (1 - t) / (1 + t)
    have hφ_deriv : ∀ t ∈ Set.uIcc a (1 : ℝ), HasDerivAt φ (-2 / (1 + t) ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le ha.2.le] at ht
      have h1t : 1 + t ≠ 0 := by linarith [ht.1, ha.1]
      have h := ((hasDerivAt_id t).const_sub 1).div ((hasDerivAt_id t).const_add 1) h1t
      refine h.congr_deriv ?_
      simp only [id_eq]
      field_simp [h1t]; ring
    have hφ'_cont : ContinuousOn (fun t : ℝ => -2 / (1 + t) ^ 2) (Set.uIcc a (1 : ℝ)) := by
      rw [Set.uIcc_of_le ha.2.le]
      exact continuousOn_const.div ((continuousOn_const.add continuousOn_id).pow 2)
        (fun t ht => (pow_pos (by linarith [ht.1, ha.1] : 0 < 1 + t) 2).ne')
    have hf_cont : ContinuousOn (fun r : ℝ => (Real.log ((1 + r) / (1 - r))) ^ 2) (φ '' Set.uIcc a (1 : ℝ)) := by
      rintro r ⟨t, ht, rfl⟩
      rw [Set.uIcc_of_le ha.2.le] at ht
      have ht0 : 0 < t := lt_of_lt_of_le ha.1 ht.1
      have h1t : 0 < 1 + t := by linarith
      have hr1 : 1 - φ t ≠ 0 := by
        dsimp only [φ]
        have hrew : 1 - (1 - t) / (1 + t) = 2 * t / (1 + t) := by field_simp [h1t.ne']; ring
        rw [hrew]; positivity
      have hr_pos : 0 < (1 + φ t) / (1 - φ t) := by
        dsimp only [φ]
        have hrew : (1 + (1 - t) / (1 + t)) / (1 - (1 - t) / (1 + t)) = 1 / t := by
          field_simp [h1t.ne', ht0.ne']; ring
        rw [hrew]; positivity
      have hrat_cont : ContinuousAt (fun r : ℝ => (1 + r) / (1 - r)) (φ t) :=
        (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) hr1
      exact ((hrat_cont.log hr_pos.ne').pow 2).continuousWithinAt
    have hsub := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hf_cont
    have hφa : φ a = (1 - a) / (1 + a) := rfl
    have hφ1 : φ 1 = 0 := by dsimp only [φ]; norm_num
    rw [hφa, hφ1, intervalIntegral.integral_symm (0 : ℝ) ((1 - a) / (1 + a))] at hsub
    have hsub2 : ∫ r in (0 : ℝ)..((1 - a) / (1 + a)), (Real.log ((1 + r) / (1 - r))) ^ 2 =
        ∫ t in a..1, (2 / (1 + t) ^ 2) * (Real.log t) ^ 2 := by
      have hneg := congrArg Neg.neg hsub
      simp only [neg_neg, ← intervalIntegral.integral_neg] at hneg
      rw [← hneg]
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le ha.2.le] at ht
      have ht0 : 0 < t := lt_of_lt_of_le ha.1 ht.1
      have h1t : 0 < 1 + t := by linarith
      have hrat : (1 + φ t) / (1 - φ t) = t⁻¹ := by
        dsimp only [φ]; field_simp [h1t.ne', ht0.ne']; ring
      simp only [Function.comp_apply]
      rw [hrat, Real.log_inv, neg_sq]; ring
    rw [hsub2]
    let G : ℝ → ℝ := fun t => (2 * t / (1 + t)) * (Real.log t) ^ 2
    have hG_deriv : ∀ t ∈ Set.uIcc a (1 : ℝ),
        HasDerivAt G ((2 / (1 + t) ^ 2) * (Real.log t) ^ 2 - 4 * ((-Real.log t) / (1 + t))) t := by
      intro t ht
      rw [Set.uIcc_of_le ha.2.le] at ht
      have ht0 : 0 < t := lt_of_lt_of_le ha.1 ht.1
      have h1t : 0 < 1 + t := by linarith
      have h1 : HasDerivAt (fun x : ℝ => 2 * x / (1 + x)) (2 / (1 + t) ^ 2) t := by
        have h := ((hasDerivAt_id t).const_mul 2).div ((hasDerivAt_id t).const_add 1) h1t.ne'
        refine h.congr_deriv ?_; simp only [id_eq]; field_simp [h1t.ne']; ring
      have h2 : HasDerivAt (fun x : ℝ => (Real.log x) ^ 2) (2 * Real.log t / t) t := by
        have h := (Real.hasDerivAt_log ht0.ne').pow 2
        refine h.congr_deriv ?_; norm_num; field_simp [ht0.ne']
      have hprod := h1.mul h2
      refine hprod.congr_deriv ?_
      field_simp [ht0.ne', h1t.ne']; ring
    have hcA : ContinuousOn (fun t : ℝ => (2 / (1 + t) ^ 2) * (Real.log t) ^ 2) (Set.uIcc a (1 : ℝ)) := by
      rw [Set.uIcc_of_le ha.2.le]
      exact ((continuousOn_const (c := (2 : ℝ))).div ((continuousOn_const.add continuousOn_id).pow 2)
        (fun t (ht : t ∈ Icc a 1) => by change (1 + t) ^ 2 ≠ 0; exact (pow_pos (by linarith [ht.1, ha.1] : 0 < 1 + t) 2).ne')).mul
        ((ContinuousOn.log continuousOn_id (fun t (ht : t ∈ Icc a 1) => (lt_of_lt_of_le ha.1 ht.1).ne')).pow 2)
    have hcB : ContinuousOn (fun t : ℝ => 4 * ((-Real.log t) / (1 + t))) (Set.uIcc a (1 : ℝ)) := by
      rw [Set.uIcc_of_le ha.2.le]
      exact continuousOn_const.mul ((ContinuousOn.log continuousOn_id
        (fun t (ht : t ∈ Icc a 1) => (lt_of_lt_of_le ha.1 ht.1).ne')).neg.div (continuousOn_const.add continuousOn_id)
        (fun t (ht : t ∈ Icc a 1) => by change 1 + t ≠ 0; linarith [ht.1, ha.1]))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcA.sub hcB).intervalIntegrable
    rw [intervalIntegral.integral_sub hcA.intervalIntegrable hcB.intervalIntegrable,
      intervalIntegral.integral_const_mul] at hFTC
    dsimp only [G] at hFTC
    rw [Real.log_one, zero_pow (by decide), mul_zero, zero_sub] at hFTC
    linarith
  have hTend_L : Tendsto (fun a : ℝ => ∫ r in (0 : ℝ)..((1 - a) / (1 + a)), (Real.log ((1 + r) / (1 - r))) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ r in (0 : ℝ)..1, (Real.log ((1 + r) / (1 - r))) ^ 2)) := by
    have hmap : Tendsto (fun a : ℝ => (1 - a) / (1 + a)) (𝓝[>] (0 : ℝ)) (𝓝[Set.uIcc (0 : ℝ) 1] 1) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hne : (1 : ℝ) + 0 ≠ 0 := by norm_num
        have hc : ContinuousAt (fun a : ℝ => (1 - a) / (1 + a)) 0 :=
          (continuousAt_const.sub continuousAt_id).div (continuousAt_const.add continuousAt_id) hne
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with a ha
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine ⟨div_nonneg (by linarith [ha.2]) (by linarith [ha.1]), ?_⟩
        rw [div_le_one (by linarith [ha.1])]; linarith [ha.1]
    have hc_prim := (intervalIntegral.continuousOn_primitive_interval' hint_L Set.left_mem_uIcc).continuousWithinAt
      Set.right_mem_uIcc
    exact hc_prim.tendsto.comp hmap
  have hTend_R : Tendsto (fun a : ℝ => -(2 * a / (1 + a)) * (Real.log a) ^ 2 + 4 * ∫ t in a..1, (-Real.log t) / (1 + t))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.pi ^ 2 / 3)) := by
    have h1 : Tendsto (fun a : ℝ => -(2 * a / (1 + a)) * (Real.log a) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hne : (1 : ℝ) + 0 ≠ 0 := by norm_num
      have hc : ContinuousAt (fun a : ℝ => -(2 / (1 + a))) 0 :=
        (continuousAt_const.div (continuousAt_const.add continuousAt_id) hne).neg
      have h := (hc.tendsto.mono_left nhdsWithin_le_nhds).mul tendsto_mul_log_sq_nhdsGT_zero
      rw [mul_zero] at h
      exact h.congr (fun a => by ring)
    have h2 : Tendsto (fun a : ℝ => ∫ t in a..1, (-Real.log t) / (1 + t)) (𝓝[>] (0 : ℝ))
        (𝓝 (Real.pi ^ 2 / 12)) := by
      have hval : ∫ t in (0 : ℝ)..1, (-Real.log t) / (1 + t) = Real.pi ^ 2 / 12 := by
        rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact integral_neg_log_div_one_add
      rw [← hval]
      exact tendsto_intervalIntegral_left_zero hint_R
    have hadd := h1.add (h2.const_mul 4)
    have hval : 0 + 4 * (Real.pi ^ 2 / 12) = Real.pi ^ 2 / 3 := by ring
    rwa [hval] at hadd
  have hTend_eq : Tendsto (fun a : ℝ => -(2 * a / (1 + a)) * (Real.log a) ^ 2 + 4 * ∫ t in a..1, (-Real.log t) / (1 + t))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ r in (0 : ℝ)..1, (Real.log ((1 + r) / (1 - r))) ^ 2)) := by
    refine hTend_L.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with a ha
    exact hEq a ha
  exact tendsto_nhds_unique hTend_eq hTend_R

noncomputable def K_ker (r s : ℝ) : ℝ := (1 / Real.pi) * Real.log (|(r + s) / (r - s)|)

lemma measurable_K_ker_prod : Measurable (fun p : ℝ × ℝ => K_ker p.1 p.2) :=
  measurable_const.mul measurable_log_abs_ratio_prod

lemma hs_norm_sq_and_integrable :
    Integrable (fun p : ℝ × ℝ => (K_ker p.1 p.2) ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) ∧
    ∫ r in Ioo (0 : ℝ) 1, ∫ s in Ioo (0 : ℝ) 1, (K_ker r s) ^ 2 = 1 / 3 := by
  have hm : Measurable (fun p : ℝ × ℝ => (K_ker p.1 p.2) ^ 2) := measurable_K_ker_prod.pow_const 2
  have htri : ∀ r ∈ Ioo (0 : ℝ) 1,
      ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2) =
        ENNReal.ofReal (r * (Real.pi ^ 2 / 3)) := by
    intro r hr
    have hcov : ∫ s in Ioo (0 : ℝ) r, (Real.log (|(r + s) / (r - s)|)) ^ 2 =
        r * ∫ u in Ioo (0 : ℝ) 1, (Real.log ((1 + u) / (1 - u))) ^ 2 := by
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1.le,
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hsub := intervalIntegral.integral_comp_mul_left
        (f := fun s : ℝ => (Real.log (|(r + s) / (r - s)|)) ^ 2) (a := (0 : ℝ)) (b := 1) hr.1.ne'
      simp only [mul_zero, mul_one, smul_eq_mul] at hsub
      have hcongr : ∫ u in (0 : ℝ)..1, (Real.log (|(r + r * u) / (r - r * u)|)) ^ 2 =
          ∫ u in (0 : ℝ)..1, (Real.log ((1 + u) / (1 - u))) ^ 2 := by
        rw [intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_of_le (by norm_num),
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
        have hrat : (r + r * u) / (r - r * u) = (1 + u) / (1 - u) := by
          have h1u : 1 - u ≠ 0 := by linarith [hu.2]
          field_simp [hr.1.ne', h1u]
        rw [hrat, abs_of_pos (div_pos (by linarith [hu.1]) (by linarith [hu.2]))]
      rw [hcongr] at hsub
      have hmul := congrArg (fun z : ℝ => r * z) hsub
      have hrhs : r * (r⁻¹ * ∫ s in (0 : ℝ)..r, (Real.log (|(r + s) / (r - s)|)) ^ 2) =
          ∫ s in (0 : ℝ)..r, (Real.log (|(r + s) / (r - s)|)) ^ 2 := by
        rw [← mul_assoc, mul_inv_cancel₀ hr.1.ne', one_mul]
      rw [hrhs] at hmul; exact hmul.symm
    have hint_r : IntegrableOn (fun s : ℝ => (Real.log (|(r + s) / (r - s)|)) ^ 2) (Ioo (0 : ℝ) r) := by
      have hi1 : IntervalIntegrable (fun u : ℝ => (Real.log ((1 + u) / (1 - u))) ^ 2) volume (0 : ℝ) 1 :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr integrableOn_log_ratio_sq
      have hi2 : IntervalIntegrable (fun s : ℝ => (Real.log ((1 + r⁻¹ * s) / (1 - r⁻¹ * s))) ^ 2) volume (0 : ℝ) r := by
        have h := hi1.comp_mul_left (c := r⁻¹)
        have hdiv : (1 : ℝ) / r⁻¹ = r := by field_simp [hr.1.ne']
        simpa [zero_div, hdiv] using h
      have hIoo := (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.1.le).mp hi2
      refine hIoo.congr_fun (fun s hs => ?_) measurableSet_Ioo
      have hrat : (1 + r⁻¹ * s) / (1 - r⁻¹ * s) = (r + s) / (r - s) := by
        have hne : r - s ≠ 0 := by linarith [hs.2]
        field_simp [hr.1.ne', hne]
      dsimp only
      rw [hrat, abs_of_pos (div_pos (by linarith [hr.1, hs.1]) (by linarith [hs.2]))]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_r (Filter.Eventually.of_forall (fun _ => sq_nonneg _)),
      hcov, integral_log_ratio_sq]
  have hprod_lint : ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ((K_ker r s) ^ 2) =
      ENNReal.ofReal (1 / 3) := by
    have hsplit : ∀ r ∈ Ioo (0 : ℝ) 1,
        ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2) =
          (∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2)) +
          (∫⁻ s in Ioo r (1 : ℝ), ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2)) := by
      intro r hr
      have hunion : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] (Ioo (0 : ℝ) r ∪ Ioo r 1 : Set ℝ) := by
        rw [MeasureTheory.ae_eq_set]
        refine ⟨measure_mono_null (fun s hs => ?_) (by simp : volume ({r} : Set ℝ) = 0),
          measure_mono_null (fun s hs => ?_) (by simp : volume ({r} : Set ℝ) = 0)⟩
        · rcases lt_trichotomy s r with hlt | rfl | hgt
          · exfalso; exact hs.2 (Or.inl ⟨hs.1.1, hlt⟩)
          · exact rfl
          · exfalso; exact hs.2 (Or.inr ⟨hgt, hs.1.2⟩)
        · exfalso; apply hs.2
          rcases hs.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨h1, lt_trans h2 hr.2⟩
          · exact ⟨lt_trans hr.1 h1, h2⟩
      rw [Measure.restrict_congr_set hunion, lintegral_union measurableSet_Ioo
        (Set.disjoint_left.mpr (fun _ (h1 : _ ∈ Ioo 0 r) (h2 : _ ∈ Ioo r 1) => lt_asymm h1.2 h2.1))]
    have hL_tot : ∫⁻ r in Ioo (0 : ℝ) 1, ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2) =
        ENNReal.ofReal (Real.pi ^ 2 / 3) := by
      have hm_log : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((Real.log (|(p.1 + p.2) / (p.1 - p.2)|)) ^ 2)) :=
        ENNReal.measurable_ofReal.comp (measurable_log_abs_ratio_prod.pow_const 2)
      have hind1 : ∀ r ∈ Ioo (0 : ℝ) 1,
          ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2) =
            ∫⁻ s in Ioo (0 : ℝ) 1, if s < r then ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2) else 0 := by
        intro r hr
        have hrew : ∀ s : ℝ, (if s < r then ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2) else 0) =
            (Iio r).indicator (fun s => ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2)) s := by
          intro s; by_cases hs : s < r <;> simp [hs]
        simp_rw [hrew]
        rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
        have hcap : Iio r ∩ Ioo (0 : ℝ) 1 = Ioo 0 r := by
          ext s; constructor
          · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨h2, h1, lt_trans h2 hr.2⟩
        rw [hcap]
      have hind2 : ∀ r ∈ Ioo (0 : ℝ) 1,
          ∫⁻ s in Ioo r (1 : ℝ), ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2) =
            ∫⁻ s in Ioo (0 : ℝ) 1, if r < s then ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2) else 0 := by
        intro r hr
        have hrew : ∀ s : ℝ, (if r < s then ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2) else 0) =
            (Ioi r).indicator (fun s => ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2)) s := by
          intro s; by_cases hs : r < s <;> simp [hs]
        simp_rw [hrew]
        rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
        have hcap : Ioi r ∩ Ioo (0 : ℝ) 1 = Ioo r 1 := by
          ext s; constructor
          · rintro ⟨h1, _, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, lt_trans hr.1 h1, h2⟩
        rw [hcap]
      have hm_lt : Measurable (fun p : ℝ × ℝ => if p.2 < p.1 then ENNReal.ofReal ((Real.log (|(p.1 + p.2) / (p.1 - p.2)|)) ^ 2) else 0) :=
        Measurable.ite (measurableSet_lt measurable_snd measurable_fst) hm_log measurable_const
      have hm_gt : Measurable (fun p : ℝ × ℝ => if p.1 < p.2 then ENNReal.ofReal ((Real.log (|(p.1 + p.2) / (p.1 - p.2)|)) ^ 2) else 0) :=
        Measurable.ite (measurableSet_lt measurable_fst measurable_snd) hm_log measurable_const
      have hsymm : ∫⁻ r in Ioo (0 : ℝ) 1, (∫⁻ s in Ioo (0 : ℝ) 1, if r < s then ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2) else 0) =
          ∫⁻ r in Ioo (0 : ℝ) 1, (∫⁻ s in Ioo (0 : ℝ) 1, if s < r then ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2) else 0) := by
        rw [lintegral_lintegral_swap hm_gt.aemeasurable]
        refine lintegral_congr (fun r => lintegral_congr (fun s => ?_))
        by_cases h : s < r
        · rw [if_pos h, if_pos h]
          have heq : |(s + r) / (s - r)| = |(r + s) / (r - s)| := by
            rw [add_comm s r, abs_div, abs_div, abs_sub_comm s r]
          rw [heq]
        · rw [if_neg h, if_neg h]
      rw [setLIntegral_congr_fun measurableSet_Ioo hsplit,
        setLIntegral_congr_fun measurableSet_Ioo (fun r hr => by rw [hind1 r hr, hind2 r hr]),
        lintegral_add_left hm_lt.lintegral_prod_right', hsymm]
      have hhalf : ∫⁻ r in Ioo (0 : ℝ) 1, (∫⁻ s in Ioo (0 : ℝ) 1, if s < r then ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2) else 0) =
          ENNReal.ofReal (Real.pi ^ 2 / 6) := by
        rw [setLIntegral_congr_fun measurableSet_Ioo (fun r hr => by rw [← hind1 r hr, htri r hr])]
        have hc : IntegrableOn (fun r : ℝ => r * (Real.pi ^ 2 / 3)) (Ioo (0 : ℝ) 1) :=
          (show Continuous (fun r : ℝ => r * (Real.pi ^ 2 / 3)) by fun_prop).integrableOn_Icc.mono_set Ioo_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hc ((ae_restrict_iff' measurableSet_Ioo).mpr
          (Filter.Eventually.of_forall (fun r hr => mul_nonneg hr.1.le (by positivity)))),
          integral_mul_const, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_id]
        congr 1; ring
      rw [hhalf, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
    have hK_eq : ∀ r s : ℝ, ENNReal.ofReal ((K_ker r s) ^ 2) =
        ENNReal.ofReal (1 / Real.pi ^ 2) * ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2) := by
      intro r s
      dsimp only [K_ker]
      rw [mul_pow, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    simp_rw [hK_eq]
    have hm_s : ∀ r : ℝ, Measurable (fun s : ℝ => ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2)) :=
      fun r => ENNReal.measurable_ofReal.comp ((Real.measurable_log.comp (continuous_abs.measurable.comp
        ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id)))).pow_const 2)
    have hm_r : Measurable (fun r : ℝ => ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal ((Real.log (|(r + s) / (r - s)|)) ^ 2)) :=
      (ENNReal.measurable_ofReal.comp (measurable_log_abs_ratio_prod.pow_const 2)).lintegral_prod_right'
    simp_rw [lintegral_const_mul _ (hm_s _)]
    rw [lintegral_const_mul _ hm_r, hL_tot, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [Real.pi_pos.ne']
  have hint_prod : Integrable (fun p : ℝ × ℝ => (K_ker p.1 p.2) ^ 2)
      ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.eNorm.aemeasurable]
    have hrew : ∀ r s : ℝ, ‖(K_ker r s) ^ 2‖ₑ = ENNReal.ofReal ((K_ker r s) ^ 2) :=
      fun r s => Real.eNorm_eq_ofReal (sq_nonneg _)
    simp_rw [hrew]
    rw [hprod_lint]; exact ENNReal.ofReal_lt_top
  refine ⟨hint_prod, ?_⟩
  have hof : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((K_ker p.1 p.2) ^ 2)) := ENNReal.measurable_ofReal.comp hm
  rw [← integral_prod _ hint_prod, integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun p => sq_nonneg _)) hm.aestronglyMeasurable,
    lintegral_prod _ hof.aemeasurable, hprod_lint, ENNReal.toReal_ofReal (by norm_num)]

/-! ### Section 2: Exact int_even_log2 and K_odd_integral over Q -/

def oddLogValQ (a : ℕ) : ℚ :=
  (1 / ((a : ℚ) + 1)) * ∑ j ∈ Finset.range (a + 1), 1 / (2 * (j : ℚ) + 1)

def IoddValQ (a b : ℕ) : ℚ :=
  (1 / (2 * (b : ℚ) + 2)) * (oddLogValQ a - oddLogValQ (a + b + 1)) +
    (2 / (2 * (b : ℚ) + 2)) * ∑ j ∈ Finset.range (b + 1),
      1 / ((2 * (j : ℚ) + 1) * (2 * (a : ℚ) + 2 * (b : ℚ) - 2 * (j : ℚ) + 3))

def evenLog2Pi2Q (m : ℕ) : ℚ := 1 / (3 * (2 * (m : ℚ) + 1))

def evenLog2RatQ (m : ℕ) : ℚ :=
  (4 / (2 * (m : ℚ) + 1)) * ∑ j ∈ Finset.range m, oddLogValQ j

def KoddPi2Q (a b : ℕ) : ℚ :=
  (1 / ((2 * (a : ℚ) + 2) * (2 * (b : ℚ) + 2))) *
    (evenLog2Pi2Q 0 - evenLog2Pi2Q (a + 1) - evenLog2Pi2Q (b + 1) + evenLog2Pi2Q (a + b + 2))

def KoddRatQ (a b : ℕ) : ℚ :=
  let d : ℚ := (2 * (a : ℚ) + 2) * (2 * (b : ℚ) + 2)
  (1 / d) * (evenLog2RatQ 0 - evenLog2RatQ (a + 1) - evenLog2RatQ (b + 1) + evenLog2RatQ (a + b + 2)) +
  (2 / d) * (∑ k ∈ Finset.range (b + 1), (1 / (2 * (k : ℚ) + 1)) * (oddLogValQ (b - k) - oddLogValQ (a + b + 1 - k))) +
  (2 / d) * (∑ j ∈ Finset.range (a + 1), (1 / (2 * (j : ℚ) + 1)) * (oddLogValQ (a - j) - oddLogValQ (a + b + 1 - j))) +
  (4 / d) * (∑ j ∈ Finset.range (a + 1), ∑ k ∈ Finset.range (b + 1),
    1 / ((2 * (j : ℚ) + 1) * (2 * (k : ℚ) + 1) * ((2 * a + 2 * b + 3 - 2 * j - 2 * k : ℕ) : ℚ)))

lemma oddLogValQ_cast (a : ℕ) : (oddLogValQ a : ℝ) = oddLogVal a := by
  dsimp only [oddLogValQ, oddLogVal]; push_cast; rfl

lemma IoddValQ_cast (a b : ℕ) : (IoddValQ a b : ℝ) = IoddVal a b := by
  dsimp only [IoddValQ, IoddVal]
  push_cast
  simp_rw [oddLogValQ_cast]

lemma integrableOn_pow_mul_log_ratio_sq (m : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ m * (Real.log ((1 + r) / (1 - r))) ^ 2) (Ioo (0 : ℝ) 1) := by
  have hmul := integrableOn_log_ratio_sq.bdd_mul (c := (1 : ℝ)) (continuous_pow m).aestronglyMeasurable (by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall (fun r hr => by
      change ‖r ^ m‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.1.le m)]
      exact pow_le_one₀ hr.1.le hr.2.le))
  exact hmul.congr (Filter.Eventually.of_forall (fun r => by ring))

lemma int_even_log2 (m : ℕ) :
    ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * m) * (Real.log ((1 + r) / (1 - r))) ^ 2 =
      (evenLog2Pi2Q m : ℝ) * Real.pi ^ 2 + (evenLog2RatQ m : ℝ) := by
  cases m with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, one_mul, evenLog2Pi2Q, evenLog2RatQ, Nat.cast_zero,
      Finset.range_zero, Finset.sum_empty, mul_zero, Rat.cast_zero, add_zero]
    rw [integral_log_ratio_sq]; push_cast; ring
  | succ m' =>
    set m := m' + 1
    have hint_m : IntervalIntegrable (fun r : ℝ => r ^ (2 * m) * (Real.log ((1 + r) / (1 - r))) ^ 2) volume (0 : ℝ) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr (integrableOn_pow_mul_log_ratio_sq (2 * m))
    have hint_0 : IntervalIntegrable (fun r : ℝ => (Real.log ((1 + r) / (1 - r))) ^ 2) volume (0 : ℝ) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr integrableOn_log_ratio_sq
    let H : ℝ → ℝ := fun r => (r ^ (2 * m + 1) - r) * (Real.log ((1 + r) / (1 - r))) ^ 2
    have hEq_t : ∀ t ∈ Ioo (0 : ℝ) 1,
        (2 * (m : ℝ) + 1) * (∫ r in (0 : ℝ)..t, r ^ (2 * m) * (Real.log ((1 + r) / (1 - r))) ^ 2) -
        (∫ r in (0 : ℝ)..t, (Real.log ((1 + r) / (1 - r))) ^ 2) -
        4 * (∑ j ∈ Finset.range m, ∫ r in (0 : ℝ)..t, r ^ (2 * j + 1) * Real.log ((1 + r) / (1 - r))) = H t := by
      intro t ht
      let rhs_fn : ℝ → ℝ := fun r =>
        ((2 * (m : ℝ) + 1) * r ^ (2 * m) - 1) * (Real.log ((1 + r) / (1 - r))) ^ 2 -
        4 * (∑ j ∈ Finset.range m, r ^ (2 * j + 1) * Real.log ((1 + r) / (1 - r)))
      have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) t, HasDerivAt H (rhs_fn r) r := by
        intro r hr
        rw [Set.uIcc_of_le ht.1.le] at hr
        have hr1 : r < 1 := lt_of_le_of_lt hr.2 ht.2
        have h1mr : 0 < 1 - r := by linarith
        have h1pr : 0 < 1 + r := by linarith [hr.1]
        have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith
        have hL_deriv : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - r ^ 2)) r := by
          have hq : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x)) (2 / (1 - r) ^ 2) r := by
            have h := ((hasDerivAt_id r).const_add 1).div ((hasDerivAt_id r).const_sub 1) h1mr.ne'
            refine h.congr_deriv ?_; simp only [id_eq]; field_simp [h1mr.ne']; ring
          have hlog := hq.log (div_pos h1pr h1mr).ne'
          refine hlog.congr_deriv ?_
          have hfac : 1 - r ^ 2 = (1 - r) * (1 + r) := by ring
          field_simp [h1mr.ne', h1pr.ne', h1r2]
          nlinarith [hfac]
        have hL2_deriv : HasDerivAt (fun x : ℝ => (Real.log ((1 + x) / (1 - x))) ^ 2)
            (4 * Real.log ((1 + r) / (1 - r)) / (1 - r ^ 2)) r := by
          have h := hL_deriv.pow 2
          refine h.congr_deriv ?_; field_simp [h1r2]; ring
        have hp_deriv : HasDerivAt (fun x : ℝ => x ^ (2 * m + 1) - x) ((2 * (m : ℝ) + 1) * r ^ (2 * m) - 1) r := by
          have h := (hasDerivAt_pow (2 * m + 1) r).sub (hasDerivAt_id r)
          refine h.congr_deriv ?_; push_cast; ring
        have hprod := hp_deriv.mul hL2_deriv
        refine hprod.congr_deriv ?_
        dsimp only [rhs_fn]
        have hgs : (1 - r ^ 2) * ∑ j ∈ Finset.range m, r ^ (2 * j) = 1 - r ^ (2 * m) := by
          have h := geom_sum_sq m' r
          have hm_eq : m = m' + 1 := rfl
          have h2m : 2 * m = 2 * m' + 2 := by omega
          rw [hm_eq, h2m]; exact h
        have hsum_eq : (1 - r ^ 2) * (∑ j ∈ Finset.range m, r ^ (2 * j + 1) * Real.log ((1 + r) / (1 - r))) =
            -(r ^ (2 * m + 1) - r) * Real.log ((1 + r) / (1 - r)) := by
          have h1 : ∑ j ∈ Finset.range m, r ^ (2 * j + 1) * Real.log ((1 + r) / (1 - r)) =
              (r * Real.log ((1 + r) / (1 - r))) * ∑ j ∈ Finset.range m, r ^ (2 * j) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => by rw [pow_succ]; ring)
          rw [h1]
          have h2 : (1 - r ^ 2) * ((r * Real.log ((1 + r) / (1 - r))) * ∑ j ∈ Finset.range m, r ^ (2 * j)) =
              (r * Real.log ((1 + r) / (1 - r))) * ((1 - r ^ 2) * ∑ j ∈ Finset.range m, r ^ (2 * j)) := by ring
          rw [h2, hgs, pow_succ]; ring
        have h4 : (r ^ (2 * m + 1) - r) * (4 * Real.log ((1 + r) / (1 - r)) / (1 - r ^ 2)) =
            -(4 * ∑ j ∈ Finset.range m, r ^ (2 * j + 1) * Real.log ((1 + r) / (1 - r))) := by
          have hL : (r ^ (2 * m + 1) - r) * (4 * Real.log ((1 + r) / (1 - r)) / (1 - r ^ 2)) =
              (4 * ((r ^ (2 * m + 1) - r) * Real.log ((1 + r) / (1 - r)))) / (1 - r ^ 2) := by ring
          have hR : -(4 * ∑ j ∈ Finset.range m, r ^ (2 * j + 1) * Real.log ((1 + r) / (1 - r))) =
              (-4 * ((1 - r ^ 2) * ∑ j ∈ Finset.range m, r ^ (2 * j + 1) * Real.log ((1 + r) / (1 - r)))) / (1 - r ^ 2) := by
            rw [← mul_assoc, mul_comm (-4), mul_assoc, mul_div_cancel_left₀ _ h1r2]; ring
          rw [hL, hR, hsum_eq]; ring
        linarith
      have hcont_L : ContinuousOn (fun r : ℝ => Real.log ((1 + r) / (1 - r))) (Set.uIcc (0 : ℝ) t) := by
        rw [Set.uIcc_of_le ht.1.le]
        exact ContinuousOn.log ((continuousOn_const.add continuousOn_id).div
          (continuousOn_const.sub continuousOn_id) (fun r hr => by change 1 - r ≠ 0; linarith [hr.2, ht.2]))
          (fun r hr => (div_pos (by linarith [hr.1]) (by linarith [hr.2, ht.2])).ne')
      have hc1 : ContinuousOn (fun r : ℝ => r ^ (2 * m) * (Real.log ((1 + r) / (1 - r))) ^ 2) (Set.uIcc (0 : ℝ) t) :=
        (continuousOn_id.pow (2 * m)).mul (hcont_L.pow 2)
      have hc2 : ContinuousOn (fun r : ℝ => (Real.log ((1 + r) / (1 - r))) ^ 2) (Set.uIcc (0 : ℝ) t) :=
        hcont_L.pow 2
      have hc3 : ∀ j ∈ Finset.range m, ContinuousOn (fun r : ℝ => r ^ (2 * j + 1) * Real.log ((1 + r) / (1 - r))) (Set.uIcc (0 : ℝ) t) :=
        fun j _ => (continuousOn_id.pow (2 * j + 1)).mul hcont_L
      have hcont_rhs : ContinuousOn rhs_fn (Set.uIcc (0 : ℝ) t) := by
        dsimp only [rhs_fn]
        refine (((continuousOn_const.mul (continuousOn_id.pow (2 * m))).sub continuousOn_const).mul (hcont_L.pow 2)).sub ?_
        exact continuousOn_const.mul (continuousOn_finset_sum_aux (Finset.range m) hc3)
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_rhs.intervalIntegrable
      have hH0 : H 0 = 0 := by dsimp only [H]; simp
      rw [hH0, sub_zero] at hFTC
      rw [← hFTC]
      dsimp only [rhs_fn]
      have hint_A : IntervalIntegrable (fun r : ℝ => ((2 * (m : ℝ) + 1) * r ^ (2 * m) - 1) * (Real.log ((1 + r) / (1 - r))) ^ 2) volume 0 t :=
        (((continuousOn_const.mul (continuousOn_id.pow (2 * m))).sub continuousOn_const).mul (hcont_L.pow 2)).intervalIntegrable
      have hint_B : IntervalIntegrable (fun r : ℝ => 4 * ∑ j ∈ Finset.range m, r ^ (2 * j + 1) * Real.log ((1 + r) / (1 - r))) volume 0 t :=
        (continuousOn_const.mul (continuousOn_finset_sum_aux (Finset.range m) hc3)).intervalIntegrable
      rw [intervalIntegral.integral_sub hint_A hint_B, intervalIntegral.integral_const_mul,
        intervalIntegral_finset_sum_aux (Finset.range m) (fun j hj => (hc3 j hj).intervalIntegrable)]
      congr 1
      have hsub_eq : (fun r : ℝ => ((2 * (m : ℝ) + 1) * r ^ (2 * m) - 1) * (Real.log ((1 + r) / (1 - r))) ^ 2) =
          fun r => (2 * (m : ℝ) + 1) * (r ^ (2 * m) * (Real.log ((1 + r) / (1 - r))) ^ 2) - (Real.log ((1 + r) / (1 - r))) ^ 2 := by
        ext r; ring
      rw [hsub_eq, intervalIntegral.integral_sub (hc1.intervalIntegrable.const_mul _) hc2.intervalIntegrable,
        intervalIntegral.integral_const_mul]
    have hTend_H : Tendsto H (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have h1mt : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
          simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          have hlt : t < 1 := Set.mem_Iio.mp ht
          change 0 < 1 - t; linarith
      have hlog1mt : Tendsto (fun t : ℝ => (1 - t) * (Real.log (1 - t)) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) :=
        tendsto_mul_log_sq_nhdsGT_zero.comp h1mt
      have hlog_rat : Tendsto (fun t : ℝ => (1 - t) * (Real.log ((1 + t) / (1 - t))) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have hne2 : (1 : ℝ) + 1 ≠ 0 := by norm_num
        have h1 : Tendsto (fun t : ℝ => (1 - t) * (Real.log (1 + t)) ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          have hc : ContinuousAt (fun t : ℝ => (1 - t) * (Real.log (1 + t)) ^ 2) 1 :=
            (continuousAt_const.sub continuousAt_id).mul
              (((continuousAt_const.add continuousAt_id).log hne2).pow 2)
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have h2 : Tendsto (fun t : ℝ => -2 * Real.log (1 + t) * ((1 - t) * Real.log (1 - t))) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          have hc : ContinuousAt (fun t : ℝ => -2 * Real.log (1 + t)) 1 :=
            continuousAt_const.mul ((continuousAt_const.add continuousAt_id).log hne2)
          have hmul := (hc.tendsto.mono_left nhdsWithin_le_nhds).mul (tendsto_mul_log_nhdsGT_zero.comp h1mt)
          simpa using hmul
        have htot := (h1.add h2).add hlog1mt
        rw [add_zero, add_zero] at htot
        refine htot.congr' ?_
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
        rw [Real.log_div (by linarith [ht.1]) (by linarith [ht.2])]; ring
      have hc_fac : Continuous (fun t : ℝ => -(t * (1 + t) * ∑ j ∈ Finset.range m, t ^ (2 * j))) := by
        have hsum_c : Continuous (fun t : ℝ => ∑ j ∈ Finset.range m, t ^ (2 * j)) :=
          continuous_finset_sum_aux (f := fun (j : ℕ) (t : ℝ) => t ^ (2 * j)) (Finset.range m)
            (fun j _ => continuous_id.pow (2 * j))
        exact ((continuous_id.mul (continuous_const.add continuous_id)).mul hsum_c).neg
      have hprod := ((hc_fac.tendsto 1).mono_left nhdsWithin_le_nhds).mul hlog_rat
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t _
      dsimp only [H]
      have hgs := geom_sum_sq m' t
      have hm_eq : m = m' + 1 := rfl
      have h2m : 2 * m + 1 = (2 * m' + 2) + 1 := by omega
      have hfac : t ^ (2 * m + 1) - t = -(t * (1 + t) * ∑ j ∈ Finset.range m, t ^ (2 * j)) * (1 - t) := by
        rw [hm_eq, h2m, pow_succ]
        have h1 : (1 - t ^ 2) * ∑ j ∈ Finset.range (m' + 1), t ^ (2 * j) =
            (1 - t) * (1 + t) * ∑ j ∈ Finset.range (m' + 1), t ^ (2 * j) := by ring
        linear_combination t * hgs - t * h1
      rw [hfac]; ring
    have hTend_L : Tendsto (fun t : ℝ =>
        (2 * (m : ℝ) + 1) * (∫ r in (0 : ℝ)..t, r ^ (2 * m) * (Real.log ((1 + r) / (1 - r))) ^ 2) -
        (∫ r in (0 : ℝ)..t, (Real.log ((1 + r) / (1 - r))) ^ 2) -
        4 * (∑ j ∈ Finset.range m, ∫ r in (0 : ℝ)..t, r ^ (2 * j + 1) * Real.log ((1 + r) / (1 - r))))
        (𝓝[<] (1 : ℝ))
        (𝓝 ((2 * (m : ℝ) + 1) * (∫ r in (0 : ℝ)..1, r ^ (2 * m) * (Real.log ((1 + r) / (1 - r))) ^ 2) -
          (∫ r in (0 : ℝ)..1, (Real.log ((1 + r) / (1 - r))) ^ 2) -
          4 * (∑ j ∈ Finset.range m, ∫ r in (0 : ℝ)..1, r ^ (2 * j + 1) * Real.log ((1 + r) / (1 - r))))) := by
      have hmk : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume (0 : ℝ) 1 →
          Tendsto (fun t : ℝ => ∫ r in (0 : ℝ)..t, g r) (𝓝[<] (1 : ℝ)) (𝓝 (∫ r in (0 : ℝ)..1, g r)) := by
        intro g hg
        have hc := (intervalIntegral.continuousOn_primitive_interval' hg Set.left_mem_uIcc).continuousWithinAt
          Set.right_mem_uIcc
        refine hc.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
        filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]; exact ⟨ht.1.le, ht.2.le⟩
      have h1 := (hmk hint_m).const_mul (2 * (m : ℝ) + 1)
      have h2 := hmk hint_0
      have h3 : Tendsto (fun t : ℝ => ∑ j ∈ Finset.range m, ∫ r in (0 : ℝ)..t, r ^ (2 * j + 1) * Real.log ((1 + r) / (1 - r)))
          (𝓝[<] (1 : ℝ)) (𝓝 (∑ j ∈ Finset.range m, ∫ r in (0 : ℝ)..1, r ^ (2 * j + 1) * Real.log ((1 + r) / (1 - r)))) :=
        tendsto_finset_sum_aux (Finset.range m) (fun j _ => hmk ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr
          (integrableOn_pow_mul_log (2 * j + 1))))
      exact (h1.sub h2).sub (h3.const_mul 4)
    have hTend_eq : Tendsto H (𝓝[<] (1 : ℝ))
        (𝓝 ((2 * (m : ℝ) + 1) * (∫ r in (0 : ℝ)..1, r ^ (2 * m) * (Real.log ((1 + r) / (1 - r))) ^ 2) -
          (∫ r in (0 : ℝ)..1, (Real.log ((1 + r) / (1 - r))) ^ 2) -
          4 * (∑ j ∈ Finset.range m, ∫ r in (0 : ℝ)..1, r ^ (2 * j + 1) * Real.log ((1 + r) / (1 - r))))) := by
      refine hTend_L.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
      exact hEq_t t ht
    have hzero := tendsto_nhds_unique hTend_eq hTend_H
    have hI0 : ∫ r in (0 : ℝ)..1, (Real.log ((1 + r) / (1 - r))) ^ 2 = Real.pi ^ 2 / 3 := by
      rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact integral_log_ratio_sq
    have hIsum : ∑ j ∈ Finset.range m, ∫ r in (0 : ℝ)..1, r ^ (2 * j + 1) * Real.log ((1 + r) / (1 - r)) =
        ∑ j ∈ Finset.range m, oddLogVal j := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo]
      exact integral_odd_pow_log j
    rw [hI0, hIsum, intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo] at hzero
    have hden : 2 * (m : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [evenLog2Pi2Q, evenLog2RatQ]
    push_cast
    simp_rw [oddLogValQ_cast]
    field_simp [hden]
    linarith

lemma measurable_Jodd (c : ℕ) : Measurable (Jodd c) := by
  unfold Jodd
  have hB : Continuous (fun r : ℝ => (2 / (2 * (c : ℝ) + 2)) *
      ∑ j ∈ Finset.range (c + 1), r ^ (2 * c + 1 - 2 * j) / (2 * (j : ℝ) + 1)) :=
    continuous_const.mul (continuous_finset_sum_aux
      (f := fun (j : ℕ) (r : ℝ) => r ^ (2 * c + 1 - 2 * j) / (2 * (j : ℝ) + 1)) (Finset.range (c + 1))
      (fun j _ => (continuous_id.pow (2 * c + 1 - 2 * j)).div_const _))
  exact (((continuous_const.sub (continuous_id.pow (2 * c + 2))).div_const _).measurable.mul measurable_log_ratio).add
    hB.measurable

lemma integrableOn_Jodd_mul_Jodd (a b : ℕ) :
    IntegrableOn (fun r : ℝ => Jodd a r * Jodd b r) (Ioo (0 : ℝ) 1) := by
  have hJ_L2 : ∀ c : ℕ, IntegrableOn (fun r : ℝ => (Jodd c r) ^ 2) (Ioo (0 : ℝ) 1) := by
    intro c
    let A : ℝ → ℝ := fun r => ((1 - r ^ (2 * c + 2)) / (2 * (c : ℝ) + 2)) * Real.log ((1 + r) / (1 - r))
    let B : ℝ → ℝ := fun r => (2 / (2 * (c : ℝ) + 2)) * ∑ j ∈ Finset.range (c + 1), r ^ (2 * c + 1 - 2 * j) / (2 * (j : ℝ) + 1)
    have hA2 : IntegrableOn (fun r : ℝ => (A r) ^ 2) (Ioo (0 : ℝ) 1) := by
      have hc : Continuous (fun r : ℝ => ((1 - r ^ (2 * c + 2)) / (2 * (c : ℝ) + 2)) ^ 2) := by fun_prop
      refine (integrableOn_log_ratio_sq.bdd_mul (c := (1 : ℝ)) hc.aestronglyMeasurable ?_).congr
        (Filter.Eventually.of_forall (fun r => by dsimp only [A]; ring))
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall (fun r hr => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h0 : 0 ≤ (1 - r ^ (2 * c + 2)) / (2 * (c : ℝ) + 2) :=
          div_nonneg (sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2.le)) (by positivity)
        have h1 : (1 - r ^ (2 * c + 2)) / (2 * (c : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith [pow_nonneg hr.1.le (2 * c + 2), show (0 : ℝ) ≤ (c : ℝ) from Nat.cast_nonneg c]
        nlinarith)
    have hB_cont : Continuous B :=
      continuous_const.mul (continuous_finset_sum_aux
        (f := fun (j : ℕ) (r : ℝ) => r ^ (2 * c + 1 - 2 * j) / (2 * (j : ℝ) + 1)) (Finset.range (c + 1))
        (fun j _ => (continuous_id.pow (2 * c + 1 - 2 * j)).div_const _))
    have hB2 : IntegrableOn (fun r : ℝ => (B r) ^ 2) (Ioo (0 : ℝ) 1) :=
      (hB_cont.pow 2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hdom : IntegrableOn (fun r : ℝ => 2 * (A r) ^ 2 + 2 * (B r) ^ 2) (Ioo (0 : ℝ) 1) :=
      (hA2.const_mul 2).add (hB2.const_mul 2)
    refine hdom.mono' ((measurable_Jodd c).pow_const 2).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall (fun r _ => by
      have hJ : Jodd c r = A r + B r := rfl
      rw [hJ, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (A r - B r)])
  have hdom : IntegrableOn (fun r : ℝ => ((Jodd a r) ^ 2 + (Jodd b r) ^ 2) / 2) (Ioo (0 : ℝ) 1) :=
    ((hJ_L2 a).add (hJ_L2 b)).div_const 2
  refine hdom.mono' ((measurable_Jodd a).mul (measurable_Jodd b)).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  exact Filter.Eventually.of_forall (fun r _ => by
    rw [Real.norm_eq_abs]
    rcases le_or_gt 0 (Jodd a r * Jodd b r) with h | h
    · rw [abs_of_nonneg h]; nlinarith [sq_nonneg (Jodd a r - Jodd b r)]
    · rw [abs_of_neg h]; nlinarith [sq_nonneg (Jodd a r + Jodd b r)])

lemma K_odd_integral (a b : ℕ) :
    ∫ r in Ioo (0 : ℝ) 1, Jodd a r * Jodd b r =
      (KoddPi2Q a b : ℝ) * Real.pi ^ 2 + (KoddRatQ a b : ℝ) := by
  set d : ℝ := (2 * (a : ℝ) + 2) * (2 * (b : ℝ) + 2)
  let p1 : ℝ → ℝ := fun r => (1 / d) * (1 - r ^ (2 * (a + 1)) - r ^ (2 * (b + 1)) + r ^ (2 * (a + b + 2))) *
    (Real.log ((1 + r) / (1 - r))) ^ 2
  let p2a : ℝ → ℝ := fun r => (2 / d) * ∑ k ∈ Finset.range (b + 1),
    (1 / (2 * (k : ℝ) + 1)) * (r ^ (2 * (b - k) + 1) - r ^ (2 * (a + b + 1 - k) + 1)) *
      Real.log ((1 + r) / (1 - r))
  let p2b : ℝ → ℝ := fun r => (2 / d) * ∑ j ∈ Finset.range (a + 1),
    (1 / (2 * (j : ℝ) + 1)) * (r ^ (2 * (a - j) + 1) - r ^ (2 * (a + b + 1 - j) + 1)) *
      Real.log ((1 + r) / (1 - r))
  let p3 : ℝ → ℝ := fun r => (4 / d) * ∑ j ∈ Finset.range (a + 1), ∑ k ∈ Finset.range (b + 1),
    (1 / ((2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 1))) * r ^ (2 * a + 2 * b + 2 - 2 * j - 2 * k)
  have hrew : ∀ r ∈ Ioo (0 : ℝ) 1, Jodd a r * Jodd b r = p1 r + p2a r + p2b r + p3 r := by
    intro r _
    dsimp only [Jodd, p1, p2a, p2b, p3]
    set La := (1 - r ^ (2 * a + 2)) / (2 * (a : ℝ) + 2) * Real.log ((1 + r) / (1 - r))
    set Lb := (1 - r ^ (2 * b + 2)) / (2 * (b : ℝ) + 2) * Real.log ((1 + r) / (1 - r))
    set Sa := (2 / (2 * (a : ℝ) + 2)) * ∑ j ∈ Finset.range (a + 1), r ^ (2 * a + 1 - 2 * j) / (2 * (j : ℝ) + 1)
    set Sb := (2 / (2 * (b : ℝ) + 2)) * ∑ k ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * k) / (2 * (k : ℝ) + 1)
    have h1 : La * Lb = (1 / d) * (1 - r ^ (2 * (a + 1)) - r ^ (2 * (b + 1)) + r ^ (2 * (a + b + 2))) *
        (Real.log ((1 + r) / (1 - r))) ^ 2 := by
      dsimp only [La, Lb, d]
      have ha1 : 2 * a + 2 = 2 * (a + 1) := by omega
      have hb1 : 2 * b + 2 = 2 * (b + 1) := by omega
      have hab : 2 * (a + 1) + 2 * (b + 1) = 2 * (a + b + 2) := by omega
      rw [ha1, hb1]
      have hpow : r ^ (2 * (a + 1)) * r ^ (2 * (b + 1)) = r ^ (2 * (a + b + 2)) := by rw [← pow_add, hab]
      have hfac : (1 - r ^ (2 * (a + 1))) * (1 - r ^ (2 * (b + 1))) =
          1 - r ^ (2 * (a + 1)) - r ^ (2 * (b + 1)) + r ^ (2 * (a + b + 2)) := by
        linear_combination hpow
      field_simp [show (2 * (a : ℝ) + 2) ≠ 0 by positivity, show (2 * (b : ℝ) + 2) ≠ 0 by positivity]
      linear_combination (Real.log ((1 + r) / (1 - r))) ^ 2 * hfac
    have h2a : La * Sb = (2 / d) * ∑ k ∈ Finset.range (b + 1),
        (1 / (2 * (k : ℝ) + 1)) * (r ^ (2 * (b - k) + 1) - r ^ (2 * (a + b + 1 - k) + 1)) *
          Real.log ((1 + r) / (1 - r)) := by
      dsimp only [La, Sb, d]
      have hpull : (1 - r ^ (2 * a + 2)) / (2 * (a : ℝ) + 2) * Real.log ((1 + r) / (1 - r)) *
          (2 / (2 * (b : ℝ) + 2) * ∑ k ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * k) / (2 * (k : ℝ) + 1)) =
          (2 / ((2 * (a : ℝ) + 2) * (2 * (b : ℝ) + 2))) *
          ∑ k ∈ Finset.range (b + 1), ((1 - r ^ (2 * a + 2)) * Real.log ((1 + r) / (1 - r))) *
            (r ^ (2 * b + 1 - 2 * k) / (2 * (k : ℝ) + 1)) := by
        rw [← Finset.mul_sum]
        have ha_ne : (2 * (a : ℝ) + 2) ≠ 0 := by positivity
        have hb_ne : (2 * (b : ℝ) + 2) ≠ 0 := by positivity
        field_simp [ha_ne, hb_ne]
      rw [hpull]; congr 1
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkle : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have he1 : 2 * b + 1 - 2 * k = 2 * (b - k) + 1 := by omega
      have he2 : (2 * a + 2) + (2 * (b - k) + 1) = 2 * (a + b + 1 - k) + 1 := by omega
      rw [he1]
      have hmul : r ^ (2 * a + 2) * r ^ (2 * (b - k) + 1) = r ^ (2 * (a + b + 1 - k) + 1) := by
        rw [← pow_add, he2]
      have h1 : (1 - r ^ (2 * a + 2)) * r ^ (2 * (b - k) + 1) =
          r ^ (2 * (b - k) + 1) - r ^ (2 * (a + b + 1 - k) + 1) := by linear_combination -hmul
      have h2 : (1 - r ^ (2 * a + 2)) * Real.log ((1 + r) / (1 - r)) * (r ^ (2 * (b - k) + 1) / (2 * (k : ℝ) + 1)) =
          1 / (2 * (k : ℝ) + 1) * ((1 - r ^ (2 * a + 2)) * r ^ (2 * (b - k) + 1)) * Real.log ((1 + r) / (1 - r)) := by ring
      rw [h2, h1]
    have h2b : Sa * Lb = (2 / d) * ∑ j ∈ Finset.range (a + 1),
        (1 / (2 * (j : ℝ) + 1)) * (r ^ (2 * (a - j) + 1) - r ^ (2 * (a + b + 1 - j) + 1)) *
          Real.log ((1 + r) / (1 - r)) := by
      dsimp only [Sa, Lb, d]
      have hpull : (2 / (2 * (a : ℝ) + 2) * ∑ j ∈ Finset.range (a + 1), r ^ (2 * a + 1 - 2 * j) / (2 * (j : ℝ) + 1)) *
          ((1 - r ^ (2 * b + 2)) / (2 * (b : ℝ) + 2) * Real.log ((1 + r) / (1 - r))) =
          (2 / ((2 * (a : ℝ) + 2) * (2 * (b : ℝ) + 2))) *
          ∑ j ∈ Finset.range (a + 1), ((1 - r ^ (2 * b + 2)) * Real.log ((1 + r) / (1 - r))) *
            (r ^ (2 * a + 1 - 2 * j) / (2 * (j : ℝ) + 1)) := by
        rw [← Finset.mul_sum]
        have ha_ne : (2 * (a : ℝ) + 2) ≠ 0 := by positivity
        have hb_ne : (2 * (b : ℝ) + 2) ≠ 0 := by positivity
        field_simp [ha_ne, hb_ne]
      rw [hpull]; congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have he1 : 2 * a + 1 - 2 * j = 2 * (a - j) + 1 := by omega
      have he2 : (2 * b + 2) + (2 * (a - j) + 1) = 2 * (a + b + 1 - j) + 1 := by omega
      rw [he1]
      have hmul : r ^ (2 * b + 2) * r ^ (2 * (a - j) + 1) = r ^ (2 * (a + b + 1 - j) + 1) := by
        rw [← pow_add, he2]
      have h1 : (1 - r ^ (2 * b + 2)) * r ^ (2 * (a - j) + 1) =
          r ^ (2 * (a - j) + 1) - r ^ (2 * (a + b + 1 - j) + 1) := by linear_combination -hmul
      have h2 : (1 - r ^ (2 * b + 2)) * Real.log ((1 + r) / (1 - r)) * (r ^ (2 * (a - j) + 1) / (2 * (j : ℝ) + 1)) =
          1 / (2 * (j : ℝ) + 1) * ((1 - r ^ (2 * b + 2)) * r ^ (2 * (a - j) + 1)) * Real.log ((1 + r) / (1 - r)) := by ring
      rw [h2, h1]
    have h3 : Sa * Sb = (4 / d) * ∑ j ∈ Finset.range (a + 1), ∑ k ∈ Finset.range (b + 1),
        (1 / ((2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 1))) * r ^ (2 * a + 2 * b + 2 - 2 * j - 2 * k) := by
      dsimp only [Sa, Sb, d]
      have hpull : (2 / (2 * (a : ℝ) + 2) * ∑ j ∈ Finset.range (a + 1), r ^ (2 * a + 1 - 2 * j) / (2 * (j : ℝ) + 1)) *
          (2 / (2 * (b : ℝ) + 2) * ∑ k ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * k) / (2 * (k : ℝ) + 1)) =
          (4 / ((2 * (a : ℝ) + 2) * (2 * (b : ℝ) + 2))) *
          ((∑ j ∈ Finset.range (a + 1), r ^ (2 * a + 1 - 2 * j) / (2 * (j : ℝ) + 1)) *
           (∑ k ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * k) / (2 * (k : ℝ) + 1))) := by
        have ha_ne : (2 * (a : ℝ) + 2) ≠ 0 := by positivity
        have hb_ne : (2 * (b : ℝ) + 2) ≠ 0 := by positivity
        field_simp [ha_ne, hb_ne]
        ring
      rw [hpull]; congr 1
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun k hk => ?_))
      have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hkle : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hexp : (2 * a + 1 - 2 * j) + (2 * b + 1 - 2 * k) = 2 * a + 2 * b + 2 - 2 * j - 2 * k := by omega
      rw [div_mul_div_comm, ← pow_add, hexp]; ring
    linarith [show (La + Sa) * (Lb + Sb) = La * Lb + La * Sb + Sa * Lb + Sa * Sb by ring]
  have hp1_int : IntegrableOn p1 (Ioo (0 : ℝ) 1) := by
    have h := (((integrableOn_pow_mul_log_ratio_sq 0).sub (integrableOn_pow_mul_log_ratio_sq (2 * (a + 1)))).sub
      (integrableOn_pow_mul_log_ratio_sq (2 * (b + 1)))).add (integrableOn_pow_mul_log_ratio_sq (2 * (a + b + 2)))
    refine (h.const_mul (1 / d)).congr (Filter.Eventually.of_forall (fun r => ?_))
    dsimp only [p1]; simp only [Pi.add_apply, Pi.sub_apply, pow_zero, one_mul]; ring
  have hp2a_term : ∀ k ∈ Finset.range (b + 1), IntegrableOn (fun r : ℝ =>
      (1 / (2 * (k : ℝ) + 1)) * (r ^ (2 * (b - k) + 1) - r ^ (2 * (a + b + 1 - k) + 1)) *
        Real.log ((1 + r) / (1 - r))) (Ioo (0 : ℝ) 1) := by
    intro k _
    have h := (integrableOn_pow_mul_log (2 * (b - k) + 1)).sub (integrableOn_pow_mul_log (2 * (a + b + 1 - k) + 1))
    exact (h.const_mul (1 / (2 * (k : ℝ) + 1))).congr (Filter.Eventually.of_forall (fun r => by simp only [Pi.sub_apply]; ring))
  have hp2a_int : IntegrableOn p2a (Ioo (0 : ℝ) 1) :=
    (integrable_finset_sum_aux (Finset.range (b + 1)) hp2a_term).const_mul (2 / d)
  have hp2b_term : ∀ j ∈ Finset.range (a + 1), IntegrableOn (fun r : ℝ =>
      (1 / (2 * (j : ℝ) + 1)) * (r ^ (2 * (a - j) + 1) - r ^ (2 * (a + b + 1 - j) + 1)) *
        Real.log ((1 + r) / (1 - r))) (Ioo (0 : ℝ) 1) := by
    intro j _
    have h := (integrableOn_pow_mul_log (2 * (a - j) + 1)).sub (integrableOn_pow_mul_log (2 * (a + b + 1 - j) + 1))
    exact (h.const_mul (1 / (2 * (j : ℝ) + 1))).congr (Filter.Eventually.of_forall (fun r => by simp only [Pi.sub_apply]; ring))
  have hp2b_int : IntegrableOn p2b (Ioo (0 : ℝ) 1) :=
    (integrable_finset_sum_aux (Finset.range (a + 1)) hp2b_term).const_mul (2 / d)
  have hp3_term : ∀ j ∈ Finset.range (a + 1), ∀ k ∈ Finset.range (b + 1), IntegrableOn (fun r : ℝ =>
      (1 / ((2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 1))) * r ^ (2 * a + 2 * b + 2 - 2 * j - 2 * k)) (Ioo (0 : ℝ) 1) := by
    intro j _ k _
    exact (show Continuous (fun r : ℝ => (1 / ((2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 1))) *
      r ^ (2 * a + 2 * b + 2 - 2 * j - 2 * k)) from continuous_const.mul (continuous_id.pow _)).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hp3_int : IntegrableOn p3 (Ioo (0 : ℝ) 1) :=
    (integrable_finset_sum_aux (Finset.range (a + 1)) (fun j hj =>
      integrable_finset_sum_aux (Finset.range (b + 1)) (hp3_term j hj))).const_mul (4 / d)
  have hp12_int : IntegrableOn (fun r => p1 r + p2a r) (Ioo (0 : ℝ) 1) := hp1_int.add hp2a_int
  have hp123_int : IntegrableOn (fun r => p1 r + p2a r + p2b r) (Ioo (0 : ℝ) 1) := hp12_int.add hp2b_int
  rw [setIntegral_congr_fun measurableSet_Ioo hrew,
    integral_add hp123_int hp3_int, integral_add hp12_int hp2b_int, integral_add hp1_int hp2a_int]
  have hI1 : ∫ r in Ioo (0 : ℝ) 1, p1 r = (1 / d) *
      (((evenLog2Pi2Q 0 : ℝ) - (evenLog2Pi2Q (a + 1) : ℝ) - (evenLog2Pi2Q (b + 1) : ℝ) + (evenLog2Pi2Q (a + b + 2) : ℝ)) * Real.pi ^ 2 +
       ((evenLog2RatQ 0 : ℝ) - (evenLog2RatQ (a + 1) : ℝ) - (evenLog2RatQ (b + 1) : ℝ) + (evenLog2RatQ (a + b + 2) : ℝ))) := by
    have hsplit : ∀ r : ℝ, p1 r = (1 / d) * (
        (r ^ (2 * 0) * (Real.log ((1 + r) / (1 - r))) ^ 2 -
         r ^ (2 * (a + 1)) * (Real.log ((1 + r) / (1 - r))) ^ 2 -
         r ^ (2 * (b + 1)) * (Real.log ((1 + r) / (1 - r))) ^ 2) +
         r ^ (2 * (a + b + 2)) * (Real.log ((1 + r) / (1 - r))) ^ 2) := fun r => by
      dsimp only [p1]; simp only [Nat.mul_zero, pow_zero, one_mul]; ring
    simp_rw [hsplit]
    have h12 : IntegrableOn (fun r => r ^ (2 * 0) * (Real.log ((1 + r) / (1 - r))) ^ 2 -
        r ^ (2 * (a + 1)) * (Real.log ((1 + r) / (1 - r))) ^ 2) (Ioo (0 : ℝ) 1) :=
      (integrableOn_pow_mul_log_ratio_sq (2 * 0)).sub (integrableOn_pow_mul_log_ratio_sq (2 * (a + 1)))
    have h123 : IntegrableOn (fun r => r ^ (2 * 0) * (Real.log ((1 + r) / (1 - r))) ^ 2 -
        r ^ (2 * (a + 1)) * (Real.log ((1 + r) / (1 - r))) ^ 2 -
        r ^ (2 * (b + 1)) * (Real.log ((1 + r) / (1 - r))) ^ 2) (Ioo (0 : ℝ) 1) :=
      h12.sub (integrableOn_pow_mul_log_ratio_sq (2 * (b + 1)))
    rw [integral_const_mul, integral_add h123 (integrableOn_pow_mul_log_ratio_sq (2 * (a + b + 2))),
      integral_sub h12 (integrableOn_pow_mul_log_ratio_sq (2 * (b + 1))),
      integral_sub (integrableOn_pow_mul_log_ratio_sq (2 * 0)) (integrableOn_pow_mul_log_ratio_sq (2 * (a + 1))),
      int_even_log2 0, int_even_log2 (a + 1), int_even_log2 (b + 1), int_even_log2 (a + b + 2)]
    ring
  have hI2a : ∫ r in Ioo (0 : ℝ) 1, p2a r = (2 / d) *
      ∑ k ∈ Finset.range (b + 1), (1 / (2 * (k : ℝ) + 1)) * (oddLogVal (b - k) - oddLogVal (a + b + 1 - k)) := by
    dsimp only [p2a]
    rw [integral_const_mul, integral_finset_sum_aux (Finset.range (b + 1)) hp2a_term]
    congr 1
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have hsp : (fun r : ℝ => (1 / (2 * (k : ℝ) + 1)) * (r ^ (2 * (b - k) + 1) - r ^ (2 * (a + b + 1 - k) + 1)) *
        Real.log ((1 + r) / (1 - r))) = fun r => (1 / (2 * (k : ℝ) + 1)) *
        (r ^ (2 * (b - k) + 1) * Real.log ((1 + r) / (1 - r)) -
         r ^ (2 * (a + b + 1 - k) + 1) * Real.log ((1 + r) / (1 - r))) := by ext r; ring
    rw [hsp, integral_const_mul,
      integral_sub (integrableOn_pow_mul_log (2 * (b - k) + 1)) (integrableOn_pow_mul_log (2 * (a + b + 1 - k) + 1)),
      integral_odd_pow_log (b - k), integral_odd_pow_log (a + b + 1 - k)]
  have hI2b : ∫ r in Ioo (0 : ℝ) 1, p2b r = (2 / d) *
      ∑ j ∈ Finset.range (a + 1), (1 / (2 * (j : ℝ) + 1)) * (oddLogVal (a - j) - oddLogVal (a + b + 1 - j)) := by
    dsimp only [p2b]
    rw [integral_const_mul, integral_finset_sum_aux (Finset.range (a + 1)) hp2b_term]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hsp : (fun r : ℝ => (1 / (2 * (j : ℝ) + 1)) * (r ^ (2 * (a - j) + 1) - r ^ (2 * (a + b + 1 - j) + 1)) *
        Real.log ((1 + r) / (1 - r))) = fun r => (1 / (2 * (j : ℝ) + 1)) *
        (r ^ (2 * (a - j) + 1) * Real.log ((1 + r) / (1 - r)) -
         r ^ (2 * (a + b + 1 - j) + 1) * Real.log ((1 + r) / (1 - r))) := by ext r; ring
    rw [hsp, integral_const_mul,
      integral_sub (integrableOn_pow_mul_log (2 * (a - j) + 1)) (integrableOn_pow_mul_log (2 * (a + b + 1 - j) + 1)),
      integral_odd_pow_log (a - j), integral_odd_pow_log (a + b + 1 - j)]
  have hI3 : ∫ r in Ioo (0 : ℝ) 1, p3 r = (4 / d) *
      ∑ j ∈ Finset.range (a + 1), ∑ k ∈ Finset.range (b + 1),
        1 / ((2 * (j : ℝ) + 1) * (2 * (k : ℝ) + 1) * ((2 * a + 2 * b + 3 - 2 * j - 2 * k : ℕ) : ℝ)) := by
    dsimp only [p3]
    rw [integral_const_mul, integral_finset_sum_aux (Finset.range (a + 1)) (fun j hj =>
      integrable_finset_sum_aux (Finset.range (b + 1)) (hp3_term j hj))]
    congr 1
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [integral_finset_sum_aux (Finset.range (b + 1)) (hp3_term j hj)]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hjle : j ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hkle : k ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow,
      one_pow, zero_pow (by omega), sub_zero]
    have hexp : ((2 * a + 2 * b + 2 - 2 * j - 2 * k : ℕ) : ℝ) + 1 =
        ((2 * a + 2 * b + 3 - 2 * j - 2 * k : ℕ) : ℝ) := by
      have h1 : (2 * a + 2 * b + 2 - 2 * j - 2 * k) + 1 = 2 * a + 2 * b + 3 - 2 * j - 2 * k := by omega
      rw [← h1]; push_cast; rfl
    rw [hexp]
    have h1 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    have h2 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h3 : ((2 * a + 2 * b + 3 - 2 * j - 2 * k : ℕ) : ℝ) ≠ 0 := by
      have : 0 < 2 * a + 2 * b + 3 - 2 * j - 2 * k := by omega
      exact_mod_cast this.ne'
    field_simp [h1, h2, h3]
  rw [hI1, hI2a, hI2b, hI3]
  dsimp only [KoddPi2Q, KoddRatQ, d]
  push_cast
  simp_rw [oddLogValQ_cast]
  ring

end Tf078Helpers
