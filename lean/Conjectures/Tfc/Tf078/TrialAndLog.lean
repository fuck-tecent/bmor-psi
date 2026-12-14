import Conjectures.Tfc.Tf078.Radial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Real Set Filter Topology
open scoped ENNReal BigOperators

namespace Tf078Helpers

lemma continuous_finset_sum_aux {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a t hat ih =>
    have ha := hf a (Finset.mem_insert_self a t)
    have ht := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [hfun]
    exact ha.add ht

lemma integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using integrable_zero α ℝ μ
  | insert a t hat ih =>
    have ha := hf a (Finset.mem_insert_self a t)
    have ht := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hfun : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      ext x; exact Finset.sum_insert hat
    rw [hfun]
    exact ha.add ht

lemma integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, Integrable (f i) μ := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun x => ∑ i ∈ t, f i x) μ := integrable_finset_sum_aux t ht
    simp_rw [Finset.sum_insert hat]
    rw [integral_add ha hsum_int, ih ht]

/-! ### Section 1: Exact Odd-Monomial Log Integrals on (0, 1) -/

lemma tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun x : ℝ => x * Real.log x) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun x : ℝ => 2 * Real.sqrt x) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x ≤ 1 := hx.2.le
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
    have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hx0.le hx1
    have h1 : -Real.log x = 2 * Real.log ((Real.sqrt x)⁻¹) := by
      rw [Real.log_inv, Real.log_sqrt hx0.le]; ring
    have h2 : Real.log ((Real.sqrt x)⁻¹) ≤ (Real.sqrt x)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hsq_pos)
    have h3 : -Real.log x ≤ 2 * (Real.sqrt x)⁻¹ := by linarith
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hx0.le hlog_nonpos)]
    have hmul : -(x * Real.log x) = x * (-Real.log x) := by ring
    rw [hmul]
    calc x * (-Real.log x)
        ≤ x * (2 * (Real.sqrt x)⁻¹) := mul_le_mul_of_nonneg_left h3 hx0.le
      _ = 2 * (x * (Real.sqrt x)⁻¹) := by ring
      _ = 2 * Real.sqrt x := by
          have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
          field_simp [hsq_pos.ne']; linarith
  · have hcont : Continuous (fun x : ℝ => 2 * Real.sqrt x) := continuous_const.mul Real.continuous_sqrt
    have h0 : Tendsto (fun x : ℝ => 2 * Real.sqrt x) (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.sqrt 0)) :=
      (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using h0

lemma tendsto_sub_one_mul_log_nhdsLT_one :
    Tendsto (fun t : ℝ => (1 - t) * Real.log ((1 + t) / (1 - t))) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => (1 - t) * Real.log (1 + t)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ => (1 - t) * Real.log (1 + t)) 1 :=
      (continuous_const.sub continuous_id).continuousAt.mul
        ((Real.continuousAt_log (by norm_num)).comp (continuous_const.add continuous_id).continuousAt)
    have ht : Tendsto (fun t : ℝ => (1 - t) * Real.log (1 + t)) (𝓝[<] (1 : ℝ)) (𝓝 ((1 - 1) * Real.log (1 + 1))) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht
  have h2 : Tendsto (fun t : ℝ => (1 - t) * Real.log (1 - t)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hmap : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
        have ht : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] (1 : ℝ)) (𝓝 (1 - 1)) :=
          (hc.tendsto 1).mono_left nhdsWithin_le_nhds
        simpa using ht
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.mpr (Set.mem_Iio.mp ht)
    exact tendsto_mul_log_nhdsGT_zero.comp hmap
  have hsub : Tendsto (fun t : ℝ => (1 - t) * Real.log (1 + t) - (1 - t) * Real.log (1 - t))
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa using h1.sub h2
  refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
  rw [Real.log_div (by linarith [ht.1]) (by linarith [ht.2])]
  ring

noncomputable def oddLogVal (a : ℕ) : ℝ :=
  (1 / ((a : ℝ) + 1)) * ∑ j ∈ Finset.range (a + 1), (1 : ℝ) / (2 * (j : ℝ) + 1)

lemma geom_sum_sq (a : ℕ) (r : ℝ) :
    (1 - r ^ 2) * ∑ j ∈ Finset.range (a + 1), r ^ (2 * j) = 1 - r ^ (2 * a + 2) := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

lemma geom_sum_sq_two (b : ℕ) (r s : ℝ) :
    (s ^ 2 - r ^ 2) * ∑ j ∈ Finset.range (b + 1), r ^ (2 * b - 2 * j) * s ^ (2 * j) =
      s ^ (2 * b + 2) - r ^ (2 * b + 2) := by
  induction b with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hshift : ∑ j ∈ Finset.range (k + 1), r ^ (2 * (k + 1) - 2 * j) * s ^ (2 * j) =
        r ^ 2 * ∑ j ∈ Finset.range (k + 1), r ^ (2 * k - 2 * j) * s ^ (2 * j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp : 2 * (k + 1) - 2 * j = 2 + (2 * k - 2 * j) := by omega
      rw [hexp, pow_add]; ring
    rw [hshift, mul_add]
    have h1 : (s ^ 2 - r ^ 2) * (r ^ 2 * ∑ j ∈ Finset.range (k + 1), r ^ (2 * k - 2 * j) * s ^ (2 * j)) =
        r ^ 2 * ((s ^ 2 - r ^ 2) * ∑ j ∈ Finset.range (k + 1), r ^ (2 * k - 2 * j) * s ^ (2 * j)) := by ring
    rw [h1, ih]
    have hzero : 2 * (k + 1) - 2 * (k + 1) = 0 := Nat.sub_self _
    rw [hzero, pow_zero, one_mul]
    ring

lemma integrableOn_log_one_add_div_one_sub :
    IntegrableOn (fun r : ℝ => Real.log ((1 + r) / (1 - r))) (Ioo 0 1) := by
  have h1 : IntegrableOn (fun r : ℝ => Real.log (1 + r)) (Ioo 0 1) := by
    have hc : ContinuousOn (fun r : ℝ => Real.log (1 + r)) (Icc 0 1) :=
      ContinuousOn.log (show Continuous (fun r : ℝ => 1 + r) from continuous_const.add continuous_id).continuousOn
        (fun r hr => by linarith [hr.1])
    exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have h2 : IntegrableOn (fun r : ℝ => Real.log (1 - r)) (Ioo 0 1) := by
    have h0 : IntervalIntegrable (fun t : ℝ => Real.log t) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'
    have hcomp : IntervalIntegrable (fun r : ℝ => Real.log (1 - r)) volume 0 1 := by
      simpa using (h0.comp_sub_left (1 : ℝ)).symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hcomp
  refine (h1.sub h2).congr_fun (fun r hr => ?_) measurableSet_Ioo
  simp only [Pi.sub_apply]
  rw [Real.log_div (by linarith [hr.1]) (by linarith [hr.2])]

lemma integrableOn_pow_mul_log (m : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ m * Real.log ((1 + r) / (1 - r))) (Ioo 0 1) := by
  have hm : AEStronglyMeasurable (fun r : ℝ => r ^ m) (volume.restrict (Ioo 0 1)) :=
    (show Continuous (fun r : ℝ => r ^ m) from continuous_id.pow m).aestronglyMeasurable
  exact integrableOn_log_one_add_div_one_sub.bdd_mul (c := (1 : ℝ)) hm (by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall (fun r hr => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr.1.le m)]
      exact pow_le_one₀ hr.1.le hr.2.le))

lemma integral_odd_pow_log (a : ℕ) :
    ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * a + 1) * Real.log ((1 + r) / (1 - r)) = oddLogVal a := by
  have hint_Ioo : IntegrableOn (fun r : ℝ => r ^ (2 * a + 1) * Real.log ((1 + r) / (1 - r))) (Ioo 0 1) :=
    integrableOn_pow_mul_log (2 * a + 1)
  have hint_iv : IntervalIntegrable (fun r : ℝ => r ^ (2 * a + 1) * Real.log ((1 + r) / (1 - r))) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hint_Ioo
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  let F : ℝ → ℝ := fun r =>
    ((r ^ (2 * a + 2) - 1) / (2 * (a : ℝ) + 2)) * Real.log ((1 + r) / (1 - r)) +
      (1 / ((a : ℝ) + 1)) * ∑ j ∈ Finset.range (a + 1), r ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
  have hF0 : F 0 = 0 := by
    dsimp only [F]
    have hsum0 : ∑ j ∈ Finset.range (a + 1), (0 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [zero_pow (by omega)]; simp
    rw [hsum0]; simp
  have hderiv : ∀ r ∈ Ico (0 : ℝ) 1,
      HasDerivAt F (r ^ (2 * a + 1) * Real.log ((1 + r) / (1 - r))) r := by
    intro r hr
    have h1r : 0 < 1 - r := sub_pos.mpr hr.2
    have h1pr : 0 < 1 + r := by linarith [hr.1]
    have hpoly : HasDerivAt (fun x : ℝ => (x ^ (2 * a + 2) - 1) / (2 * (a : ℝ) + 2)) (r ^ (2 * a + 1)) r := by
      have h1 := ((hasDerivAt_pow (2 * a + 2) r).sub_const (1 : ℝ)).div_const (2 * (a : ℝ) + 2)
      refine h1.congr_deriv ?_
      have hne : (2 * (a : ℝ) + 2) ≠ 0 := by positivity
      have hcast : ((2 * a + 2 : ℕ) : ℝ) = 2 * (a : ℝ) + 2 := by push_cast; ring
      rw [hcast, show 2 * a + 2 - 1 = 2 * a + 1 by omega]
      field_simp [hne]
    have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - r ^ 2)) r := by
      have hnum : HasDerivAt (fun x : ℝ => 1 + x) 1 r := (hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_id r) |>.congr_deriv (by ring)
      have hden : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r) |>.congr_deriv (by ring)
      have hq := hnum.div hden h1r.ne'
      have hl := hq.log (div_pos h1pr h1r).ne'
      refine hl.congr_deriv ?_
      have hsq : 1 - r ^ 2 = (1 + r) * (1 - r) := by ring
      simp only [Pi.div_apply]
      rw [hsq]
      field_simp [h1r.ne', h1pr.ne']
      ring
    have hsum : HasDerivAt
        (fun x : ℝ => (1 / ((a : ℝ) + 1)) * ∑ j ∈ Finset.range (a + 1), x ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
        ((1 / ((a : ℝ) + 1)) * ∑ j ∈ Finset.range (a + 1), r ^ (2 * j)) r := by
      refine HasDerivAt.const_mul (1 / ((a : ℝ) + 1)) ?_
      have hterm : ∀ j ∈ Finset.range (a + 1),
          HasDerivAt (fun x : ℝ => x ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) (r ^ (2 * j)) r := by
        intro j _
        have hj := (hasDerivAt_pow (2 * j + 1) r).div_const (2 * (j : ℝ) + 1)
        refine hj.congr_deriv ?_
        have hne : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
        have hcast : ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by push_cast; ring
        rw [hcast, show 2 * j + 1 - 1 = 2 * j by omega]
        field_simp [hne]
      exact HasDerivAt.fun_sum hterm
    have htot := (hpoly.mul hlog).add hsum
    refine htot.congr_deriv ?_
    have hgs := geom_sum_sq a r
    have h1r2 : 1 - r ^ 2 ≠ 0 := by nlinarith [hr.1, hr.2]
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have h2a2 : 2 * (a : ℝ) + 2 = 2 * ((a : ℝ) + 1) := by ring
    rw [h2a2]
    field_simp [h1r2, ha1]
    nlinarith [hgs]
  have hEq_t : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∫ r in (0 : ℝ)..t, r ^ (2 * a + 1) * Real.log ((1 + r) / (1 - r)) = F t := by
    intro t ht
    have hsub : ∀ r ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt F (r ^ (2 * a + 1) * Real.log ((1 + r) / (1 - r))) r := by
      intro r hr
      rw [Set.uIcc_of_le ht.1.le] at hr
      exact hderiv r ⟨hr.1, lt_of_le_of_lt hr.2 ht.2⟩
    have hint_t : IntervalIntegrable (fun r : ℝ => r ^ (2 * a + 1) * Real.log ((1 + r) / (1 - r))) volume 0 t :=
      hint_iv.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.1.le ht.2.le))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hsub hint_t, hF0, sub_zero]
  have hTend_int : Tendsto (fun t : ℝ => ∫ r in (0 : ℝ)..t, r ^ (2 * a + 1) * Real.log ((1 + r) / (1 - r)))
      (𝓝[<] (1 : ℝ)) (𝓝 (∫ r in (0 : ℝ)..1, r ^ (2 * a + 1) * Real.log ((1 + r) / (1 - r)))) := by
    have hc := intervalIntegral.continuousOn_primitive_interval' hint_iv Set.left_mem_uIcc
    have hcw := hc.continuousWithinAt Set.right_mem_uIcc
    refine hcw.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact ⟨ht.1.le, ht.2.le⟩
  have hTend_F : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (oddLogVal a)) := by
    have hterm1 : Tendsto (fun t : ℝ => ((t ^ (2 * a + 2) - 1) / (2 * (a : ℝ) + 2)) * Real.log ((1 + t) / (1 - t)))
        (𝓝[<] (1 : ℝ)) (𝓝 0) := by
      have hc_fac : Continuous (fun t : ℝ => (-(1 + t) * ∑ j ∈ Finset.range (a + 1), t ^ (2 * j)) / (2 * (a : ℝ) + 2)) :=
        (((continuous_const.add continuous_id).neg).mul
          (continuous_finset_sum_aux (f := fun j t => t ^ (2 * j)) _ (fun j _ => continuous_id.pow (2 * j)))).div_const _
      have hfac : Tendsto (fun t : ℝ => (-(1 + t) * ∑ j ∈ Finset.range (a + 1), t ^ (2 * j)) / (2 * (a : ℝ) + 2))
          (𝓝[<] (1 : ℝ)) (𝓝 ((-(1 + 1) * ∑ j ∈ Finset.range (a + 1), (1 : ℝ) ^ (2 * j)) / (2 * (a : ℝ) + 2))) :=
        (hc_fac.tendsto 1).mono_left nhdsWithin_le_nhds
      have hprod := hfac.mul tendsto_sub_one_mul_log_nhdsLT_one
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t _
      have hgs := geom_sum_sq a t
      have hnum : t ^ (2 * a + 2) - 1 = (-(1 + t) * ∑ j ∈ Finset.range (a + 1), t ^ (2 * j)) * (1 - t) := by
        nlinarith [hgs]
      rw [hnum]; ring
    have hterm2 : Tendsto (fun t : ℝ => (1 / ((a : ℝ) + 1)) * ∑ j ∈ Finset.range (a + 1), t ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
        (𝓝[<] (1 : ℝ)) (𝓝 (oddLogVal a)) := by
      have hc2 : Continuous (fun t : ℝ => (1 / ((a : ℝ) + 1)) * ∑ j ∈ Finset.range (a + 1), t ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) :=
        continuous_const.mul (continuous_finset_sum_aux
          (f := fun (j : ℕ) (t : ℝ) => t ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) (Finset.range (a + 1))
          (fun j _ => (continuous_id.pow (2 * j + 1)).div_const _))
      have hval : (1 / ((a : ℝ) + 1)) * ∑ j ∈ Finset.range (a + 1), (1 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) = oddLogVal a := by
        dsimp only [oddLogVal]; simp
      rw [← hval]
      exact (hc2.tendsto 1).mono_left nhdsWithin_le_nhds
    have hadd := hterm1.add hterm2
    simpa [F] using hadd
  have hTend_int2 : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (∫ r in (0 : ℝ)..1, r ^ (2 * a + 1) * Real.log ((1 + r) / (1 - r)))) := by
    refine hTend_int.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with t ht
    exact hEq_t t ht
  exact tendsto_nhds_unique hTend_int2 hTend_F

noncomputable def Jodd (b : ℕ) (r : ℝ) : ℝ :=
  ((1 - r ^ (2 * b + 2)) / (2 * (b : ℝ) + 2)) * Real.log ((1 + r) / (1 - r)) +
    (2 / (2 * (b : ℝ) + 2)) * ∑ j ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * j) / (2 * (j : ℝ) + 1)

lemma integrableOn_odd_pow_log_ratio (b : ℕ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    IntegrableOn (fun s : ℝ => s ^ (2 * b + 1) * Real.log (|(r + s) / (r - s)|)) (Ioo 0 R) := by
  have h1 := integrableOn_log_abs_ratio hr hR
  have hm : AEStronglyMeasurable (fun s : ℝ => s ^ (2 * b)) (volume.restrict (Ioo 0 R)) :=
    (show Continuous (fun s : ℝ => s ^ (2 * b)) from continuous_id.pow (2 * b)).aestronglyMeasurable
  have hmul := h1.bdd_mul (c := R ^ (2 * b)) hm (by
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall (fun s hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hs.1.le (2 * b))]
      exact pow_le_pow_left₀ hs.1.le hs.2.le (2 * b)))
  refine hmul.congr (Filter.Eventually.of_forall (fun s => ?_))
  dsimp only
  rw [pow_succ]; ring

lemma hasDerivAt_Godd (b : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) (hne : s ≠ r) :
    HasDerivAt
      (fun x : ℝ =>
        ((x ^ (2 * b + 2) - r ^ (2 * b + 2)) / (2 * (b : ℝ) + 2)) * Real.log (|(r + x) / (r - x)|) +
          (2 / (2 * (b : ℝ) + 2)) * ∑ j ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * j) * x ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
      (s ^ (2 * b + 1) * Real.log (|(r + s) / (r - s)|)) s := by
  have hrps : 0 < r + s := by linarith
  have hrms : r - s ≠ 0 := sub_ne_zero.mpr hne.symm
  have hpoly : HasDerivAt (fun x : ℝ => (x ^ (2 * b + 2) - r ^ (2 * b + 2)) / (2 * (b : ℝ) + 2))
      (s ^ (2 * b + 1)) s := by
    have h1 := ((hasDerivAt_pow (2 * b + 2) s).sub_const (r ^ (2 * b + 2))).div_const (2 * (b : ℝ) + 2)
    refine h1.congr_deriv ?_
    have hne0 : (2 * (b : ℝ) + 2) ≠ 0 := by positivity
    have hcast : ((2 * b + 2 : ℕ) : ℝ) = 2 * (b : ℝ) + 2 := by push_cast; ring
    rw [hcast, show 2 * b + 2 - 1 = 2 * b + 1 by omega]
    field_simp [hne0]
  have hlog : HasDerivAt (fun x : ℝ => Real.log (|(r + x) / (r - x)|)) (2 * r / (r ^ 2 - s ^ 2)) s := by
    have heq : (fun x : ℝ => Real.log (|(r + x) / (r - x)|)) =
        fun x => Real.log ((r + x) / (r - x)) := by
      ext x; exact Real.log_abs _
    rw [heq]
    have hnum : HasDerivAt (fun x : ℝ => r + x) 1 s := (hasDerivAt_const s r).add (hasDerivAt_id s) |>.congr_deriv (by ring)
    have hden : HasDerivAt (fun x : ℝ => r - x) (-1) s := (hasDerivAt_const s r).sub (hasDerivAt_id s) |>.congr_deriv (by ring)
    have hq := hnum.div hden hrms
    have hl := hq.log (div_ne_zero hrps.ne' hrms)
    refine hl.congr_deriv ?_
    have hsq : r ^ 2 - s ^ 2 = (r + s) * (r - s) := by ring
    simp only [Pi.div_apply]
    rw [hsq]
    field_simp [hrps.ne', hrms]
    ring
  have hsum : HasDerivAt
      (fun x : ℝ => (2 / (2 * (b : ℝ) + 2)) *
        ∑ j ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * j) * x ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
      ((2 / (2 * (b : ℝ) + 2)) * ∑ j ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * j) * s ^ (2 * j)) s := by
    refine HasDerivAt.const_mul (2 / (2 * (b : ℝ) + 2)) ?_
    refine HasDerivAt.fun_sum (fun j _ => ?_)
    have hj := ((hasDerivAt_pow (2 * j + 1) s).const_mul (r ^ (2 * b + 1 - 2 * j))).div_const (2 * (j : ℝ) + 1)
    refine hj.congr_deriv ?_
    have hne0 : (2 * (j : ℝ) + 1) ≠ 0 := by positivity
    have hcast : ((2 * j + 1 : ℕ) : ℝ) = 2 * (j : ℝ) + 1 := by push_cast; ring
    rw [hcast, show 2 * j + 1 - 1 = 2 * j by omega]
    field_simp [hne0]
  have htot := (hpoly.mul hlog).add hsum
  refine htot.congr_deriv ?_
  have hgs := geom_sum_sq_two b r s
  have hsum_r : ∑ j ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * j) * s ^ (2 * j) =
      r * ∑ j ∈ Finset.range (b + 1), r ^ (2 * b - 2 * j) * s ^ (2 * j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have hjle : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : 2 * b + 1 - 2 * j = (2 * b - 2 * j) + 1 := by omega
    rw [hexp, pow_succ]; ring
  rw [hsum_r]
  have hden1 : r ^ 2 - s ^ 2 ≠ 0 := by
    have : r ^ 2 - s ^ 2 = (r + s) * (r - s) := by ring
    rw [this]; exact mul_ne_zero hrps.ne' hrms
  have hden2 : 2 * (b : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hden1, hden2]
  nlinarith [hgs]

lemma tendsto_pow_sub_mul_log_abs (b : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun s : ℝ => (s ^ (2 * b + 2) - r ^ (2 * b + 2)) * Real.log (|(r + s) / (r - s)|))
      (𝓝[≠] r) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => (s ^ (2 * b + 2) - r ^ (2 * b + 2)) * Real.log (r + s)) (𝓝[≠] r) (𝓝 0) := by
    have hc : ContinuousAt (fun s : ℝ => (s ^ (2 * b + 2) - r ^ (2 * b + 2)) * Real.log (r + s)) r :=
      ((continuous_id.pow (2 * b + 2)).sub continuous_const).continuousAt.mul
        ((Real.continuousAt_log (by linarith)).comp (continuous_const.add continuous_id).continuousAt)
    have ht : Tendsto (fun s : ℝ => (s ^ (2 * b + 2) - r ^ (2 * b + 2)) * Real.log (r + s))
        (𝓝[≠] r) (𝓝 ((r ^ (2 * b + 2) - r ^ (2 * b + 2)) * Real.log (r + r))) :=
      hc.tendsto.mono_left nhdsWithin_le_nhds
    simpa using ht
  have h2 : Tendsto (fun s : ℝ => (s ^ (2 * b + 2) - r ^ (2 * b + 2)) * Real.log |r - s|) (𝓝[≠] r) (𝓝 0) := by
    have habs_map : Tendsto (fun s : ℝ => |r - s|) (𝓝[≠] r) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : Continuous (fun s : ℝ => |r - s|) := continuous_abs.comp (continuous_const.sub continuous_id)
        have ht : Tendsto (fun s : ℝ => |r - s|) (𝓝[≠] r) (𝓝 |r - r|) :=
          (hc.tendsto r).mono_left nhdsWithin_le_nhds
        simpa using ht
      · filter_upwards [self_mem_nhdsWithin] with s hs
        have hne : s ≠ r := hs
        exact abs_pos.mpr (sub_ne_zero.mpr hne.symm)
    have hml := tendsto_mul_log_nhdsGT_zero.comp habs_map
    have hc_fac : Continuous (fun s : ℝ => (r + s) * ∑ j ∈ Finset.range (b + 1), r ^ (2 * b - 2 * j) * s ^ (2 * j)) :=
      (continuous_const.add continuous_id).mul
        (continuous_finset_sum_aux (f := fun (j : ℕ) (s : ℝ) => r ^ (2 * b - 2 * j) * s ^ (2 * j))
          (Finset.range (b + 1))
          (fun j _ => continuous_const.mul (continuous_id.pow (2 * j))))
    have hfac : Tendsto (fun s : ℝ => (r + s) * ∑ j ∈ Finset.range (b + 1), r ^ (2 * b - 2 * j) * s ^ (2 * j))
        (𝓝[≠] r) (𝓝 ((r + r) * ∑ j ∈ Finset.range (b + 1), r ^ (2 * b - 2 * j) * r ^ (2 * j))) :=
      (hc_fac.tendsto r).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun s : ℝ =>
        |(r + s) * ∑ j ∈ Finset.range (b + 1), r ^ (2 * b - 2 * j) * s ^ (2 * j)| * (|r - s| * |Real.log (|r - s|)|)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s _
      have hgs := geom_sum_sq_two b r s
      have hrew : s ^ (2 * b + 2) - r ^ (2 * b + 2) =
          -(r - s) * ((r + s) * ∑ j ∈ Finset.range (b + 1), r ^ (2 * b - 2 * j) * s ^ (2 * j)) := by
        nlinarith [hgs]
      rw [Real.norm_eq_abs, hrew, abs_mul, abs_mul, abs_neg]
      have : |r - s| * |(r + s) * ∑ j ∈ Finset.range (b + 1), r ^ (2 * b - 2 * j) * s ^ (2 * j)| * |Real.log (|r - s|)| =
          |(r + s) * ∑ j ∈ Finset.range (b + 1), r ^ (2 * b - 2 * j) * s ^ (2 * j)| * (|r - s| * |Real.log (|r - s|)|) := by ring
      linarith
    · have hml_norm : Tendsto (fun s : ℝ => |r - s| * |Real.log (|r - s|)|) (𝓝[≠] r) (𝓝 0) := by
        have hn := hml.norm
        simp only [Real.norm_eq_abs, norm_zero] at hn
        refine hn.congr (fun s => ?_)
        change abs (|r - s| * Real.log (|r - s|)) = |r - s| * abs (Real.log (|r - s|))
        rw [abs_mul, abs_abs]
      have hprod2 := hfac.norm.mul hml_norm
      simpa [Real.norm_eq_abs] using hprod2
  have hsub := h1.sub h2
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  have hmem : Ioi (-r) ∈ 𝓝[≠] r := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith))
  filter_upwards [hmem, self_mem_nhdsWithin] with s hs hne
  have hne' : s ≠ r := hne
  have hrps : 0 < r + s := by linarith [Set.mem_Ioi.mp hs]
  rw [abs_div, abs_of_pos hrps, Real.log_div hrps.ne' (abs_ne_zero.mpr (sub_ne_zero.mpr hne'.symm))]
  ring

lemma J_odd_integral (b : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ s in Ioo (0 : ℝ) 1, s ^ (2 * b + 1) * Real.log (|(r + s) / (r - s)|) = Jodd b r := by
  have hint_Ioo := integrableOn_odd_pow_log_ratio b hr0 (by norm_num : (0 : ℝ) < 1)
  have hint_iv : IntervalIntegrable (fun s : ℝ => s ^ (2 * b + 1) * Real.log (|(r + s) / (r - s)|)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hint_Ioo
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
  have hint_L : IntervalIntegrable (fun s : ℝ => s ^ (2 * b + 1) * Real.log (|(r + s) / (r - s)|)) volume 0 r :=
    hint_iv.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hr0.le hr1.le))
  have hint_R : IntervalIntegrable (fun s : ℝ => s ^ (2 * b + 1) * Real.log (|(r + s) / (r - s)|)) volume r 1 :=
    hint_iv.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hr0.le hr1.le))
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_L hint_R]
  let G : ℝ → ℝ := fun s =>
    ((s ^ (2 * b + 2) - r ^ (2 * b + 2)) / (2 * (b : ℝ) + 2)) * Real.log (|(r + s) / (r - s)|) +
      (2 / (2 * (b : ℝ) + 2)) * ∑ j ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * j) * s ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
  have hG0 : G 0 = 0 := by
    dsimp only [G]
    have hsum0 : ∑ j ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * j) * (0 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) = 0 := by
      refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [zero_pow (by omega)]; simp
    rw [hsum0, add_zero, sub_zero, div_self hr0.ne', abs_one, Real.log_one, mul_zero, mul_zero, add_zero]
  have hG1 : G 1 = Jodd b r := by
    dsimp only [G, Jodd]
    have habs : |(r + 1) / (r - 1)| = (1 + r) / (1 - r) := by
      rw [abs_div, abs_of_pos (by linarith), abs_of_neg (by linarith : r - 1 < 0)]
      ring
    rw [one_pow, habs]
    have hsum1 : ∑ j ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * j) * (1 : ℝ) ^ (2 * j + 1) / (2 * (j : ℝ) + 1) =
        ∑ j ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * j) / (2 * (j : ℝ) + 1) := by
      refine Finset.sum_congr rfl (fun j _ => by simp)
    rw [hsum1]
  let Lr : ℝ := (2 / (2 * (b : ℝ) + 2)) *
    ∑ j ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * j) * r ^ (2 * j + 1) / (2 * (j : ℝ) + 1)
  have hTend_G : Tendsto G (𝓝[≠] r) (𝓝 Lr) := by
    have h1 := (tendsto_pow_sub_mul_log_abs b hr0).div_const (2 * (b : ℝ) + 2)
    rw [zero_div] at h1
    have h1' : Tendsto (fun s : ℝ => ((s ^ (2 * b + 2) - r ^ (2 * b + 2)) / (2 * (b : ℝ) + 2)) * Real.log (|(r + s) / (r - s)|))
        (𝓝[≠] r) (𝓝 0) := by
      refine h1.congr (fun s => by ring)
    have hc2 : Continuous (fun s : ℝ => (2 / (2 * (b : ℝ) + 2)) *
        ∑ j ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * j) * s ^ (2 * j + 1) / (2 * (j : ℝ) + 1)) :=
      continuous_const.mul (continuous_finset_sum_aux
        (f := fun (j : ℕ) (s : ℝ) => r ^ (2 * b + 1 - 2 * j) * s ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
        (Finset.range (b + 1))
        (fun j _ => (continuous_const.mul (continuous_id.pow (2 * j + 1))).div_const _))
    have h2 : Tendsto (fun s : ℝ => (2 / (2 * (b : ℝ) + 2)) *
        ∑ j ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * j) * s ^ (2 * j + 1) / (2 * (j : ℝ) + 1))
        (𝓝[≠] r) (𝓝 Lr) := (hc2.tendsto r).mono_left nhdsWithin_le_nhds
    simpa [G] using h1'.add h2
  have hInt_L : ∫ s in (0 : ℝ)..r, s ^ (2 * b + 1) * Real.log (|(r + s) / (r - s)|) = Lr := by
    have hTend_int : Tendsto (fun t : ℝ => ∫ s in (0 : ℝ)..t, s ^ (2 * b + 1) * Real.log (|(r + s) / (r - s)|))
        (𝓝[<] r) (𝓝 (∫ s in (0 : ℝ)..r, s ^ (2 * b + 1) * Real.log (|(r + s) / (r - s)|))) := by
      have hc := (intervalIntegral.continuousOn_primitive_interval' hint_L Set.left_mem_uIcc).continuousWithinAt
        Set.right_mem_uIcc
      refine hc.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
      filter_upwards [Ioo_mem_nhdsLT hr0] with t ht
      rw [Set.uIcc_of_le hr0.le]; exact ⟨ht.1.le, ht.2.le⟩
    have hTend_G_lt : Tendsto G (𝓝[<] r) (𝓝 Lr) :=
      hTend_G.mono_left (nhdsWithin_mono r (fun _ ht => ne_of_lt ht))
    have hTend_eq : Tendsto G (𝓝[<] r) (𝓝 (∫ s in (0 : ℝ)..r, s ^ (2 * b + 1) * Real.log (|(r + s) / (r - s)|))) := by
      refine hTend_int.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hr0] with t ht
      have hsub : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt G (s ^ (2 * b + 1) * Real.log (|(r + s) / (r - s)|)) s := by
        intro s hs
        rw [Set.uIcc_of_le ht.1.le] at hs
        exact hasDerivAt_Godd b hr0 hs.1 (ne_of_lt (lt_of_le_of_lt hs.2 ht.2))
      have hi := hint_L.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le ht.1.le ht.2.le))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hsub hi, hG0, sub_zero]
    exact tendsto_nhds_unique hTend_eq hTend_G_lt
  have hInt_R : ∫ s in r..(1 : ℝ), s ^ (2 * b + 1) * Real.log (|(r + s) / (r - s)|) = G 1 - Lr := by
    have hTend_int : Tendsto (fun t : ℝ => ∫ s in t..(1 : ℝ), s ^ (2 * b + 1) * Real.log (|(r + s) / (r - s)|))
        (𝓝[>] r) (𝓝 (∫ s in r..(1 : ℝ), s ^ (2 * b + 1) * Real.log (|(r + s) / (r - s)|))) := by
      have hc0 := (intervalIntegral.continuousOn_primitive_interval' hint_R Set.right_mem_uIcc).neg
      have hc : ContinuousOn (fun t : ℝ => ∫ s in t..(1 : ℝ), s ^ (2 * b + 1) * Real.log (|(r + s) / (r - s)|))
          (Set.uIcc r 1) := by
        refine hc0.congr (fun t _ => ?_)
        dsimp only [Pi.neg_apply]
        rw [intervalIntegral.integral_symm]
      have hcw := hc.continuousWithinAt Set.left_mem_uIcc
      refine hcw.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
      filter_upwards [Ioo_mem_nhdsGT hr1] with t ht
      rw [Set.uIcc_of_le hr1.le]; exact ⟨ht.1.le, ht.2.le⟩
    have hTend_G_gt : Tendsto (fun t : ℝ => G 1 - G t) (𝓝[>] r) (𝓝 (G 1 - Lr)) :=
      tendsto_const_nhds.sub (hTend_G.mono_left (nhdsWithin_mono r (fun _ ht => ne_of_gt ht)))
    have hTend_eq : Tendsto (fun t : ℝ => G 1 - G t) (𝓝[>] r)
        (𝓝 (∫ s in r..(1 : ℝ), s ^ (2 * b + 1) * Real.log (|(r + s) / (r - s)|))) := by
      refine hTend_int.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hr1] with t ht
      have hsub : ∀ s ∈ Set.uIcc t (1 : ℝ), HasDerivAt G (s ^ (2 * b + 1) * Real.log (|(r + s) / (r - s)|)) s := by
        intro s hs
        rw [Set.uIcc_of_le ht.2.le] at hs
        exact hasDerivAt_Godd b hr0 (le_trans (le_trans hr0.le ht.1.le) hs.1) (ne_of_gt (lt_of_lt_of_le ht.1 hs.1))
      have hi := hint_R.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le ht.1.le ht.2.le))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hsub hi]
    exact tendsto_nhds_unique hTend_eq hTend_G_gt
  rw [hInt_L, hInt_R, hG1]; ring

lemma log_one_add_div_one_sub_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.log ((1 + x) / (1 - x)) ≤ 2 * x / (1 - x ^ 2) := by
  let h : ℝ → ℝ := fun t => 2 * t / (1 - t ^ 2) - Real.log ((1 + t) / (1 - t))
  have hh0 : h 0 = 0 := by simp [h]
  have hderiv_pt : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (4 * t ^ 2 / (1 - t ^ 2) ^ 2) t := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hd1 : HasDerivAt (fun u : ℝ => 2 * u / (1 - u ^ 2)) ((2 * (1 + t ^ 2)) / (1 - t ^ 2) ^ 2) t := by
      have hnum : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hden : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * t) t := by
        have := (hasDerivAt_pow 2 t).const_sub (1 : ℝ)
        refine this.congr_deriv ?_; ring
      refine (hnum.div hden h1t2).congr_deriv ?_
      field_simp [h1t2]; ring
    have hd2 : HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u))) (2 / (1 - t ^ 2)) t := by
      have hnum : HasDerivAt (fun u : ℝ => 1 + u) 1 t := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t) |>.congr_deriv (by ring)
      have hden : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) |>.congr_deriv (by ring)
      have hq := hnum.div hden h1t.ne'
      refine (hq.log (div_pos h1pt h1t).ne').congr_deriv ?_
      have hsq : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
      simp only [Pi.div_apply]
      rw [hsq]; field_simp [h1t.ne', h1pt.ne']; ring
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [h1t2]; ring
  have hmono : MonotoneOn h (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1) ?_ ?_ ?_
    · have hc1 : ContinuousOn (fun t : ℝ => 2 * t / (1 - t ^ 2)) (Ico 0 1) :=
        (show Continuous (fun t : ℝ => 2 * t) from continuous_const.mul continuous_id).continuousOn.div
          (show Continuous (fun t : ℝ => 1 - t ^ 2) from continuous_const.sub (continuous_id.pow 2)).continuousOn
          (fun t ht => by nlinarith [ht.1, ht.2])
      have hc2 : ContinuousOn (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (Ico 0 1) :=
        ContinuousOn.log
          ((show Continuous (fun t : ℝ => 1 + t) from continuous_const.add continuous_id).continuousOn.div
            (show Continuous (fun t : ℝ => 1 - t) from continuous_const.sub continuous_id).continuousOn
            (fun t ht => by linarith [ht.2]))
          (fun t ht => (div_pos (by linarith [ht.1]) (by linarith [ht.2])).ne')
      exact hc1.sub hc2
    · intro t ht
      rw [interior_Ico] at ht
      exact (hderiv_pt t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      rw [(hderiv_pt t ht).deriv]
      positivity
  have hge := hmono ⟨le_refl 0, by norm_num⟩ ⟨hx0.le, hx1⟩ hx0.le
  dsimp only [h] at hge hh0
  linarith

lemma integral_s_log_abs_ratio_le {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∫ s in Ioo (0 : ℝ) t, s * Real.log (|(r + s) / (r - s)|) ≤ 2 * r * t := by
  have hcov : ∫ s in Ioo (0 : ℝ) t, s * Real.log (|(r + s) / (r - s)|) =
      t ^ 2 * ∫ u in Ioo (0 : ℝ) 1, u * Real.log (|((r / t) + u) / ((r / t) - u)|) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hsub := intervalIntegral.integral_comp_mul_left
      (f := fun s : ℝ => s * Real.log (|(r + s) / (r - s)|)) (a := (0 : ℝ)) (b := 1) ht.ne'
    simp only [mul_zero, mul_one] at hsub
    have hsm : (∫ u in (0 : ℝ)..1, (t * u) * Real.log (|(r + t * u) / (r - t * u)|)) =
        t * ∫ u in (0 : ℝ)..1, u * Real.log (|((r / t) + u) / ((r / t) - u)|) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun u _ => ?_)
      have hrat : (r + t * u) / (r - t * u) = (r / t + u) / (r / t - u) := by
        field_simp [ht.ne']
      rw [hrat]; ring
    rw [hsm] at hsub
    have hmul := congrArg (fun z : ℝ => t * z) hsub
    simp only [smul_eq_mul] at hmul
    have hrhs : t * (t⁻¹ * ∫ s in (0 : ℝ)..t, s * Real.log (|(r + s) / (r - s)|)) =
        ∫ s in (0 : ℝ)..t, s * Real.log (|(r + s) / (r - s)|) := by
      rw [← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    rw [hrhs] at hmul
    rw [← hmul]; ring
  rw [hcov]
  set x : ℝ := r / t
  have hx : 0 < x := div_pos hr ht
  have hgoal : ∫ u in Ioo (0 : ℝ) 1, u * Real.log (|(x + u) / (x - u)|) ≤ 2 * x := by
    rcases lt_trichotomy x 1 with hx1 | hx1 | hx1
    · have hJ := J_odd_integral 0 hx hx1
      simp only [Nat.mul_zero, zero_add, pow_one, Jodd, Nat.cast_zero, Finset.range_one,
        Finset.sum_singleton, pow_zero, Nat.sub_zero, div_one] at hJ
      rw [hJ]
      have hle := log_one_add_div_one_sub_le hx hx1
      have h1x2 : 0 < 1 - x ^ 2 := by nlinarith
      have hmul : (1 - x ^ 2) / 2 * Real.log ((1 + x) / (1 - x)) ≤ x := by
        calc (1 - x ^ 2) / 2 * Real.log ((1 + x) / (1 - x))
            ≤ (1 - x ^ 2) / 2 * (2 * x / (1 - x ^ 2)) :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = x := by field_simp [h1x2.ne']
      linarith
    · rw [hx1]
      have h1 := integral_odd_pow_log 0
      simp only [Nat.mul_zero, zero_add, pow_one, oddLogVal, Nat.cast_zero, Finset.range_one,
        Finset.sum_singleton, div_one, mul_one] at h1
      have heq : ∫ u in Ioo (0 : ℝ) 1, u * Real.log (|(1 + u) / (1 - u)|) =
          ∫ u in Ioo (0 : ℝ) 1, u * Real.log ((1 + u) / (1 - u)) := by
        refine setIntegral_congr_fun measurableSet_Ioo (fun u hu => ?_)
        rw [abs_of_pos (div_pos (by linarith [hu.1]) (by linarith [hu.2]))]
      rw [heq, h1]; norm_num
    · let G0 : ℝ → ℝ := fun u => ((u ^ 2 - x ^ 2) / 2) * Real.log (|(x + u) / (x - u)|) + x * u
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt G0 (u * Real.log (|(x + u) / (x - u)|)) u := by
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
        have h0 := hasDerivAt_Godd 0 hx hu.1 (ne_of_lt (lt_of_le_of_lt hu.2 hx1))
        simpa [G0] using h0
      have hint_iv : IntervalIntegrable (fun u : ℝ => u * Real.log (|(x + u) / (x - u)|)) volume 0 1 := by
        have hI : IntegrableOn (fun u : ℝ => u * Real.log (|(x + u) / (x - u)|)) (Ioo 0 1) :=
          integrableOn_log_abs_ratio hx (by norm_num : (0 : ℝ) < 1)
        exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr hI
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
      have hG0 : G0 0 = 0 := by simp [G0, div_self hx.ne']
      rw [hG0, sub_zero]
      dsimp only [G0]
      have hlog_nn : 0 ≤ Real.log (|(x + 1) / (x - 1)|) :=
        log_abs_ratio_nonneg hx (by norm_num) (ne_of_lt hx1)
      have hneg : ((1 : ℝ) ^ 2 - x ^ 2) / 2 ≤ 0 := by nlinarith
      nlinarith
  calc t ^ 2 * ∫ u in Ioo (0 : ℝ) 1, u * Real.log (|(x + u) / (x - u)|)
      ≤ t ^ 2 * (2 * x) := mul_le_mul_of_nonneg_left hgoal (sq_nonneg t)
    _ = 2 * r * t := by dsimp only [x]; field_simp [ht.ne']

noncomputable def IoddVal (a b : ℕ) : ℝ :=
  (1 / (2 * (b : ℝ) + 2)) * (oddLogVal a - oddLogVal (a + b + 1)) +
    (2 / (2 * (b : ℝ) + 2)) * ∑ j ∈ Finset.range (b + 1),
      (1 : ℝ) / ((2 * (j : ℝ) + 1) * (2 * (a : ℝ) + 2 * (b : ℝ) - 2 * (j : ℝ) + 3))

lemma I_odd_integral (a b : ℕ) :
    ∫ r in Ioo (0 : ℝ) 1, r ^ (2 * a + 1) * Jodd b r = IoddVal a b := by
  have hrew : ∀ r ∈ Ioo (0 : ℝ) 1,
      r ^ (2 * a + 1) * Jodd b r =
        (1 / (2 * (b : ℝ) + 2)) * (r ^ (2 * a + 1) * Real.log ((1 + r) / (1 - r)) -
            r ^ (2 * (a + b + 1) + 1) * Real.log ((1 + r) / (1 - r))) +
          (2 / (2 * (b : ℝ) + 2)) * ∑ j ∈ Finset.range (b + 1),
            (1 / (2 * (j : ℝ) + 1)) * r ^ (2 * a + 2 * b + 2 - 2 * j) := by
    intro r _
    dsimp only [Jodd]
    have h1 : r ^ (2 * a + 1) * (((1 - r ^ (2 * b + 2)) / (2 * (b : ℝ) + 2)) * Real.log ((1 + r) / (1 - r))) =
        (1 / (2 * (b : ℝ) + 2)) * (r ^ (2 * a + 1) * Real.log ((1 + r) / (1 - r)) -
          r ^ (2 * (a + b + 1) + 1) * Real.log ((1 + r) / (1 - r))) := by
      have hexp : 2 * a + 1 + (2 * b + 2) = 2 * (a + b + 1) + 1 := by omega
      rw [← hexp, pow_add]; ring
    have h2 : r ^ (2 * a + 1) * ((2 / (2 * (b : ℝ) + 2)) *
          ∑ j ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * j) / (2 * (j : ℝ) + 1)) =
        (2 / (2 * (b : ℝ) + 2)) * ∑ j ∈ Finset.range (b + 1),
          (1 / (2 * (j : ℝ) + 1)) * r ^ (2 * a + 2 * b + 2 - 2 * j) := by
      rw [← mul_assoc, mul_comm (r ^ (2 * a + 1)), mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun j hj => ?_)
      have hjle : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hexp : 2 * a + 1 + (2 * b + 1 - 2 * j) = 2 * a + 2 * b + 2 - 2 * j := by omega
      rw [← hexp, pow_add]; ring
    rw [mul_add, h1, h2]
  rw [setIntegral_congr_fun measurableSet_Ioo hrew]
  have hint1 : IntegrableOn (fun r : ℝ =>
      (1 / (2 * (b : ℝ) + 2)) * (r ^ (2 * a + 1) * Real.log ((1 + r) / (1 - r)) -
        r ^ (2 * (a + b + 1) + 1) * Real.log ((1 + r) / (1 - r)))) (Ioo 0 1) :=
    ((integrableOn_pow_mul_log (2 * a + 1)).sub (integrableOn_pow_mul_log (2 * (a + b + 1) + 1))).const_mul _
  have hc_sum : Continuous (fun r : ℝ =>
      (2 / (2 * (b : ℝ) + 2)) * ∑ j ∈ Finset.range (b + 1),
        (1 / (2 * (j : ℝ) + 1)) * r ^ (2 * a + 2 * b + 2 - 2 * j)) :=
    continuous_const.mul (continuous_finset_sum_aux
      (f := fun (j : ℕ) (r : ℝ) => (1 / (2 * (j : ℝ) + 1)) * r ^ (2 * a + 2 * b + 2 - 2 * j))
      (Finset.range (b + 1))
      (fun j _ => continuous_const.mul (continuous_id.pow (2 * a + 2 * b + 2 - 2 * j))))
  have hint2 : IntegrableOn (fun r : ℝ =>
      (2 / (2 * (b : ℝ) + 2)) * ∑ j ∈ Finset.range (b + 1),
        (1 / (2 * (j : ℝ) + 1)) * r ^ (2 * a + 2 * b + 2 - 2 * j)) (Ioo 0 1) :=
    hc_sum.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    integral_sub (integrableOn_pow_mul_log (2 * a + 1)) (integrableOn_pow_mul_log (2 * (a + b + 1) + 1)),
    integral_odd_pow_log a, integral_odd_pow_log (a + b + 1)]
  dsimp only [IoddVal]
  congr 1
  congr 1
  have hterm_int : ∀ j ∈ Finset.range (b + 1),
      IntegrableOn (fun r : ℝ => (1 / (2 * (j : ℝ) + 1)) * r ^ (2 * a + 2 * b + 2 - 2 * j)) (Ioo 0 1) := by
    intro j _
    exact (show Continuous (fun r : ℝ => (1 / (2 * (j : ℝ) + 1)) * r ^ (2 * a + 2 * b + 2 - 2 * j)) from
      continuous_const.mul (continuous_id.pow _)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_finset_sum_aux _ hterm_int]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hjle : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]
  have hcast : ((2 * a + 2 * b + 2 - 2 * j : ℕ) : ℝ) + 1 =
      2 * (a : ℝ) + 2 * (b : ℝ) - 2 * (j : ℝ) + 3 := by
    have hle : 2 * j ≤ 2 * a + 2 * b + 2 := by omega
    rw [Nat.cast_sub hle]; push_cast; ring
  rw [one_pow, zero_pow (by omega), sub_zero, hcast]
  rw [one_div, one_div, one_div, ← mul_inv]

lemma IoddVal_00 : IoddVal 0 0 = 1 / 2 := by
  simp [IoddVal, oddLogVal, Finset.sum_range_succ]; norm_num
lemma IoddVal_01 : IoddVal 0 1 = 5 / 18 := by
  simp [IoddVal, oddLogVal, Finset.sum_range_succ]; norm_num
lemma IoddVal_02 : IoddVal 0 2 = 17 / 90 := by
  simp [IoddVal, oddLogVal, Finset.sum_range_succ]; norm_num
lemma IoddVal_03 : IoddVal 0 3 = 149 / 1050 := by
  simp [IoddVal, oddLogVal, Finset.sum_range_succ]; norm_num
lemma IoddVal_10 : IoddVal 1 0 = 5 / 18 := by
  simp [IoddVal, oddLogVal, Finset.sum_range_succ]; norm_num
lemma IoddVal_11 : IoddVal 1 1 = 1 / 6 := by
  simp [IoddVal, oddLogVal, Finset.sum_range_succ]; norm_num
lemma IoddVal_12 : IoddVal 1 2 = 53 / 450 := by
  simp [IoddVal, oddLogVal, Finset.sum_range_succ]; norm_num
lemma IoddVal_13 : IoddVal 1 3 = 19 / 210 := by
  simp [IoddVal, oddLogVal, Finset.sum_range_succ]; norm_num
lemma IoddVal_20 : IoddVal 2 0 = 17 / 90 := by
  simp [IoddVal, oddLogVal, Finset.sum_range_succ]; norm_num
lemma IoddVal_21 : IoddVal 2 1 = 53 / 450 := by
  simp [IoddVal, oddLogVal, Finset.sum_range_succ]; norm_num
lemma IoddVal_22 : IoddVal 2 2 = 23 / 270 := by
  simp [IoddVal, oddLogVal, Finset.sum_range_succ]; norm_num
lemma IoddVal_23 : IoddVal 2 3 = 293 / 4410 := by
  simp [IoddVal, oddLogVal, Finset.sum_range_succ]; norm_num
lemma IoddVal_30 : IoddVal 3 0 = 149 / 1050 := by
  simp [IoddVal, oddLogVal, Finset.sum_range_succ]; norm_num
lemma IoddVal_31 : IoddVal 3 1 = 19 / 210 := by
  simp [IoddVal, oddLogVal, Finset.sum_range_succ]; norm_num
lemma IoddVal_32 : IoddVal 3 2 = 293 / 4410 := by
  simp [IoddVal, oddLogVal, Finset.sum_range_succ]; norm_num
lemma IoddVal_33 : IoddVal 3 3 = 11 / 210 := by
  simp [IoddVal, oddLogVal, Finset.sum_range_succ]; norm_num

/-! ### Section 2: Explicit Radial Trial Energy Bound E u ≤ 528 / 100 -/

noncomputable def trialRad (r : ℝ) : ℝ :=
  if r ∈ Ico (0 : ℝ) 1 then Real.sqrt (1 - (5 / 9 : ℝ) * r ^ 2) else 0

noncomputable def trialU (x : X3) : ℝ :=
  (181 / 100 : ℝ) * trialRad ‖x‖

lemma trialRad_nonneg (r : ℝ) : 0 ≤ trialRad r := by
  dsimp only [trialRad]
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_refl 0

lemma trialRad_le_one (r : ℝ) : trialRad r ≤ 1 := by
  dsimp only [trialRad]
  split_ifs with h
  · exact Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg r])
  · norm_num

lemma trialRad_zero_of_ge_one {r : ℝ} (hr : 1 ≤ r) : trialRad r = 0 := by
  dsimp only [trialRad]
  rw [ite_eq_right_iff]
  intro h; linarith [h.2]

lemma measurable_trialRad : Measurable trialRad := by
  unfold trialRad
  exact Measurable.ite measurableSet_Ico
    (Real.continuous_sqrt.comp (continuous_const.sub (continuous_const.mul (continuous_id.pow 2)))).measurable
    measurable_const

lemma trialRad_sq_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    (trialRad r) ^ 2 = 1 - (5 / 9 : ℝ) * r ^ 2 := by
  dsimp only [trialRad]
  rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨h0, h1⟩ hn), Real.sq_sqrt (by nlinarith)]

lemma trialRad_pow6_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    (trialRad r) ^ 6 = (1 - (5 / 9 : ℝ) * r ^ 2) ^ 3 := by
  rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, trialRad_sq_of_mem h0 h1]

lemma trialRad_pow10_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    (trialRad r) ^ 10 = (1 - (5 / 9 : ℝ) * r ^ 2) ^ 5 := by
  rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul, trialRad_sq_of_mem h0 h1]

lemma trialU_memLp_two : MemLp trialU 2 volume := by
  have hmeas : Measurable trialU :=
    measurable_const.mul (measurable_trialRad.comp continuous_norm.measurable)
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  have hrad_int : IntegrableOn (fun s : ℝ => s ^ 2 * ((181 / 100 : ℝ) * trialRad s) ^ 2) (Ioi 0) := by
    have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := (Ioo_union_Ici_eq_Ioi (by norm_num)).symm
    rw [IntegrableOn, hsplit]
    refine IntegrableOn.union ?_ ?_
    · have hc : Continuous (fun s : ℝ => s ^ 2 * ((181 / 100 : ℝ) ^ 2 * (1 - (5 / 9 : ℝ) * s ^ 2))) :=
        (continuous_id.pow 2).mul (continuous_const.mul (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))))
      refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun s hs => by rw [mul_pow, trialRad_sq_of_mem hs.1.le hs.2]) measurableSet_Ioo
    · refine (integrableOn_zero (μ := volume) (s := Ici 1)).congr_fun
        (fun s hs => by rw [trialRad_zero_of_ge_one hs]; ring) measurableSet_Ici
  have hm_sq : Measurable (fun s : ℝ => ((181 / 100 : ℝ) * trialRad s) ^ 2) :=
    (measurable_const.mul measurable_trialRad).pow_const 2
  exact (integrable_radial_3d_iff hm_sq).mpr hrad_int

lemma trialU_memLp_ten : MemLp trialU (ENNReal.ofReal (10 : ℝ)) volume := by
  have hmeas : Measurable trialU :=
    measurable_const.mul (measurable_trialRad.comp continuous_norm.measurable)
  have hp0 : (ENNReal.ofReal (10 : ℝ)) ≠ 0 := by rw [ne_eq, ENNReal.ofReal_eq_zero]; norm_num
  have hp_top : (ENNReal.ofReal (10 : ℝ)) ≠ ∞ := ENNReal.ofReal_ne_top
  rw [← integrable_norm_rpow_iff hmeas.aestronglyMeasurable hp0 hp_top, ENNReal.toReal_ofReal (by norm_num)]
  have hrad_int : IntegrableOn (fun s : ℝ => s ^ 2 * |((181 / 100 : ℝ) * trialRad s)| ^ (10 : ℝ)) (Ioi 0) := by
    have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := (Ioo_union_Ici_eq_Ioi (by norm_num)).symm
    rw [IntegrableOn, hsplit]
    refine IntegrableOn.union ?_ ?_
    · have hc : Continuous (fun s : ℝ => s ^ 2 * ((181 / 100 : ℝ) ^ 10 * (1 - (5 / 9 : ℝ) * s ^ 2) ^ 5)) :=
        (continuous_id.pow 2).mul (continuous_const.mul ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).pow 5))
      refine (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
        (fun s hs => by
          rw [abs_of_nonneg (mul_nonneg (by norm_num) (trialRad_nonneg s))]
          norm_cast
          rw [mul_pow, trialRad_pow10_of_mem hs.1.le hs.2]) measurableSet_Ioo
    · refine (integrableOn_zero (μ := volume) (s := Ici 1)).congr_fun
        (fun s hs => by
          rw [trialRad_zero_of_ge_one hs, mul_zero, abs_zero, Real.zero_rpow (by norm_num), mul_zero])
        measurableSet_Ici
  have hm10 : Measurable (fun s : ℝ => |((181 / 100 : ℝ) * trialRad s)| ^ (10 : ℝ)) :=
    (continuous_abs.measurable.comp (measurable_const.mul measurable_trialRad)).pow_const (10 : ℝ)
  have hint := (integrable_radial_3d_iff hm10).mpr hrad_int
  exact hint.congr (Filter.Eventually.of_forall (fun x => by
    simp only [trialU, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 181 / 100)]))

lemma AFun_trialU : AFun trialU = 4 * Real.pi * ((181 / 100 : ℝ) ^ 2 * (2 / 9 : ℝ)) := by
  have hint : Integrable (fun x : X3 => |(181 / 100 : ℝ) * trialRad ‖x‖| ^ (2 : ℕ)) :=
    memLp_two_integrable_sq trialU_memLp_two
  have hm2 : Measurable (fun s : ℝ => |(181 / 100 : ℝ) * trialRad s| ^ (2 : ℕ)) :=
    (continuous_abs.measurable.comp (measurable_const.mul measurable_trialRad)).pow_const 2
  have hrad := integral_radial_3d hm2 hint
  dsimp only [AFun, trialU]
  rw [hrad.2]
  congr 1
  have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := (Ioo_union_Ici_eq_Ioi (by norm_num)).symm
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) := Set.disjoint_left.mpr (fun _ h1 h2 => not_lt_of_ge h2 h1.2)
  rw [hsplit, setIntegral_union hdisj measurableSet_Ici
    (hrad.1.mono_set (fun _ h => h.1))
    (hrad.1.mono_set (fun _ (h : _ ∈ Ici (1 : ℝ)) => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) h))]
  have hzero : ∫ s in Ici (1 : ℝ), s ^ 2 * |(181 / 100 : ℝ) * trialRad s| ^ (2 : ℕ) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero (fun s hs => ?_)
    rw [trialRad_zero_of_ge_one hs]; simp
  rw [hzero, add_zero]
  have hcongr : ∫ s in Ioo (0 : ℝ) 1, s ^ 2 * |(181 / 100 : ℝ) * trialRad s| ^ (2 : ℕ) =
      (181 / 100 : ℝ) ^ 2 * ∫ s in (0 : ℝ)..1, (s ^ 2 - (5 / 9 : ℝ) * s ^ 4) := by
    rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo (fun s hs => ?_)
    rw [sq_abs, mul_pow, trialRad_sq_of_mem hs.1.le hs.2]; ring
  have hi2 : IntervalIntegrable (fun s : ℝ => s ^ 2) volume 0 1 :=
    (show Continuous (fun s : ℝ => s ^ 2) from continuous_id.pow 2).intervalIntegrable _ _
  have hi4 : IntervalIntegrable (fun s : ℝ => (5 / 9 : ℝ) * s ^ 4) volume 0 1 :=
    (show Continuous (fun s : ℝ => (5 / 9 : ℝ) * s ^ 4) from continuous_const.mul (continuous_id.pow 4)).intervalIntegrable _ _
  rw [hcongr, intervalIntegral.integral_sub hi2 hi4,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  norm_num

lemma BFun_trialU : BFun trialU = 4 * Real.pi * ((181 / 100 : ℝ) ^ 10 * (3984128 / 59108049 : ℝ)) := by
  have hint : Integrable (fun x : X3 => |(181 / 100 : ℝ) * trialRad ‖x‖| ^ (10 : ℝ)) :=
    memLp_ten_integrable_rpow trialU_memLp_ten
  have hm10 : Measurable (fun s : ℝ => |(181 / 100 : ℝ) * trialRad s| ^ (10 : ℝ)) :=
    (continuous_abs.measurable.comp (measurable_const.mul measurable_trialRad)).pow_const (10 : ℝ)
  have hrad := integral_radial_3d hm10 hint
  dsimp only [BFun, trialU]
  rw [hrad.2]
  congr 1
  have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := (Ioo_union_Ici_eq_Ioi (by norm_num)).symm
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) := Set.disjoint_left.mpr (fun _ h1 h2 => not_lt_of_ge h2 h1.2)
  rw [hsplit, setIntegral_union hdisj measurableSet_Ici
    (hrad.1.mono_set (fun _ h => h.1))
    (hrad.1.mono_set (fun _ (h : _ ∈ Ici (1 : ℝ)) => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) h))]
  have hzero : ∫ s in Ici (1 : ℝ), s ^ 2 * |(181 / 100 : ℝ) * trialRad s| ^ (10 : ℝ) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero (fun s hs => ?_)
    rw [trialRad_zero_of_ge_one hs, mul_zero, abs_zero, Real.zero_rpow (by norm_num), mul_zero]
  rw [hzero, add_zero]
  have hcongr : ∫ s in Ioo (0 : ℝ) 1, s ^ 2 * |(181 / 100 : ℝ) * trialRad s| ^ (10 : ℝ) =
      (181 / 100 : ℝ) ^ 10 * ∫ s in (0 : ℝ)..1,
        (s ^ 2 - (25 / 9 : ℝ) * s ^ 4 + (250 / 81 : ℝ) * s ^ 6 - (1250 / 729 : ℝ) * s ^ 8 +
          (3125 / 6561 : ℝ) * s ^ 10 - (3125 / 59049 : ℝ) * s ^ 12) := by
    rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo (fun s hs => ?_)
    rw [abs_of_nonneg (mul_nonneg (by norm_num) (trialRad_nonneg s))]
    norm_cast
    rw [mul_pow, trialRad_pow10_of_mem hs.1.le hs.2]
    ring
  rw [hcongr]
  have hi : ∀ (c : ℝ) (k : ℕ), IntervalIntegrable (fun s : ℝ => c * s ^ k) volume 0 1 :=
    fun _ k => (continuous_const.mul (continuous_id.pow k)).intervalIntegrable _ _
  have hi0 : IntervalIntegrable (fun s : ℝ => s ^ 2) volume 0 1 := (continuous_id.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (((((hi0.sub (hi _ 4)).add (hi _ 6)).sub (hi _ 8)).add (hi _ 10))) (hi _ 12),
    intervalIntegral.integral_add ((((hi0.sub (hi _ 4)).add (hi _ 6)).sub (hi _ 8))) (hi _ 10),
    intervalIntegral.integral_sub (((hi0.sub (hi _ 4)).add (hi _ 6))) (hi _ 8),
    intervalIntegral.integral_add (hi0.sub (hi _ 4)) (hi _ 6),
    intervalIntegral.integral_sub hi0 (hi _ 4)]
  simp only [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

lemma potFun_trialU {x : X3} (hx0 : x ≠ 0) (hx1 : ‖x‖ < 1) :
    potFun trialU x = ((181 / 100 : ℝ) ^ 6 / (Real.pi * ‖x‖)) *
      (Jodd 0 ‖x‖ - (5 / 3 : ℝ) * Jodd 1 ‖x‖ + (25 / 27 : ℝ) * Jodd 2 ‖x‖ - (125 / 729 : ℝ) * Jodd 3 ‖x‖) := by
  have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hpot := potFun_radial_ball (R := 1) (M := 181 / 100) (u := trialU) (by norm_num)
    (g := fun s => (181 / 100 : ℝ) * trialRad s)
    (measurable_const.mul measurable_trialRad)
    (fun s => mul_nonneg (by norm_num) (trialRad_nonneg s))
    (fun s _ => by nlinarith [trialRad_le_one s])
    (fun s hs => by rw [trialRad_zero_of_ge_one hs, mul_zero])
    (Filter.Eventually.of_forall (fun _ => rfl)) hx0
  rw [hpot]
  have hcongr : ∫ s in Ioo (0 : ℝ) 1, s * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) * ((181 / 100 : ℝ) * trialRad s) ^ (6 : ℕ) =
      (181 / 100 : ℝ) ^ 6 * ∫ s in Ioo (0 : ℝ) 1,
        (s ^ 1 * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) -
          (5 / 3 : ℝ) * (s ^ 3 * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) +
          (25 / 27 : ℝ) * (s ^ 5 * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) -
          (125 / 729 : ℝ) * (s ^ 7 * Real.log (|(‖x‖ + s) / (‖x‖ - s)|))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo (fun s hs => ?_)
    rw [mul_pow, trialRad_pow6_of_mem hs.1.le hs.2]
    ring
  rw [hcongr]
  have hI0 : IntegrableOn (fun s : ℝ => s ^ 1 * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) (Ioo 0 1) :=
    integrableOn_odd_pow_log_ratio 0 hr0 (by norm_num : (0 : ℝ) < 1)
  have hI1 : IntegrableOn (fun s : ℝ => s ^ 3 * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) (Ioo 0 1) :=
    integrableOn_odd_pow_log_ratio 1 hr0 (by norm_num : (0 : ℝ) < 1)
  have hI2 : IntegrableOn (fun s : ℝ => s ^ 5 * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) (Ioo 0 1) :=
    integrableOn_odd_pow_log_ratio 2 hr0 (by norm_num : (0 : ℝ) < 1)
  have hI3 : IntegrableOn (fun s : ℝ => s ^ 7 * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) (Ioo 0 1) :=
    integrableOn_odd_pow_log_ratio 3 hr0 (by norm_num : (0 : ℝ) < 1)
  have hI01 : IntegrableOn (fun s : ℝ =>
      s ^ 1 * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) - (5 / 3 : ℝ) * (s ^ 3 * Real.log (|(‖x‖ + s) / (‖x‖ - s)|))) (Ioo 0 1) :=
    hI0.sub (hI1.const_mul _)
  have hI012 : IntegrableOn (fun s : ℝ =>
      s ^ 1 * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) - (5 / 3 : ℝ) * (s ^ 3 * Real.log (|(‖x‖ + s) / (‖x‖ - s)|)) +
        (25 / 27 : ℝ) * (s ^ 5 * Real.log (|(‖x‖ + s) / (‖x‖ - s)|))) (Ioo 0 1) :=
    hI01.add (hI2.const_mul _)
  rw [integral_sub hI012 (hI3.const_mul _),
    integral_add hI01 (hI2.const_mul _),
    integral_sub hI0 (hI1.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hJ0 : ∫ s in Ioo (0 : ℝ) 1, s ^ 1 * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) = Jodd 0 ‖x‖ :=
    J_odd_integral 0 hr0 hx1
  have hJ1 : ∫ s in Ioo (0 : ℝ) 1, s ^ 3 * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) = Jodd 1 ‖x‖ :=
    J_odd_integral 1 hr0 hx1
  have hJ2 : ∫ s in Ioo (0 : ℝ) 1, s ^ 5 * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) = Jodd 2 ‖x‖ :=
    J_odd_integral 2 hr0 hx1
  have hJ3 : ∫ s in Ioo (0 : ℝ) 1, s ^ 7 * Real.log (|(‖x‖ + s) / (‖x‖ - s)|) = Jodd 3 ‖x‖ :=
    J_odd_integral 3 hr0 hx1
  rw [hJ0, hJ1, hJ2, hJ3]
  ring

lemma DFun_trialU : DFun trialU = (181 / 100 : ℝ) ^ 12 * (24950144 / 78121827 : ℝ) := by
  let P : ℝ → ℝ := fun r =>
    if r ∈ Ioo (0 : ℝ) 1 then
      ((181 / 100 : ℝ) ^ 12 / (Real.pi * r)) *
        (Jodd 0 r - (5 / 3 : ℝ) * Jodd 1 r + (25 / 27 : ℝ) * Jodd 2 r - (125 / 729 : ℝ) * Jodd 3 r) *
        (1 - (5 / 9 : ℝ) * r ^ 2) ^ 3
    else 0
  have hJ_meas : ∀ b : ℕ, Measurable (Jodd b) := by
    intro b; unfold Jodd
    have hsum_m : Measurable (fun r : ℝ =>
        ∑ j ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * j) / (2 * (j : ℝ) + 1)) :=
      (continuous_finset_sum_aux (f := fun j r => r ^ (2 * b + 1 - 2 * j) / (2 * (j : ℝ) + 1)) _
        (fun j _ => (continuous_id.pow (2 * b + 1 - 2 * j)).div_const _)).measurable
    refine Measurable.add ?_ (measurable_const.mul hsum_m)
    exact ((measurable_const.sub (measurable_id.pow_const (2 * b + 2))).div_const _).mul
      (Real.measurable_log.comp ((measurable_const.add measurable_id).div (measurable_const.sub measurable_id)))
  have hP_meas : Measurable P := by
    unfold P
    refine Measurable.ite measurableSet_Ioo ?_ measurable_const
    have hlin : Measurable (fun r : ℝ =>
        Jodd 0 r - (5 / 3 : ℝ) * Jodd 1 r + (25 / 27 : ℝ) * Jodd 2 r - (125 / 729 : ℝ) * Jodd 3 r) :=
      (((hJ_meas 0).sub (measurable_const.mul (hJ_meas 1))).add (measurable_const.mul (hJ_meas 2))).sub
        (measurable_const.mul (hJ_meas 3))
    exact ((measurable_const.div (measurable_const.mul measurable_id)).mul hlin).mul
      ((measurable_const.sub (measurable_const.mul (measurable_id.pow_const 2))).pow_const 3)
  have hIoo_int : IntegrableOn (fun r : ℝ => r ^ 2 * P r) (Ioo 0 1) := by
    have hcongr : ∀ r ∈ Ioo (0 : ℝ) 1,
        r ^ 2 * P r = ((181 / 100 : ℝ) ^ 12 / Real.pi) *
          (r * (1 - (5 / 9 : ℝ) * r ^ 2) ^ 3 *
            (Jodd 0 r - (5 / 3 : ℝ) * Jodd 1 r + (25 / 27 : ℝ) * Jodd 2 r - (125 / 729 : ℝ) * Jodd 3 r)) := by
      intro r hr
      dsimp only [P]
      rw [ite_eq_left_iff.mpr (fun hn => absurd hr hn)]
      field_simp [hr.1.ne', Real.pi_pos.ne']
    have hJ_int : ∀ b : ℕ, IntegrableOn (fun r : ℝ => Jodd b r) (Ioo 0 1) := by
      intro b
      unfold Jodd
      have hc_sum : Continuous (fun r : ℝ =>
          (2 / (2 * (b : ℝ) + 2)) * ∑ j ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * j) / (2 * (j : ℝ) + 1)) :=
        continuous_const.mul (continuous_finset_sum_aux
          (f := fun (j : ℕ) (r : ℝ) => r ^ (2 * b + 1 - 2 * j) / (2 * (j : ℝ) + 1))
          (Finset.range (b + 1))
          (fun j _ => (continuous_id.pow (2 * b + 1 - 2 * j)).div_const _))
      refine IntegrableOn.add ?_ (hc_sum.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      have hc_pre : Continuous (fun r : ℝ => (1 - r ^ (2 * b + 2)) / (2 * (b : ℝ) + 2)) :=
        (continuous_const.sub (continuous_id.pow (2 * b + 2))).div_const _
      exact integrableOn_log_one_add_div_one_sub.bdd_mul (c := (1 : ℝ)) hc_pre.aestronglyMeasurable (by
        rw [ae_restrict_iff' measurableSet_Ioo]
        exact Filter.Eventually.of_forall (fun r hr => by
          change ‖(1 - r ^ (2 * b + 2)) / (2 * (b : ℝ) + 2)‖ ≤ 1
          have h0 : 0 ≤ 1 - r ^ (2 * b + 2) := sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2.le)
          have h2 : 1 - r ^ (2 * b + 2) ≤ 1 := by linarith [pow_nonneg hr.1.le (2 * b + 2)]
          have hd : (0 : ℝ) < 2 * (b : ℝ) + 2 := by positivity
          have hd1 : (1 : ℝ) ≤ 2 * (b : ℝ) + 2 := by linarith [show (0 : ℝ) ≤ (b : ℝ) from Nat.cast_nonneg b]
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 hd.le)]
          exact (div_le_one hd).mpr (by linarith)))
    have hlin : IntegrableOn (fun r : ℝ =>
        Jodd 0 r - (5 / 3 : ℝ) * Jodd 1 r + (25 / 27 : ℝ) * Jodd 2 r - (125 / 729 : ℝ) * Jodd 3 r) (Ioo 0 1) :=
      (((hJ_int 0).sub ((hJ_int 1).const_mul _)).add ((hJ_int 2).const_mul _)).sub ((hJ_int 3).const_mul _)
    have hc_w : Continuous (fun r : ℝ => r * (1 - (5 / 9 : ℝ) * r ^ 2) ^ 3) :=
      continuous_id.mul ((continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).pow 3)
    have hmul := hlin.bdd_mul (c := (1 : ℝ)) hc_w.aestronglyMeasurable (by
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Filter.Eventually.of_forall (fun r hr => by
        change ‖r * (1 - (5 / 9 : ℝ) * r ^ 2) ^ 3‖ ≤ 1
        have h1 : 0 ≤ 1 - (5 / 9 : ℝ) * r ^ 2 := by nlinarith [hr.1, hr.2]
        have h2 : 1 - (5 / 9 : ℝ) * r ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hr.1.le (pow_nonneg h1 3))]
        have h3 : (1 - (5 / 9 : ℝ) * r ^ 2) ^ 3 ≤ 1 := pow_le_one₀ h1 h2
        nlinarith [hr.1, hr.2]))
    refine Integrable.congr (hmul.const_mul ((181 / 100 : ℝ) ^ 12 / Real.pi)) ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall (fun r hr => (hcongr r hr).symm)
  have hIoi_int : IntegrableOn (fun r : ℝ => r ^ 2 * P r) (Ioi 0) := by
    have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := (Ioo_union_Ici_eq_Ioi (by norm_num)).symm
    rw [IntegrableOn, hsplit]
    refine IntegrableOn.union hIoo_int ?_
    refine (integrableOn_zero (μ := volume) (s := Ici 1)).congr_fun (fun r hr => ?_) measurableSet_Ici
    dsimp only [P]
    rw [ite_eq_right_iff.mpr (fun h => by linarith [h.2, Set.mem_Ici.mp hr]), mul_zero]
  have hP_int : Integrable (fun x : X3 => P ‖x‖) := (integrable_radial_3d_iff hP_meas).mpr hIoi_int
  have hcongr_X : ∀ᵐ x : X3 ∂volume, potFun trialU x * |trialU x| ^ (6 : ℝ) = P ‖x‖ := by
    have hne0 : ∀ᵐ x : X3 ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hne0] with x hx
    have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
    by_cases h1 : ‖x‖ < 1
    · rw [potFun_trialU hx h1]
      dsimp only [trialU, P]
      rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hr0, h1⟩ hn),
        abs_of_nonneg (mul_nonneg (by norm_num) (trialRad_nonneg ‖x‖))]
      norm_cast
      rw [mul_pow, trialRad_pow6_of_mem hr0.le h1]
      ring
    · push Not at h1
      dsimp only [trialU, P]
      rw [trialRad_zero_of_ge_one h1, ite_eq_right_iff.mpr (fun h => by linarith [h.2]),
        mul_zero, abs_zero, Real.zero_rpow (by norm_num), mul_zero]
  dsimp only [DFun]
  rw [integral_congr_ae hcongr_X, (integral_radial_3d hP_meas hP_int).2]
  have hsplit : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := (Ioo_union_Ici_eq_Ioi (by norm_num)).symm
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) := Set.disjoint_left.mpr (fun _ h1 h2 => not_lt_of_ge h2 h1.2)
  rw [hsplit, setIntegral_union hdisj measurableSet_Ici hIoo_int
    (hIoi_int.mono_set (fun _ (h : _ ∈ Ici (1 : ℝ)) => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) h))]
  have hzero : ∫ r in Ici (1 : ℝ), r ^ 2 * P r = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero (fun r hr => ?_)
    dsimp only [P]
    rw [ite_eq_right_iff.mpr (fun h => by linarith [h.2, Set.mem_Ici.mp hr]), mul_zero]
  rw [hzero, add_zero]
  have hint_ab : ∀ a b : ℕ, IntegrableOn (fun r : ℝ => r ^ (2 * a + 1) * Jodd b r) (Ioo 0 1) := by
    intro a b
    unfold Jodd
    have h1 : IntegrableOn (fun r : ℝ =>
        r ^ (2 * a + 1) * (((1 - r ^ (2 * b + 2)) / (2 * (b : ℝ) + 2)) * Real.log ((1 + r) / (1 - r)))) (Ioo 0 1) := by
      have hm := (integrableOn_pow_mul_log (2 * a + 1)).sub (integrableOn_pow_mul_log (2 * (a + b + 1) + 1))
      refine Integrable.congr (hm.const_mul (1 / (2 * (b : ℝ) + 2))) (Filter.Eventually.of_forall (fun r => ?_))
      simp only [Pi.sub_apply]
      have hexp : 2 * a + 1 + (2 * b + 2) = 2 * (a + b + 1) + 1 := by omega
      rw [← hexp, pow_add]; ring
    have hc2 : Continuous (fun r : ℝ =>
        r ^ (2 * a + 1) * ((2 / (2 * (b : ℝ) + 2)) *
          ∑ j ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * j) / (2 * (j : ℝ) + 1))) :=
      (continuous_id.pow (2 * a + 1)).mul (continuous_const.mul
        (continuous_finset_sum_aux (f := fun (j : ℕ) (r : ℝ) => r ^ (2 * b + 1 - 2 * j) / (2 * (j : ℝ) + 1))
          (Finset.range (b + 1))
          (fun j _ => (continuous_id.pow (2 * b + 1 - 2 * j)).div_const _)))
    have h2 : IntegrableOn (fun r : ℝ =>
        r ^ (2 * a + 1) * ((2 / (2 * (b : ℝ) + 2)) *
          ∑ j ∈ Finset.range (b + 1), r ^ (2 * b + 1 - 2 * j) / (2 * (j : ℝ) + 1))) (Ioo 0 1) :=
      hc2.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    exact (h1.add h2).congr (Filter.Eventually.of_forall (fun r => by simp only [Pi.add_apply]; ring))
  let coeff : Fin 4 → ℝ := ![1, -(5 / 3 : ℝ), 25 / 27, -(125 / 729 : ℝ)]
  have hexpand : ∀ r ∈ Ioo (0 : ℝ) 1,
      r ^ 2 * P r = ((181 / 100 : ℝ) ^ 12 / Real.pi) *
        ∑ a : Fin 4, ∑ b : Fin 4, (coeff a * coeff b) * (r ^ (2 * a.val + 1) * Jodd b.val r) := by
    intro r hr
    dsimp only [P]
    rw [ite_eq_left_iff.mpr (fun hn => absurd hr hn)]
    have hsum : (∑ a : Fin 4, ∑ b : Fin 4, (coeff a * coeff b) * (r ^ (2 * a.val + 1) * Jodd b.val r)) =
        (r * (1 - (5 / 9 : ℝ) * r ^ 2) ^ 3) *
          (Jodd 0 r - (5 / 3 : ℝ) * Jodd 1 r + (25 / 27 : ℝ) * Jodd 2 r - (125 / 729 : ℝ) * Jodd 3 r) := by
      simp only [Fin.sum_univ_four, coeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two]
      change (1 * 1 * (r ^ 1 * Jodd 0 r) + 1 * -(5 / 3) * (r ^ 1 * Jodd 1 r) +
          1 * (25 / 27) * (r ^ 1 * Jodd 2 r) + 1 * -(125 / 729) * (r ^ 1 * Jodd 3 r)) +
        (-(5 / 3) * 1 * (r ^ 3 * Jodd 0 r) + -(5 / 3) * -(5 / 3) * (r ^ 3 * Jodd 1 r) +
          -(5 / 3) * (25 / 27) * (r ^ 3 * Jodd 2 r) + -(5 / 3) * -(125 / 729) * (r ^ 3 * Jodd 3 r)) +
        (25 / 27 * 1 * (r ^ 5 * Jodd 0 r) + 25 / 27 * -(5 / 3) * (r ^ 5 * Jodd 1 r) +
          25 / 27 * (25 / 27) * (r ^ 5 * Jodd 2 r) + 25 / 27 * -(125 / 729) * (r ^ 5 * Jodd 3 r)) +
        (-(125 / 729) * 1 * (r ^ 7 * Jodd 0 r) + -(125 / 729) * -(5 / 3) * (r ^ 7 * Jodd 1 r) +
          -(125 / 729) * (25 / 27) * (r ^ 7 * Jodd 2 r) + -(125 / 729) * -(125 / 729) * (r ^ 7 * Jodd 3 r)) = _
      ring
    rw [hsum]
    field_simp [hr.1.ne', Real.pi_pos.ne']
  rw [setIntegral_congr_fun measurableSet_Ioo hexpand, integral_const_mul,
    integral_finset_sum_aux _ (fun a _ =>
      integrable_finset_sum_aux _ (fun b _ => (hint_ab a.val b.val).const_mul _))]
  have hinner : ∀ a : Fin 4,
      ∫ r in Ioo (0 : ℝ) 1, ∑ b : Fin 4, (coeff a * coeff b) * (r ^ (2 * a.val + 1) * Jodd b.val r) =
        ∑ b : Fin 4, (coeff a * coeff b) * IoddVal a.val b.val := by
    intro a
    rw [integral_finset_sum_aux _ (fun b _ => (hint_ab a.val b.val).const_mul _)]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [integral_const_mul, I_odd_integral]
  simp_rw [hinner]
  have hval : ∑ a : Fin 4, ∑ b : Fin 4, (coeff a * coeff b) * IoddVal a.val b.val =
      6237536 / 78121827 := by
    rw [Fin.sum_univ_four]
    simp only [Fin.sum_univ_four, coeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val]
    change (1 * 1 * IoddVal 0 0 + 1 * -(5 / 3) * IoddVal 0 1 + 1 * (25 / 27) * IoddVal 0 2 + 1 * -(125 / 729) * IoddVal 0 3) +
      (-(5 / 3) * 1 * IoddVal 1 0 + -(5 / 3) * -(5 / 3) * IoddVal 1 1 + -(5 / 3) * (25 / 27) * IoddVal 1 2 + -(5 / 3) * -(125 / 729) * IoddVal 1 3) +
      (25 / 27 * 1 * IoddVal 2 0 + 25 / 27 * -(5 / 3) * IoddVal 2 1 + 25 / 27 * (25 / 27) * IoddVal 2 2 + 25 / 27 * -(125 / 729) * IoddVal 2 3) +
      (-(125 / 729) * 1 * IoddVal 3 0 + -(125 / 729) * -(5 / 3) * IoddVal 3 1 + -(125 / 729) * (25 / 27) * IoddVal 3 2 + -(125 / 729) * -(125 / 729) * IoddVal 3 3) = _
    rw [IoddVal_00, IoddVal_01, IoddVal_02, IoddVal_03,
      IoddVal_10, IoddVal_11, IoddVal_12, IoddVal_13,
      IoddVal_20, IoddVal_21, IoddVal_22, IoddVal_23,
      IoddVal_30, IoddVal_31, IoddVal_32, IoddVal_33]
    norm_num
  rw [hval]
  field_simp [Real.pi_pos.ne']
  norm_num

lemma trialU_not_ae_zero : ¬ (trialU =ᵐ[volume] (fun _ => 0)) := by
  intro h0
  have hA0 : AFun trialU = 0 := by
    dsimp only [AFun]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h0] with x hx
    simp [hx]
  rw [AFun_trialU] at hA0
  have hpos : 0 < 4 * Real.pi * ((181 / 100 : ℝ) ^ 2 * (2 / 9 : ℝ)) := by positivity
  linarith

theorem ground_energy_le_528 {u : X3 → ℝ} (hu : groundFun u) :
    EFun u ≤ 528 / 100 := by
  have hA := AFun_trialU
  have hB := BFun_trialU
  have hD := DFun_trialU
  have hC : CFun trialU = 4 * Real.pi * ((181 / 100 : ℝ) ^ 2 * (1 / 9 : ℝ) +
      (181 / 100 : ℝ) ^ 10 * (3984128 / 591080490 : ℝ)) := by
    dsimp only [CFun]
    dsimp only [AFun, BFun] at hA hB
    rw [hA, hB]; ring
  have hC_pos : 0 < CFun trialU := by rw [hC]; positivity
  have hD_pos : 0 < DFun trialU := by rw [hD]; positivity
  have hle := ground_energy_le_scaling hu trialU_memLp_two trialU_memLp_ten trialU_not_ae_zero hC_pos hD_pos
  have hpi_lt : Real.pi < 3.141593 := Real.pi_lt_d6
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hC_ub : CFun trialU < 4 * 3.141593 * ((181 / 100 : ℝ) ^ 2 * (1 / 9 : ℝ) +
      (181 / 100 : ℝ) ^ 10 * (3984128 / 591080490 : ℝ)) := by
    rw [hC]
    have hfac : 0 < (181 / 100 : ℝ) ^ 2 * (1 / 9 : ℝ) + (181 / 100 : ℝ) ^ 10 * (3984128 / 591080490 : ℝ) := by
      positivity
    nlinarith
  have hC4 : (CFun trialU) ^ 4 < (4 * 3.141593 * ((181 / 100 : ℝ) ^ 2 * (1 / 9 : ℝ) +
      (181 / 100 : ℝ) ^ 10 * (3984128 / 591080490 : ℝ))) ^ 4 :=
    pow_lt_pow_left₀ hC_ub hC_pos.le (by decide)
  have hnum : (729 / 4 : ℝ) * (CFun trialU) ^ 4 / (DFun trialU) ^ 3 ≤ 528 / 100 := by
    rw [div_le_iff₀ (pow_pos hD_pos 3), hD]
    have hconst : (729 / 4 : ℝ) * (4 * 3.141593 * ((181 / 100 : ℝ) ^ 2 * (1 / 9 : ℝ) +
        (181 / 100 : ℝ) ^ 10 * (3984128 / 591080490 : ℝ))) ^ 4 ≤
        (528 / 100 : ℝ) * ((181 / 100 : ℝ) ^ 12 * (24950144 / 78121827 : ℝ)) ^ 3 := by
      norm_num
    linarith
  linarith

end Tf078Helpers
