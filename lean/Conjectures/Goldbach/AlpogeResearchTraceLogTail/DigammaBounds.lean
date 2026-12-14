import Mathlib
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.ThetaL
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.Algebra
import Conjectures.Goldbach.GrhProgressionError

/-!
# Digamma bounds and sharp zero-density estimates for `Lambda`

We establish:
1. Digamma bounds on `Re(s) ∈ [1, 2]` and `Re(s) = -1/2` via `Complex.logDeriv_tendsto`
   applied to `Complex.GammaSeq → Complex.Gamma` on `{w | 0 < w.re}`.
2. Logarithmic derivative bounds on `Re(s) = 2` and `Re(s) = -1/2` for `LFun` and `Lambda`.
3. The sharp pointwise zero-density inequality (WITHOUT Hadamard product!), proved directly
   by applying `Goldbach.rectBoundaryIntegral_eq_sum_residues` to
   `logDeriv Lambda (1/2 + w) * (1/2) * (1/(w - u) - 1/(w + u)) * (1 + w^2 / H^2)` on `[-R, R] × [-H, H]`
   and sending `R → ∞`:
     `∑ ρ ∈ S, m_ρ * (3/2) / ((3/2)^2 + (τ - ρ.im)^2) ≤ (logDeriv Lambda (2 + I * τ)).re`.
4. Integrated sharp zero-sum bounds on the main window `|ρ.im - t| ≤ T₀` (with leading
   coefficient `1 / 3.05`, giving `(1 + √2) / 3.05 ≈ 0.792 < 1` in the explicit formula)
   and the tail `|ρ.im - t| > T₀`.
-/

noncomputable section

open Complex Filter Topology MeasureTheory Set
open scoped Real ComplexConjugate

namespace TraceLogTail

/-! ## Section 1: Digamma series limit and elementary bounds -/

private lemma one_sub_div_pow_le_exp_neg' {x : ℝ} {n : ℕ} (hn : n ≠ 0) (_hx0 : 0 ≤ x) (hxn : x ≤ n) :
    (1 - x / n) ^ n ≤ Real.exp (-x) := by
  have h1 : 0 ≤ 1 - x / n := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [sub_nonneg, div_le_one hn_pos]; exact hxn
  have h2 : 1 - x / n ≤ Real.exp (-(x / n)) := by
    have := Real.add_one_le_exp (-(x / n)); linarith
  calc (1 - x / n) ^ n
      ≤ (Real.exp (-(x / n))) ^ n := pow_le_pow_left₀ h1 h2 n
    _ = Real.exp ((n : ℝ) * (-(x / n))) := (Real.exp_nat_mul _ n).symm
    _ = Real.exp (-x) := by
        congr 1
        have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        field_simp [hn0]

/-- Local uniform convergence of `Complex.GammaSeq · n → Complex.Gamma` on `{w | 0 < w.re}`. -/
private lemma GammaSeq_tendstoLocallyUniformlyOn :
    TendstoLocallyUniformlyOn (fun (n : ℕ) (w : ℂ) => Complex.GammaSeq w n) Complex.Gamma
      atTop {w : ℂ | 0 < w.re} := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  have hz_pos : 0 < z.re := hz
  let r : ℝ := z.re / 2
  have hr : 0 < r := half_pos hz_pos
  let a : ℝ := z.re / 2
  let b : ℝ := 3 * z.re / 2
  have ha : 0 < a := hr
  have hb : 0 < b := by dsimp [b]; linarith
  -- Show `Gamma a - GammaSeq a n → 0` and `Gamma b - GammaSeq b n → 0`.
  have hTa : Tendsto (fun n : ℕ => Real.Gamma a - Real.GammaSeq a n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Real.Gamma a)).sub (Real.GammaSeq_tendsto_Gamma a)
  have hTb : Tendsto (fun n : ℕ => Real.Gamma b - Real.GammaSeq b n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Real.Gamma b)).sub (Real.GammaSeq_tendsto_Gamma b)
  have hTsum : Tendsto (fun n : ℕ => (Real.Gamma a - Real.GammaSeq a n) + (Real.Gamma b - Real.GammaSeq b n))
      atTop (𝓝 0) := by simpa using hTa.add hTb
  refine ⟨Metric.ball z r ∩ {w : ℂ | 0 < w.re},
    inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds z hr)) self_mem_nhdsWithin, ?_⟩
  filter_upwards [eventually_ne_atTop 0, (Metric.tendsto_nhds.mp hTsum) ε hε] with n hn hsum_lt w hw
  have hw_ball : w ∈ Metric.ball z r := hw.1
  have hw_re : 0 < w.re := hw.2
  have hre_dist : |w.re - z.re| < r := by
    calc |w.re - z.re| = |(w - z).re| := by simp
      _ ≤ ‖w - z‖ := Complex.abs_re_le_norm _
      _ < r := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw_ball
  have haw : a ≤ w.re := by dsimp [a, r] at *; linarith [(abs_lt.mp hre_dist).1]
  have hwb : w.re ≤ b := by dsimp [b, r] at *; linarith [(abs_lt.mp hre_dist).2]
  -- Write `Gamma w - GammaSeq w n` as an integral over `Ioi 0`.
  let gn : ℝ → ℝ := Set.indicator (Set.Ioc 0 (n : ℝ)) (fun t => (1 - t / n) ^ n)
  have hgn_le : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (-t) - gn t := fun t ht => by
    dsimp [gn]
    by_cases htn : t ≤ (n : ℝ)
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht, htn⟩), sub_nonneg]
      exact one_sub_div_pow_le_exp_neg' hn ht.le htn
    · rw [Set.indicator_of_notMem (fun h => htn (Set.mem_Ioc.mp h).2), sub_zero]
      exact (Real.exp_pos _).le
  have hgn_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ gn t := fun t ht => by
    dsimp [gn]
    by_cases htn : t ≤ (n : ℝ)
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht, htn⟩)]
      exact pow_nonneg (sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr htn)) n
    · rw [Set.indicator_of_notMem (fun h => htn (Set.mem_Ioc.mp h).2)]
  have hint_Gamma (s : ℂ) (hs : 0 < s.re) :
      IntegrableOn (fun t : ℝ => (Real.exp (-t) : ℂ) * (t : ℂ) ^ (s - 1)) (Set.Ioi 0) :=
    Complex.GammaIntegral_convergent hs
  have hint_gn (s : ℂ) (hs : 0 < s.re) :
      IntegrableOn (fun t : ℝ => (gn t : ℂ) * (t : ℂ) ^ (s - 1)) (Set.Ioi 0) := by
    refine (hint_Gamma s hs).norm.mono' ?_ ?_
    · have hm1 : AEStronglyMeasurable (fun t : ℝ => (gn t : ℂ)) (volume.restrict (Set.Ioi 0)) := by
        refine Continuous.comp_aestronglyMeasurable Complex.continuous_ofReal ?_
        exact (Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ioc
      have hm2 : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (s - 1)) (volume.restrict (Set.Ioi 0)) := by
        have hcont : ContinuousOn (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (s - 1))) (Set.Ioi 0) :=
          ((Complex.continuous_ofReal.comp_continuousOn
            (Real.continuousOn_log.mono fun t ht => ne_of_gt (Set.mem_Ioi.mp ht))).mul
            continuousOn_const).cexp
        refine (hcont.aestronglyMeasurable measurableSet_Ioi).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'),
          Complex.ofReal_log ht0.le]
      exact hm1.mul hm2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (hgn_nonneg t ht), abs_of_nonneg (Real.exp_pos _).le]
      have hle : gn t ≤ Real.exp (-t) := by linarith [hgn_le t ht]
      exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
  have hSeq_int (s : ℂ) (hs : 0 < s.re) :
      Complex.GammaSeq s n = ∫ t in Set.Ioi (0 : ℝ), (gn t : ℂ) * (t : ℂ) ^ (s - 1) := by
    rw [Complex.GammaSeq_eq_approx_Gamma_integral hs hn,
      intervalIntegral.integral_of_le (Nat.cast_nonneg n)]
    have heq : (∫ t in Set.Ioi (0 : ℝ), (gn t : ℂ) * (t : ℂ) ^ (s - 1)) =
        ∫ t in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioc 0 (n : ℝ))
          (fun t : ℝ => (((1 - t / n) ^ n : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
      dsimp [gn]
      by_cases h : t ∈ Set.Ioc 0 (n : ℝ)
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    rw [heq, MeasureTheory.integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self]
  have hdiff_eq (s : ℂ) (hs : 0 < s.re) :
      Complex.Gamma s - Complex.GammaSeq s n =
        ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-t) - gn t : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) := by
    rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, hSeq_int s hs,
      ← integral_sub (hint_Gamma s hs) (hint_gn s hs)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    push_cast; ring
  have hreal_diff (x : ℝ) (hx : 0 < x) :
      Real.Gamma x - Real.GammaSeq x n =
        ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) - gn t) * t ^ (x - 1) := by
    have hc := hdiff_eq (x : ℂ) (by simpa using hx)
    have h1 : (Real.Gamma x : ℂ) = Complex.Gamma (x : ℂ) := (Complex.Gamma_ofReal x).symm
    have h2 : (Real.GammaSeq x n : ℂ) = Complex.GammaSeq (x : ℂ) n := by
      simp [Real.GammaSeq, Complex.GammaSeq, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    have h3 : (((∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) - gn t) * t ^ (x - 1)) : ℝ) : ℂ) =
        ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-t) - gn t : ℝ) : ℂ) * (t : ℂ) ^ ((x : ℂ) - 1) := by
      calc (((∫ t in Set.Ioi (0 : ℝ), (Real.exp (-t) - gn t) * t ^ (x - 1)) : ℝ) : ℂ)
          = ∫ t in Set.Ioi (0 : ℝ), (((Real.exp (-t) - gn t) * t ^ (x - 1) : ℝ) : ℂ) :=
              (integral_ofReal (f := fun t => (Real.exp (-t) - gn t) * t ^ (x - 1))).symm
        _ = ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-t) - gn t : ℝ) : ℂ) * (t : ℂ) ^ ((x : ℂ) - 1) := by
              refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
              rw [Complex.ofReal_mul, Complex.ofReal_cpow (Set.mem_Ioi.mp ht).le]
              simp
    exact Complex.ofReal_injective (by rw [Complex.ofReal_sub, h1, h2, h3]; exact hc)
  have hint_real (x : ℝ) (hx : 0 < x) :
      IntegrableOn (fun t : ℝ => (Real.exp (-t) - gn t) * t ^ (x - 1)) (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (x - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent hx
    refine h1.mono' ?_ ?_
    · exact ((Continuous.aestronglyMeasurable (by fun_prop)).sub
        ((Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_Ioc)).mul
        ((ContinuousOn.aestronglyMeasurable (fun t ht =>
          (Real.continuousAt_rpow_const t (x - 1) (Or.inl (Set.mem_Ioi.mp ht).ne')).continuousWithinAt)
          measurableSet_Ioi))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hgn_le t ht) (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _))]
      exact mul_le_mul_of_nonneg_right (by linarith [hgn_nonneg t ht]) (Real.rpow_nonneg (Set.mem_Ioi.mp ht).le _)
  have hnorm_le : ‖Complex.Gamma w - Complex.GammaSeq w n‖ ≤
      (Real.Gamma a - Real.GammaSeq a n) + (Real.Gamma b - Real.GammaSeq b n) := by
    rw [hdiff_eq w hw_re, hreal_diff a ha, hreal_diff b hb, ← integral_add (hint_real a ha) (hint_real b hb)]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on ?_ ((hint_real a ha).add (hint_real b hb)) measurableSet_Ioi fun t ht => ?_
    · exact ((hint_Gamma w hw_re).sub (hint_gn w hw_re)).norm.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        simp [sub_mul])
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hgn_le t ht),
        Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (hgn_le t ht)
      by_cases ht1 : t ≤ 1
      · have hle : t ^ (w.re - 1) ≤ t ^ (a - 1) :=
          Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
        linarith [Real.rpow_nonneg ht.le (b - 1)]
      · push Not at ht1
        have hle : t ^ (w.re - 1) ≤ t ^ (b - 1) :=
          Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
        linarith [Real.rpow_nonneg ht.le (a - 1)]
  rw [dist_eq_norm]
  calc ‖Complex.Gamma w - Complex.GammaSeq w n‖
      ≤ (Real.Gamma a - Real.GammaSeq a n) + (Real.Gamma b - Real.GammaSeq b n) := hnorm_le
    _ ≤ |(Real.Gamma a - Real.GammaSeq a n) + (Real.Gamma b - Real.GammaSeq b n)| := le_abs_self _
    _ < ε := by simpa [Real.dist_eq] using hsum_lt

private lemma differentiableAt_prod_linear (n : ℕ) (w : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => ∏ k ∈ Finset.range (n + 1), (z + (k : ℂ))) w := by
  have h : ∀ S : Finset ℕ, DifferentiableAt ℂ (fun z : ℂ => ∏ k ∈ S, (z + (k : ℂ))) w := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      have heq : (fun z : ℂ => ∏ k ∈ insert a s, (z + (k : ℂ))) =
          fun z => (z + (a : ℂ)) * ∏ k ∈ s, (z + (k : ℂ)) := by
        ext z; exact Finset.prod_insert ha
      rw [heq]
      exact (differentiableAt_id.add (differentiableAt_const _)).mul ih
  exact h _

/-- Explicit logarithmic derivative of `Complex.GammaSeq · n`. -/
private lemma logDeriv_GammaSeq_eq {s : ℂ} (hs : 0 < s.re) {n : ℕ} (hn : 1 ≤ n) :
    logDeriv (fun w => Complex.GammaSeq w n) s =
      (Real.log n : ℂ) - ∑ k ∈ Finset.range (n + 1), (s + k)⁻¹ := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsk0 : ∀ k ∈ Finset.range (n + 1), s + (k : ℂ) ≠ 0 := fun k _ h => by
    have : (s + (k : ℂ)).re = 0 := by rw [h]; simp
    simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hprod0 : (∏ k ∈ Finset.range (n + 1), (s + (k : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hsk0
  have hcpow0 : (n : ℂ) ^ s ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hn0]
  have hdef : (fun w => Complex.GammaSeq w n) =
      fun w => ((n : ℂ) ^ w * (n.factorial : ℂ)) / (∏ k ∈ Finset.range (n + 1), (w + (k : ℂ))) := by
    ext w; simp [Complex.GammaSeq]
  have hd_num : DifferentiableAt ℂ (fun w : ℂ => (n : ℂ) ^ w * (n.factorial : ℂ)) s :=
    (((hasDerivAt_id s).const_cpow (Or.inl hn0)).mul_const _).differentiableAt
  have hd_den : DifferentiableAt ℂ (fun w : ℂ => ∏ k ∈ Finset.range (n + 1), (w + (k : ℂ))) s :=
    differentiableAt_prod_linear n s
  rw [hdef, logDeriv_fun_div (f := fun w : ℂ => (n : ℂ) ^ w * (n.factorial : ℂ))
    (g := fun w : ℂ => ∏ k ∈ Finset.range (n + 1), (w + (k : ℂ))) s
    (mul_ne_zero hcpow0 hfac0) hprod0 hd_num hd_den]
  have hd_cpow : DifferentiableAt ℂ (fun w : ℂ => (n : ℂ) ^ w) s :=
    ((hasDerivAt_id s).const_cpow (Or.inl hn0)).differentiableAt
  rw [logDeriv_fun_mul (f := fun w : ℂ => (n : ℂ) ^ w) (g := fun _ : ℂ => (n.factorial : ℂ)) s
    hcpow0 hfac0 hd_cpow (differentiableAt_const _), logDeriv_const, Pi.zero_apply, add_zero]
  have h1 : logDeriv (fun w : ℂ => (n : ℂ) ^ w) s = (Real.log n : ℂ) := by
    rw [logDeriv_apply]
    have hd : HasDerivAt (fun w : ℂ => (n : ℂ) ^ w) ((n : ℂ) ^ s * Complex.log (n : ℂ)) s := by
      simpa using (hasDerivAt_id s).const_cpow (Or.inl hn0)
    rw [hd.deriv, mul_div_cancel_left₀ _ hcpow0, ← Complex.ofReal_natCast,
      Complex.ofReal_log (Nat.cast_nonneg n)]
  have h2 : logDeriv (fun w : ℂ => ∏ k ∈ Finset.range (n + 1), (w + (k : ℂ))) s =
      ∑ k ∈ Finset.range (n + 1), (s + (k : ℂ))⁻¹ := by
    have hlogp : ∀ S : Finset ℕ, (∀ k ∈ S, s + (k : ℂ) ≠ 0) →
        logDeriv (fun w : ℂ => ∏ k ∈ S, (w + (k : ℂ))) s = ∑ k ∈ S, (s + (k : ℂ))⁻¹ := by
      intro S
      induction S using Finset.induction with
      | empty => intro _; simp [logDeriv_apply]
      | insert a t ha ih =>
        intro hne
        have heq : (fun w : ℂ => ∏ k ∈ insert a t, (w + (k : ℂ))) =
            fun w => (w + (a : ℂ)) * ∏ k ∈ t, (w + (k : ℂ)) := by
          ext w; exact Finset.prod_insert ha
        have ha_ne : s + (a : ℂ) ≠ 0 := hne a (Finset.mem_insert_self a t)
        have ht_ne : (∏ k ∈ t, (s + (k : ℂ))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun k hk => hne k (Finset.mem_insert_of_mem hk)
        have hdt : DifferentiableAt ℂ (fun w : ℂ => ∏ k ∈ t, (w + (k : ℂ))) s := by
          clear ih ht_ne hne ha_ne heq ha
          induction t using Finset.induction with
          | empty => simp
          | insert b u hb ihu =>
            have : (fun w : ℂ => ∏ k ∈ insert b u, (w + (k : ℂ))) =
                fun w => (w + (b : ℂ)) * ∏ k ∈ u, (w + (k : ℂ)) := by
              ext w; exact Finset.prod_insert hb
            rw [this]; exact (differentiableAt_id.add (differentiableAt_const _)).mul ihu
        rw [heq, logDeriv_fun_mul (f := fun w : ℂ => w + (a : ℂ))
          (g := fun w : ℂ => ∏ k ∈ t, (w + (k : ℂ))) s ha_ne ht_ne
          (differentiableAt_id.add (differentiableAt_const _)) hdt,
          ih (fun k hk => hne k (Finset.mem_insert_of_mem hk)), Finset.sum_insert ha]
        congr 1
        rw [logDeriv_apply, deriv_add_const, deriv_id'', one_div]
    exact hlogp (Finset.range (n + 1)) hsk0
  rw [h1, h2]

/-- Series limit for `digamma s - digamma 1` on `{s | 0 < s.re}`. -/
lemma tendsto_digamma_sub_digamma_one {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), ((1 + (k : ℂ))⁻¹ - (s + (k : ℂ))⁻¹))
      atTop (𝓝 (Complex.digamma s - Complex.digamma 1)) := by
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (fun w => Complex.GammaSeq w n) {w : ℂ | 0 < w.re} := by
    filter_upwards [eventually_ge_atTop 1] with n hn w hw
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hprod0 : (∏ k ∈ Finset.range (n + 1), (w + (k : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ h => by
        have : (w + (k : ℂ)).re = 0 := by rw [h]; simp
        simp at this; linarith [show 0 < w.re from hw, Nat.cast_nonneg (α := ℝ) k]
    have hd1 : DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ z * (n.factorial : ℂ)) w :=
      (((hasDerivAt_id w).const_cpow (Or.inl hn0)).mul_const _).differentiableAt
    have hd2 : DifferentiableAt ℂ (fun z : ℂ => ∏ k ∈ Finset.range (n + 1), (z + (k : ℂ))) w :=
      differentiableAt_prod_linear n w
    exact (hd1.div hd2 hprod0).differentiableWithinAt
  have hne (z : ℂ) (hz : 0 < z.re) : Complex.Gamma z ≠ 0 :=
    Complex.Gamma_ne_zero fun m hm => by
      have : z.re = -(m : ℝ) := by rw [hm]; simp
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have hTs := Complex.logDeriv_tendsto hopen hs GammaSeq_tendstoLocallyUniformlyOn hdiff (hne s hs)
  have hT1 := Complex.logDeriv_tendsto hopen (by simp : (0 : ℝ) < (1 : ℂ).re)
    GammaSeq_tendstoLocallyUniformlyOn hdiff (hne 1 (by simp))
  have hsub := hTs.sub hT1
  rw [← Complex.digamma_def] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [logDeriv_GammaSeq_eq hs hn, logDeriv_GammaSeq_eq (by simp) hn, Finset.sum_sub_distrib]
  ring

/-- Elementary telescoping bound `∑_{k=K}^{n} 1 / (k + 1)^2 ≤ 1 / K` for `1 ≤ K`. -/
private lemma sum_inv_sq_tail_le {K : ℕ} (hK : 1 ≤ K) (n : ℕ) :
    (∑ k ∈ (Finset.range (n + 1)).filter (fun k => K ≤ k), (1 : ℝ) / ((k : ℝ) + 1) ^ 2) ≤ 1 / (K : ℝ) := by
  have hsub : (Finset.range (n + 1)).filter (fun k => K ≤ k) ⊆ Finset.Ico K (max K (n + 1)) := by
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_Ico]
    exact ⟨hk.2, lt_of_lt_of_le hk.1 (le_max_right _ _)⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  have hterm : ∀ k ∈ Finset.Ico K (max K (n + 1)),
      (1 : ℝ) / ((k : ℝ) + 1) ^ 2 ≤ (1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1) := fun k hk => by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
      have := (Finset.mem_Ico.mp hk).1
      exact_mod_cast le_trans hK this
    have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    rw [div_sub_div _ _ hk_pos.ne' hk1_pos.ne']
    have hnum : 1 * ((k : ℝ) + 1) - (k : ℝ) * 1 = 1 := by ring
    rw [hnum]
    exact one_div_le_one_div_of_le (mul_pos hk_pos hk1_pos) (by nlinarith)
  refine (Finset.sum_le_sum hterm).trans ?_
  have htel : (∑ k ∈ Finset.Ico K (max K (n + 1)), ((1 : ℝ) / (k : ℝ) - 1 / ((k : ℝ) + 1))) =
      1 / (K : ℝ) - 1 / ((max K (n + 1) : ℕ) : ℝ) := by
    have hle : K ≤ max K (n + 1) := le_max_left _ _
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd]; clear hd hle
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
      push_cast; ring
  rw [htel]
  linarith [show (0 : ℝ) ≤ 1 / ((max K (n + 1) : ℕ) : ℝ) by positivity]

/-- Elementary harmonic sum bound `∑_{k < K} 1 / (k + 1) ≤ Real.log K + 1` for `1 ≤ K`. -/
private lemma harmonic_le_log_add_one {K : ℕ} (hK : 1 ≤ K) :
    (∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1)) ≤ Real.log (K : ℝ) + 1 := by
  induction K with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      rw [Finset.sum_range_succ]
      have hih := ih hm1
      have hstep : (1 : ℝ) / ((m : ℝ) + 1) ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
        have hinv : (m : ℝ) / ((m : ℝ) + 1) = 1 - 1 / ((m : ℝ) + 1) := by field_simp [hm1_pos.ne']; ring
        have hlog := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
        rw [Real.log_div hm_pos.ne' hm1_pos.ne', hinv] at hlog
        linarith
      push_cast; linarith

/-- Real part bounds for `Complex.digamma (σ + I * τ)` on `σ ∈ [1, 2]`. -/
lemma digamma_re_bounds {σ : ℝ} (hσ1 : 1 ≤ σ) (hσ2 : σ ≤ 2) (τ : ℝ) :
    -Real.eulerMascheroniConstant ≤ (Complex.digamma ((σ : ℂ) + (τ : ℂ) * I)).re ∧
    (Complex.digamma ((σ : ℂ) + (τ : ℂ) * I)).re ≤ Real.log (|τ| + 2) + 6 := by
  let s : ℂ := (σ : ℂ) + (τ : ℂ) * I
  have hs : 0 < s.re := by simp [s]; linarith
  have hT := (Complex.continuous_re.tendsto _).comp (tendsto_digamma_sub_digamma_one hs)
  have hre1 : (Complex.digamma 1).re = -Real.eulerMascheroniConstant := by
    rw [Complex.digamma_one]; simp
  -- Each real summand equals `((σ - 1) * (σ + k) + τ^2) / ((k + 1) * ((σ + k)^2 + τ^2)) ≥ 0`.
  have hterm_re (k : ℕ) :
      (((1 + (k : ℂ))⁻¹ - (s + (k : ℂ))⁻¹) : ℂ).re =
        ((σ - 1) * (σ + (k : ℝ)) + τ ^ 2) / (((k : ℝ) + 1) * ((σ + (k : ℝ)) ^ 2 + τ ^ 2)) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hsk_re : (s + (k : ℂ)).re = σ + (k : ℝ) := by simp [s]
    have hsk_im : (s + (k : ℂ)).im = τ := by simp [s]
    have hden_pos : (0 : ℝ) < (σ + (k : ℝ)) ^ 2 + τ ^ 2 := by positivity
    have h1 : ((1 + (k : ℂ))⁻¹).re = 1 / ((k : ℝ) + 1) := by
      have : (1 + (k : ℂ)) = (((1 + (k : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ← Complex.ofReal_inv, Complex.ofReal_re, one_div]; ring_nf
    have h2 : ((s + (k : ℂ))⁻¹).re = (σ + (k : ℝ)) / ((σ + (k : ℝ)) ^ 2 + τ ^ 2) := by
      rw [Complex.inv_re, Complex.normSq_apply, hsk_re, hsk_im, sq, sq]
    rw [Complex.sub_re, h1, h2]
    field_simp [hk_pos.ne', hden_pos.ne']
    ring
  have hnonneg : ∀ n : ℕ, 0 ≤ (∑ k ∈ Finset.range (n + 1), ((1 + (k : ℂ))⁻¹ - (s + (k : ℂ))⁻¹)).re := fun n => by
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    rw [hterm_re k]
    exact div_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg τ]) (by positivity)
  have hlower : 0 ≤ (Complex.digamma s - Complex.digamma 1).re :=
    ge_of_tendsto hT (Eventually.of_forall hnonneg)
  -- Upper bound on every finite sum: split at `K = ⌊|τ|⌋₊ + 1`.
  let K : ℕ := ⌊|τ|⌋₊ + 1
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hK_gt : |τ| < (K : ℝ) := by dsimp [K]; push_cast; exact Nat.lt_floor_add_one |τ|
  have hK_le : (K : ℝ) ≤ |τ| + 1 := by
    dsimp [K]; push_cast; linarith [Nat.floor_le (abs_nonneg τ)]
  have hupper_n : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), ((1 + (k : ℂ))⁻¹ - (s + (k : ℂ))⁻¹)).re ≤
        Real.log (|τ| + 2) + 5 := fun n => by
    rw [Complex.re_sum]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k => k < K)]
    have h1 : (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k < K),
        (((1 + (k : ℂ))⁻¹ - (s + (k : ℂ))⁻¹) : ℂ).re) ≤ Real.log (|τ| + 2) + 1 := by
      have hsub : (Finset.range (n + 1)).filter (fun k => k < K) ⊆ Finset.range K :=
        fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      have hle1 : ∀ k ∈ (Finset.range (n + 1)).filter (fun k => k < K),
          (((1 + (k : ℂ))⁻¹ - (s + (k : ℂ))⁻¹) : ℂ).re ≤ (1 : ℝ) / ((k : ℝ) + 1) := fun k _ => by
        rw [hterm_re k]
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hden_pos : (0 : ℝ) < (σ + (k : ℝ)) ^ 2 + τ ^ 2 := by positivity
        rw [div_le_div_iff₀ (mul_pos hk_pos hden_pos) hk_pos]
        have hnum : (σ - 1) * (σ + (k : ℝ)) + τ ^ 2 ≤ (σ + (k : ℝ)) ^ 2 + τ ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        nlinarith
      calc _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => k < K), (1 : ℝ) / ((k : ℝ) + 1) :=
            Finset.sum_le_sum hle1
        _ ≤ ∑ k ∈ Finset.range K, (1 : ℝ) / ((k : ℝ) + 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ Real.log (K : ℝ) + 1 := harmonic_le_log_add_one hK1
        _ ≤ Real.log (|τ| + 2) + 1 := by
            gcongr; linarith
    have h2 : (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k < K),
        (((1 + (k : ℂ))⁻¹ - (s + (k : ℂ))⁻¹) : ℂ).re) ≤ 4 := by
      have hfilt : (Finset.range (n + 1)).filter (fun k => ¬ k < K) =
          (Finset.range (n + 1)).filter (fun k => K ≤ k) := by
        ext k; simp [not_lt]
      rw [hfilt]
      have hle2 : ∀ k ∈ (Finset.range (n + 1)).filter (fun k => K ≤ k),
          (((1 + (k : ℂ))⁻¹ - (s + (k : ℂ))⁻¹) : ℂ).re ≤
            (2 + (K : ℝ)) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := fun k hk => by
        have hkK : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hk).2
        rw [hterm_re k]
        have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hσk_ge : (k : ℝ) + 1 ≤ σ + (k : ℝ) := by linarith
        have hden_ge : ((k : ℝ) + 1) ^ 2 ≤ (σ + (k : ℝ)) ^ 2 + τ ^ 2 := by nlinarith [sq_nonneg τ]
        have hden_pos : (0 : ℝ) < (σ + (k : ℝ)) ^ 2 + τ ^ 2 := by positivity
        have hnum_le : (σ - 1) * (σ + (k : ℝ)) + τ ^ 2 ≤ (2 + (K : ℝ)) * ((k : ℝ) + 1) := by
          have hτ2 : τ ^ 2 ≤ (K : ℝ) ^ 2 := by
            rw [← sq_abs τ]; exact sq_le_sq' (by linarith [abs_nonneg τ]) hK_gt.le
          have hK_le_k1 : (K : ℝ) ≤ (k : ℝ) + 1 := by linarith
          have hτ2' : τ ^ 2 ≤ (K : ℝ) * ((k : ℝ) + 1) := hτ2.trans (by nlinarith)
          nlinarith [Nat.cast_nonneg (α := ℝ) k]
        calc ((σ - 1) * (σ + (k : ℝ)) + τ ^ 2) / (((k : ℝ) + 1) * ((σ + (k : ℝ)) ^ 2 + τ ^ 2))
            ≤ ((2 + (K : ℝ)) * ((k : ℝ) + 1)) / (((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2) := by
              rw [div_le_div_iff₀ (mul_pos hk_pos hden_pos) (mul_pos hk_pos (sq_pos_of_pos hk_pos))]
              have h1' : ((σ - 1) * (σ + (k : ℝ)) + τ ^ 2) * (((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2) ≤
                  ((2 + (K : ℝ)) * ((k : ℝ) + 1)) * (((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2) :=
                mul_le_mul_of_nonneg_right hnum_le (by positivity)
              have h2' : ((2 + (K : ℝ)) * ((k : ℝ) + 1)) * (((k : ℝ) + 1) * ((k : ℝ) + 1) ^ 2) ≤
                  ((2 + (K : ℝ)) * ((k : ℝ) + 1)) * (((k : ℝ) + 1) * ((σ + (k : ℝ)) ^ 2 + τ ^ 2)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden_ge hk_pos.le) (by positivity)
              exact h1'.trans h2'
          _ = (2 + (K : ℝ)) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by field_simp [hk_pos.ne']
      calc _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => K ≤ k),
              (2 + (K : ℝ)) * ((1 : ℝ) / ((k : ℝ) + 1) ^ 2) := Finset.sum_le_sum hle2
        _ = (2 + (K : ℝ)) * ∑ k ∈ (Finset.range (n + 1)).filter (fun k => K ≤ k),
              (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ (2 + (K : ℝ)) * (1 / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le hK1 n) (by positivity)
        _ = 2 / (K : ℝ) + 1 := by
            have hKp : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
            field_simp [hKp.ne']
        _ ≤ 4 := by
            have hKge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
            have : 2 / (K : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
            linarith
    linarith
  have hupper : (Complex.digamma s - Complex.digamma 1).re ≤ Real.log (|τ| + 2) + 5 :=
    le_of_tendsto hT (Eventually.of_forall hupper_n)
  have hγ_nonneg : 0 ≤ Real.eulerMascheroniConstant := by
    have := Real.one_half_lt_eulerMascheroniConstant; linarith
  have hγ_le : Real.eulerMascheroniConstant ≤ 1 := by
    have := Real.eulerMascheroniConstant_lt_two_thirds; linarith
  rw [Complex.sub_re, hre1] at hlower hupper
  constructor <;> linarith

/-- Imaginary part bound `|Im(digamma (σ + I * τ))| ≤ 3` on `σ ∈ [1, 2]`. -/
lemma digamma_im_abs_le {σ : ℝ} (hσ1 : 1 ≤ σ) (τ : ℝ) :
    |(Complex.digamma ((σ : ℂ) + (τ : ℂ) * I)).im| ≤ 3 := by
  let s : ℂ := (σ : ℂ) + (τ : ℂ) * I
  have hs : 0 < s.re := by simp [s]; linarith
  have hT := (Complex.continuous_im.tendsto _).comp (tendsto_digamma_sub_digamma_one hs)
  have him1 : (Complex.digamma 1).im = 0 := by rw [Complex.digamma_one]; simp
  have hterm_im (k : ℕ) :
      (((1 + (k : ℂ))⁻¹ - (s + (k : ℂ))⁻¹) : ℂ).im =
        τ / ((σ + (k : ℝ)) ^ 2 + τ ^ 2) := by
    have h1 : ((1 + (k : ℂ))⁻¹).im = 0 := by
      have : (1 + (k : ℂ)) = (((1 + (k : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
      rw [this, ← Complex.ofReal_inv, Complex.ofReal_im]
    have h2 : ((s + (k : ℂ))⁻¹).im = -τ / ((σ + (k : ℝ)) ^ 2 + τ ^ 2) := by
      rw [Complex.inv_im, Complex.normSq_apply]
      simp [s, sq]
    rw [Complex.sub_im, h1, h2]; ring
  let K : ℕ := ⌊|τ|⌋₊ + 1
  have hK1 : 1 ≤ K := Nat.succ_le_succ (Nat.zero_le _)
  have hK_gt : |τ| < (K : ℝ) := by dsimp [K]; push_cast; exact Nat.lt_floor_add_one |τ|
  have hK_le : (K : ℝ) ≤ |τ| + 1 := by dsimp [K]; push_cast; linarith [Nat.floor_le (abs_nonneg τ)]
  have habs_n : ∀ n : ℕ,
      |(∑ k ∈ Finset.range (n + 1), ((1 + (k : ℂ))⁻¹ - (s + (k : ℂ))⁻¹)).im| ≤ 3 := fun n => by
    rw [Complex.im_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun k => k < K)]
    have h1' : (∑ k ∈ (Finset.range (n + 1)).filter (fun k => k < K),
        |(((1 + (k : ℂ))⁻¹ - (s + (k : ℂ))⁻¹) : ℂ).im|) ≤ 2 := by
      have hsub : (Finset.range (n + 1)).filter (fun k => k < K) ⊆ Finset.range K :=
        fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans ?_
      by_cases hτ1 : |τ| < 1
      · have hKeq : K = 1 := by dsimp [K]; rw [Nat.floor_eq_zero.mpr hτ1]
        rw [hKeq, Finset.sum_range_one, hterm_im 0, abs_div]
        simp only [Nat.cast_zero, add_zero]
        rw [abs_of_pos (by positivity : (0 : ℝ) < σ ^ 2 + τ ^ 2)]
        have hden : 1 ≤ σ ^ 2 + τ ^ 2 := by nlinarith [sq_nonneg τ]
        calc |τ| / (σ ^ 2 + τ ^ 2) ≤ 1 / 1 := div_le_div₀ zero_le_one hτ1.le zero_lt_one hden
          _ ≤ 2 := by norm_num
      · push Not at hτ1
        have hτ_pos : 0 < |τ| := by linarith
        have hterm : ∀ k ∈ Finset.range K,
            |(((1 + (k : ℂ))⁻¹ - (s + (k : ℂ))⁻¹) : ℂ).im| ≤ 1 / |τ| := fun k _ => by
          rw [hterm_im k, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (σ + (k : ℝ)) ^ 2 + τ ^ 2)]
          rw [div_le_div_iff₀ (by positivity) hτ_pos]
          have : |τ| * |τ| = τ ^ 2 := by rw [← sq, sq_abs]
          nlinarith [sq_nonneg (σ + (k : ℝ))]
        calc _ ≤ ∑ _k ∈ Finset.range K, (1 / |τ|) := Finset.sum_le_sum hterm
          _ = (K : ℝ) / |τ| := by simp [div_eq_mul_inv]
          _ ≤ (|τ| + 1) / |τ| := by gcongr
          _ ≤ 2 := by rw [div_le_iff₀ hτ_pos]; linarith
    have h2' : (∑ k ∈ (Finset.range (n + 1)).filter (fun k => ¬ k < K),
        |(((1 + (k : ℂ))⁻¹ - (s + (k : ℂ))⁻¹) : ℂ).im|) ≤ 1 := by
      have hfilt : (Finset.range (n + 1)).filter (fun k => ¬ k < K) =
          (Finset.range (n + 1)).filter (fun k => K ≤ k) := by
        ext k; simp [not_lt]
      rw [hfilt]
      have hterm : ∀ k ∈ (Finset.range (n + 1)).filter (fun k => K ≤ k),
          |(((1 + (k : ℂ))⁻¹ - (s + (k : ℂ))⁻¹) : ℂ).im| ≤ |τ| * (1 / ((k : ℝ) + 1) ^ 2) := fun k _ => by
        rw [hterm_im k, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (σ + (k : ℝ)) ^ 2 + τ ^ 2),
          mul_one_div]
        refine div_le_div_of_nonneg_left (abs_nonneg τ) (by positivity) ?_
        nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg τ]
      calc _ ≤ ∑ k ∈ (Finset.range (n + 1)).filter (fun k => K ≤ k), |τ| * (1 / ((k : ℝ) + 1) ^ 2) :=
            Finset.sum_le_sum hterm
        _ = |τ| * ∑ k ∈ (Finset.range (n + 1)).filter (fun k => K ≤ k), (1 / ((k : ℝ) + 1) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ |τ| * (1 / (K : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sq_tail_le hK1 n) (abs_nonneg τ)
        _ = |τ| / (K : ℝ) := by ring
        _ ≤ 1 := (div_le_one (Nat.cast_pos.mpr hK1)).mpr hK_gt.le
    linarith
  have hT_abs := (continuous_abs.tendsto _).comp hT
  have hbd := le_of_tendsto hT_abs (Eventually.of_forall habs_n)
  simpa [Complex.sub_im, him1] using hbd

/-- Norm bound `‖digamma (σ + I * τ)‖ ≤ Real.log (|τ| + 2) + 10` on `σ ∈ [1, 2]`. -/
lemma digamma_norm_le {σ : ℝ} (hσ1 : 1 ≤ σ) (hσ2 : σ ≤ 2) (τ : ℝ) :
    ‖Complex.digamma ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ Real.log (|τ| + 2) + 10 := by
  obtain ⟨hlo, hhi⟩ := digamma_re_bounds hσ1 hσ2 τ
  have him := digamma_im_abs_le hσ1 τ
  have hγ_le : Real.eulerMascheroniConstant ≤ 1 := by
    have := Real.eulerMascheroniConstant_lt_two_thirds; linarith
  have hre_abs : |(Complex.digamma ((σ : ℂ) + (τ : ℂ) * I)).re| ≤ Real.log (|τ| + 2) + 6 := by
    rw [abs_le]
    have hlog_nonneg : 0 ≤ Real.log (|τ| + 2) := Real.log_nonneg (by linarith [abs_nonneg τ])
    exact ⟨by linarith, hhi⟩
  calc ‖Complex.digamma ((σ : ℂ) + (τ : ℂ) * I)‖
      ≤ |(Complex.digamma ((σ : ℂ) + (τ : ℂ) * I)).re| +
          |(Complex.digamma ((σ : ℂ) + (τ : ℂ) * I)).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (Real.log (|τ| + 2) + 6) + 3 := add_le_add hre_abs him
    _ ≤ Real.log (|τ| + 2) + 10 := by linarith

/-- Norm bound `‖digamma (-1/2 + I * τ)‖ ≤ Real.log (|τ| + 2) + 14`. -/
lemma digamma_neg_half_norm_le (τ : ℝ) :
    ‖Complex.digamma ((-1 / 2 : ℂ) + (τ : ℂ) * I)‖ ≤ Real.log (|τ| + 2) + 14 := by
  have hne1 : ∀ m : ℕ, (-1 / 2 : ℂ) + (τ : ℂ) * I ≠ -(m : ℂ) := fun m h => by
    have := congrArg Complex.re h; simp at this
    have h2 : ((2 * m : ℕ) : ℝ) = 1 := by push_cast; linarith
    have : 2 * m = 1 := by exact_mod_cast h2
    omega
  have hne2 : ∀ m : ℕ, (1 / 2 : ℂ) + (τ : ℂ) * I ≠ -(m : ℂ) := fun m h => by
    have := congrArg Complex.re h; simp at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hstep1 := Complex.digamma_apply_add_one ((-1 / 2 : ℂ) + (τ : ℂ) * I) hne1
  have hstep2 := Complex.digamma_apply_add_one ((1 / 2 : ℂ) + (τ : ℂ) * I) hne2
  have heq : Complex.digamma ((-1 / 2 : ℂ) + (τ : ℂ) * I) =
      Complex.digamma (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) -
        ((-1 / 2 : ℂ) + (τ : ℂ) * I)⁻¹ - ((1 / 2 : ℂ) + (τ : ℂ) * I)⁻¹ := by
    have h1 : (-1 / 2 : ℂ) + (τ : ℂ) * I + 1 = (1 / 2 : ℂ) + (τ : ℂ) * I := by ring
    have h2 : (1 / 2 : ℂ) + (τ : ℂ) * I + 1 = ((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I := by push_cast; ring
    rw [h1] at hstep1; rw [h2] at hstep2
    linear_combination -hstep1 - hstep2
  rw [heq]
  have hn1 : ‖((-1 / 2 : ℂ) + (τ : ℂ) * I)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have hge : (1 / 2 : ℝ) ≤ ‖(-1 / 2 : ℂ) + (τ : ℂ) * I‖ := by
      calc (1 / 2 : ℝ) = |((-1 / 2 : ℂ) + (τ : ℂ) * I).re| := by simp; norm_num
        _ ≤ ‖(-1 / 2 : ℂ) + (τ : ℂ) * I‖ := Complex.abs_re_le_norm _
    calc ‖(-1 / 2 : ℂ) + (τ : ℂ) * I‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hge
      _ = 2 := by norm_num
  have hn2 : ‖((1 / 2 : ℂ) + (τ : ℂ) * I)⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    have hge : (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℂ) + (τ : ℂ) * I‖ := by
      calc (1 / 2 : ℝ) = |((1 / 2 : ℂ) + (τ : ℂ) * I).re| := by simp
        _ ≤ ‖(1 / 2 : ℂ) + (τ : ℂ) * I‖ := Complex.abs_re_le_norm _
    calc ‖(1 / 2 : ℂ) + (τ : ℂ) * I‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hge
      _ = 2 := by norm_num
  have hmain := digamma_norm_le (σ := 3 / 2) (by norm_num) (by norm_num) τ
  calc ‖Complex.digamma (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) -
          ((-1 / 2 : ℂ) + (τ : ℂ) * I)⁻¹ - ((1 / 2 : ℂ) + (τ : ℂ) * I)⁻¹‖
      ≤ ‖Complex.digamma (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I) - ((-1 / 2 : ℂ) + (τ : ℂ) * I)⁻¹‖ +
          ‖((1 / 2 : ℂ) + (τ : ℂ) * I)⁻¹‖ := norm_sub_le _ _
    _ ≤ ‖Complex.digamma (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)‖ +
          ‖((-1 / 2 : ℂ) + (τ : ℂ) * I)⁻¹‖ + ‖((1 / 2 : ℂ) + (τ : ℂ) * I)⁻¹‖ := by
        linarith [norm_sub_le (Complex.digamma (((3 / 2 : ℝ) : ℂ) + (τ : ℂ) * I)) (((-1 / 2 : ℂ) + (τ : ℂ) * I)⁻¹)]
    _ ≤ (Real.log (|τ| + 2) + 10) + 2 + 2 := by linarith
    _ = Real.log (|τ| + 2) + 14 := by ring

/-- Uniform bound on `‖logDeriv LFun (σ + I * τ)‖` for any fixed `σ > 1`. -/
lemma logDeriv_LFun_norm_le_of_re_gt_one {σ : ℝ} (hσ : 1 < σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, ‖logDeriv LFun ((σ : ℂ) + (τ : ℂ) * I)‖ ≤ C := by
  have hΛ : Summable (fun n : ℕ => ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (σ : ℂ) n‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hσ)).norm
  refine ⟨2 * ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (σ : ℂ) n‖,
    mul_nonneg (by norm_num) (tsum_nonneg fun _ => norm_nonneg _), fun τ => ?_⟩
  let s : ℂ := (σ : ℂ) + (τ : ℂ) * I
  have hs : 1 < s.re := by simpa [s] using hσ
  obtain ⟨hsum, heq⟩ := neg_logDeriv_LFun_eq_LSeries hs
  rw [← norm_neg, heq]
  calc ‖LSeries (fun n => (cCoeff n : ℂ)) s‖
      ≤ ∑' n : ℕ, ‖LSeries.term (fun k => (cCoeff k : ℂ)) s n‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, 2 * ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (σ : ℂ) n‖ := by
        refine Summable.tsum_le_tsum (fun n => ?_) hsum.norm (hΛ.mul_left 2)
        unfold LSeries.term
        split_ifs with hn0
        · simp
        · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          rw [norm_div, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
            Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
          have hsre : s.re = (σ : ℂ).re := by simp [s]
          rw [hsre, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right (abs_cCoeff_le n) (Real.rpow_nonneg hn_pos.le _)
    _ = 2 * ∑' n : ℕ, ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (σ : ℂ) n‖ :=
        tsum_mul_left

/-- Relation between `logDeriv Lambda` and `logDeriv LFun` away from non-positive integers. -/
lemma logDeriv_Lambda_eq {s : ℂ} (hsG : ∀ m : ℕ, s ≠ -(m : ℂ)) (hL : LFun s ≠ 0) :
    logDeriv Lambda s = -(Real.log c23 : ℂ) + Complex.digamma s + logDeriv LFun s := by
  have hc_ne : (c23 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c23_pos.ne'
  have hG_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hsG
  have hcpow_ne : (c23 : ℂ) ^ (-s) ≠ 0 := by simp [Complex.cpow_eq_zero_iff, hc_ne]
  have hev : Lambda =ᶠ[𝓝 s] fun z => (c23 : ℂ) ^ (-z) * Complex.Gamma z * LFun z := by
    have hopen : IsOpen {z : ℂ | ∀ m : ℕ, z ≠ -(m : ℂ)} := by
      -- Even simpler: `s` has a ball avoiding all `-(m : ℕ)`!
      let r : ℝ := min (1 / 2) (dist s (-(⌊-s.re⌋₊ : ℂ)))
      -- Actually `Complex.differentiableAt_Gamma` gives `ContinuousAt` / pole-free nhd:
      -- `Set.Iio`? Better: `fun z => Gamma z` is analytic at `s` and `Gamma s ≠ 0`, so `Gamma z ≠ 0` and differentiable near `s`.
      -- Wait: every `z ∈ closedBall s ε` with `ε < min_{m ≤ ⌈‖s‖⌉ + 1} ‖s + m‖` avoids all `-m`!
      rw [isOpen_iff_mem_nhds]
      intro z hz
      let N : ℕ := ⌈‖z‖⌉₊ + 2
      have hpos : ∀ m ∈ Finset.range N, (0 : ℝ) < ‖z - (-(m : ℂ))‖ := fun m _ =>
        norm_pos_iff.mpr (sub_ne_zero.mpr (hz m))
      let δ : ℝ := min 1 ((Finset.range N).inf' ⟨0, Finset.mem_range.mpr (by omega)⟩
        (fun m => ‖z - (-(m : ℂ))‖))
      have hδ : 0 < δ := lt_min zero_lt_one ((Finset.lt_inf'_iff _).mpr hpos)
      refine Filter.mem_of_superset (Metric.ball_mem_nhds z hδ) fun w hw m hm => ?_
      have hdw : ‖w - z‖ < δ := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw
      by_cases hmN : m < N
      · have hle : δ ≤ ‖z - (-(m : ℂ))‖ :=
          (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_range.mpr hmN))
        rw [hm] at hdw
        have : ‖(-(m : ℂ)) - z‖ = ‖z - (-(m : ℂ))‖ := norm_sub_rev _ _
        linarith
      · have hm_ge : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast not_lt.mp hmN
        have hδ1 : δ ≤ 1 := min_le_left _ _
        have hw_norm : ‖w‖ ≤ ‖z‖ + 1 := by
          calc ‖w‖ = ‖z + (w - z)‖ := by ring_nf
            _ ≤ ‖z‖ + ‖w - z‖ := norm_add_le _ _
            _ ≤ ‖z‖ + 1 := by linarith
        have hwm : ‖w‖ = (m : ℝ) := by rw [hm, norm_neg, Complex.norm_natCast]
        have hN_gt : ‖z‖ + 1 < (N : ℝ) := by
          dsimp [N]; push_cast; linarith [Nat.le_ceil ‖z‖]
        linarith
    filter_upwards [hopen.mem_nhds hsG] with z hz
    have hL_eq := LFun_eq_Gamma_inv hz
    have hGz : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hz
    have hc_z : (c23 : ℂ) ^ z * (c23 : ℂ) ^ (-z) = 1 := by
      rw [← Complex.cpow_add _ _ hc_ne, add_neg_cancel, Complex.cpow_zero]
    rw [hL_eq]
    calc Lambda z = (c23 : ℂ) ^ (-z) * (c23 : ℂ) ^ z * Lambda z * (Complex.Gamma z * (Complex.Gamma z)⁻¹) := by
          rw [mul_comm ((c23 : ℂ) ^ (-z)), hc_z, mul_inv_cancel₀ hGz]; ring
      _ = (c23 : ℂ) ^ (-z) * Complex.Gamma z * (Lambda z * (c23 : ℂ) ^ z * (Complex.Gamma z)⁻¹) := by ring
  rw [(logDeriv_congr_nhds hev).eq_of_nhds]
  have hd_cpow : HasDerivAt (fun z : ℂ => (c23 : ℂ) ^ (-z))
      ((c23 : ℂ) ^ (-s) * Complex.log (c23 : ℂ) * (-1)) s := by
    simpa using (hasDerivAt_neg s).const_cpow (Or.inl hc_ne)
  have hd_G : DifferentiableAt ℂ Complex.Gamma s := Complex.differentiableAt_Gamma s hsG
  have hd_L : DifferentiableAt ℂ LFun s := LFun_differentiable s
  rw [logDeriv_fun_mul (f := fun z => (c23 : ℂ) ^ (-z) * Complex.Gamma z) (g := LFun) s
    (mul_ne_zero hcpow_ne hG_ne) hL (hd_cpow.differentiableAt.mul hd_G) hd_L]
  rw [logDeriv_fun_mul (f := fun z => (c23 : ℂ) ^ (-z)) (g := Complex.Gamma) s
    hcpow_ne hG_ne hd_cpow.differentiableAt hd_G]
  have h1 : logDeriv (fun z : ℂ => (c23 : ℂ) ^ (-z)) s = -(Real.log c23 : ℂ) := by
    rw [logDeriv_apply, hd_cpow.deriv, ← Complex.ofReal_log c23_pos.le]
    field_simp [hcpow_ne]
  rw [h1, ← Complex.digamma_def]

/-- Pointwise bound `(logDeriv Lambda (2 + I * τ)).re ≤ Real.log (|τ| + 2) + C₀`. -/
theorem logDeriv_Lambda_re_two_le :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ τ : ℝ, (logDeriv Lambda (2 + (τ : ℂ) * I)).re ≤ Real.log (|τ| + 2) + C₀ := by
  obtain ⟨CL, hCL_nonneg, hCL⟩ := logDeriv_LFun_norm_le_of_re_gt_one (σ := 2) (by norm_num)
  refine ⟨6 + CL, by linarith, fun τ => ?_⟩
  let s : ℂ := ((2 : ℝ) : ℂ) + (τ : ℂ) * I
  have hsG : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m h => by
    have := congrArg Complex.re h; simp [s] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hLne : LFun s ≠ 0 := LFun_ne_zero_of_one_le_re (by simp [s])
  have heq := logDeriv_Lambda_eq hsG hLne
  change (logDeriv Lambda s).re ≤ Real.log (|τ| + 2) + (6 + CL)
  rw [heq, Complex.add_re, Complex.add_re, Complex.neg_re, Complex.ofReal_re]
  have hlogc : 0 ≤ Real.log c23 := Real.log_nonneg c23_gt_one.le
  have hdig := (digamma_re_bounds (σ := 2) (by norm_num) (by norm_num) τ).2
  have hLbd : (logDeriv LFun s).re ≤ CL :=
    (Complex.re_le_norm _).trans (hCL τ)
  linarith

/-- Functional equation for `logDeriv Lambda`: `logDeriv Lambda (1 - s) = -logDeriv Lambda s`. -/
lemma logDeriv_Lambda_one_sub (s : ℂ) : logDeriv Lambda (1 - s) = -logDeriv Lambda s := by
  have heq : (fun z => Lambda (1 - z)) = Lambda := funext Lambda_one_sub
  have hd : HasDerivAt (fun z : ℂ => 1 - z) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1 : ℂ)
  have hcomp := logDeriv_comp (Lambda_differentiable (1 - s)) hd.differentiableAt
  have h1 : logDeriv (Lambda ∘ fun z : ℂ => 1 - z) s = logDeriv Lambda s := by
    change logDeriv (fun z => Lambda (1 - z)) s = _; rw [heq]
  rw [h1, hd.deriv] at hcomp
  linear_combination hcomp

/-- Left-line bound `‖logDeriv LFun (-1/2 + I * τ)‖ ≤ 2 * Real.log (|τ| + 2) + C_left`. -/
theorem logDeriv_LFun_neg_half_norm_le :
    ∃ C_left : ℝ, 0 ≤ C_left ∧ ∀ τ : ℝ,
      ‖logDeriv LFun ((-1 / 2 : ℂ) + (τ : ℂ) * I)‖ ≤ 2 * Real.log (|τ| + 2) + C_left := by
  obtain ⟨CL, hCL_nonneg, hCL⟩ := logDeriv_LFun_norm_le_of_re_gt_one (σ := 3 / 2) (by norm_num)
  refine ⟨2 * Real.log c23 + 24 + CL, by linarith [Real.log_nonneg c23_gt_one.le], fun τ => ?_⟩
  let s : ℂ := (-1 / 2 : ℂ) + (τ : ℂ) * I
  let s' : ℂ := ((3 / 2 : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I
  have hs' : 1 - s = s' := by dsimp [s, s']; push_cast; ring
  have hsG : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m h => by
    have := congrArg Complex.re h; simp [s] at this
    have h2 : ((2 * m : ℕ) : ℝ) = 1 := by push_cast; linarith
    have : 2 * m = 1 := by exact_mod_cast h2
    omega
  have hs'G : ∀ m : ℕ, s' ≠ -(m : ℂ) := fun m h => by
    have := congrArg Complex.re h; simp [s'] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hL'_ne : LFun s' ≠ 0 := LFun_ne_zero_of_one_le_re (by simp [s']; norm_num)
  have hΛs'_ne : Lambda s' ≠ 0 := fun h => by
    have := Lambda_zero_re h; simp [s'] at this; norm_num at this
  have hΛs_ne : Lambda s ≠ 0 := by rw [← Lambda_one_sub, hs']; exact hΛs'_ne
  have hL_ne : LFun s ≠ 0 := by
    rw [LFun_eq_Gamma_inv hsG]
    exact mul_ne_zero (mul_ne_zero hΛs_ne (by simp [Complex.cpow_eq_zero_iff, Complex.ofReal_ne_zero.mpr c23_pos.ne']))
      (inv_ne_zero (Complex.Gamma_ne_zero hsG))
  have h1 := logDeriv_Lambda_eq hsG hL_ne
  have h2 := logDeriv_Lambda_eq hs'G hL'_ne
  have hfe := logDeriv_Lambda_one_sub s
  rw [hs'] at hfe
  have hL_eq : logDeriv LFun s =
      (2 * (Real.log c23 : ℂ)) - Complex.digamma s - Complex.digamma s' - logDeriv LFun s' := by
    linear_combination -h1 - h2 + hfe
  rw [hL_eq]
  have hdig1 : ‖Complex.digamma s‖ ≤ Real.log (|τ| + 2) + 14 := digamma_neg_half_norm_le τ
  have hdig2 : ‖Complex.digamma s'‖ ≤ Real.log (|τ| + 2) + 10 := by
    simpa [s', abs_neg] using digamma_norm_le (σ := 3 / 2) (by norm_num) (by norm_num) (-τ)
  have hLbd : ‖logDeriv LFun s'‖ ≤ CL := hCL (-τ)
  have hc_norm : ‖(2 * (Real.log c23 : ℂ))‖ = 2 * Real.log c23 := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg c23_gt_one.le)]
  calc ‖(2 * (Real.log c23 : ℂ)) - Complex.digamma s - Complex.digamma s' - logDeriv LFun s'‖
      ≤ ‖(2 * (Real.log c23 : ℂ)) - Complex.digamma s - Complex.digamma s'‖ + ‖logDeriv LFun s'‖ := norm_sub_le _ _
    _ ≤ ‖(2 * (Real.log c23 : ℂ)) - Complex.digamma s‖ + ‖Complex.digamma s'‖ + ‖logDeriv LFun s'‖ := by
        linarith [norm_sub_le ((2 * (Real.log c23 : ℂ)) - Complex.digamma s) (Complex.digamma s')]
    _ ≤ ‖(2 * (Real.log c23 : ℂ))‖ + ‖Complex.digamma s‖ + ‖Complex.digamma s'‖ + ‖logDeriv LFun s'‖ := by
        linarith [norm_sub_le (2 * (Real.log c23 : ℂ)) (Complex.digamma s)]
    _ ≤ 2 * Real.log c23 + (Real.log (|τ| + 2) + 14) + (Real.log (|τ| + 2) + 10) + CL := by
        rw [hc_norm]; linarith
    _ = 2 * Real.log (|τ| + 2) + (2 * Real.log c23 + 24 + CL) := by ring


end TraceLogTail
