import Mathlib
import Main
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsComplexAnalysisBorelCaratheodory
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.DirichletSeriesHigherPerron

section

open Complex Filter MeasureTheory Metric Set
open scoped Topology BigOperators
open AnalyticNumberTheory.DirichletSeries
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis

namespace KcRadicalIwaniecProof

/-! ### Section 1: Character finite sums and convexity bound on Re s ≥ 1/2 -/

private lemma sum_char_block_eq_zero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (a : ℕ) :
    ∑ r ∈ Finset.range q, χ ((a + r : ℕ) : ZMod q) = 0 := by
  have hbij : ∑ r ∈ Finset.range q, χ ((a + r : ℕ) : ZMod q) =
      ∑ y : ZMod q, χ ((a : ZMod q) + y) := by
    refine Finset.sum_bij (fun r _ => (r : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro r₁ hr₁ r₂ hr₂ h
      rw [Finset.mem_range] at hr₁ hr₂
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt hr₁, ZMod.val_natCast_of_lt hr₂] at this
    · intro y _
      exact ⟨y.val, Finset.mem_range.mpr y.val_lt, ZMod.natCast_zmod_val y⟩
    · intro r _
      simp [Nat.cast_add]
  rw [hbij]
  have hadd := Equiv.sum_comp (Equiv.addLeft (a : ZMod q)) (fun y : ZMod q => χ y)
  change ∑ y : ZMod q, χ ((a : ZMod q) + y) = ∑ y : ZMod q, χ y at hadd
  rw [hadd]
  exact MulChar.sum_eq_zero_of_ne_one hχ

private lemma norm_char_partialSum_zero_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) : ∀ N : ℕ, ‖dirichletPartialSum (fun n => χ (n : ZMod q)) 0 N‖ ≤ (q : ℝ) := by
  intro N
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hval : ∀ M : ℕ, dirichletPartialSum (fun n => χ (n : ZMod q)) 0 M =
      ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod q) := by
    intro M
    unfold dirichletPartialSum
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by
      simp only [Finset.mem_Icc] at hn
      omega
    simp [LSeries.term_of_ne_zero hn0]
  rw [hval N]
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hlt : N < q
    · calc ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q)‖
          ≤ ∑ n ∈ Finset.Icc 1 N, ‖χ (n : ZMod q)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc 1 N, (1 : ℝ) := Finset.sum_le_sum fun n _ => χ.norm_le_one _
        _ = (N : ℝ) := by simp
        _ ≤ (q : ℝ) := by exact_mod_cast hlt.le
    · have hge : q ≤ N := not_lt.mp hlt
      have hunion : Finset.Icc 1 N = Finset.Icc 1 (N - q) ∪ Finset.Icc (N - q + 1) N := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 (N - q)) (Finset.Icc (N - q + 1) N) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2
        omega
      have hblock : ∑ n ∈ Finset.Icc (N - q + 1) N, χ (n : ZMod q) = 0 := by
        have hbij : ∑ n ∈ Finset.Icc (N - q + 1) N, χ (n : ZMod q) =
            ∑ r ∈ Finset.range q, χ ((N - q + 1 + r : ℕ) : ZMod q) := by
          refine Finset.sum_bij (fun n _ => n - (N - q + 1)) ?_ ?_ ?_ ?_
          · intro n hn
            simp only [Finset.mem_Icc] at hn
            simp only [Finset.mem_range]
            omega
          · intro n₁ hn₁ n₂ hn₂ heq
            simp only [Finset.mem_Icc] at hn₁ hn₂
            omega
          · intro r hr
            simp only [Finset.mem_range] at hr
            refine ⟨N - q + 1 + r, ?_, by omega⟩
            simp only [Finset.mem_Icc]
            omega
          · intro n hn
            simp only [Finset.mem_Icc] at hn
            congr 1
            have : N - q + 1 + (n - (N - q + 1)) = n := by omega
            rw [this]
        rw [hbij]
        exact sum_char_block_eq_zero χ hχ (N - q + 1)
      rw [hunion, Finset.sum_union hdisj, hblock, add_zero]
      exact ih (N - q) (by omega)

private lemma char_dirichletConvergesAt_and_bound {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DirichletConvergesAt (fun n => χ (n : ZMod q)) s ∧
      ‖dirichletSum (fun n => χ (n : ZMod q)) s‖ ≤ 2 * (q : ℝ) * (‖s‖ / s.re) := by
  let f : ℕ → ℂ := fun n => χ (n : ZMod q)
  have hB : ∀ M N : ℕ, M ≤ N → ∀ k ∈ Finset.Icc M N,
      ‖dirichletPartialSum f 0 k - dirichletPartialSum f 0 M‖ ≤ 2 * (q : ℝ) := by
    intro M N _ k _
    calc ‖dirichletPartialSum f 0 k - dirichletPartialSum f 0 M‖
        ≤ ‖dirichletPartialSum f 0 k‖ + ‖dirichletPartialSum f 0 M‖ := norm_sub_le _ _
      _ ≤ (q : ℝ) + (q : ℝ) := by
          exact add_le_add (norm_char_partialSum_zero_le χ hχ k) (norm_char_partialSum_zero_le χ hχ M)
      _ = 2 * (q : ℝ) := by ring
  have hdiff : ∀ M N : ℕ, M ≤ N →
      ‖dirichletPartialSum f s N - dirichletPartialSum f s M‖ ≤
        (2 * (q : ℝ)) * (‖s‖ / s.re) * ((M + 1 : ℕ) : ℝ) ^ (-s.re) := by
    intro M N hMN
    have h := norm_dirichletPartialSum_sub_le f (s₀ := 0) (s := s) (by simpa using hs) hMN (hB M N hMN)
    simpa only [sub_zero, Complex.zero_re, zero_sub] using h
  have hcauchy : CauchySeq (dirichletPartialSum f s) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set C : ℝ := 2 * (q : ℝ) * (‖s‖ / s.re) + 1
    have hCpos : 0 < C := by
      have : 0 ≤ 2 * (q : ℝ) * (‖s‖ / s.re) := by positivity
      linarith
    have htend : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop hs
      have h2 : Tendsto (fun M : ℕ => ((M + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      exact h1.comp h2
    have hev : ∀ᶠ M : ℕ in atTop, ((M + 1 : ℕ) : ℝ) ^ (-s.re) < ε / (2 * C) :=
      htend.eventually (gt_mem_nhds (by positivity))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨M₀, hM₀⟩ := hev
    refine ⟨M₀, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have h1 : ‖dirichletPartialSum f s m - dirichletPartialSum f s M₀‖ ≤
        (2 * (q : ℝ)) * (‖s‖ / s.re) * ((M₀ + 1 : ℕ) : ℝ) ^ (-s.re) := hdiff M₀ m hm
    have h2 : ‖dirichletPartialSum f s n - dirichletPartialSum f s M₀‖ ≤
        (2 * (q : ℝ)) * (‖s‖ / s.re) * ((M₀ + 1 : ℕ) : ℝ) ^ (-s.re) := hdiff M₀ n hn
    have h3 : ((M₀ + 1 : ℕ) : ℝ) ^ (-s.re) < ε / (2 * C) := hM₀ M₀ le_rfl
    have h4 : (2 * (q : ℝ)) * (‖s‖ / s.re) * ((M₀ + 1 : ℕ) : ℝ) ^ (-s.re) < ε / 2 := by
      have hnn : 0 ≤ ((M₀ + 1 : ℕ) : ℝ) ^ (-s.re) := Real.rpow_nonneg (by positivity) _
      have h5 : (2 * (q : ℝ)) * (‖s‖ / s.re) * ((M₀ + 1 : ℕ) : ℝ) ^ (-s.re) ≤
          C * ((M₀ + 1 : ℕ) : ℝ) ^ (-s.re) :=
        mul_le_mul_of_nonneg_right (by linarith) hnn
      have h6 : C * ((M₀ + 1 : ℕ) : ℝ) ^ (-s.re) < C * (ε / (2 * C)) :=
        mul_lt_mul_of_pos_left h3 hCpos
      have h7 : C * (ε / (2 * C)) = ε / 2 := by field_simp [hCpos.ne']
      linarith
    calc ‖dirichletPartialSum f s m - dirichletPartialSum f s n‖
        = ‖(dirichletPartialSum f s m - dirichletPartialSum f s M₀) -
            (dirichletPartialSum f s n - dirichletPartialSum f s M₀)‖ := by ring_nf
      _ ≤ ‖dirichletPartialSum f s m - dirichletPartialSum f s M₀‖ +
            ‖dirichletPartialSum f s n - dirichletPartialSum f s M₀‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hconv : DirichletConvergesAt f s := ⟨L, hL⟩
  refine ⟨hconv, ?_⟩
  have hbd : ∀ N : ℕ, ‖dirichletPartialSum f s N‖ ≤ 2 * (q : ℝ) * (‖s‖ / s.re) := by
    intro N
    have h0 := hdiff 0 N (Nat.zero_le N)
    simp only [dirichletPartialSum_zero, sub_zero, zero_add, Nat.cast_one, Real.one_rpow,
      mul_one] at h0
    exact h0
  exact le_of_tendsto hconv.tendsto.norm (Eventually.of_forall hbd)

private lemma norm_LFunction_le_of_re_ge_half {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖χ.LFunction s‖ ≤ 4 * (q : ℝ) * ‖s‖ := by
  let f : ℕ → ℂ := fun n => χ (n : ZMod q)
  have habsc : abscissaOfConvergence f ≤ 0 := by
    refine EReal.le_of_forall_lt_iff_le.mp fun x hx => ?_
    have hx0 : 0 < x := by
      have : (0 : EReal) < (x : EReal) := by simpa using hx
      exact EReal.coe_lt_coe_iff.mp this
    exact abscissaOfConvergence_le_of_dirichletConvergesAt
      (char_dirichletConvergesAt_and_bound χ hχ (s := (x : ℂ)) (by simpa using hx0)).1
  have hU_sub : {z : ℂ | 0 < z.re} ⊆ {z : ℂ | abscissaOfConvergence f < (z.re : EReal)} := by
    intro z hz
    have h0z : (0 : EReal) < (z.re : EReal) := by exact_mod_cast hz
    exact lt_of_le_of_lt habsc h0z
  have hL_an : AnalyticOnNhd ℂ χ.LFunction {z : ℂ | 0 < z.re} :=
    (χ.differentiable_LFunction hχ).differentiableOn.analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)
  have hD_an : AnalyticOnNhd ℂ (dirichletSum f) {z : ℂ | 0 < z.re} :=
    (dirichletSum_analyticOnNhd f).mono hU_sub
  have hU_pre : IsPreconnected {z : ℂ | 0 < z.re} :=
    (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
  have h2_mem : (2 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hev : χ.LFunction =ᶠ[𝓝 (2 : ℂ)] dirichletSum f := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
    filter_upwards [hopen.mem_nhds hmem] with z hz
    have hsum : LSeriesSummable f z := (DirichletCharacter.LSeriesSummable_iff (NeZero.ne q) χ).mpr hz
    rw [χ.LFunction_eq_LSeries hz, hsum.dirichletSum_eq_LSeries]
  have heq : EqOn χ.LFunction (dirichletSum f) {z : ℂ | 0 < z.re} :=
    hL_an.eqOn_of_preconnected_of_eventuallyEq hD_an hU_pre h2_mem hev
  have hspos : 0 < s.re := by linarith
  rw [heq hspos]
  have hbd := (char_dirichletConvergesAt_and_bound χ hχ hspos).2
  have hdiv : ‖s‖ / s.re ≤ 2 * ‖s‖ := by
    rw [div_le_iff₀ hspos]
    nlinarith [norm_nonneg s]
  calc ‖dirichletSum f s‖ ≤ 2 * (q : ℝ) * (‖s‖ / s.re) := hbd
    _ ≤ 2 * (q : ℝ) * (2 * ‖s‖) := mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = 4 * (q : ℝ) * ‖s‖ := by ring

/-! ### Section 2: Global holomorphic logarithm of L(s, χ) on Re s > 1/2 -/

private noncomputable def logCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  if n ≤ 1 then 0
  else χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log (n : ℝ) : ℂ)

private lemma norm_logCoeff_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖logCoeff χ n‖ ≤ 1 := by
  unfold logCoeff
  split_ifs with h
  · simp
  · have hn2 : 2 ≤ n := by omega
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
    have hv_nn : 0 ≤ ArithmeticFunction.vonMangoldt n := ArithmeticFunction.vonMangoldt_nonneg
    have hv_le : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hv_nn, abs_of_pos hlog_pos, div_le_one hlog_pos]
    calc ‖χ (n : ZMod q)‖ * ArithmeticFunction.vonMangoldt n
        ≤ 1 * Real.log (n : ℝ) := mul_le_mul (χ.norm_le_one _) hv_le hv_nn zero_le_one
      _ = Real.log (n : ℝ) := one_mul _

private lemma abscissa_logCoeff_le_one {q : ℕ} (χ : DirichletCharacter ℂ q) :
    LSeries.abscissaOfAbsConv (logCoeff χ) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ => norm_logCoeff_le_one χ n⟩

private lemma tail_pseries_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (if n ≤ 1 then (0 : ℝ) else (n : ℝ) ^ (-σ)) ≤ 1 / (σ - 1) := by
  have hsum : Summable (fun n : ℕ => if n ≤ 1 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
      (Real.summable_nat_rpow_inv.mpr hσ)
    split_ifs with h
    · positivity
    · rw [Real.rpow_neg (Nat.cast_nonneg n)]
  refine hsum.tsum_le_of_sum_range_le fun N => ?_
  have hstep : ∀ n : ℕ, 2 ≤ n →
      (n : ℝ) ^ (-σ) ≤ (((n - 1 : ℕ) : ℝ) ^ (1 - σ) - (n : ℝ) ^ (1 - σ)) / (σ - 1) := by
    intro n hn2
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      have : n - 1 + 1 = n := by omega
      exact_mod_cast this
    have hderiv : ∀ x ∈ Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ),
        HasDerivAt (fun t : ℝ => t ^ (1 - σ) / (1 - σ)) (x ^ (-σ)) x := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ))] at hx
      have hxpos : 0 < x := lt_of_lt_of_le hn1_pos hx.1
      have h1 : HasDerivAt (fun t : ℝ => t ^ (1 - σ)) ((1 - σ) * x ^ ((1 - σ) - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
      have h2 := h1.div_const (1 - σ)
      have hne : (1 - σ : ℝ) ≠ 0 := by linarith
      have hexp : (1 - σ) - 1 = -σ := by ring
      rw [hexp, mul_div_cancel_left₀ _ hne] at h2
      exact h2
    have hcont : ContinuousOn (fun t : ℝ => t ^ (-σ)) (Set.uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ))] at hx
      have hxpos : 0 < x := lt_of_lt_of_le hn1_pos hx.1
      exact (Real.continuousAt_rpow_const x (-σ) (Or.inl hxpos.ne')).continuousWithinAt
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hmono : ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) * (n : ℝ) ^ (-σ) ≤
        ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-σ) := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_const]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        hcont.intervalIntegrable fun x hx => ?_
      have hxpos : 0 < x := lt_of_lt_of_le hn1_pos hx.1
      exact Real.rpow_le_rpow_of_nonpos hxpos hx.2 (by linarith)
    rw [show (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 by linarith, one_mul, hint] at hmono
    have heq : (n : ℝ) ^ (1 - σ) / (1 - σ) - ((n - 1 : ℕ) : ℝ) ^ (1 - σ) / (1 - σ) =
        (((n - 1 : ℕ) : ℝ) ^ (1 - σ) - (n : ℝ) ^ (1 - σ)) / (σ - 1) := by
      have hne1 : (1 - σ : ℝ) ≠ 0 := by linarith
      have hne2 : (σ - 1 : ℝ) ≠ 0 := by linarith
      field_simp [hne1, hne2]
      ring
    linarith
  have htel : ∀ M : ℕ, 2 ≤ M →
      ∑ n ∈ Finset.range M, (if n ≤ 1 then (0 : ℝ) else (n : ℝ) ^ (-σ)) ≤
        (1 - ((M - 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) := by
    intro M hM
    induction M with
    | zero => omega
    | succ k ih =>
      by_cases hk : k ≤ 1
      · have hk1 : k = 1 := by omega
        subst hk1
        simp [Finset.sum_range_succ]
      · have hk2 : 2 ≤ k := by omega
        rw [Finset.sum_range_succ, ite_eq_right (by omega : ¬ k ≤ 1)]
        have h1 := ih hk2
        have h2 := hstep k hk2
        have h3 : (k + 1 - 1 : ℕ) = k := by omega
        rw [h3]
        have hsum_eq : (1 - ((k - 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) +
            (((k - 1 : ℕ) : ℝ) ^ (1 - σ) - (k : ℝ) ^ (1 - σ)) / (σ - 1) =
            (1 - (k : ℝ) ^ (1 - σ)) / (σ - 1) := by
          rw [← add_div]; congr 1; ring
        linarith
  by_cases hN : N ≤ 1
  · have hzero : ∑ n ∈ Finset.range N, (if n ≤ 1 then (0 : ℝ) else (n : ℝ) ^ (-σ)) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      rw [Finset.mem_range] at hn
      simp only [show n ≤ 1 by omega, ite_true]
    rw [hzero]
    exact div_nonneg zero_le_one (by linarith)
  · have h1 := htel N (by omega)
    have hnn : 0 ≤ ((N - 1 : ℕ) : ℝ) ^ (1 - σ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have h2 : (1 - ((N - 1 : ℕ) : ℝ) ^ (1 - σ)) / (σ - 1) ≤ 1 / (σ - 1) :=
      div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact h1.trans h2

private lemma norm_LSeries_logCoeff_le {q : ℕ} (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : 1 < s.re) : ‖LSeries (logCoeff χ) s‖ ≤ 1 / (s.re - 1) := by
  have hsum : LSeriesSummable (logCoeff χ) s := by
    refine LSeriesSummable_of_abscissaOfAbsConv_lt_re ?_
    exact lt_of_le_of_lt (abscissa_logCoeff_le_one χ) (by exact_mod_cast hs)
  have hts : Summable (fun n : ℕ => if n ≤ 1 then (0 : ℝ) else (n : ℝ) ^ (-s.re)) := by
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
      (Real.summable_nat_rpow_inv.mpr hs)
    split_ifs with h
    · positivity
    · rw [Real.rpow_neg (Nat.cast_nonneg n)]
  calc ‖LSeries (logCoeff χ) s‖
      ≤ ∑' n : ℕ, ‖LSeries.term (logCoeff χ) s n‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' n : ℕ, (if n ≤ 1 then (0 : ℝ) else (n : ℝ) ^ (-s.re)) := by
        refine hsum.norm.tsum_le_tsum (fun n => ?_) hts
        by_cases hn : n ≤ 1
        · simp only [hn, ite_true]
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
          · simp
          · simp [LSeries.term_of_ne_zero, logCoeff]
        · simp only [hn, ite_false]
          have hn0 : n ≠ 0 := by omega
          have hnpos : 0 < n := by omega
          rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_natCast_cpow_of_pos hnpos,
            Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
          exact mul_le_of_le_one_left (by positivity) (norm_logCoeff_le_one χ n)
    _ ≤ 1 / (s.re - 1) := tail_pseries_le hs

private lemma hasDerivAt_LSeries_logCoeff {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (LSeries (logCoeff χ)) (logDeriv χ.LFunction s) s := by
  have hab : LSeries.abscissaOfAbsConv (logCoeff χ) < (s.re : EReal) :=
    lt_of_le_of_lt (abscissa_logCoeff_le_one χ) (by exact_mod_cast hs)
  have h := hasDerivAt_LSeries (f := logCoeff χ) hab
  have heq : LSeries (fun m : ℕ => -Complex.log m * logCoeff χ m) s = logDeriv χ.LFunction s := by
    have hterm : ∀ m : ℕ, LSeries.term (fun m : ℕ => -Complex.log m * logCoeff χ m) s m =
        -LSeries.term (fun m : ℕ => χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)) s m := by
      intro m
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · by_cases hm1 : m = 1
        · subst hm1
          simp [LSeries.term_of_ne_zero, logCoeff, ArithmeticFunction.vonMangoldt_apply_one]
        · have hm2 : 2 ≤ m := by omega
          have hm1' : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
          have hlog_ne : (Real.log (m : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast (Real.log_pos hm1').ne'
          have hclog : Complex.log (m : ℂ) = (Real.log (m : ℝ) : ℂ) := by
            simpa only [Complex.ofReal_natCast] using (Complex.ofReal_log (Nat.cast_nonneg m)).symm
          rw [LSeries.term_of_ne_zero hm0, LSeries.term_of_ne_zero hm0, logCoeff]
          simp only [show ¬ m ≤ 1 by omega, ite_false, hclog]
          field_simp [hlog_ne]
    have h1 : LSeries (fun m : ℕ => -Complex.log m * logCoeff χ m) s =
        -LSeries (fun m : ℕ => χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)) s := by
      unfold LSeries
      rw [← tsum_neg]
      exact tsum_congr hterm
    rw [h1, logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries hs, χ.LFunction_eq_LSeries hs]
    have htw := χ.LSeries_twist_vonMangoldt_eq hs
    change LSeries (fun m : ℕ => χ (m : ZMod q) * (ArithmeticFunction.vonMangoldt m : ℂ)) s =
      -deriv (LSeries fun n : ℕ => χ (n : ZMod q)) s / LSeries (fun n : ℕ => χ (n : ZMod q)) s at htw
    rw [htw, neg_div, neg_neg]
  rwa [heq] at h

private lemma exp_LSeries_logCoeff_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (LSeries (logCoeff χ) s) = χ.LFunction s := by
  let R : ℂ → ℂ := fun z => χ.LFunction z * Complex.exp (-LSeries (logCoeff χ) z)
  have hR_deriv : ∀ z ∈ {w : ℂ | 1 < w.re}, HasDerivAt R 0 z := by
    intro z hz
    have hL : HasDerivAt χ.LFunction (deriv χ.LFunction z) z :=
      (χ.differentiableAt_LFunction z (Or.inl (by intro h; rw [h] at hz; simp at hz))).hasDerivAt
    have hlog := hasDerivAt_LSeries_logCoeff χ hz
    have hexp : HasDerivAt (fun w => Complex.exp (-LSeries (logCoeff χ) w))
        (Complex.exp (-LSeries (logCoeff χ) z) * (-logDeriv χ.LFunction z)) z :=
      hlog.neg.cexp
    have hmul := hL.mul hexp
    have hne : χ.LFunction z ≠ 0 :=
      DirichletCharacter.LFunction_ne_zero_of_one_le_re χ
        (Or.inr (by intro h; rw [h] at hz; simp at hz)) hz.le
    refine hmul.congr_deriv ?_
    rw [logDeriv_apply]
    field_simp [hne]
    ring
  have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hpre : IsPreconnected {w : ℂ | 1 < w.re} := (convex_halfSpace_re_gt (1 : ℝ)).isPreconnected
  have hR_diff : DifferentiableOn ℂ R {w : ℂ | 1 < w.re} :=
    fun z hz => (hR_deriv z hz).differentiableAt.differentiableWithinAt
  have hR_dzero : EqOn (deriv R) 0 {w : ℂ | 1 < w.re} :=
    fun z hz => (hR_deriv z hz).deriv
  have hconst : ∀ z ∈ {w : ℂ | 1 < w.re}, R z = R s :=
    fun z hz => hopen.is_const_of_deriv_eq_zero hpre hR_diff hR_dzero hz hs
  have h0 : Tendsto (fun σ : ℝ => 1 / (σ - 1)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun σ : ℝ => σ - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1) tendsto_id
    have hinv : Tendsto (fun σ : ℝ => (σ - 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsub
    simpa only [one_div] using hinv
  have hlim_log : Tendsto (fun σ : ℝ => LSeries (logCoeff χ) (σ : ℂ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with σ hσ
    simpa using norm_LSeries_logCoeff_le χ (s := (σ : ℂ)) (by simpa using hσ)
  have hlim_L : Tendsto (fun σ : ℝ => χ.LFunction (σ : ℂ)) atTop (𝓝 1) := by
    have htail : Tendsto (fun σ : ℝ => χ.LFunction (σ : ℂ) - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with σ hσ
      have hσc : (1 : ℝ) < ((σ : ℂ)).re := by simpa using hσ
      rw [χ.LFunction_eq_LSeries hσc]
      have hsum : Summable (fun n : ℕ => LSeries.term (fun n => χ (n : ZMod q)) (σ : ℂ) n) :=
        (DirichletCharacter.LSeriesSummable_iff (NeZero.ne q) χ).mpr hσc
      have hsplit : LSeries (fun n => χ (n : ZMod q)) (σ : ℂ) - 1 =
          ∑' n : ℕ, (if n ≤ 1 then 0 else LSeries.term (fun n => χ (n : ZMod q)) (σ : ℂ) n) := by
        unfold LSeries
        have hsub_sum : Summable (fun n : ℕ =>
            if n ≤ 1 then LSeries.term (fun n => χ (n : ZMod q)) (σ : ℂ) n else 0) := by
          refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
          simp only [show ¬ n ≤ 1 by omega, ite_false]
        have hrem_sum : Summable (fun n : ℕ =>
            if n ≤ 1 then 0 else LSeries.term (fun n => χ (n : ZMod q)) (σ : ℂ) n) := by
          have heq : (fun n : ℕ => if n ≤ 1 then 0 else LSeries.term (fun n => χ (n : ZMod q)) (σ : ℂ) n) =
              fun n => LSeries.term (fun n => χ (n : ZMod q)) (σ : ℂ) n -
                (if n ≤ 1 then LSeries.term (fun n => χ (n : ZMod q)) (σ : ℂ) n else 0) := by
            ext n; split_ifs <;> simp
          rw [heq]
          exact hsum.sub hsub_sum
        have hadd := hsub_sum.tsum_add hrem_sum
        have hcomb : (fun n : ℕ =>
            (if n ≤ 1 then LSeries.term (fun n => χ (n : ZMod q)) (σ : ℂ) n else 0) +
            (if n ≤ 1 then 0 else LSeries.term (fun n => χ (n : ZMod q)) (σ : ℂ) n)) =
            fun n => LSeries.term (fun n => χ (n : ZMod q)) (σ : ℂ) n := by
          ext n; split_ifs <;> simp
        rw [hcomb] at hadd
        have hfin : (∑' n : ℕ, if n ≤ 1 then LSeries.term (fun n => χ (n : ZMod q)) (σ : ℂ) n else 0) = 1 := by
          rw [tsum_eq_sum (s := {0, 1}) (fun n hn => by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
            simp only [show ¬ n ≤ 1 by omega, ite_false])]
          simp [LSeries.term_of_ne_zero]
        rw [hadd, hfin, add_sub_cancel_left]
      rw [hsplit]
      have hts : Summable (fun n : ℕ => if n ≤ 1 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
        refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
          (Real.summable_nat_rpow_inv.mpr hσ)
        split_ifs with h
        · positivity
        · rw [Real.rpow_neg (Nat.cast_nonneg n)]
      have hrem_norm : Summable (fun n : ℕ =>
          ‖if n ≤ 1 then 0 else LSeries.term (fun n => χ (n : ZMod q)) (σ : ℂ) n‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hts
        split_ifs with hn
        · simp
        · have hn0 : n ≠ 0 := by omega
          have hnpos : 0 < n := by omega
          rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_natCast_cpow_of_pos hnpos,
            Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
          exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
      calc ‖∑' n : ℕ, (if n ≤ 1 then 0 else LSeries.term (fun n => χ (n : ZMod q)) (σ : ℂ) n)‖
          ≤ ∑' n : ℕ, ‖if n ≤ 1 then 0 else LSeries.term (fun n => χ (n : ZMod q)) (σ : ℂ) n‖ :=
            norm_tsum_le_tsum_norm hrem_norm
        _ ≤ ∑' n : ℕ, (if n ≤ 1 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
            refine hrem_norm.tsum_le_tsum (fun n => ?_) hts
            split_ifs with hn
            · simp
            · have hn0 : n ≠ 0 := by omega
              have hnpos : 0 < n := by omega
              rw [LSeries.term_of_ne_zero hn0, norm_div, Complex.norm_natCast_cpow_of_pos hnpos,
                Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
              exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
        _ ≤ 1 / (σ - 1) := tail_pseries_le hσ
    simpa using htail.add_const (1 : ℂ)
  have hlim_R : Tendsto (fun σ : ℝ => R (σ : ℂ)) atTop (𝓝 1) := by
    have h1 := hlim_L.mul (Complex.continuous_exp.tendsto 0 |>.comp hlim_log.neg)
    simpa [R] using h1
  have hlim_Rs : Tendsto (fun σ : ℝ => R (σ : ℂ)) atTop (𝓝 (R s)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with σ hσ
    exact (hconst (σ : ℂ) (by simpa using hσ)).symm
  have hRs1 : R s = 1 := tendsto_nhds_unique hlim_Rs hlim_R
  dsimp only [R] at hRs1
  have h2 := congrArg (· * Complex.exp (LSeries (logCoeff χ) s)) hRs1
  simp only [one_mul, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] at h2
  exact h2.symm

private noncomputable def gLog {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  LSeries (logCoeff χ) 2 + Complex.wedgeIntegral 2 s (logDeriv χ.LFunction)

private lemma gLog_properties {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hGRH_chi : ∀ s : ℂ, 1 / 2 < s.re → χ.LFunction s ≠ 0) :
    DifferentiableOn ℂ (gLog χ) {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 / 2 < s.re → Complex.exp (gLog χ s) = χ.LFunction s) ∧
      (∀ s : ℂ, 1 < s.re → gLog χ s = LSeries (logCoeff χ) s) := by
  have hU_open : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hld_diff : DifferentiableOn ℂ (logDeriv χ.LFunction) {s : ℂ | 1 / 2 < s.re} := by
    intro z hz
    have hL : Differentiable ℂ χ.LFunction := χ.differentiable_LFunction hχ
    have hd : DifferentiableAt ℂ (deriv χ.LFunction) z := ((hL.analyticAt z).deriv).differentiableAt
    have hfun : logDeriv χ.LFunction = fun w => deriv χ.LFunction w / χ.LFunction w := by
      ext w; exact logDeriv_apply _ _
    rw [hfun]
    exact (hd.div (hL z) (hGRH_chi z hz)).differentiableWithinAt
  have hderiv : ∀ z : ℂ, 1 / 2 < z.re → HasDerivAt (gLog χ) (logDeriv χ.LFunction z) z := by
    intro z hz
    set ε : ℝ := min ((z.re - 1 / 2) / 2) (1 / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε_le1 : ε ≤ (z.re - 1 / 2) / 2 := min_le_left _ _
    have hε_le2 : ε ≤ 1 / 2 := min_le_right _ _
    set C : ℝ := max 3 (z.re + z.im ^ 2 / ε + 1)
    have hC3 : 3 ≤ C := le_max_left _ _
    have hCz : z.re + z.im ^ 2 / ε + 1 ≤ C := le_max_right _ _
    set c : ℂ := (C : ℂ)
    set r : ℝ := C - (1 / 2 + ε) with hr_def
    have hr_pos : 0 < r := by linarith [hr_def]
    have hball_sub : Metric.ball c r ⊆ {w : ℂ | 1 / 2 < w.re} := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hre : C - w.re ≤ ‖w - c‖ := by
        have h1 := Complex.abs_re_le_norm (w - c)
        rw [Complex.sub_re, show c.re = C by simp [c]] at h1
        linarith [neg_le_abs (w.re - C)]
      change 1 / 2 < w.re
      linarith [hr_def]
    have h2_mem : (2 : ℂ) ∈ Metric.ball c r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have : (2 : ℂ) - c = ((2 - C : ℝ) : ℂ) := by simp [c]
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith [hr_def]
    have hz_mem : z ∈ Metric.ball c r := by
      rw [Metric.mem_ball, Complex.dist_eq_re_im]
      rw [Real.sqrt_lt' hr_pos]
      simp only [c, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      have h1 : ε ≤ z.re - 1 / 2 - ε := by linarith
      have h2 : z.im ^ 2 / ε + 1 ≤ C - z.re := by linarith
      have h3 : 2 * (z.im ^ 2 / ε + 1) ≤ 2 * C - z.re - 1 / 2 - ε := by linarith
      have h4 : z.im ^ 2 / ε * ε = z.im ^ 2 := div_mul_cancel₀ _ hε_pos.ne'
      have h5 : (z.re - 1 / 2 - ε) * (2 * C - z.re - 1 / 2 - ε) > z.im ^ 2 := by
        have h6 : ε * (z.im ^ 2 / ε + 1) ≤ (z.re - 1 / 2 - ε) * (2 * C - z.re - 1 / 2 - ε) := by
          refine mul_le_mul h1 (by linarith [div_nonneg (sq_nonneg z.im) hε_pos.le])
            (by positivity) (by linarith)
        nlinarith
      have hdiff_sq : r ^ 2 - (z.re - C) ^ 2 = (z.re - 1 / 2 - ε) * (2 * C - z.re - 1 / 2 - ε) := by
        dsimp [r]; ring
      linarith
    obtain ⟨F, hF⟩ := (hld_diff.mono hball_sub).isExactOn_ball
    have hwedge : ∀ w ∈ Metric.ball c r,
        Complex.wedgeIntegral 2 w (logDeriv χ.LFunction) = F w - F 2 := by
      intro w hw
      have hcorner : (w.re : ℂ) ∈ Metric.ball c r := by
        rw [Metric.mem_ball, Complex.dist_eq_re_im] at hw ⊢
        simp only [c, Complex.ofReal_re, Complex.ofReal_im, sub_zero] at hw ⊢
        refine lt_of_le_of_lt ?_ hw
        apply Real.sqrt_le_sqrt
        nlinarith [sq_nonneg w.im]
      have hseg1 : ∀ x ∈ Set.uIcc (2 : ℝ) w.re, (x : ℂ) ∈ Metric.ball c r := by
        intro x hx
        rw [Metric.mem_ball, Complex.dist_eq_re_im] at h2_mem hcorner ⊢
        simp only [c, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
          sub_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_lt] at h2_mem hcorner ⊢
        rw [Set.mem_uIcc] at hx
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
      have hseg2 : ∀ y ∈ Set.uIcc (0 : ℝ) w.im, (w.re : ℂ) + (y : ℂ) * I ∈ Metric.ball c r := by
        intro y hy
        rw [Metric.mem_ball, Complex.dist_eq_re_im] at hw ⊢
        simp only [c, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
          sub_zero, add_zero, zero_add] at hw ⊢
        refine lt_of_le_of_lt ?_ hw
        apply Real.sqrt_le_sqrt
        rw [Set.mem_uIcc] at hy
        rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
      have hd1 : ∀ x ∈ Set.uIcc (2 : ℝ) w.re,
          HasDerivAt (fun t : ℝ => F (t : ℂ)) (logDeriv χ.LFunction (x : ℂ)) x := by
        intro x hx
        exact (hF (x : ℂ) (hseg1 x hx)).comp_ofReal
      have hc1 : ContinuousOn (fun x : ℝ => logDeriv χ.LFunction (x : ℂ)) (Set.uIcc (2 : ℝ) w.re) :=
        (hld_diff.continuousOn.mono hball_sub).comp Complex.continuous_ofReal.continuousOn
          fun x hx => hseg1 x hx
      have hint1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hc1.intervalIntegrable
      have hd2 : ∀ y ∈ Set.uIcc (0 : ℝ) w.im,
          HasDerivAt (fun t : ℝ => F ((w.re : ℂ) + (t : ℂ) * I))
            (I * logDeriv χ.LFunction ((w.re : ℂ) + (y : ℂ) * I)) y := by
        intro y hy
        have hline : HasDerivAt (fun t : ℝ => (w.re : ℂ) + (t : ℂ) * I) I y := by
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) y :=
            (hasDerivAt_id y).ofReal_comp
          simpa only [one_mul] using (h1.mul_const I).const_add (w.re : ℂ)
        have h2 := ((hF ((w.re : ℂ) + (y : ℂ) * I) (hseg2 y hy)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hline
        exact h2.congr_deriv (by simp [ContinuousLinearMap.toSpanSingleton_apply])
      have hc2 : ContinuousOn (fun y : ℝ => I * logDeriv χ.LFunction ((w.re : ℂ) + (y : ℂ) * I))
          (Set.uIcc (0 : ℝ) w.im) := by
        refine continuousOn_const.mul ?_
        exact (hld_diff.continuousOn.mono hball_sub).comp
          (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
          fun y hy => hseg2 y hy
      have hint2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hc2.intervalIntegrable
      rw [intervalIntegral.integral_const_mul] at hint2
      have hw_eq : (w.re : ℂ) + (w.im : ℂ) * I = w := Complex.re_add_im w
      rw [hw_eq, Complex.ofReal_zero, zero_mul, add_zero] at hint2
      unfold Complex.wedgeIntegral
      simp only [show (2 : ℂ).re = 2 by simp, show (2 : ℂ).im = 0 by simp,
        Complex.ofReal_zero, zero_mul, add_zero, smul_eq_mul]
      rw [hint1, hint2]
      simp only [Complex.ofReal_ofNat]
      ring
    have hev_eq : gLog χ =ᶠ[𝓝 z] fun w => LSeries (logCoeff χ) 2 + (F w - F 2) := by
      filter_upwards [isOpen_ball.mem_nhds hz_mem] with w hw
      simp only [gLog, hwedge w hw]
    exact ((hF z hz_mem).sub_const (F 2) |>.const_add (LSeries (logCoeff χ) 2)).congr_of_eventuallyEq
      hev_eq
  have hg_diff : DifferentiableOn ℂ (gLog χ) {s : ℂ | 1 / 2 < s.re} :=
    fun z hz => (hderiv z hz).differentiableAt.differentiableWithinAt
  have hg_eq_Llog : ∀ s : ℂ, 1 < s.re → gLog χ s = LSeries (logCoeff χ) s := by
    intro s hs
    let D : ℂ → ℂ := fun z => gLog χ z - LSeries (logCoeff χ) z
    have hD_deriv : ∀ z ∈ {w : ℂ | 1 < w.re}, HasDerivAt D 0 z := by
      intro z hz
      have hz' : 1 < z.re := hz
      have h1 := hderiv z (by linarith)
      have h2 := hasDerivAt_LSeries_logCoeff χ hz'
      have h3 := h1.sub h2
      rw [sub_self] at h3
      exact h3
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    have hpre : IsPreconnected {w : ℂ | 1 < w.re} := (convex_halfSpace_re_gt (1 : ℝ)).isPreconnected
    have hD_diff : DifferentiableOn ℂ D {w : ℂ | 1 < w.re} :=
      fun z hz => (hD_deriv z hz).differentiableAt.differentiableWithinAt
    have hD_zero : EqOn (deriv D) 0 {w : ℂ | 1 < w.re} :=
      fun z hz => (hD_deriv z hz).deriv
    have h2mem1 : (2 : ℂ) ∈ {w : ℂ | 1 < w.re} := by show (1 : ℝ) < (2 : ℂ).re; simp
    have hc := hopen.is_const_of_deriv_eq_zero hpre hD_diff hD_zero hs h2mem1
    have hD2 : D 2 = 0 := by
      simp [D, gLog, Complex.wedgeIntegral]
    rw [hD2] at hc
    exact sub_eq_zero.mp hc
  have hexp : ∀ s : ℂ, 1 / 2 < s.re → Complex.exp (gLog χ s) = χ.LFunction s := by
    intro s hs
    let Q : ℂ → ℂ := fun z => χ.LFunction z * Complex.exp (-gLog χ z)
    have hQ_deriv : ∀ z ∈ {w : ℂ | 1 / 2 < w.re}, HasDerivAt Q 0 z := by
      intro z hz
      have hL : HasDerivAt χ.LFunction (deriv χ.LFunction z) z :=
        (χ.differentiable_LFunction hχ z).hasDerivAt
      have hg := hderiv z hz
      have hmul := hL.mul hg.neg.cexp
      refine hmul.congr_deriv ?_
      have hne := hGRH_chi z hz
      rw [logDeriv_apply]
      field_simp [hne]
      ring
    have hpre : IsPreconnected {w : ℂ | 1 / 2 < w.re} :=
      (convex_halfSpace_re_gt (1 / 2 : ℝ)).isPreconnected
    have hQ_diff : DifferentiableOn ℂ Q {w : ℂ | 1 / 2 < w.re} :=
      fun z hz => (hQ_deriv z hz).differentiableAt.differentiableWithinAt
    have hQ_zero : EqOn (deriv Q) 0 {w : ℂ | 1 / 2 < w.re} :=
      fun z hz => (hQ_deriv z hz).deriv
    have h2mem2 : (2 : ℂ) ∈ {w : ℂ | 1 / 2 < w.re} := by
      show (1 / 2 : ℝ) < (2 : ℂ).re; simp; norm_num
    have hc := hU_open.is_const_of_deriv_eq_zero hpre hQ_diff hQ_zero hs h2mem2
    have hQ2 : Q 2 = 1 := by
      dsimp only [Q]
      rw [hg_eq_Llog 2 (by simp), ← exp_LSeries_logCoeff_eq χ (s := 2) (by simp),
        ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [hQ2] at hc
    dsimp only [Q] at hc
    have h2 := congrArg (· * Complex.exp (gLog χ s)) hc
    simp only [one_mul, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] at h2
    exact h2.symm
  exact ⟨hg_diff, hexp, hg_eq_Llog⟩

/-! ### Section 3: Borel-Caratheodory and Hadamard Three-Lines GRH Bound -/

private lemma gLog_borel_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hGRH_chi : ∀ s : ℂ, 1 / 2 < s.re → χ.LFunction s ≠ 0)
    (s : ℂ) (hs1 : 5 / 8 ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖gLog χ s‖ ≤ 90 * (Real.log (8 * (q : ℝ) * (|s.im| + 2)) + 1) := by
  obtain ⟨hg_diff, hexp, hg_eq⟩ := gLog_properties χ hχ hGRH_chi
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set z₀ : ℂ := (2 : ℂ) + (s.im : ℂ) * I
  set R : ℝ := 23 / 16
  set r : ℝ := 22 / 16
  have hball_sub : Metric.ball z₀ R ⊆ {w : ℂ | 1 / 2 < w.re} := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hre : 2 - w.re ≤ ‖w - z₀‖ := by
      have h1 := Complex.abs_re_le_norm (w - z₀)
      rw [Complex.sub_re, show z₀.re = 2 by simp [z₀]] at h1
      linarith [neg_le_abs (w.re - 2)]
    dsimp [R] at hw
    change 1 / 2 < w.re
    linarith
  have hM : 0 ≤ Real.log (8 * (q : ℝ) * (|s.im| + 2)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg s.im])
  have hre_le : ∀ w ∈ Metric.ball z₀ R,
      (gLog χ w).re ≤ Real.log (8 * (q : ℝ) * (|s.im| + 2)) := by
    intro w hw
    have hw_half : 1 / 2 < w.re := hball_sub hw
    have hw_norm : ‖w‖ ≤ 2 * (|s.im| + 2) := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hz₀_norm : ‖z₀‖ ≤ 2 + |s.im| := by
        calc ‖z₀‖ ≤ ‖(2 : ℂ)‖ + ‖(s.im : ℂ) * I‖ := norm_add_le _ _
          _ = 2 + |s.im| := by simp [Complex.norm_real]
      have h1 : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := norm_le_norm_sub_add w z₀
      dsimp [R] at hw
      linarith [abs_nonneg s.im]
    have hL_bd := norm_LFunction_le_of_re_ge_half χ hχ hw_half.le
    have hL_pos : 0 < ‖χ.LFunction w‖ := norm_pos_iff.mpr (hGRH_chi w hw_half)
    have hre_eq : (gLog χ w).re = Real.log ‖χ.LFunction w‖ := by
      have h1 : Real.exp (gLog χ w).re = ‖χ.LFunction w‖ := by
        rw [← Complex.norm_exp, hexp w hw_half]
      rw [← h1, Real.log_exp]
    rw [hre_eq]
    refine Real.log_le_log hL_pos ?_
    calc ‖χ.LFunction w‖ ≤ 4 * (q : ℝ) * ‖w‖ := hL_bd
      _ ≤ 4 * (q : ℝ) * (2 * (|s.im| + 2)) := mul_le_mul_of_nonneg_left hw_norm (by positivity)
      _ = 8 * (q : ℝ) * (|s.im| + 2) := by ring
  have hs_mem : s ∈ Metric.closedBall z₀ r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : s - z₀ = ((s.re - 2 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [z₀]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    dsimp [r]
    constructor <;> linarith
  have hz₀_bd : ‖gLog χ z₀‖ ≤ 1 := by
    rw [hg_eq z₀ (by simp [z₀])]
    have h1 := norm_LSeries_logCoeff_le χ (s := z₀) (by simp [z₀])
    simp only [z₀, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero] at h1
    linarith
  have hbc := borel_caratheodory_on_closedBall (hr := (by dsimp [r]; norm_num : (0 : ℝ) ≤ r))
    (hrR := (by dsimp [r, R]; norm_num : r < R)) hM (hg_diff.mono hball_sub) hre_le hs_mem
  have hnum1 : 2 * r / (R - r) = 44 := by dsimp [r, R]; norm_num
  have hnum2 : (R + r) / (R - r) = 45 := by dsimp [r, R]; norm_num
  rw [hnum1, hnum2] at hbc
  nlinarith

private lemma abs_mul_exp_neg_sq_le_one (y : ℝ) : |y| * Real.exp (-(y ^ 2)) ≤ 1 := by
  have h1 : |y| ≤ Real.exp (y ^ 2) := by
    have h2 : y ^ 2 + 1 ≤ Real.exp (y ^ 2) := Real.add_one_le_exp _
    have h3 : |y| ≤ y ^ 2 + 1 := by
      have h4 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      nlinarith [sq_nonneg (|y| - 1), abs_nonneg y]
    linarith
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  exact h1

private lemma log_shift_8q {q : ℕ} [NeZero q] (y t : ℝ) :
    Real.log (8 * (q : ℝ) * (|y + t| + 2)) ≤ Real.log (8 * (q : ℝ) * (|t| + 2)) + |y| := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hle : 8 * (q : ℝ) * (|y + t| + 2) ≤ (8 * (q : ℝ) * (|t| + 2)) * (1 + |y|) := by
    have habs : |y + t| ≤ |y| + |t| := abs_add_le _ _
    have h3 : |y + t| + 2 ≤ (|t| + 2) * (1 + |y|) := by
      nlinarith [abs_nonneg y, abs_nonneg t, mul_nonneg (abs_nonneg t) (abs_nonneg y)]
    calc 8 * (q : ℝ) * (|y + t| + 2)
        ≤ 8 * (q : ℝ) * ((|t| + 2) * (1 + |y|)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (8 * (q : ℝ) * (|t| + 2)) * (1 + |y|) := by ring
  have hpos1 : 0 < 8 * (q : ℝ) * (|y + t| + 2) := by positivity
  have hpos2 : 0 < 8 * (q : ℝ) * (|t| + 2) := by positivity
  have hpos3 : 0 < 1 + |y| := by linarith [abs_nonneg y]
  calc Real.log (8 * (q : ℝ) * (|y + t| + 2))
      ≤ Real.log ((8 * (q : ℝ) * (|t| + 2)) * (1 + |y|)) := Real.log_le_log hpos1 hle
    _ = Real.log (8 * (q : ℝ) * (|t| + 2)) + Real.log (1 + |y|) := Real.log_mul hpos2.ne' hpos3.ne'
    _ ≤ Real.log (8 * (q : ℝ) * (|t| + 2)) + |y| := by
        linarith [Real.log_le_sub_one_of_pos hpos3]

private lemma gLog_three_lines_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hGRH_chi : ∀ s : ℂ, 1 / 2 < s.re → χ.LFunction s ≠ 0)
    (s : ℂ) (hs : 15 / 16 ≤ s.re) :
    ‖gLog χ s‖ ≤ 45 * (Real.log (8 * (q : ℝ) * (|s.im| + 2)) + 2) ^ ((3 : ℝ) / 8) := by
  obtain ⟨hg_diff, _, hg_eq⟩ := gLog_properties χ hχ hGRH_chi
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hℓ_nn : 0 ≤ Real.log (8 * (q : ℝ) * (|s.im| + 2)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg s.im])
  by_cases h98 : 9 / 8 ≤ s.re
  · rw [hg_eq s (by linarith)]
    have h1 := norm_LSeries_logCoeff_le χ (s := s) (by linarith)
    have h2 : 1 / (s.re - 1) ≤ 8 := by
      rw [div_le_iff₀ (by linarith : 0 < s.re - 1)]
      linarith
    have h3 : (1 : ℝ) ≤ (Real.log (8 * (q : ℝ) * (|s.im| + 2)) + 2) ^ ((3 : ℝ) / 8) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  · have hs_le : s.re ≤ 9 / 8 := le_of_not_ge h98
    set t : ℝ := s.im
    let F : ℂ → ℂ := fun z => gLog χ (z + (t : ℂ) * I) * Complex.exp ((z - 1) ^ 2)
    have hFnorm : ∀ z : ℂ, ‖F z‖ = ‖gLog χ (z + (t : ℂ) * I)‖ *
        Real.exp ((z.re - 1) ^ 2 - z.im ^ 2) := by
      intro z
      dsimp [F]
      rw [norm_mul, Complex.norm_exp]
      congr 2
      simp [sq, Complex.mul_re]
    have hexp_le : ∀ z : ℂ, 5 / 8 ≤ z.re → z.re ≤ 9 / 8 →
        Real.exp ((z.re - 1) ^ 2 - z.im ^ 2) ≤ 2 * Real.exp (-(z.im ^ 2)) := by
      intro z hz1 hz2
      have hsq : (z.re - 1) ^ 2 ≤ 1 / 4 := by nlinarith
      have he1 : Real.exp (1 / 4 : ℝ) ≤ 2 := by
        have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 ≤ 2 ^ 4 := by
          rw [← Real.exp_nat_mul]
          norm_num
          linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 4 : ℝ), sq_nonneg (Real.exp (1 / 4 : ℝ)),
          sq_nonneg (Real.exp (1 / 4 : ℝ) ^ 2 - 4)]
      calc Real.exp ((z.re - 1) ^ 2 - z.im ^ 2)
          = Real.exp ((z.re - 1) ^ 2) * Real.exp (-(z.im ^ 2)) := by
            rw [← Real.exp_add]; rfl
        _ ≤ Real.exp (1 / 4 : ℝ) * Real.exp (-(z.im ^ 2)) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsq) (Real.exp_pos _).le
        _ ≤ 2 * Real.exp (-(z.im ^ 2)) :=
            mul_le_mul_of_nonneg_right he1 (Real.exp_pos _).le
    have hhd : DiffContOnCl ℂ F (HadamardThreeLines.verticalStrip (5 / 8) (9 / 8)) := by
      refine DifferentiableOn.diffContOnCl fun z hz => ?_
      have hsub : HadamardThreeLines.verticalStrip (5 / 8) (9 / 8) ⊆
          HadamardThreeLines.verticalClosedStrip (5 / 8) (9 / 8) :=
        fun w hw => ⟨hw.1.le, hw.2.le⟩
      have hcl : IsClosed (HadamardThreeLines.verticalClosedStrip (5 / 8) (9 / 8)) :=
        isClosed_Icc.preimage Complex.continuous_re
      have hzc := (closure_minimal hsub hcl) hz
      have hre : 1 / 2 < (z + (t : ℂ) * I).re := by simp; linarith [hzc.1]
      have h1 : DifferentiableAt ℂ (fun w : ℂ => gLog χ (w + (t : ℂ) * I)) z :=
        (hg_diff.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre)).comp
          z (differentiableAt_id.add_const _)
      have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp ((w - 1) ^ 2)) z := by fun_prop
      exact (h1.mul h2).differentiableWithinAt
    set L : ℝ := Real.log (8 * (q : ℝ) * (|t| + 2)) + 2
    have hL2 : 2 ≤ L := by dsimp [L]; linarith
    have hbound : ∀ z ∈ HadamardThreeLines.verticalClosedStrip (5 / 8) (9 / 8),
        ‖F z‖ ≤ 180 * L := by
      intro z hz
      have hzre : (z + (t : ℂ) * I).re = z.re := by simp
      have hzim : (z + (t : ℂ) * I).im = z.im + t := by simp
      have hb := gLog_borel_bound χ hχ hGRH_chi (z + (t : ℂ) * I)
        (by rw [hzre]; exact hz.1) (by rw [hzre]; linarith [hz.2])
      rw [hzim] at hb
      have hsh := log_shift_8q (q := q) z.im t
      have he := hexp_le z hz.1 hz.2
      have hey1 : Real.exp (-(z.im ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z.im])
      have hy := abs_mul_exp_neg_sq_le_one z.im
      rw [hFnorm]
      calc ‖gLog χ (z + (t : ℂ) * I)‖ * Real.exp ((z.re - 1) ^ 2 - z.im ^ 2)
          ≤ (90 * (Real.log (8 * (q : ℝ) * (|t| + 2)) + 1 + |z.im|)) *
              (2 * Real.exp (-(z.im ^ 2))) :=
            mul_le_mul (by linarith) he (Real.exp_pos _).le (by linarith [abs_nonneg z.im])
        _ = 180 * ((Real.log (8 * (q : ℝ) * (|t| + 2)) + 1) * Real.exp (-(z.im ^ 2)) +
              |z.im| * Real.exp (-(z.im ^ 2))) := by ring
        _ ≤ 180 * ((Real.log (8 * (q : ℝ) * (|t| + 2)) + 1) * 1 + 1) := by
            gcongr
        _ = 180 * L := by dsimp [L]; ring
    have hB : BddAbove ((norm ∘ F) '' HadamardThreeLines.verticalClosedStrip (5 / 8) (9 / 8)) := by
      refine ⟨180 * L, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      exact hbound z hz
    have ha : ∀ z ∈ Complex.re ⁻¹' {(5 / 8 : ℝ)}, ‖F z‖ ≤ 180 * L := by
      intro z hz
      exact hbound z ⟨by rw [Set.mem_preimage, Set.mem_singleton_iff] at hz; linarith,
        by rw [Set.mem_preimage, Set.mem_singleton_iff] at hz; linarith⟩
    have hb : ∀ z ∈ Complex.re ⁻¹' {(9 / 8 : ℝ)}, ‖F z‖ ≤ 16 := by
      intro z hz
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
      have hzre : (z + (t : ℂ) * I).re = 9 / 8 := by simp [hz]
      rw [hFnorm, hg_eq (z + (t : ℂ) * I) (by linarith)]
      have h1 := norm_LSeries_logCoeff_le χ (s := z + (t : ℂ) * I) (by linarith)
      rw [hzre] at h1
      have h2 : 1 / ((9 / 8 : ℝ) - 1) = 8 := by norm_num
      rw [h2] at h1
      have h3 : Real.exp ((z.re - 1) ^ 2 - z.im ^ 2) ≤ 2 := by
        have h4 := hexp_le z (by linarith) (by linarith)
        have h5 : Real.exp (-(z.im ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg z.im])
        linarith
      calc ‖LSeries (logCoeff χ) (z + (t : ℂ) * I)‖ * Real.exp ((z.re - 1) ^ 2 - z.im ^ 2)
          ≤ 8 * 2 := mul_le_mul h1 h3 (Real.exp_pos _).le (by norm_num)
        _ = 16 := by norm_num
    have hs_mem : (s.re : ℂ) ∈ HadamardThreeLines.verticalClosedStrip (5 / 8) (9 / 8) := by
      constructor <;> simp <;> linarith
    have key := HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip' (f := F)
      (by norm_num : (5 / 8 : ℝ) < 9 / 8) hs_mem hhd hB ha hb
    rw [Complex.ofReal_re] at key
    have hFs : ‖gLog χ s‖ ≤ ‖F (s.re : ℂ)‖ := by
      rw [hFnorm]
      have hst : (s.re : ℂ) + (t : ℂ) * I = s := Complex.re_add_im s
      rw [hst]
      simp only [Complex.ofReal_re, Complex.ofReal_im, zero_pow two_ne_zero, sub_zero]
      exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (sq_nonneg _))
    set θ : ℝ := (s.re - 5 / 8) / (9 / 8 - 5 / 8)
    have hθ_eq : θ = 2 * (s.re - 5 / 8) := by dsimp [θ]; ring
    have hθ_ge : 5 / 8 ≤ θ := by linarith
    have h1θ_le : 1 - θ ≤ 3 / 8 := by linarith
    have h1θ_nn : 0 ≤ 1 - θ := by linarith
    have hL1 : 1 ≤ L := by linarith
    have h180 : (180 : ℝ) ^ (1 - θ) * (16 : ℝ) ^ θ ≤ 45 := by
      have heq : (180 : ℝ) ^ (1 - θ) * (16 : ℝ) ^ θ = 16 * ((180 / 16 : ℝ) ^ (1 - θ)) := by
        rw [Real.div_rpow (by norm_num) (by norm_num)]
        have h16 : (16 : ℝ) ^ θ * (16 : ℝ) ^ (1 - θ) = 16 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 16)]; norm_num
        have hpos : (16 : ℝ) ^ (1 - θ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        field_simp [hpos]
        exact h16
      rw [heq]
      have h3 : (180 / 16 : ℝ) ^ (1 - θ) ≤ (180 / 16 : ℝ) ^ ((3 : ℝ) / 8) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) h1θ_le
      have h4 : (180 / 16 : ℝ) ^ ((3 : ℝ) / 8) ≤ 45 / 16 := by
        have hpow : ((180 / 16 : ℝ) ^ ((3 : ℝ) / 8)) ^ (8 : ℕ) ≤ (45 / 16 : ℝ) ^ (8 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 180 / 16)]
          norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0) (by norm_num) hpow
      linarith
    have hL_pow : L ^ (1 - θ) ≤ L ^ ((3 : ℝ) / 8) :=
      Real.rpow_le_rpow_of_exponent_le hL1 h1θ_le
    calc ‖gLog χ s‖ ≤ ‖F (s.re : ℂ)‖ := hFs
      _ ≤ (180 * L) ^ (1 - θ) * (16 : ℝ) ^ θ := key
      _ = ((180 : ℝ) ^ (1 - θ) * (16 : ℝ) ^ θ) * L ^ (1 - θ) := by
          rw [Real.mul_rpow (by norm_num) (by linarith)]; ring
      _ ≤ 45 * L ^ ((3 : ℝ) / 8) :=
          mul_le_mul h180 hL_pow (Real.rpow_nonneg (by linarith) _) (by norm_num)

private lemma rpow_three_eighths_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ ((3 : ℝ) / 8) ≤ a ^ ((3 : ℝ) / 8) + b ^ ((3 : ℝ) / 8) := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp
  · rcases eq_or_lt_of_le hb with rfl | hb'
    · simp
    · have hab : 0 < a + b := by linarith
      have h1 : (a / (a + b)) ≤ (a / (a + b)) ^ ((3 : ℝ) / 8) := by
        conv_lhs => rw [← Real.rpow_one (a / (a + b))]
        exact Real.rpow_le_rpow_of_exponent_ge (div_pos ha' hab)
          ((div_le_one hab).mpr (by linarith)) (by norm_num)
      have h2 : (b / (a + b)) ≤ (b / (a + b)) ^ ((3 : ℝ) / 8) := by
        conv_lhs => rw [← Real.rpow_one (b / (a + b))]
        exact Real.rpow_le_rpow_of_exponent_ge (div_pos hb' hab)
          ((div_le_one hab).mpr (by linarith)) (by norm_num)
      have h3 : (1 : ℝ) ≤ (a / (a + b)) ^ ((3 : ℝ) / 8) + (b / (a + b)) ^ ((3 : ℝ) / 8) := by
        have hsum : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab.ne']
        linarith
      rw [Real.div_rpow ha hab.le, Real.div_rpow hb hab.le, ← add_div,
        le_div_iff₀ (Real.rpow_pos_of_pos hab _)] at h3
      linarith

private lemma absorb_three_eighths (y : ℝ) (hy : 0 ≤ y) :
    45 * y ^ ((3 : ℝ) / 8) ≤ (1 / 2) * y + 700 := by
  by_cases h : y ≤ 1400
  · have h1 : y ^ ((3 : ℝ) / 8) ≤ 1400 ^ ((3 : ℝ) / 8) :=
      Real.rpow_le_rpow hy h (by norm_num)
    have h2 : (1400 : ℝ) ^ ((3 : ℝ) / 8) ≤ 15.5 := by
      have hpow : ((1400 : ℝ) ^ ((3 : ℝ) / 8)) ^ (8 : ℕ) ≤ (15.5 : ℝ) ^ (8 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1400)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0) (by norm_num) hpow
    linarith
  · have hy1 : 1400 < y := not_le.mp h
    have hypos : 0 < y := by linarith
    have h1 : (90 : ℝ) ≤ y ^ ((5 : ℝ) / 8) := by
      have hpow : (90 : ℝ) ^ (8 : ℕ) ≤ (1400 : ℝ) ^ (5 : ℕ) := by norm_num
      have h2 : (90 : ℝ) ≤ (1400 : ℝ) ^ ((5 : ℝ) / 8) := by
        refine le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0) (Real.rpow_nonneg (by norm_num) _) ?_
        conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1400)]
        norm_num
      exact h2.trans (Real.rpow_le_rpow (by norm_num) hy1.le (by norm_num))
    have hmul : 90 * y ^ ((3 : ℝ) / 8) ≤ y := by
      calc 90 * y ^ ((3 : ℝ) / 8)
          ≤ y ^ ((5 : ℝ) / 8) * y ^ ((3 : ℝ) / 8) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hy _)
        _ = y ^ ((5 : ℝ) / 8 + (3 : ℝ) / 8) := (Real.rpow_add hypos _ _).symm
        _ = y := by norm_num
    linarith

private lemma norm_LFunction_grh_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hGRH_chi : ∀ s : ℂ, 1 / 2 < s.re → χ.LFunction s ≠ 0)
    (s : ℂ) (hs : 15 / 16 ≤ s.re) :
    ‖χ.LFunction s‖ ≤
      Real.exp (700 + 45 * (Real.log (8 * (q : ℝ)) + 2) ^ ((3 : ℝ) / 8)) *
        (2 + |s.im|) ^ ((1 : ℝ) / 2) := by
  obtain ⟨_, hexp, _⟩ := gLog_properties χ hχ hGRH_chi
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hL : ‖χ.LFunction s‖ = Real.exp (gLog χ s).re := by
    rw [← hexp s (by linarith), Complex.norm_exp]
  rw [hL]
  have hre_le : (gLog χ s).re ≤ ‖gLog χ s‖ := Complex.re_le_norm _
  have h3 := gLog_three_lines_bound χ hχ hGRH_chi s hs
  have hlog_split : Real.log (8 * (q : ℝ) * (|s.im| + 2)) + 2 =
      (Real.log (8 * (q : ℝ)) + 2) + Real.log (2 + |s.im|) := by
    rw [Real.log_mul (by positivity) (by positivity), add_comm |s.im| 2]
    ring
  have hlog_q_nn : 0 ≤ Real.log (8 * (q : ℝ)) + 2 := by
    have : 0 ≤ Real.log (8 * (q : ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hlog_t_nn : 0 ≤ Real.log (2 + |s.im|) := Real.log_nonneg (by linarith [abs_nonneg s.im])
  have hsplit := rpow_three_eighths_add_le hlog_q_nn hlog_t_nn
  have habs := absorb_three_eighths (Real.log (2 + |s.im|)) hlog_t_nn
  have hexp_le : (gLog χ s).re ≤
      (700 + 45 * (Real.log (8 * (q : ℝ)) + 2) ^ ((3 : ℝ) / 8)) +
        (1 / 2) * Real.log (2 + |s.im|) := by
    rw [hlog_split] at h3
    linarith
  calc Real.exp (gLog χ s).re
      ≤ Real.exp ((700 + 45 * (Real.log (8 * (q : ℝ)) + 2) ^ ((3 : ℝ) / 8)) +
          (1 / 2) * Real.log (2 + |s.im|)) := Real.exp_le_exp.mpr hexp_le
    _ = Real.exp (700 + 45 * (Real.log (8 * (q : ℝ)) + 2) ^ ((3 : ℝ) / 8)) *
          Real.exp (Real.log (2 + |s.im|) * (1 / 2)) := by
        rw [Real.exp_add]; ring_nf
    _ = Real.exp (700 + 45 * (Real.log (8 * (q : ℝ)) + 2) ^ ((3 : ℝ) / 8)) *
          (2 + |s.im|) ^ ((1 : ℝ) / 2) := by
        have hrp : (2 + |s.im|) ^ ((1 : ℝ) / 2) = Real.exp (Real.log (2 + |s.im|) * (1 / 2)) :=
          Real.rpow_def_of_pos (by linarith [abs_nonneg s.im]) _
        rw [hrp]

/-! ### Section 4: Higher Perron (k = 2) contour shift and second difference -/

private lemma norm_powerLogPerron2_mul_sqrt_le {σ u t : ℝ} (hσ : 15 / 16 ≤ σ) :
    ‖powerLogPerronKernel 2 σ u t‖ * (2 + |t|) ^ ((1 : ℝ) / 2) ≤
      12 * Real.exp (σ * u) * (1 + t ^ 2)⁻¹ := by
  have hσ_pos : 0 < σ := by linarith
  have hnorm_z : ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hnorm_k : ‖powerLogPerronKernel 2 σ u t‖ =
      Real.exp (σ * u) / ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 3 := by
    unfold powerLogPerronKernel
    rw [norm_div, Complex.norm_exp, norm_pow]
    simp [Complex.mul_re]
  rw [hnorm_k]
  have hz_ge : 1 / 2 * (1 + t ^ 2) ≤ σ ^ 2 + t ^ 2 := by nlinarith
  have hz_pos : 0 < ‖(σ : ℂ) + (t : ℂ) * I‖ := by
    have : 0 < ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 := by rw [hnorm_z]; positivity
    exact (sq_pos_iff.mp this) |> fun h => lt_of_le_of_ne (norm_nonneg _) h.symm
  have hz_lb : 1 / 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ := by
    have : (1 / 2 : ℝ) ^ 2 ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 := by rw [hnorm_z]; nlinarith
    nlinarith
  have hsqrt_le : (2 + |t|) ^ ((1 : ℝ) / 2) ≤ 3 * ‖(σ : ℂ) + (t : ℂ) * I‖ := by
    have hsq : 2 + |t| ≤ 9 * (σ ^ 2 + t ^ 2) := by
      have ht2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
      nlinarith [sq_nonneg (|t| - 1), abs_nonneg t]
    have h1 : (2 + |t|) ^ ((1 : ℝ) / 2) ≤ (9 * ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [hnorm_z]
      exact Real.rpow_le_rpow (by linarith [abs_nonneg t]) hsq (by norm_num)
    have h2 : (9 * ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2) ^ ((1 : ℝ) / 2) = 3 * ‖(σ : ℂ) + (t : ℂ) * I‖ := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← Real.rpow_natCast,
        ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos hz_pos 3)]
  have hden : (1 + t ^ 2)⁻¹ * ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 ≥ 1 / 2 := by
    rw [hnorm_z, inv_mul_eq_div, ge_iff_le, le_div_iff₀ (by positivity)]
    linarith
  have he_pos : 0 < Real.exp (σ * u) := Real.exp_pos _
  have h3 : 3 * ‖(σ : ℂ) + (t : ℂ) * I‖ ≤ 12 * (1 + t ^ 2)⁻¹ * ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 3 := by
    have : ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 3 = ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2 * ‖(σ : ℂ) + (t : ℂ) * I‖ := by
      ring
    rw [this]
    have h4 : 12 * ((1 + t ^ 2)⁻¹ * ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 2) ≥ 6 := by linarith
    nlinarith
  calc Real.exp (σ * u) * (2 + |t|) ^ ((1 : ℝ) / 2)
      ≤ Real.exp (σ * u) * (3 * ‖(σ : ℂ) + (t : ℂ) * I‖) :=
        mul_le_mul_of_nonneg_left hsqrt_le he_pos.le
    _ ≤ Real.exp (σ * u) * (12 * (1 + t ^ 2)⁻¹ * ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 3) :=
        mul_le_mul_of_nonneg_left h3 he_pos.le
    _ = 12 * Real.exp (σ * u) * (1 + t ^ 2)⁻¹ * ‖(σ : ℂ) + (t : ℂ) * I‖ ^ 3 := by ring

private noncomputable def psi2 {q : ℕ} (χ : DirichletCharacter ℂ q) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (DirichletFrequency.logarithmic.count u),
    χ ((n + 1 : ℕ) : ZMod q) * (((u - Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 / 2)

private lemma norm_psi2_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hGRH_chi : ∀ s : ℂ, 1 / 2 < s.re → χ.LFunction s ≠ 0) {u : ℝ} (hu : 0 ≤ u) :
    ‖psi2 χ u‖ ≤
      6 * Real.exp (15 / 16 * u) *
        Real.exp (700 + 45 * (Real.log (8 * (q : ℝ)) + 2) ^ ((3 : ℝ) / 8)) := by
  set M : ℝ := Real.exp (700 + 45 * (Real.log (8 * (q : ℝ)) + 2) ^ ((3 : ℝ) / 8))
  have hM_pos : 0 < M := Real.exp_pos _
  let a : ℕ → ℂ := fun n => χ ((n + 1 : ℕ) : ZMod q)
  have habs : DirichletFrequency.logarithmic.AbsConvergesAt a (2 : ℂ) := by
    rw [DirichletFrequency.absConvergesAt_iff]
    simp only [Complex.re_ofNat]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        (Nat.succ_injective))
    change ‖a n‖ * Real.exp (-(2 : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ 2
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hexp : Real.exp (-(2 : ℝ) * Real.log ((n + 1 : ℕ) : ℝ)) = 1 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [neg_mul, Real.exp_neg, mul_comm, Real.exp_mul, Real.exp_log hpos, one_div]
      norm_cast
    rw [hexp]
    exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
  have hperron := DirichletFrequency.logarithmic.powerLogPerron_formula a
    (k := 2) (by norm_num) (σ := 2) (by norm_num) habs u
  have hsum_eq : ∀ t : ℝ, DirichletFrequency.logarithmic.sum a (((2 : ℝ) : ℂ) + (t : ℂ) * I) =
      χ.LFunction ((2 : ℂ) + (t : ℂ) * I) := by
    intro t
    have h1 := DirichletFrequency.logarithmic_sum (fun n => χ (n : ZMod q)) ((2 : ℂ) + (t : ℂ) * I)
    have hre : (1 : ℝ) < ((2 : ℂ) + (t : ℂ) * I).re := by simp
    have hls : LSeriesSummable (fun n => χ (n : ZMod q)) ((2 : ℂ) + (t : ℂ) * I) :=
      (DirichletCharacter.LSeriesSummable_iff (NeZero.ne q) χ).mpr hre
    rw [Complex.ofReal_ofNat, show a = fun n => χ ((n + 1 : ℕ) : ZMod q) from rfl, h1,
      hls.dirichletSum_eq_LSeries, χ.LFunction_eq_LSeries hre]
  simp_rw [hsum_eq] at hperron
  have hpsi_eq : psi2 χ u =
      (∫ t : ℝ, χ.LFunction ((2 : ℂ) + (t : ℂ) * I) * powerLogPerronKernel 2 2 u t) /
        (2 * Real.pi : ℂ) := by
    rw [hperron]
    unfold psi2
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [a, DirichletFrequency.logarithmic, Nat.factorial]
  let G : ℂ → ℂ := fun z => χ.LFunction z * (Complex.exp (z * (u : ℂ)) / z ^ 3)
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 1 / 2 < z.re} := by
    intro z hz
    have hne : z ≠ 0 := by
      intro h
      have : (1 / 2 : ℝ) < 0 := by simpa [h] using hz
      linarith
    have h1 := (χ.differentiable_LFunction hχ z).differentiableWithinAt (s := {w : ℂ | 1 / 2 < w.re})
    have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w * (u : ℂ)) / w ^ 3) z :=
      (Complex.differentiable_exp.comp (differentiable_id.mul_const (u : ℂ)) z).div
        (differentiable_id.pow 3 z) (pow_ne_zero 3 hne)
    exact h1.mul h2.differentiableWithinAt
  have hG_line : ∀ σ t : ℝ, G ((σ : ℂ) + (t : ℂ) * I) =
      χ.LFunction ((σ : ℂ) + (t : ℂ) * I) * powerLogPerronKernel 2 σ u t := by
    intro σ t; rfl
  have hG_bound : ∀ σ t : ℝ, 15 / 16 ≤ σ →
      ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ 12 * M * Real.exp (σ * u) * (1 + t ^ 2)⁻¹ := by
    intro σ t hσ
    rw [hG_line, norm_mul]
    have hL := norm_LFunction_grh_bound χ hχ hGRH_chi ((σ : ℂ) + (t : ℂ) * I) (by simpa using hσ)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, zero_add, add_zero] at hL
    have hk := norm_powerLogPerron2_mul_sqrt_le (u := u) (t := t) hσ
    calc ‖χ.LFunction ((σ : ℂ) + (t : ℂ) * I)‖ * ‖powerLogPerronKernel 2 σ u t‖
        ≤ (M * (2 + |t|) ^ ((1 : ℝ) / 2)) * ‖powerLogPerronKernel 2 σ u t‖ :=
          mul_le_mul_of_nonneg_right hL (norm_nonneg _)
      _ = M * (‖powerLogPerronKernel 2 σ u t‖ * (2 + |t|) ^ ((1 : ℝ) / 2)) := by ring
      _ ≤ M * (12 * Real.exp (σ * u) * (1 + t ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hk hM_pos.le
      _ = 12 * M * Real.exp (σ * u) * (1 + t ^ 2)⁻¹ := by ring
  have hG_int : ∀ σ : ℝ, 15 / 16 ≤ σ → Integrable (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * I)) := by
    intro σ hσ
    have hcont : Continuous (fun t : ℝ => G ((σ : ℂ) + (t : ℂ) * I)) := by
      refine hG_diff.continuousOn.comp_continuous (by fun_prop) fun t => ?_
      simp; linarith
    refine (integrable_inv_one_add_sq.const_mul (12 * M * Real.exp (σ * u))).mono'
      hcont.aestronglyMeasurable (ae_of_all _ fun t => hG_bound σ t hσ)
  have hshift : ∫ t : ℝ, G ((2 : ℂ) + (t : ℂ) * I) = ∫ t : ℝ, G (((15 / 16 : ℝ) : ℂ) + (t : ℂ) * I) := by
    have hI2 := hG_int 2 (by norm_num)
    have hI1 := hG_int (15 / 16) le_rfl
    have hrect : ∀ R : ℝ,
        ((∫ x : ℝ in (15 / 16 : ℝ)..2, G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (15 / 16 : ℝ)..2, G ((x : ℂ) + (R : ℂ) * I))) +
          I • (∫ y : ℝ in (-R)..R, G ((2 : ℂ) + (y : ℂ) * I)) -
          I • (∫ y : ℝ in (-R)..R, G (((15 / 16 : ℝ) : ℂ) + (y : ℂ) * I)) = 0 := by
      intro R
      have hsub : Set.uIcc (15 / 16 : ℝ) 2 ×ℂ Set.uIcc (-R) R ⊆ {z : ℂ | 1 / 2 < z.re} := by
        intro z hz
        rw [Complex.mem_reProdIm, Set.uIcc_of_le (by norm_num)] at hz
        change 1 / 2 < z.re
        linarith [hz.1.1]
      exact Complex.integral_boundary_rect_eq_zero_of_differentiableOn G
        (⟨15 / 16, -R⟩ : ℂ) (⟨2, R⟩ : ℂ) (hG_diff.mono hsub)
    set K : ℝ := 12 * M * Real.exp (2 * u)
    have hK_nn : 0 ≤ K := by positivity
    have hedge : ∀ R : ℝ, ∀ y : ℝ, (y = R ∨ y = -R) →
        ‖∫ x : ℝ in (15 / 16 : ℝ)..2, G ((x : ℂ) + (y : ℂ) * I)‖ ≤
          K * (1 + R ^ 2)⁻¹ * (17 / 16) := by
      intro R y hy
      have hy2 : y ^ 2 = R ^ 2 := by rcases hy with rfl | rfl <;> ring
      have hbd : ∀ x ∈ Set.uIoc (15 / 16 : ℝ) 2, ‖G ((x : ℂ) + (y : ℂ) * I)‖ ≤ K * (1 + R ^ 2)⁻¹ := by
        intro x hx
        rw [Set.uIoc_of_le (by norm_num)] at hx
        have h1 := hG_bound x y hx.1.le
        rw [hy2] at h1
        have hexp : Real.exp (x * u) ≤ Real.exp (2 * u) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hx.2 hu)
        refine h1.trans ?_
        dsimp [K]
        gcongr
      have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      rw [show |(2 : ℝ) - 15 / 16| = 17 / 16 by norm_num] at h2
      exact h2
    have hE : Tendsto (fun R : ℝ =>
        (∫ x : ℝ in (15 / 16 : ℝ)..2, G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (15 / 16 : ℝ)..2, G ((x : ℂ) + (R : ℂ) * I))) atTop (𝓝 0) := by
      have hlim0 : Tendsto (fun R : ℝ => 2 * (K * (1 + R ^ 2)⁻¹ * (17 / 16))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun R : ℝ => (1 + R ^ 2)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop (1 : ℝ)
            (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)))
        simpa using ((h1.const_mul K).mul_const (17 / 16)).const_mul 2
      refine squeeze_zero_norm' (Eventually.of_forall fun R => ?_) hlim0
      have h1 := hedge R (-R) (Or.inr rfl)
      have h2 := hedge R R (Or.inl rfl)
      calc ‖(∫ x : ℝ in (15 / 16 : ℝ)..2, G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
            (∫ x : ℝ in (15 / 16 : ℝ)..2, G ((x : ℂ) + (R : ℂ) * I))‖
          ≤ ‖∫ x : ℝ in (15 / 16 : ℝ)..2, G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
            ‖∫ x : ℝ in (15 / 16 : ℝ)..2, G ((x : ℂ) + (R : ℂ) * I)‖ := norm_sub_le _ _
        _ ≤ 2 * (K * (1 + R ^ 2)⁻¹ * (17 / 16)) := by linarith
    have hV2 : Tendsto (fun R : ℝ => ∫ y : ℝ in (-R)..R, G ((2 : ℂ) + (y : ℂ) * I)) atTop
        (𝓝 (∫ y : ℝ, G ((2 : ℂ) + (y : ℂ) * I))) :=
      intervalIntegral_tendsto_integral hI2 tendsto_neg_atTop_atBot tendsto_id
    have hV1 : Tendsto (fun R : ℝ => ∫ y : ℝ in (-R)..R, G (((15 / 16 : ℝ) : ℂ) + (y : ℂ) * I)) atTop
        (𝓝 (∫ y : ℝ, G (((15 / 16 : ℝ) : ℂ) + (y : ℂ) * I))) :=
      intervalIntegral_tendsto_integral hI1 tendsto_neg_atTop_atBot tendsto_id
    have hlim := (hE.add (hV2.const_smul I)).sub (hV1.const_smul I)
    rw [show (fun R : ℝ =>
        ((∫ x : ℝ in (15 / 16 : ℝ)..2, G ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (15 / 16 : ℝ)..2, G ((x : ℂ) + (R : ℂ) * I))) +
          I • (∫ y : ℝ in (-R)..R, G ((2 : ℂ) + (y : ℂ) * I)) -
          I • (∫ y : ℝ in (-R)..R, G (((15 / 16 : ℝ) : ℂ) + (y : ℂ) * I))) = fun _ => 0 from
      funext hrect] at hlim
    have h0 := tendsto_nhds_unique hlim tendsto_const_nhds
    have h4 : I • ((∫ y : ℝ, G ((2 : ℂ) + (y : ℂ) * I)) -
        ∫ y : ℝ, G (((15 / 16 : ℝ) : ℂ) + (y : ℂ) * I)) = 0 := by
      rw [smul_sub]; simpa using h0
    exact sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_left I_ne_zero)
  have hG2 : ∀ t : ℝ, χ.LFunction ((2 : ℂ) + (t : ℂ) * I) * powerLogPerronKernel 2 2 u t =
      G ((2 : ℂ) + (t : ℂ) * I) := by
    intro t
    simp [G, powerLogPerronKernel]
  rw [hpsi_eq]
  simp_rw [hG2]
  rw [hshift, norm_div]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpi_norm : ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
  rw [hpi_norm, div_le_iff₀ hpi]
  have hint_bd : ‖∫ t : ℝ, G (((15 / 16 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      ∫ t : ℝ, (12 * M * Real.exp (15 / 16 * u)) * (1 + t ^ 2)⁻¹ := by
    refine norm_integral_le_of_norm_le
      (integrable_inv_one_add_sq.const_mul (12 * M * Real.exp (15 / 16 * u))) ?_
    exact ae_of_all _ fun t => hG_bound (15 / 16) t le_rfl
  rw [integral_const_mul, integral_univ_inv_one_add_sq] at hint_bd
  linarith

private lemma second_diff_weight_props {r δ : ℝ} (hδ : 0 < δ) :
    let W := (max (r + 2 * δ) 0 ^ 2 - 2 * max (r + δ) 0 ^ 2 + max r 0 ^ 2) / (2 * δ ^ 2)
    (0 ≤ r → W = 1) ∧ (0 ≤ W ∧ W ≤ 1) := by
  intro W
  have hden : 0 < 2 * δ ^ 2 := by positivity
  constructor
  · intro hr
    dsimp [W]
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left hr]
    field_simp [hden.ne']
    ring
  · by_cases h1 : 0 ≤ r
    · have : W = 1 := by
        dsimp [W]
        rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left h1]
        field_simp [hden.ne']; ring
      rw [this]; norm_num
    · by_cases h2 : 0 ≤ r + δ
      · have : W = 1 - r ^ 2 / (2 * δ ^ 2) := by
          dsimp [W]
          rw [max_eq_left (by linarith), max_eq_left h2, max_eq_right (le_of_not_ge h1)]
          field_simp [hden.ne']; ring
        rw [this]
        have hsq : r ^ 2 ≤ δ ^ 2 := by nlinarith
        have hdiv1 : 0 ≤ r ^ 2 / (2 * δ ^ 2) := by positivity
        have hdiv2 : r ^ 2 / (2 * δ ^ 2) ≤ 1 := by rw [div_le_one hden]; nlinarith
        constructor <;> linarith
      · by_cases h3 : 0 ≤ r + 2 * δ
        · have : W = (r + 2 * δ) ^ 2 / (2 * δ ^ 2) := by
            dsimp [W]
            rw [max_eq_left h3, max_eq_right (le_of_not_ge h2), max_eq_right (le_of_not_ge h1)]
            ring
          rw [this]
          have hsq : (r + 2 * δ) ^ 2 ≤ δ ^ 2 := by nlinarith
          constructor
          · positivity
          · rw [div_le_one hden]; nlinarith
        · have : W = 0 := by
            dsimp [W]
            rw [max_eq_right (le_of_not_ge h3), max_eq_right (le_of_not_ge h2),
              max_eq_right (le_of_not_ge h1)]
            ring
          rw [this]; norm_num

private lemma char_sum_prefix_grh_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hGRH_chi : ∀ s : ℂ, 1 / 2 < s.re → χ.LFunction s ≠ 0)
    (N : ℕ) (hN : 1 ≤ N) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q)‖ ≤
      (4 * (N : ℝ) * δ + 2) +
        (48 / δ ^ 2) * ((N : ℝ) + 1) ^ ((15 : ℝ) / 16) *
          Real.exp (700 + 45 * (Real.log (8 * (q : ℝ)) + 2) ^ ((3 : ℝ) / 8)) := by
  set u : ℝ := Real.log ((N : ℝ) + 1 / 2)
  have hu_pos : 0 ≤ u := Real.log_nonneg (by
    have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith)
  set F := DirichletFrequency.logarithmic
  have hcount_u : F.count u = N := by
    have hl : F (N - 1) ≤ u := by
      change Real.log ((N - 1 + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) + 1 / 2)
      rw [Nat.sub_add_cancel hN]
      exact Real.log_le_log (by positivity) (by linarith)
    have hr : u < F (N - 1 + 1) := by
      rw [Nat.sub_add_cancel hN]
      change Real.log ((N : ℝ) + 1 / 2) < Real.log ((N + 1 : ℕ) : ℝ)
      exact Real.log_lt_log (by positivity) (by push_cast; linarith)
    have hc := F.count_eq_succ hl hr
    omega
  set M : ℕ := F.count (u + 2 * δ)
  have hNM : N ≤ M := by
    rw [← hcount_u]
    exact F.monotone_count (by linarith)
  have hpsi_ext : ∀ v : ℝ, v ≤ u + 2 * δ →
      psi2 χ v = ∑ n ∈ Finset.range M,
        χ ((n + 1 : ℕ) : ZMod q) * (((max (v - F n) 0 : ℝ) : ℂ) ^ 2 / 2) := by
    intro v hv
    have hle : F.count v ≤ M := F.monotone_count hv
    unfold psi2
    have h1 : ∑ n ∈ Finset.range (F.count v),
        χ ((n + 1 : ℕ) : ZMod q) * (((v - Real.log ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ 2 / 2) =
        ∑ n ∈ Finset.range (F.count v),
          χ ((n + 1 : ℕ) : ZMod q) * (((max (v - F n) 0 : ℝ) : ℂ) ^ 2 / 2) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hFn : F n ≤ v := F.lt_count_iff.mp (Finset.mem_range.mp hn)
      rw [max_eq_left (sub_nonneg.mpr hFn)]
      rfl
    rw [h1]
    refine Finset.sum_subset (Finset.range_mono hle) fun n _ hn => ?_
    have hFn : v < F n := lt_of_not_ge fun h => hn (Finset.mem_range.mpr (F.lt_count_iff.mpr h))
    rw [max_eq_right (sub_nonpos.mpr hFn.le)]
    simp
  let W : ℕ → ℝ := fun n =>
    (max (u - F n + 2 * δ) 0 ^ 2 - 2 * max (u - F n + δ) 0 ^ 2 + max (u - F n) 0 ^ 2) / (2 * δ ^ 2)
  have hdiff_id : (psi2 χ (u + 2 * δ) - 2 * psi2 χ (u + δ) + psi2 χ u) / ((δ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.range M, χ ((n + 1 : ℕ) : ZMod q) * (W n : ℂ) := by
    rw [hpsi_ext (u + 2 * δ) le_rfl, hpsi_ext (u + δ) (by linarith), hpsi_ext u (by linarith)]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hδc : ((δ : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hδ0.ne')
    have hsub1 : u + 2 * δ - F n = u - F n + 2 * δ := by ring
    have hsub2 : u + δ - F n = u - F n + δ := by ring
    rw [hsub1, hsub2]
    dsimp [W]
    push_cast
    field_simp [hδc]
  have hsum_Icc : ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) =
      ∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod q) := by
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn; simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ h; simp only [Finset.mem_Icc] at hn₁ hn₂; omega
    · intro n hn; simp only [Finset.mem_range] at hn
      exact ⟨n + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
    · intro n hn; simp only [Finset.mem_Icc] at hn
      have hne : n - 1 + 1 = n := by omega
      rw [hne]
  have hsplit_range : ∑ n ∈ Finset.range M, χ ((n + 1 : ℕ) : ZMod q) * (W n : ℂ) =
      (∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod q)) +
        ∑ n ∈ Finset.Ico N M, χ ((n + 1 : ℕ) : ZMod q) * (W n : ℂ) := by
    have hunion : Finset.range M = Finset.range N ∪ Finset.Ico N M := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range N) (Finset.Ico N M) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2; simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hlt : n < F.count u := by rw [hcount_u]; exact Finset.mem_range.mp hn
    have hr : 0 ≤ u - F n := sub_nonneg.mpr (F.lt_count_iff.mp hlt)
    have hW1 : W n = 1 := (second_diff_weight_props (r := u - F n) hδ0).1 hr
    rw [hW1]; simp
  have htail_bd : ‖∑ n ∈ Finset.Ico N M, χ ((n + 1 : ℕ) : ZMod q) * (W n : ℂ)‖ ≤
      4 * (N : ℝ) * δ + 2 := by
    have h1 : ‖∑ n ∈ Finset.Ico N M, χ ((n + 1 : ℕ) : ZMod q) * (W n : ℂ)‖ ≤ ((M - N : ℕ) : ℝ) := by
      calc ‖∑ n ∈ Finset.Ico N M, χ ((n + 1 : ℕ) : ZMod q) * (W n : ℂ)‖
          ≤ ∑ n ∈ Finset.Ico N M, ‖χ ((n + 1 : ℕ) : ZMod q) * (W n : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Ico N M, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n _ => ?_
            have hW := (second_diff_weight_props (r := u - F n) hδ0).2
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hW.1]
            exact (mul_le_of_le_one_left hW.1 (χ.norm_le_one _)).trans hW.2
        _ = ((M - N : ℕ) : ℝ) := by simp [Nat.card_Ico]
    have hM_le : (M : ℝ) ≤ ((N : ℝ) + 1 / 2) * Real.exp (2 * δ) := by
      rcases eq_or_lt_of_le (Nat.zero_le M) with hM0 | hMpos
      · rw [← hM0]; positivity
      · have hlt : M - 1 < F.count (u + 2 * δ) := by omega
        have hle := F.lt_count_iff.mp hlt
        change Real.log ((M - 1 + 1 : ℕ) : ℝ) ≤ Real.log ((N : ℝ) + 1 / 2) + 2 * δ at hle
        rw [Nat.sub_add_cancel hMpos] at hle
        have h2 := Real.exp_le_exp.mpr hle
        rw [Real.exp_log (by exact_mod_cast hMpos), Real.exp_add,
          Real.exp_log (by positivity : 0 < (N : ℝ) + 1 / 2)] at h2
        exact h2
    have hexp_bd : Real.exp (2 * δ) ≤ 1 + 4 * δ := by
      have hpos1 : 0 < 1 - 2 * δ := by linarith
      have h1 := Real.add_one_le_exp (-(2 * δ))
      have h2 : 1 - 2 * δ ≤ (Real.exp (2 * δ))⁻¹ := by
        rw [← Real.exp_neg]; linarith
      have h3 : Real.exp (2 * δ) ≤ (1 - 2 * δ)⁻¹ := by
        rw [← inv_inv (Real.exp (2 * δ))]
        exact inv_anti₀ hpos1 h2
      have h4 : (1 - 2 * δ)⁻¹ ≤ 1 + 4 * δ := by
        rw [inv_le_iff_one_le_mul₀ hpos1]
        nlinarith
      exact h3.trans h4
    have hcast_sub : ((M - N : ℕ) : ℝ) = (M : ℝ) - (N : ℝ) := Nat.cast_sub hNM
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    calc ‖∑ n ∈ Finset.Ico N M, χ ((n + 1 : ℕ) : ZMod q) * (W n : ℂ)‖
        ≤ (M : ℝ) - (N : ℝ) := by rw [← hcast_sub]; exact h1
      _ ≤ ((N : ℝ) + 1 / 2) * (1 + 4 * δ) - (N : ℝ) := by
          have : ((N : ℝ) + 1 / 2) * Real.exp (2 * δ) ≤ ((N : ℝ) + 1 / 2) * (1 + 4 * δ) :=
            mul_le_mul_of_nonneg_left hexp_bd (by positivity)
          linarith
      _ = 4 * (N : ℝ) * δ + 2 * δ + 1 / 2 := by ring
      _ ≤ 4 * (N : ℝ) * δ + 2 := by linarith
  set B : ℝ := Real.exp (700 + 45 * (Real.log (8 * (q : ℝ)) + 2) ^ ((3 : ℝ) / 8))
  have hB_pos : 0 < B := Real.exp_pos _
  have hpsi_bd : ‖(psi2 χ (u + 2 * δ) - 2 * psi2 χ (u + δ) + psi2 χ u) / ((δ ^ 2 : ℝ) : ℂ)‖ ≤
      (48 / δ ^ 2) * ((N : ℝ) + 1) ^ ((15 : ℝ) / 16) * B := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sq_pos_of_pos hδ0)]
    have h1 := norm_psi2_le χ hχ hGRH_chi (u := u + 2 * δ) (by linarith)
    have h2 := norm_psi2_le χ hχ hGRH_chi (u := u + δ) (by linarith)
    have h3 := norm_psi2_le χ hχ hGRH_chi (u := u) hu_pos
    have hmono1 : Real.exp (15 / 16 * (u + δ)) ≤ Real.exp (15 / 16 * (u + 2 * δ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hmono2 : Real.exp (15 / 16 * u) ≤ Real.exp (15 / 16 * (u + 2 * δ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hnum : ‖psi2 χ (u + 2 * δ) - 2 * psi2 χ (u + δ) + psi2 χ u‖ ≤
        24 * Real.exp (15 / 16 * (u + 2 * δ)) * B := by
      calc ‖psi2 χ (u + 2 * δ) - 2 * psi2 χ (u + δ) + psi2 χ u‖
          ≤ ‖psi2 χ (u + 2 * δ) - 2 * psi2 χ (u + δ)‖ + ‖psi2 χ u‖ := norm_add_le _ _
        _ ≤ (‖psi2 χ (u + 2 * δ)‖ + ‖2 * psi2 χ (u + δ)‖) + ‖psi2 χ u‖ := by
            gcongr; exact norm_sub_le _ _
        _ = ‖psi2 χ (u + 2 * δ)‖ + 2 * ‖psi2 χ (u + δ)‖ + ‖psi2 χ u‖ := by
            rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        _ ≤ 6 * Real.exp (15 / 16 * (u + 2 * δ)) * B +
              2 * (6 * Real.exp (15 / 16 * (u + 2 * δ)) * B) +
              6 * Real.exp (15 / 16 * (u + 2 * δ)) * B := by
            have h2' : ‖psi2 χ (u + δ)‖ ≤ 6 * Real.exp (15 / 16 * (u + 2 * δ)) * B :=
              h2.trans (by gcongr)
            have h3' : ‖psi2 χ u‖ ≤ 6 * Real.exp (15 / 16 * (u + 2 * δ)) * B :=
              h3.trans (by gcongr)
            linarith
        _ = 24 * Real.exp (15 / 16 * (u + 2 * δ)) * B := by ring
    have hexp_u : Real.exp (15 / 16 * (u + 2 * δ)) ≤ 2 * ((N : ℝ) + 1) ^ ((15 : ℝ) / 16) := by
      have h1 : Real.exp (15 / 16 * (u + 2 * δ)) =
          Real.exp (15 / 16 * u) * Real.exp (15 / 8 * δ) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h1]
      have h2 : Real.exp (15 / 16 * u) = ((N : ℝ) + 1 / 2) ^ ((15 : ℝ) / 16) := by
        rw [Real.rpow_def_of_pos (by positivity : 0 < (N : ℝ) + 1 / 2)]
        congr 1; ring
      have h3 : ((N : ℝ) + 1 / 2) ^ ((15 : ℝ) / 16) ≤ ((N : ℝ) + 1) ^ ((15 : ℝ) / 16) :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have h4 : Real.exp (15 / 8 * δ) ≤ 2 := by
        have : 15 / 8 * δ ≤ 1 / 2 := by linarith
        have he12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
            rw [← Real.exp_nat_mul]; norm_num; linarith [Real.exp_one_lt_d9]
          nlinarith [Real.exp_pos (1 / 2 : ℝ)]
        exact (Real.exp_le_exp.mpr this).trans he12
      calc Real.exp (15 / 16 * u) * Real.exp (15 / 8 * δ)
          ≤ ((N : ℝ) + 1) ^ ((15 : ℝ) / 16) * 2 :=
            mul_le_mul (by rw [h2]; exact h3) h4 (Real.exp_pos _).le (by positivity)
        _ = 2 * ((N : ℝ) + 1) ^ ((15 : ℝ) / 16) := by ring
    calc ‖psi2 χ (u + 2 * δ) - 2 * psi2 χ (u + δ) + psi2 χ u‖ / δ ^ 2
        ≤ (24 * Real.exp (15 / 16 * (u + 2 * δ)) * B) / δ ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg δ)
      _ ≤ (24 * (2 * ((N : ℝ) + 1) ^ ((15 : ℝ) / 16)) * B) / δ ^ 2 := by gcongr
      _ = (48 / δ ^ 2) * ((N : ℝ) + 1) ^ ((15 : ℝ) / 16) * B := by ring
  rw [hsum_Icc]
  have heq : ∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod q) =
      (psi2 χ (u + 2 * δ) - 2 * psi2 χ (u + δ) + psi2 χ u) / ((δ ^ 2 : ℝ) : ℂ) -
        ∑ n ∈ Finset.Ico N M, χ ((n + 1 : ℕ) : ZMod q) * (W n : ℂ) := by
    rw [hdiff_id, hsplit_range]; ring
  rw [heq]
  calc ‖(psi2 χ (u + 2 * δ) - 2 * psi2 χ (u + δ) + psi2 χ u) / ((δ ^ 2 : ℝ) : ℂ) -
        ∑ n ∈ Finset.Ico N M, χ ((n + 1 : ℕ) : ZMod q) * (W n : ℂ)‖
      ≤ ‖(psi2 χ (u + 2 * δ) - 2 * psi2 χ (u + δ) + psi2 χ u) / ((δ ^ 2 : ℝ) : ℂ)‖ +
        ‖∑ n ∈ Finset.Ico N M, χ ((n + 1 : ℕ) : ZMod q) * (W n : ℂ)‖ := norm_sub_le _ _
    _ ≤ (48 / δ ^ 2) * ((N : ℝ) + 1) ^ ((15 : ℝ) / 16) * B + (4 * (N : ℝ) * δ + 2) := by
        exact add_le_add hpsi_bd htail_bd
    _ = _ := by ring

private lemma iwaniec_case2_finish {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (hGRH_chi : ∀ s : ℂ, 1 / 2 < s.re → χ.LFunction s ≠ 0)
    {x x' eVal : ℝ} (hx1 : 1 < x) (hxx' : x < x') (hx'2 : x' < 2 * x)
    (hlogx_huge : 7000000000 < Real.log x) (heVal : eVal < 1 / 1000000)
    (hB_exp : 700 + 45 * (Real.log (8 * (q : ℝ)) + 2) ^ ((3 : ℝ) / 8) ≤ (1 / 64) * Real.log x) :
    ‖∑ n ∈ Finset.Icc (Nat.ceil x) (Nat.floor x'), (χ (n : ZMod q) : ℂ)‖ < x ^ (1 - eVal) := by
  have hx0 : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  have he2_gt4 : (4 : ℝ) < Real.exp 2 := by
    have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 : (2 : ℝ) ^ 2 < Real.exp 1 ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2
    exact h2
  set δ : ℝ := x ^ (-(1 : ℝ) / 64)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hx0 _
  have hδ_le : δ ≤ 1 / 4 := by
    dsimp [δ]
    rw [Real.rpow_def_of_pos hx0]
    have hlog4_lt : Real.log 4 < 2 := by
      have := Real.log_lt_log (by norm_num) he2_gt4
      rwa [Real.log_exp] at this
    calc Real.exp (Real.log x * (-(1 : ℝ) / 64))
        ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hprefix_bd : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ 2 * x →
      ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q)‖ ≤ 400 * x ^ ((63 : ℝ) / 64) := by
    intro N hN1 hN2x
    have hbd := char_sum_prefix_grh_bound χ hχ hGRH_chi N hN1 hδ_pos hδ_le
    have hB_le : Real.exp (700 + 45 * (Real.log (8 * (q : ℝ)) + 2) ^ ((3 : ℝ) / 8)) ≤
        x ^ ((1 : ℝ) / 64) := by
      rw [Real.rpow_def_of_pos hx0]
      exact Real.exp_le_exp.mpr (by linarith)
    have hNδ : 4 * (N : ℝ) * δ ≤ 8 * x ^ ((63 : ℝ) / 64) := by
      have h1 : 4 * (N : ℝ) * δ ≤ 8 * x * δ := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2x (by norm_num : (0 : ℝ) ≤ 4)) hδ_pos.le
        linarith
      have hxδ : x * δ = x ^ ((63 : ℝ) / 64) := by
        dsimp [δ]
        calc x * x ^ (-(1 : ℝ) / 64)
            = x ^ (1 : ℝ) * x ^ (-(1 : ℝ) / 64) := by rw [Real.rpow_one]
          _ = x ^ (1 + (-(1 : ℝ) / 64)) := (Real.rpow_add hx0 _ _).symm
          _ = x ^ ((63 : ℝ) / 64) := by norm_num
      linarith
    have h2le : (2 : ℝ) ≤ 2 * x ^ ((63 : ℝ) / 64) := by
      have : (1 : ℝ) ≤ x ^ ((63 : ℝ) / 64) := Real.one_le_rpow hx1.le (by norm_num)
      linarith
    have hN1_pow : ((N : ℝ) + 1) ^ ((15 : ℝ) / 16) ≤ 3 * x ^ ((15 : ℝ) / 16) := by
      have h1 : (N : ℝ) + 1 ≤ 3 * x := by linarith
      calc ((N : ℝ) + 1) ^ ((15 : ℝ) / 16)
          ≤ (3 * x) ^ ((15 : ℝ) / 16) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ = (3 : ℝ) ^ ((15 : ℝ) / 16) * x ^ ((15 : ℝ) / 16) := Real.mul_rpow (by norm_num) hx0.le
        _ ≤ 3 * x ^ ((15 : ℝ) / 16) := by
            have : (3 : ℝ) ^ ((15 : ℝ) / 16) ≤ (3 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            rw [Real.rpow_one] at this
            exact mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hx0.le _)
    have hinv_δ2 : 1 / δ ^ 2 = x ^ ((1 : ℝ) / 32) := by
      dsimp [δ]
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_neg hx0.le]
      norm_num
    have hterm2 : (48 / δ ^ 2) * ((N : ℝ) + 1) ^ ((15 : ℝ) / 16) *
        Real.exp (700 + 45 * (Real.log (8 * (q : ℝ)) + 2) ^ ((3 : ℝ) / 8)) ≤
        144 * x ^ ((63 : ℝ) / 64) := by
      have h1 : 48 / δ ^ 2 = 48 * x ^ ((1 : ℝ) / 32) := by rw [div_eq_mul_one_div, hinv_δ2]
      rw [h1]
      have hstep1 : (48 * x ^ ((1 : ℝ) / 32)) * ((N : ℝ) + 1) ^ ((15 : ℝ) / 16) ≤
          (48 * x ^ ((1 : ℝ) / 32)) * (3 * x ^ ((15 : ℝ) / 16)) :=
        mul_le_mul_of_nonneg_left hN1_pow (by positivity)
      calc (48 * x ^ ((1 : ℝ) / 32)) * ((N : ℝ) + 1) ^ ((15 : ℝ) / 16) *
            Real.exp (700 + 45 * (Real.log (8 * (q : ℝ)) + 2) ^ ((3 : ℝ) / 8))
          ≤ (48 * x ^ ((1 : ℝ) / 32)) * (3 * x ^ ((15 : ℝ) / 16)) * x ^ ((1 : ℝ) / 64) :=
            mul_le_mul hstep1 hB_le (Real.exp_pos _).le (by positivity)
        _ = 144 * (x ^ ((1 : ℝ) / 32) * x ^ ((15 : ℝ) / 16) * x ^ ((1 : ℝ) / 64)) := by ring
        _ = 144 * x ^ ((63 : ℝ) / 64) := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
    linarith
  have hsum_bd : ‖∑ n ∈ Finset.Icc (Nat.ceil x) (Nat.floor x'), (χ (n : ZMod q) : ℂ)‖ ≤
      800 * x ^ ((63 : ℝ) / 64) := by
    by_cases hemp : Nat.floor x' < Nat.ceil x
    · have hIcc : Finset.Icc (Nat.ceil x) (Nat.floor x') = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hIcc]; simp; positivity
    · have hle : Nat.ceil x ≤ Nat.floor x' := not_lt.mp hemp
      have hceil_ge2 : 2 ≤ Nat.ceil x := by
        have h1 : (1 : ℝ) < (Nat.ceil x : ℝ) := lt_of_lt_of_le hx1 (Nat.le_ceil x)
        have h2 : 1 < Nat.ceil x := by exact_mod_cast h1
        omega
      have hsplit : Finset.Icc 1 (Nat.floor x') =
          Finset.Icc 1 (Nat.ceil x - 1) ∪ Finset.Icc (Nat.ceil x) (Nat.floor x') := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (Nat.ceil x - 1))
          (Finset.Icc (Nat.ceil x) (Nat.floor x')) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
      have hsub : ∑ n ∈ Finset.Icc (Nat.ceil x) (Nat.floor x'), (χ (n : ZMod q) : ℂ) =
          (∑ n ∈ Finset.Icc 1 (Nat.floor x'), (χ (n : ZMod q) : ℂ)) -
            ∑ n ∈ Finset.Icc 1 (Nat.ceil x - 1), (χ (n : ZMod q) : ℂ) := by
        rw [hsplit, Finset.sum_union hdisj, add_sub_cancel_left]
      rw [hsub]
      have hN1 : (Nat.floor x' : ℝ) ≤ 2 * x := (Nat.floor_le (by linarith)).trans hx'2.le
      have hN2 : ((Nat.ceil x - 1 : ℕ) : ℝ) ≤ 2 * x := by
        have h1 : ((Nat.ceil x - 1 : ℕ) : ℝ) < x := by
          have := Nat.ceil_lt_add_one hx0.le
          rw [Nat.cast_sub (by omega), Nat.cast_one]
          linarith
        linarith
      calc ‖(∑ n ∈ Finset.Icc 1 (Nat.floor x'), (χ (n : ZMod q) : ℂ)) -
            ∑ n ∈ Finset.Icc 1 (Nat.ceil x - 1), (χ (n : ZMod q) : ℂ)‖
          ≤ ‖∑ n ∈ Finset.Icc 1 (Nat.floor x'), (χ (n : ZMod q) : ℂ)‖ +
            ‖∑ n ∈ Finset.Icc 1 (Nat.ceil x - 1), (χ (n : ZMod q) : ℂ)‖ := norm_sub_le _ _
        _ ≤ 400 * x ^ ((63 : ℝ) / 64) + 400 * x ^ ((63 : ℝ) / 64) := by
            exact add_le_add (hprefix_bd (Nat.floor x') (by omega) hN1)
              (hprefix_bd (Nat.ceil x - 1) (by omega) hN2)
        _ = 800 * x ^ ((63 : ℝ) / 64) := by ring
  have hfinal : 800 * x ^ ((63 : ℝ) / 64) < x ^ (1 - eVal) := by
    have hlog800 : Real.log 800 < 7 := by
      have h1 : (800 : ℝ) < Real.exp 7 := by
        have he1 := Real.exp_one_gt_d9
        have h7 : Real.exp 7 = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h7]
        have : (2.7 : ℝ) ^ 7 < Real.exp 1 ^ 7 :=
          pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
        linarith [show (800 : ℝ) < (2.7 : ℝ) ^ 7 by norm_num]
      have := Real.log_lt_log (by norm_num) h1
      rwa [Real.log_exp] at this
    have hlhs : 800 * x ^ ((63 : ℝ) / 64) = Real.exp (Real.log 800 + (63 / 64) * Real.log x) := by
      rw [Real.rpow_def_of_pos hx0, Real.exp_add, Real.exp_log (by norm_num)]; ring_nf
    rw [hlhs, Real.rpow_def_of_pos hx0]
    have hgap : (63 / 64 + 1 / 100 : ℝ) < 1 - eVal := by linarith
    have hmul := mul_lt_mul_of_pos_left hgap hlogx_pos
    exact Real.exp_lt_exp.mpr (by linarith)
  exact lt_of_le_of_lt hsum_bd hfinal

/-! ### Section 5: Final Assembly -/

set_option maxRecDepth 4096 in
theorem kc_radical_iwaniec_of_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0) :
    (by
      classical
      exact
        let rad : ℕ → ℝ := fun q => ((q.primeFactors.prod id : ℕ) : ℝ)
        let γ : ℝ → ℝ := fun v => Real.exp (v * (Real.log (6 * v)) ^ 2)
        let ε : ℝ → ℝ := fun v => 1 / ((3 * v) ^ 2 * Real.log (6 * v))
        ∀ q : ℕ, ∀ [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
          ∀ x x' : ℝ, rad q ^ 100 < x → x < x' → x' < 2 * x →
            1 / 2 ≤ Real.log (3 * (q : ℝ)) / Real.log x →
            ‖∑ n ∈ Finset.Icc (Nat.ceil x) (Nat.floor x'), (χ (n : ZMod q) : ℂ)‖ <
              γ (200 * (Real.log (3 * (q : ℝ)) / Real.log x)) *
                x ^ (1 - ε (600 * (Real.log (3 * (q : ℝ)) / Real.log x)))) := by
  classical
  intro rad γ ε q _ χ hprim x x' hrad hxx' hx'2 hz0
  have hrad_ge1 : (1 : ℝ) ≤ rad q := by
    have hprod : 1 ≤ q.primeFactors.prod id :=
      Finset.one_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).one_le
    dsimp [rad]
    exact_mod_cast hprod
  have hx1 : (1 : ℝ) < x := by
    have hpow : (1 : ℝ) ≤ rad q ^ 100 := one_le_pow₀ hrad_ge1
    linarith
  have hx0 : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
  set u : ℝ := Real.log (3 * (q : ℝ)) / Real.log x
  have hu : 1 / 2 ≤ u := hz0
  have htriv : ‖∑ n ∈ Finset.Icc (Nat.ceil x) (Nat.floor x'), (χ (n : ZMod q) : ℂ)‖ < 2 * x := by
    by_cases hemp : Nat.floor x' < Nat.ceil x
    · have hIcc : Finset.Icc (Nat.ceil x) (Nat.floor x') = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hIcc]; simp; linarith
    · have hle : Nat.ceil x ≤ Nat.floor x' := not_lt.mp hemp
      calc ‖∑ n ∈ Finset.Icc (Nat.ceil x) (Nat.floor x'), (χ (n : ZMod q) : ℂ)‖
          ≤ ∑ n ∈ Finset.Icc (Nat.ceil x) (Nat.floor x'), ‖(χ (n : ZMod q) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.Icc (Nat.ceil x) (Nat.floor x'), (1 : ℝ) :=
            Finset.sum_le_sum fun n _ => χ.norm_le_one _
        _ = ((Nat.floor x' + 1 - Nat.ceil x : ℕ) : ℝ) := by simp [Nat.card_Icc]
        _ = (Nat.floor x' : ℝ) + 1 - (Nat.ceil x : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
        _ ≤ x' + 1 - x := by
            linarith [Nat.floor_le (by linarith : 0 ≤ x'), Nat.le_ceil x]
        _ < 2 * x := by linarith
  have hlog600 : (6 : ℝ) < Real.log (6 * (200 * u)) := by
    have he6 : Real.exp 6 < 600 := by
      have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h6]
      have hpow : (Real.exp 1) ^ 6 < (2.72 : ℝ) ^ 6 :=
        pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)
      linarith [show (2.72 : ℝ) ^ 6 < 600 by norm_num]
    have h600 : (600 : ℝ) ≤ 6 * (200 * u) := by linarith
    have := Real.log_lt_log (Real.exp_pos 6) (lt_of_lt_of_le he6 h600)
    rwa [Real.log_exp] at this
  have hlog3600 : (6 : ℝ) < Real.log (6 * (600 * u)) := by
    refine lt_of_lt_of_le hlog600 (Real.log_le_log (by linarith) (by linarith))
  have hε_pos : 0 < ε (600 * u) := by
    dsimp [ε]
    have h1 : 0 < (3 * (600 * u)) ^ 2 := by positivity
    have h2 : 0 < Real.log (6 * (600 * u)) := by linarith
    positivity
  have hε_small : ε (600 * u) < 1 / 1000000 := by
    dsimp [ε]
    have h1 : (900 : ℝ) ≤ 3 * (600 * u) := by linarith
    have h1sq : (900 : ℝ) ^ 2 ≤ (3 * (600 * u)) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
    have h2 : (4860000 : ℝ) < (3 * (600 * u)) ^ 2 * Real.log (6 * (600 * u)) := by
      have h3 : (900 : ℝ) ^ 2 * 6 < (3 * (600 * u)) ^ 2 * Real.log (6 * (600 * u)) :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_left hlog3600 (by norm_num))
          (mul_le_mul_of_nonneg_right h1sq (by linarith))
      linarith
    rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  by_cases hcase :
      Real.log 2 + ε (600 * u) * Real.log x ≤ 200 * u * (Real.log (6 * (200 * u))) ^ 2
  · have hrhs_ge : 2 * x ≤ γ (200 * u) * x ^ (1 - ε (600 * u)) := by
      dsimp [γ]
      rw [Real.rpow_def_of_pos hx0, ← Real.exp_add]
      have h2x : 2 * x = Real.exp (Real.log 2 + Real.log x) := by
        rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log hx0]
      rw [h2x]
      exact Real.exp_le_exp.mpr (by linarith)
    exact lt_of_lt_of_le htriv hrhs_ge
  · have hmain : 200 * u * (Real.log (6 * (200 * u))) ^ 2 <
        Real.log 2 + ε (600 * u) * Real.log x := not_le.mp hcase
    have hlog2_lt : Real.log 2 < 1 := by
      have := Real.log_lt_log (by norm_num : (0 : ℝ) < 2)
        (lt_trans (by norm_num : (2 : ℝ) < 2.7182818283) Real.exp_one_gt_d9)
      rwa [Real.log_exp] at this
    have hsq6 : (36 : ℝ) < (Real.log (6 * (200 * u))) ^ 2 := by
      have := pow_lt_pow_left₀ hlog600 (by norm_num) (by norm_num : (2 : ℕ) ≠ 0)
      linarith
    have hbig_lhs : 100 * u * (Real.log (6 * (200 * u))) ^ 2 < ε (600 * u) * Real.log x := by
      have h100 : (100 : ℝ) ≤ 200 * u := by linarith
      have h3 : (100 : ℝ) * 36 < (200 * u) * (Real.log (6 * (200 * u))) ^ 2 :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_left hsq6 (by norm_num))
          (mul_le_mul_of_nonneg_right h100 (by linarith))
      linarith
    have hlogx_gt_u3 : 60000000000 * u ^ 3 < Real.log x := by
      dsimp [ε] at hbig_lhs
      have hden_pos : 0 < (3 * (600 * u)) ^ 2 * Real.log (6 * (600 * u)) :=
        mul_pos (by positivity) (by linarith)
      rw [one_div_mul_eq_div, lt_div_iff₀ hden_pos] at hbig_lhs
      have hcube : (216 : ℝ) < (Real.log (6 * (200 * u))) ^ 2 * Real.log (6 * (600 * u)) := by
        have h3 : (36 : ℝ) * 6 < (Real.log (6 * (200 * u))) ^ 2 * Real.log (6 * (600 * u)) :=
          lt_of_lt_of_le (mul_lt_mul_of_pos_left hlog3600 (by norm_num))
            (mul_le_mul_of_nonneg_right hsq6.le (by linarith))
        linarith
      have hmul : 100 * u * (3 * (600 * u)) ^ 2 * 216 <
          100 * u * (Real.log (6 * (200 * u))) ^ 2 * ((3 * (600 * u)) ^ 2 * Real.log (6 * (600 * u))) := by
        have hu_pos : 0 < 100 * u * (3 * (600 * u)) ^ 2 := by positivity
        have h1 := mul_lt_mul_of_pos_left hcube hu_pos
        linarith
      have hnum : 60000000000 * u ^ 3 ≤ 100 * u * (3 * (600 * u)) ^ 2 * 216 := by
        have hident : 100 * u * (3 * (600 * u)) ^ 2 * 216 = 69984000000 * u ^ 3 := by ring
        have hu3_nn : 0 ≤ u ^ 3 := by positivity
        linarith
      linarith
    have hlogx_huge : 7000000000 < Real.log x := by
      have hu3 : (1 / 8 : ℝ) ≤ u ^ 3 := by
        have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hu 3
        linarith
      linarith
    have he2_gt4 : (4 : ℝ) < Real.exp 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h2 : (2 : ℝ) ^ 2 < Real.exp 1 ^ 2 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at h2
      norm_num at h2
      exact h2
    have hq_gt1 : 1 < q := by
      by_contra hle
      have hq1 : q = 1 := by
        have := Nat.pos_of_ne_zero (NeZero.ne q)
        omega
      have hlog3 : Real.log (3 * (q : ℝ)) = Real.log 3 := by rw [hq1]; norm_num
      have h3lt : Real.log 3 < 2 := by
        have := Real.log_lt_log (by norm_num) (by linarith : (3 : ℝ) < Real.exp 2)
        rwa [Real.log_exp] at this
      have hprod : (1 / 2) * Real.log x ≤ Real.log (3 * (q : ℝ)) := by
        have h1 : u * Real.log x = Real.log (3 * (q : ℝ)) := div_mul_cancel₀ _ hlogx_pos.ne'
        have h2 := mul_le_mul_of_nonneg_right hu hlogx_pos.le
        linarith
      linarith
    have hχ : χ ≠ 1 := by
      rintro rfl
      rw [DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hprim
      omega
    have hGRH_chi : ∀ s : ℂ, 1 / 2 < s.re → χ.LFunction s ≠ 0 :=
      fun s hs => hGRH q χ s hs (Or.inl hχ)
    have hu_le : u ≤ (Real.log x) ^ ((1 : ℝ) / 3) / 3000 := by
      rw [le_div_iff₀ (by norm_num)]
      have hpow : (u * 3000) ^ (3 : ℕ) ≤ Real.log x := by
        have hident : (u * 3000) ^ (3 : ℕ) = 27000000000 * u ^ 3 := by ring
        have hu3_nn : 0 ≤ u ^ 3 := by positivity
        linarith
      have h1 : (u * 3000) ^ (3 : ℕ) ≤ ((Real.log x) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) := by
        conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le]
        norm_num
        exact hpow
      exact le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0)
        (Real.rpow_nonneg hlogx_pos.le _) h1
    have hlog8q : Real.log (8 * (q : ℝ)) + 2 ≤ (Real.log x) ^ ((4 : ℝ) / 3) / 1000 := by
      have hlog3q : Real.log (3 * (q : ℝ)) = u * Real.log x :=
        (div_mul_cancel₀ _ hlogx_pos.ne').symm
      have h83 : Real.log (8 * (q : ℝ)) ≤ Real.log (3 * (q : ℝ)) + 2 := by
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
        have hle : 8 * (q : ℝ) ≤ (3 * (q : ℝ)) * Real.exp 2 := by
          have h1 := mul_le_mul_of_nonneg_left (by linarith : (3 : ℝ) ≤ Real.exp 2) hqpos.le
          linarith
        calc Real.log (8 * (q : ℝ))
            ≤ Real.log ((3 * (q : ℝ)) * Real.exp 2) := Real.log_le_log (by positivity) hle
          _ = Real.log (3 * (q : ℝ)) + 2 := by
              rw [Real.log_mul (by positivity) (Real.exp_pos 2).ne', Real.log_exp]
      have hpow43 : (Real.log x) ^ ((1 : ℝ) / 3) * Real.log x = (Real.log x) ^ ((4 : ℝ) / 3) := by
        calc (Real.log x) ^ ((1 : ℝ) / 3) * Real.log x
            = (Real.log x) ^ ((1 : ℝ) / 3) * (Real.log x) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (Real.log x) ^ ((1 : ℝ) / 3 + 1) := (Real.rpow_add hlogx_pos _ _).symm
          _ = (Real.log x) ^ ((4 : ℝ) / 3) := by norm_num
      have h1 : Real.log (3 * (q : ℝ)) ≤ (Real.log x) ^ ((4 : ℝ) / 3) / 3000 := by
        rw [hlog3q]
        calc u * Real.log x ≤ ((Real.log x) ^ ((1 : ℝ) / 3) / 3000) * Real.log x :=
              mul_le_mul_of_nonneg_right hu_le hlogx_pos.le
          _ = (Real.log x) ^ ((4 : ℝ) / 3) / 3000 := by rw [div_mul_eq_mul_div, hpow43]
      have h2 : (4 : ℝ) ≤ (Real.log x) ^ ((4 : ℝ) / 3) / 3000 := by
        have : (12000 : ℝ) ≤ (Real.log x) ^ ((4 : ℝ) / 3) := by
          have hle1 : (Real.log x) ^ (1 : ℝ) ≤ (Real.log x) ^ ((4 : ℝ) / 3) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
          rw [Real.rpow_one] at hle1
          linarith
        linarith
      linarith
    have hB_exp : 700 + 45 * (Real.log (8 * (q : ℝ)) + 2) ^ ((3 : ℝ) / 8) ≤ (1 / 64) * Real.log x := by
      have hq1' : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
      have hlog8q_nn : 0 ≤ Real.log (8 * (q : ℝ)) + 2 := by
        have : 0 ≤ Real.log (8 * (q : ℝ)) := Real.log_nonneg (by linarith)
        linarith
      have h1 : (Real.log (8 * (q : ℝ)) + 2) ^ ((3 : ℝ) / 8) ≤
          ((Real.log x) ^ ((4 : ℝ) / 3) / 1000) ^ ((3 : ℝ) / 8) :=
        Real.rpow_le_rpow hlog8q_nn hlog8q (by norm_num)
      have h2 : ((Real.log x) ^ ((4 : ℝ) / 3) / 1000) ^ ((3 : ℝ) / 8) =
          (Real.log x) ^ ((1 : ℝ) / 2) / (1000 : ℝ) ^ ((3 : ℝ) / 8) := by
        rw [Real.div_rpow (Real.rpow_nonneg hlogx_pos.le _) (by norm_num),
          ← Real.rpow_mul hlogx_pos.le]
        norm_num
      have h1000 : (10 : ℝ) ≤ (1000 : ℝ) ^ ((3 : ℝ) / 8) := by
        refine le_of_pow_le_pow_left₀ (by norm_num : (8 : ℕ) ≠ 0)
          (Real.rpow_nonneg (by norm_num) _) ?_
        conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1000)]
        norm_num
      have h3 : (Real.log x) ^ ((1 : ℝ) / 2) / (1000 : ℝ) ^ ((3 : ℝ) / 8) ≤
          (Real.log x) ^ ((1 : ℝ) / 2) / 10 :=
        div_le_div_of_nonneg_left (Real.rpow_nonneg hlogx_pos.le _) (by norm_num) h1000
      have hsqrt_le : (Real.log x) ^ ((1 : ℝ) / 2) ≤ Real.log x / 80000 := by
        rw [le_div_iff₀ (by norm_num)]
        have hsq : ((Real.log x) ^ ((1 : ℝ) / 2) * 80000) ^ (2 : ℕ) ≤ (Real.log x) ^ (2 : ℕ) := by
          have hl : ((Real.log x) ^ ((1 : ℝ) / 2) * 80000) ^ (2 : ℕ) = Real.log x * 6400000000 := by
            rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le]
            norm_num
          rw [hl, sq]
          exact mul_le_mul_of_nonneg_left (by linarith) hlogx_pos.le
        exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) hlogx_pos.le hsq
      linarith
    have hγ_ge1 : (1 : ℝ) ≤ γ (200 * u) := by
      dsimp [γ]
      exact Real.one_le_exp (by positivity)
    have hlt := iwaniec_case2_finish χ hχ hGRH_chi hx1 hxx' hx'2 hlogx_huge hε_small hB_exp
    have hrhs_ge : x ^ (1 - ε (600 * u)) ≤ γ (200 * u) * x ^ (1 - ε (600 * u)) :=
      le_mul_of_one_le_left (Real.rpow_nonneg hx0.le _) hγ_ge1
    exact lt_of_lt_of_le hlt hrhs_ge

end KcRadicalIwaniecProof

end

theorem Conjectures.Goldbach.KcRadicalIwaniecShortCharSums : (by
  classical
  exact
    let rad : ℕ → ℝ := fun q => ((q.primeFactors.prod id : ℕ) : ℝ)
    let γ : ℝ → ℝ := fun v => Real.exp (v * (Real.log (6 * v)) ^ 2)
    let ε : ℝ → ℝ := fun v => 1 / ((3 * v) ^ 2 * Real.log (6 * v))
    ∀ q : ℕ, ∀ [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ x x' : ℝ, rad q ^ 100 < x → x < x' → x' < 2 * x →
        1 / 2 ≤ Real.log (3 * (q : ℝ)) / Real.log x →
        ‖∑ n ∈ Finset.Icc (Nat.ceil x) (Nat.floor x'), (χ (n : ZMod q) : ℂ)‖ <
          γ (200 * (Real.log (3 * (q : ℝ)) / Real.log x)) *
            x ^ (1 - ε (600 * (Real.log (3 * (q : ℝ)) / Real.log x)))) := by
  exact KcRadicalIwaniecProof.kc_radical_iwaniec_of_grh
    (fun N _ χ s hs h => LFunction_ne_zero_of_half_lt_re N χ s hs h)
