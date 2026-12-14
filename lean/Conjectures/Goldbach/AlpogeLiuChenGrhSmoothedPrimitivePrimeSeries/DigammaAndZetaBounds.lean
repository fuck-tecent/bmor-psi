import Mathlib

/-!
# Digamma and Logarithmic-Derivative Bounds for `Re s > 1`

1. Complex digamma real-part upper bound `digamma_re_le` for `1/2 ≤ z.re`,
   adapted from `GBLinnikDigammaUpper`, `GBLinnikWeilDigammaEuler`, and
   `GBLinnikWeilDigammaSharp` (Apache-2.0).
2. Elementary upper bound on `∑' n, Λ(n) / n^s0` and `Re(L'/L(s0 + i t, χ))` for `s0 > 1`:
   `Re(L'/L(s0 + i t, χ)) ≤ 1 / (s0 - 1) + 2 * (s0 - 1) / (Real.exp 1 * s0)`.
-/

noncomputable section

namespace Conjectures.Goldbach.AlcSmoothedPrimeSeries

open Complex Real Filter Set MeasureTheory Finset
open scoped Topology BigOperators

/-! ### Part 1: Euler limit and sharp upper bound for `Re(digamma z)` when `1/2 ≤ z.re` -/

private def gammaEulerKernel (n : ℕ) (x : ℝ) : ℝ :=
  (Ioc (0 : ℝ) (n : ℝ)).indicator (fun t => (1 - t / n) ^ n) x

private lemma gammaEulerKernel_measurable (n : ℕ) : Measurable (gammaEulerKernel n) := by
  unfold gammaEulerKernel
  exact (by fun_prop : Measurable (fun t : ℝ => (1 - t / n) ^ n)).indicator measurableSet_Ioc

private lemma gammaEulerKernel_nonneg_le (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 ≤ gammaEulerKernel n x ∧ gammaEulerKernel n x ≤ Real.exp (-x) := by
  by_cases hxn : x ≤ (n : ℝ)
  · rw [gammaEulerKernel, indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, hxn⟩)]
    exact ⟨pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ hxn (by positivity))) _,
      Real.one_sub_div_pow_le_exp_neg hxn⟩
  · rw [gammaEulerKernel, indicator_of_notMem (notMem_Ioc_of_gt (lt_of_not_ge hxn))]
    exact ⟨le_rfl, (Real.exp_pos _).le⟩

private lemma tendsto_gammaEulerKernel {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n => gammaEulerKernel n x) atTop (𝓝 (Real.exp (-x))) := by
  apply (Real.tendsto_one_add_div_pow_exp (-x)).congr'
  filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
  rw [Nat.ceil_le] at hn
  rw [gammaEulerKernel, indicator_of_mem (Set.mem_Ioc.mpr ⟨hx, hn⟩), neg_div, sub_eq_add_neg]

private lemma integrable_gammaEuler_integrand {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    IntegrableOn (fun x : ℝ => (gammaEulerKernel n x : ℂ) * (x : ℂ) ^ (z - 1)) (Ioi 0) := by
  have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (z - 1)) (Ioi 0) := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    exact (continuousAt_cpow_const (ofReal_mem_slitPlane.mpr hx)).comp continuous_ofReal.continuousAt
  refine (Real.GammaIntegral_convergent hz).mono' ?_ ?_
  · exact (continuous_ofReal.measurable.comp (gammaEulerKernel_measurable n)).aestronglyMeasurable.mul
      (hcont.aestronglyMeasurable measurableSet_Ioi)
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hk := gammaEulerKernel_nonneg_le n hx
    rw [norm_mul, Complex.norm_of_nonneg hk.1, norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re]
    exact mul_le_mul_of_nonneg_right hk.2 (Real.rpow_nonneg hx.le _)

private lemma gammaSeq_eq_kernelIntegral {z : ℂ} (hz : 0 < z.re) {n : ℕ} (hn : n ≠ 0) :
    Complex.GammaSeq z n = ∫ x in Ioi (0 : ℝ), (gammaEulerKernel n x : ℂ) * (x : ℂ) ^ (z - 1) := by
  rw [Complex.GammaSeq_eq_approx_Gamma_integral hz hn, intervalIntegral.integral_of_le (Nat.cast_nonneg _)]
  have he : (fun x : ℝ => (gammaEulerKernel n x : ℂ) * (x : ℂ) ^ (z - 1)) =
      (Ioc (0 : ℝ) (n : ℝ)).indicator (fun x => (((1 - x / n) ^ n : ℝ) : ℂ) * (x : ℂ) ^ (z - 1)) := by
    funext x
    by_cases hx : x ∈ Ioc (0 : ℝ) (n : ℝ) <;> simp [gammaEulerKernel, hx]
  rw [he, integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self]

private lemma tendstoUniformlyOn_gammaSeq_re_band {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    TendstoUniformlyOn (fun n z => Complex.GammaSeq z n) Complex.Gamma atTop {z | a ≤ z.re ∧ z.re ≤ b} := by
  let W (x : ℝ) := x ^ (a - 1) + x ^ (b - 1)
  let D (n : ℕ) (x : ℝ) := |Real.exp (-x) - gammaEulerKernel n x| * W x
  let B (x : ℝ) := Real.exp (-x) * W x
  let ν := volume.restrict (Ioi (0 : ℝ))
  have hB : Integrable B ν := by
    have he : B = (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) +
        (fun x : ℝ => Real.exp (-x) * x ^ (b - 1)) := by
      funext x; simp only [B, W, Pi.add_apply, mul_add]
    rw [he]
    exact (Real.GammaIntegral_convergent ha).add (Real.GammaIntegral_convergent hb)
  have hW : Measurable W := by unfold W; fun_prop
  have hDm (n : ℕ) : AEStronglyMeasurable (D n) ν := by
    have hE : Measurable (fun x : ℝ => Real.exp (-x) - gammaEulerKernel n x) :=
      (by fun_prop : Measurable (fun x : ℝ => Real.exp (-x))).sub (gammaEulerKernel_measurable n)
    exact ((continuous_abs.measurable.comp hE).mul hW).aestronglyMeasurable
  have hDb (n : ℕ) : ∀ᵐ x ∂ν, ‖D n x‖ ≤ B x := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hk := gammaEulerKernel_nonneg_le n hx
    have hW₀ : 0 ≤ W x := add_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _)
    dsimp only [D]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) hW₀),
      abs_of_nonneg (sub_nonneg.mpr hk.2)]
    exact mul_le_mul_of_nonneg_right (sub_le_self _ hk.1) hW₀
  have hD (n : ℕ) : Integrable (D n) ν := hB.mono' (hDm n) (hDb n)
  have hlim : Tendsto (fun n => ∫ x, D n x ∂ν) atTop (𝓝 (0 : ℝ)) := by
    have ht : ∀ᵐ x ∂ν, Tendsto (fun n => D n x) atTop (𝓝 ((0 : ℝ → ℝ) x)) := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      have hc : Tendsto (fun _ : ℕ => Real.exp (-x)) atTop (𝓝 (Real.exp (-x))) := tendsto_const_nhds
      simpa only [D, Pi.zero_apply, sub_self, abs_zero, zero_mul] using
        ((hc.sub (tendsto_gammaEulerKernel hx)).abs).mul_const (W x)
    simpa only [Pi.zero_apply, integral_zero] using
      tendsto_integral_of_dominated_convergence B hDm hB hDb ht
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.mp hlim).2 _ hε, eventually_ne_atTop 0] with n hlt hn z hz
  obtain ⟨haz, hzb⟩ := hz
  have hz₀ : 0 < z.re := ha.trans_le haz
  rw [dist_eq_norm, Complex.Gamma_eq_integral hz₀, Complex.GammaIntegral, gammaSeq_eq_kernelIntegral hz₀ hn,
    ← integral_sub (Complex.GammaIntegral_convergent hz₀) (integrable_gammaEuler_integrand hz₀ n)]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le (hD n) ?_) hlt
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with x hx
  have hpow : x ^ (z.re - 1) ≤ W x := by
    rcases le_total x 1 with hx₁ | hx₁
    · exact (Real.rpow_le_rpow_of_exponent_ge hx hx₁ (by linarith)).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hx.le _))
    · exact (Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hx.le _))
  simp only [← sub_mul, ← ofReal_sub, norm_mul, norm_real, Real.norm_eq_abs,
    norm_cpow_eq_rpow_re_of_pos hx, sub_re, one_re, D]
  exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)

private lemma tendsto_euler_digamma {z : ℂ} (hz : 0 < z.re) :
    Tendsto (fun n : ℕ => Complex.log (n : ℂ) -
      ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹) atTop (𝓝 (digamma z)) := by
  have hlu : TendstoLocallyUniformlyOn (fun n w => Complex.GammaSeq w n) Complex.Gamma atTop {w | 0 < w.re} := by
    apply Metric.tendstoLocallyUniformlyOn_iff.mpr
    intro ε hε w hw
    have hw₀ : 0 < w.re := hw
    let t : Set ℂ := {v | w.re / 2 ≤ v.re ∧ v.re ≤ w.re + 1}
    have ht₁ : ∀ᶠ v in 𝓝 w, w.re / 2 < v.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by dsimp; linarith)
    have ht₂ : ∀ᶠ v in 𝓝 w, v.re < w.re + 1 :=
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by dsimp; linarith)
    have ht : t ∈ 𝓝 w := by
      filter_upwards [ht₁, ht₂] with v h₁ h₂
      exact ⟨h₁.le, h₂.le⟩
    exact ⟨t, nhdsWithin_le_nhds ht,
      Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_gammaSeq_re_band
        (by positivity : 0 < w.re / 2) (by positivity : 0 < w.re + 1)) ε hε⟩
  have hne : ∀ (w : ℂ), 0 < w.re → ∀ j : ℕ, w + (j : ℂ) ≠ 0 := by
    intro w hw j h
    have hre := congrArg Complex.re h
    simp only [add_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hd : ∀ᶠ n : ℕ in atTop, DifferentiableOn ℂ (fun w => Complex.GammaSeq w n) {w | 0 < w.re} := by
    filter_upwards [eventually_ne_atTop 0] with n hn w hw
    have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    refine (((differentiableAt_id.const_cpow (.inl hn₀)).mul_const _).div ?_ ?_).differentiableWithinAt
    · exact .fun_finsetProd fun j _ => differentiableAt_id.add_const (j : ℂ)
    · exact Finset.prod_ne_zero_iff.mpr fun j _ => hne w hw j
  have ht := Complex.logDeriv_tendsto (isOpen_lt continuous_const Complex.continuous_re) hz
    hlu hd (Gamma_ne_zero_of_re_pos hz)
  apply ht.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  let p (w : ℂ) := (n : ℂ) ^ w
  let q (w : ℂ) := ∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))
  have hn₀ : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hpn : p z ≠ 0 := cpow_ne_zero_iff.mpr (.inl hn₀)
  have hpd : HasDerivAt p (p z * Complex.log (n : ℂ)) z := by
    simpa only [p, id_eq, mul_one] using (hasDerivAt_id z).const_cpow (.inl hn₀)
  have hqn : q z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hne z hz j
  have hqd : DifferentiableAt ℂ q z := .fun_finsetProd fun j _ => differentiableAt_id.add_const (j : ℂ)
  have hpl : logDeriv p z = Complex.log (n : ℂ) := by
    rw [logDeriv_apply, hpd.deriv, mul_div_cancel_left₀ _ hpn]
  have hql : logDeriv q z = ∑ j ∈ Finset.range (n + 1), (z + (j : ℂ))⁻¹ := by
    unfold q
    rw [logDeriv_fun_prod (f := fun (j : ℕ) (w : ℂ) => w + (j : ℂ))
      (fun j _ => hne z hz j) (fun j _ => differentiableAt_id.add_const (j : ℂ))]
    apply Finset.sum_congr rfl
    intro j _; simp [logDeriv_apply, one_div]
  change logDeriv (fun w => (p w * (n.factorial : ℂ)) / q w) z = _
  have hf : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [logDeriv_fun_div (f := fun w => p w * (n.factorial : ℂ)) (g := q) z
    (mul_ne_zero hpn hf) hqn (hpd.differentiableAt.mul_const _) hqd,
    logDeriv_mul_const z _ hf, hpl, hql]

private lemma log_le_symm {r : ℝ} (hr : 1 ≤ r) : Real.log r ≤ (r - r⁻¹) / 2 := by
  let f : ℝ → ℝ := fun x => (x - x⁻¹) / 2 - Real.log x
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f ((x - 1) ^ 2 / (2 * x ^ 2)) x := by
    have h := (((hasDerivAt_id x).sub ((hasDerivAt_id x).inv hx.ne')).div_const 2).sub
      (Real.hasDerivAt_log hx.ne')
    refine h.congr_deriv ?_
    simp only [id]; field_simp; ring
  have hm : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x hx => (hd x (by linarith [hx.out])).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (lt_of_lt_of_le zero_lt_one
        (Set.mem_Ici.mp (interior_subset hx)))).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [interior_Ici] at hx
    rw [(hd x (by have hh : (1 : ℝ) < x := hx; linarith)).deriv]
    positivity
  have h := hm (Set.mem_Ici.mpr le_rfl) hr hr
  simpa [f, sub_nonneg] using h

theorem digamma_re_le {z : ℂ} (hx : 1 / 2 ≤ z.re) :
    (Complex.digamma z).re ≤ Real.log (z.re ^ 2 + z.im ^ 2) / 2 := by
  let F : ℕ → ℝ := fun n => Real.log ((z.re + n) ^ 2 + z.im ^ 2) / 2
  let A : ℕ → ℝ := fun n => (z.re + n) / ((z.re + n) ^ 2 + z.im ^ 2)
  let B : ℕ → ℝ := fun n => (1 / 4 - (z.re + n) / 2) / ((z.re + n) ^ 2 + z.im ^ 2)
  have hinc : ∀ n : ℕ, F (n + 1) - F n ≤ A n + B n - B (n + 1) := by
    intro n
    let u := z.re + (n : ℝ)
    let D := u ^ 2 + z.im ^ 2
    let E := (u + 1) ^ 2 + z.im ^ 2
    have hu : 0 < u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hD : 0 < D := by dsimp [D]; positivity
    have hE : 0 < E := by dsimp [E]; positivity
    have hDE : D ≤ E := by dsimp [D, E]; nlinarith
    have h := log_le_symm ((one_le_div hD).mpr hDE)
    rw [Real.log_div hE.ne' hD.ne', inv_div] at h
    have he : (E / D - D / E) / 4 = u / D + (1 / 4 - u / 2) / D - (1 / 4 - (u + 1) / 2) / E := by
      field_simp; dsimp [D, E]; ring
    dsimp only [F, A, B]
    push_cast
    rw [← add_assoc z.re (n : ℝ) 1]
    change Real.log E / 2 - Real.log D / 2 ≤ u / D + (1 / 4 - u / 2) / D - (1 / 4 - (u + 1) / 2) / E
    linarith only [h, he]
  have htelF : ∀ n : ℕ, ∑ i ∈ range n, (F (i + 1) - F i) = F n - F 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  have htelB : ∀ n : ℕ, ∑ j ∈ range n, (A j + B j - B (j + 1)) = (∑ j ∈ range n, A j) + B 0 - B n := by
    intro n; induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, sum_range_succ, ih]; ring
  have hL := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_euler_digamma (z := z) (by linarith))
  apply le_of_tendsto hL
  filter_upwards [eventually_ne_atTop 0] with n hn
  change (Complex.log (n : ℂ) - ∑ j ∈ range (n + 1), (z + (j : ℂ))⁻¹).re ≤ _
  rw [Complex.sub_re, Complex.log_re, Complex.norm_natCast, Complex.re_sum]
  have he (j : ℕ) : ((z + (j : ℂ))⁻¹).re = A j := by
    rw [Complex.inv_re, Complex.normSq_apply]; simp [A, pow_two]
  simp_rw [he]
  have h := sum_le_sum (s := range n) (fun j _ => hinc j)
  rw [htelF, htelB] at h
  have hB₀ : B 0 ≤ 0 := by
    dsimp only [B]; apply div_nonpos_of_nonpos_of_nonneg _ (by positivity); push_cast; linarith
  have hBₙ : 0 ≤ B n + A n := by
    dsimp only [B, A]; rw [← add_div]; apply div_nonneg _ (by positivity)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hF : Real.log (n : ℝ) ≤ F n := by
    have hp := pow_le_pow_left₀ hn₀.le (show (n : ℝ) ≤ z.re + n by linarith) 2
    have hl := Real.log_le_log (sq_pos_of_pos hn₀)
      (show (n : ℝ) ^ 2 ≤ (z.re + n) ^ 2 + z.im ^ 2 by nlinarith only [hp, sq_nonneg z.im])
    rw [Real.log_pow] at hl; dsimp only [F]; norm_num at hl; linarith
  have hF0 : F 0 = Real.log (z.re ^ 2 + z.im ^ 2) / 2 := by simp [F]
  rw [sum_range_succ]
  linarith only [h, hB₀, hBₙ, hF, hF0]

theorem digamma_shift_bound {s0 t aχ : ℝ} (hs0 : 1 < s0) (ha0 : 0 ≤ aχ) (ha1 : aχ ≤ 1) :
    let z : ℂ := (((s0 + aχ) / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I
    (deriv Complex.Gamma z / Complex.Gamma z).re - Real.log Real.pi ≤
      Real.log ((s0 + 1) / (2 * Real.pi)) + 1 / (3 * s0 ^ 2) +
        Real.log (1 + |t| / (s0 + 1)) := by
  intro z
  have hzre : z.re = (s0 + aχ) / 2 := by simp [z]
  have hzim : z.im = t / 2 := by simp [z]
  have hdig : (deriv Complex.Gamma z / Complex.Gamma z).re ≤
      Real.log (z.re ^ 2 + z.im ^ 2) / 2 := by
    have h1 := digamma_re_le (z := z) (by rw [hzre]; linarith)
    simpa [Complex.digamma_def, logDeriv_apply] using h1
  have hsq_pos : 0 < z.re ^ 2 + z.im ^ 2 := by rw [hzre]; positivity
  have hsq_le : z.re ^ 2 + z.im ^ 2 ≤ ((s0 + 1 + |t|) / 2) ^ 2 := by
    rw [hzre, hzim]
    have h1 : (s0 + aχ) ^ 2 ≤ (s0 + 1) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    have h3 : 0 ≤ (s0 + 1) * |t| := mul_nonneg (by linarith) (abs_nonneg t)
    nlinarith only [h1, h2, h3]
  have hlog1 : Real.log (z.re ^ 2 + z.im ^ 2) / 2 ≤ Real.log ((s0 + 1 + |t|) / 2) := by
    have h := Real.log_le_log hsq_pos hsq_le
    rw [Real.log_pow] at h
    push_cast at h
    linarith only [h]
  have hsplit : Real.log ((s0 + 1 + |t|) / 2) - Real.log Real.pi =
      Real.log ((s0 + 1) / (2 * Real.pi)) + Real.log (1 + |t| / (s0 + 1)) := by
    have h1 : 0 < s0 + 1 := by linarith
    have h2 : 0 < 1 + |t| / (s0 + 1) := by positivity
    have h3 : (s0 + 1 + |t|) / 2 / Real.pi =
        ((s0 + 1) / (2 * Real.pi)) * (1 + |t| / (s0 + 1)) := by
      field_simp [h1.ne', Real.pi_ne_zero]
    rw [← Real.log_div (by positivity) Real.pi_ne_zero, h3,
      Real.log_mul (by positivity) h2.ne']
  have hslack : 0 ≤ 1 / (3 * s0 ^ 2) := by positivity
  linarith only [hdig, hlog1, hsplit, hslack]

/-! ### Part 2: Elementary upper bound `Re(L'/L(s0 + i t, χ)) ≤ U` for `s0 > 1` -/

private lemma integral_log_mul_rpow_le {s0 : ℝ} (hs0 : 1 < s0) {N : ℝ} (hN : 1 ≤ N) :
    ∫ t in (1 : ℝ)..N, Real.log t * t ^ (-s0) ≤ 1 / (s0 - 1) ^ 2 := by
  let F : ℝ → ℝ := fun t => -t ^ (1 - s0) * (Real.log t / (s0 - 1) + 1 / (s0 - 1) ^ 2)
  have hsm1 : s0 - 1 ≠ 0 := by linarith
  have hderiv : ∀ t ∈ uIcc (1 : ℝ) N, HasDerivAt F (Real.log t * t ^ (-s0)) t := by
    intro t ht
    rw [uIcc_of_le hN] at ht
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have hd1 : HasDerivAt (fun x : ℝ => -(x ^ (1 - s0))) (-((1 - s0) * t ^ ((1 - s0) - 1))) t :=
      (Real.hasDerivAt_rpow_const (p := 1 - s0) (Or.inl htpos.ne')).neg
    have hd2 : HasDerivAt (fun x : ℝ => Real.log x / (s0 - 1) + 1 / (s0 - 1) ^ 2)
        (t⁻¹ / (s0 - 1)) t := by
      simpa using ((Real.hasDerivAt_log htpos.ne').div_const (s0 - 1)).add_const (1 / (s0 - 1) ^ 2)
    have hmul := hd1.mul hd2
    refine hmul.congr_deriv ?_
    have hexp1 : (1 - s0) - 1 = -s0 := by ring
    have hexp2 : t ^ (1 - s0) * t⁻¹ = t ^ (-s0) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add htpos, show (1 - s0) + -1 = -s0 by ring]
    rw [hexp1]
    calc -((1 - s0) * t ^ (-s0)) * (Real.log t / (s0 - 1) + 1 / (s0 - 1) ^ 2) +
          -(t ^ (1 - s0)) * (t⁻¹ / (s0 - 1))
        = (s0 - 1) * t ^ (-s0) * (Real.log t / (s0 - 1) + 1 / (s0 - 1) ^ 2) -
          (t ^ (1 - s0) * t⁻¹) / (s0 - 1) := by ring
      _ = (s0 - 1) * t ^ (-s0) * (Real.log t / (s0 - 1) + 1 / (s0 - 1) ^ 2) -
          t ^ (-s0) / (s0 - 1) := by rw [hexp2]
      _ = Real.log t * t ^ (-s0) := by field_simp [hsm1]; ring
  have hcont : ContinuousOn (fun t : ℝ => Real.log t * t ^ (-s0)) (uIcc 1 N) := by
    rw [uIcc_of_le hN]
    refine ContinuousOn.mul ?_ ?_
    · exact Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1)
    · exact ContinuousOn.rpow_const continuousOn_id fun t ht =>
        Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one ht.1))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  have hFN : F N ≤ 0 := by
    dsimp only [F]
    have h1 : 0 ≤ N ^ (1 - s0) := Real.rpow_nonneg (by linarith) _
    have h2 : 0 ≤ Real.log N / (s0 - 1) + 1 / (s0 - 1) ^ 2 := by
      have : 0 ≤ Real.log N := Real.log_nonneg hN
      have : 0 < s0 - 1 := by linarith
      positivity
    nlinarith only [h1, h2]
  have hF1 : F 1 = -(1 / (s0 - 1) ^ 2) := by
    simp [F]
  linarith only [hFN, hF1]

private lemma sum_log_div_rpow_le {s0 : ℝ} (hs0 : 1 < s0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / (n : ℝ) ^ s0 ≤
      1 / (s0 - 1) ^ 2 + 2 / (Real.exp 1 * s0) := by
  let g : ℝ → ℝ := fun t => Real.log t * t ^ (-s0)
  have hs0pos : 0 < s0 := by linarith
  have hg_eq : ∀ n : ℕ, 1 ≤ n → Real.log (n : ℝ) / (n : ℝ) ^ s0 = g (n : ℝ) := by
    intro n hn
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    dsimp only [g]; rw [Real.rpow_neg hnpos.le, div_eq_mul_inv]
  have hg_nn : ∀ t : ℝ, 1 ≤ t → 0 ≤ g t := fun t ht =>
    mul_nonneg (Real.log_nonneg ht) (Real.rpow_nonneg (by linarith) _)
  let tStar : ℝ := Real.exp (1 / s0)
  have htStar_gt1 : 1 < tStar := Real.one_lt_exp_iff.mpr (by positivity)
  have hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g ((1 - s0 * Real.log t) * t ^ (-s0 - 1)) t := by
    intro t ht
    have hd1 := Real.hasDerivAt_log ht.ne'
    have hd2 := Real.hasDerivAt_rpow_const (x := t) (p := -s0) (Or.inl ht.ne')
    have hmul := hd1.mul hd2
    refine hmul.congr_deriv ?_
    have hexp : t⁻¹ * t ^ (-s0) = t ^ (-s0 - 1) := by
      rw [← Real.rpow_neg_one t, ← Real.rpow_add ht]; congr 1; ring
    calc t⁻¹ * t ^ (-s0) + Real.log t * (-s0 * t ^ (-s0 - 1))
        = t ^ (-s0 - 1) + Real.log t * (-s0 * t ^ (-s0 - 1)) := by rw [hexp]
      _ = (1 - s0 * Real.log t) * t ^ (-s0 - 1) := by ring
  have hg_mono : MonotoneOn g (Set.Icc 1 tStar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 tStar) ?_ ?_ ?_
    · intro t ht; exact (hg_deriv t (by linarith [ht.1])).continuousAt.continuousWithinAt
    · intro t ht; exact (hg_deriv t (by linarith [(interior_subset ht).1])).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hg_deriv t (by linarith [ht'.1])).deriv]
      have hlog : Real.log t ≤ 1 / s0 := by
        have := Real.log_le_log (by linarith [ht'.1]) ht'.2
        rwa [Real.log_exp] at this
      have hmul : s0 * Real.log t ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog hs0pos.le
        rwa [mul_one_div_cancel hs0pos.ne'] at this
      exact mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith [ht'.1]) _)
  have hg_anti : AntitoneOn g (Set.Ici tStar) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici tStar) ?_ ?_ ?_
    · intro t ht; exact (hg_deriv t (by linarith [ht.out])).continuousAt.continuousWithinAt
    · intro t ht; exact (hg_deriv t (by linarith [(interior_subset ht).out])).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' := interior_subset ht
      rw [(hg_deriv t (by linarith [ht'.out])).deriv]
      have hlog : 1 / s0 ≤ Real.log t := by
        have := Real.log_le_log (by linarith) ht'.out
        rwa [Real.log_exp] at this
      have hmul : 1 ≤ s0 * Real.log t := by
        have := mul_le_mul_of_nonneg_left hlog hs0pos.le
        rwa [mul_one_div_cancel hs0pos.ne'] at this
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (by linarith [ht'.out]) _)
  have hg_max : ∀ t : ℝ, 1 ≤ t → g t ≤ 1 / (Real.exp 1 * s0) := by
    intro t ht
    have hval : g tStar = 1 / (Real.exp 1 * s0) := by
      dsimp only [g, tStar]
      rw [Real.log_exp, ← Real.exp_mul, show (1 / s0) * (-s0) = -1 by field_simp [hs0pos.ne'],
        Real.exp_neg]
      field_simp [hs0pos.ne', (Real.exp_pos 1).ne']
    rw [← hval]
    rcases le_total t tStar with h | h
    · exact hg_mono ⟨ht, h⟩ ⟨htStar_gt1.le, le_rfl⟩ h
    · exact hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  have hg_int : ∀ a b : ℝ, 1 ≤ a → a ≤ b → IntervalIntegrable g volume a b := by
    intro a b ha hab
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact ContinuousOn.mul
      (Real.continuousOn_log.mono fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one (ha.trans ht.1)))
      (ContinuousOn.rpow_const continuousOn_id fun t ht =>
        Or.inl (ne_of_gt (lt_of_lt_of_le zero_lt_one (ha.trans ht.1))))
  let M : ℕ := ⌊tStar⌋₊
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr htStar_gt1.le
  have hMle : (M : ℝ) ≤ tStar := Nat.floor_le (by linarith)
  have hltM1 : tStar < (M : ℝ) + 1 := Nat.lt_floor_add_one tStar
  have hsum_eq : ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) / (n : ℝ) ^ s0 =
      ∑ n ∈ Finset.Icc 1 N, g (n : ℝ) :=
    Finset.sum_congr rfl fun n hn => hg_eq n (Finset.mem_Icc.mp hn).1
  rw [hsum_eq]
  -- Split Icc 1 N into left (≤ M - 1), middle ({M, M+1}), right (≥ M + 2)
  let Lset := (Finset.Icc 1 N).filter (fun n => n + 1 ≤ M)
  let Mset := (Finset.Icc 1 N).filter (fun n => n = M ∨ n = M + 1)
  let Rset := (Finset.Icc 1 N).filter (fun n => M + 2 ≤ n)
  have hsplit : ∑ n ∈ Finset.Icc 1 N, g (n : ℝ) ≤
      (∑ n ∈ Lset, g (n : ℝ)) + (∑ n ∈ Mset, g (n : ℝ)) + (∑ n ∈ Rset, g (n : ℝ)) := by
    have hdisj1 : Disjoint Lset (Mset ∪ Rset) := Finset.disjoint_left.mpr fun n h1 h2 => by
      simp only [Lset, Mset, Rset, Finset.mem_filter, Finset.mem_union] at h1 h2; omega
    have hdisj2 : Disjoint Mset Rset := Finset.disjoint_left.mpr fun n h1 h2 => by
      simp only [Mset, Rset, Finset.mem_filter] at h1 h2; omega
    have hunion : Finset.Icc 1 N = Lset ∪ (Mset ∪ Rset) := by
      ext n
      simp only [Lset, Mset, Rset, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hn
        by_cases h1 : n + 1 ≤ M
        · exact Or.inl ⟨hn, h1⟩
        · by_cases h2 : n = M ∨ n = M + 1
          · exact Or.inr (Or.inl ⟨hn, h2⟩)
          · exact Or.inr (Or.inr ⟨hn, by omega⟩)
      · rintro (h | h | h) <;> exact h.1
    rw [hunion, Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    linarith
  -- Bound Mset by 2 / (e * s0)
  have hM_bd : ∑ n ∈ Mset, g (n : ℝ) ≤ 2 / (Real.exp 1 * s0) := by
    have hsub : Mset ⊆ {M, M + 1} := by
      intro n hn; simp only [Mset, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hn ⊢; exact hn.2
    calc ∑ n ∈ Mset, g (n : ℝ)
        ≤ ∑ n ∈ Mset, (1 / (Real.exp 1 * s0)) :=
          Finset.sum_le_sum fun n hn => hg_max _ (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1)
      _ = (Mset.card : ℝ) * (1 / (Real.exp 1 * s0)) := by simp
      _ ≤ 2 * (1 / (Real.exp 1 * s0)) := by
          have hcard : Mset.card ≤ 2 := (Finset.card_le_card hsub).trans (Finset.card_le_two)
          have hcardR : (Mset.card : ℝ) ≤ 2 := by exact_mod_cast hcard
          exact mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = 2 / (Real.exp 1 * s0) := by ring
  -- Bound Lset by ∫_1^M g
  have hL_bd : ∑ n ∈ Lset, g (n : ℝ) ≤ ∫ t in (1 : ℝ)..(M : ℝ), g t := by
    have hsub : Lset ⊆ Finset.Ico 1 M := by
      intro n hn
      simp only [Lset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hn ⊢; omega
    have hle1 : ∑ n ∈ Lset, g (n : ℝ) ≤ ∑ n ∈ Finset.Ico 1 M, g (n : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ =>
        hg_nn _ (by exact_mod_cast (Finset.mem_Ico.mp hn).1)
    have hle2 : ∑ n ∈ Finset.Ico 1 M, g (n : ℝ) ≤ ∑ n ∈ Finset.Ico 1 M, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), g t := by
      refine Finset.sum_le_sum fun n hn => ?_
      have h1n : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hnM : n + 1 ≤ M := (Finset.mem_Ico.mp hn).2
      have hlen : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      have hle_int := intervalIntegral.integral_mono_on (a := (n : ℝ)) (b := ((n + 1 : ℕ) : ℝ))
        (by push_cast; linarith) intervalIntegrable_const
        (hg_int _ _ (by exact_mod_cast h1n) (by push_cast; linarith))
        (fun t ht => hg_mono ⟨by exact_mod_cast h1n, by
          have : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : n ≤ M)
          linarith⟩ ⟨by linarith [ht.1, (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast h1n)], by
          have : ((n + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnM
          linarith [ht.2]⟩ ht.1)
      simpa [intervalIntegral.integral_const, hlen] using hle_int
    have hsum_int : ∑ n ∈ Finset.Ico 1 M, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), g t =
        ∫ t in (1 : ℝ)..(M : ℝ), g t := by
      have h := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ => (k : ℝ))
        (f := g) (μ := volume) hM1
        (fun k hk => hg_int _ _ (by exact_mod_cast hk.1) (by push_cast; linarith))
      simpa using h
    linarith only [hle1, hle2, hsum_int]
  -- Bound Rset by ∫_(M+1)^(max (M+1) N) g
  have hR_bd : ∑ n ∈ Rset, g (n : ℝ) ≤ ∫ t in ((M + 1 : ℕ) : ℝ)..((max (M + 1) N : ℕ) : ℝ), g t := by
    by_cases hNM : N < M + 2
    · have hemp : Rset = ∅ := by
        ext n; simp only [Rset, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [hemp, Finset.sum_empty]
      exact intervalIntegral.integral_nonneg (by exact_mod_cast Nat.le_max_left (M + 1) N)
        (fun t ht => hg_nn t (le_trans (by exact_mod_cast (by omega : 1 ≤ M + 1)) ht.1))
    · push_neg at hNM
      have hmax : max (M + 1) N = N := max_eq_right (by omega)
      rw [hmax]
      have hsub : Rset ⊆ Finset.Ico (M + 2) (N + 1) := by
        intro n hn; simp only [Rset, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hn ⊢; omega
      have hle1 : ∑ n ∈ Rset, g (n : ℝ) ≤ ∑ n ∈ Finset.Ico (M + 2) (N + 1), g (n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ =>
          hg_nn _ (by exact_mod_cast (by have := (Finset.mem_Ico.mp hn).1; omega : 1 ≤ n))
      have hle2 : ∑ n ∈ Finset.Ico (M + 2) (N + 1), g (n : ℝ) ≤
          ∑ n ∈ Finset.Ico (M + 2) (N + 1), ∫ t in (((n - 1 : ℕ) : ℝ))..(n : ℝ), g t := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnM : M + 2 ≤ n := (Finset.mem_Ico.mp hn).1
        have hlen : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
          have : (n - 1 : ℕ) + 1 = n := by omega
          have h1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
          linarith
        have h1 : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
        have ht1 : tStar ≤ ((n - 1 : ℕ) : ℝ) := by
          have : (M : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ n - 1)
          linarith
        have hle_int := intervalIntegral.integral_mono_on (a := ((n - 1 : ℕ) : ℝ)) (b := (n : ℝ))
          (by linarith) intervalIntegrable_const (hg_int _ _ h1 (by linarith))
          (fun t ht => hg_anti (Set.mem_Ici.mpr (ht1.trans ht.1))
            (Set.mem_Ici.mpr (ht1.trans (ht.1.trans ht.2))) ht.2)
        simpa [intervalIntegral.integral_const, hlen] using hle_int
      have hshift : ∑ n ∈ Finset.Ico (M + 2) (N + 1), ∫ t in (((n - 1 : ℕ) : ℝ))..(n : ℝ), g t =
          ∑ k ∈ Finset.Ico (M + 1) N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t := by
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Ico] at hn ⊢; omega
        · intro a ha b hb h; simp only [Finset.mem_Ico] at ha hb; omega
        · intro k hk; refine ⟨k + 1, ?_, by omega⟩; simp only [Finset.mem_Ico] at hk ⊢; omega
        · intro n hn; simp only [Finset.mem_Ico] at hn
          have : n - 1 + 1 = n := by omega
          rw [this]
      have hsum_int : ∑ k ∈ Finset.Ico (M + 1) N, ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), g t =
          ∫ t in ((M + 1 : ℕ) : ℝ)..(N : ℝ), g t :=
        intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ => (k : ℝ))
          (f := g) (μ := volume) (by omega : M + 1 ≤ N)
          (fun k hk => hg_int _ _ (by exact_mod_cast (by have := hk.1; omega : 1 ≤ k))
            (by push_cast; linarith))
      linarith only [hle1, hle2, hshift, hsum_int]
  -- Combine ∫_1^M + ∫_(M+1)^(max (M+1) N) ≤ ∫_1^(max (M+1) N) ≤ 1/(s0-1)^2
  let Kmax : ℕ := max (M + 1) N
  have hM_le_K : (M : ℝ) ≤ (Kmax : ℝ) := by exact_mod_cast (by omega : M ≤ Kmax)
  have hM1_le_K : ((M + 1 : ℕ) : ℝ) ≤ (Kmax : ℝ) := by exact_mod_cast (Nat.le_max_left (M + 1) N)
  have h1_le_M : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have h1_le_M1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ M + 1)
  have hmid_nn : 0 ≤ ∫ t in (M : ℝ)..((M + 1 : ℕ) : ℝ), g t :=
    intervalIntegral.integral_nonneg (by push_cast; linarith) (fun t ht => hg_nn t (h1_le_M.trans ht.1))
  have hcomb1 := intervalIntegral.integral_add_adjacent_intervals
    (hg_int 1 M le_rfl h1_le_M) (hg_int M (M + 1 : ℕ) h1_le_M (by push_cast; linarith))
  have hcomb2 := intervalIntegral.integral_add_adjacent_intervals
    (hg_int 1 (M + 1 : ℕ) le_rfl h1_le_M1) (hg_int (M + 1 : ℕ) Kmax h1_le_M1 hM1_le_K)
  have htot := integral_log_mul_rpow_le hs0 (N := (Kmax : ℝ)) (h1_le_M.trans hM_le_K)
  linarith only [hsplit, hM_bd, hL_bd, hR_bd, hmid_nn, hcomb1, hcomb2, htot]

private lemma inv_sub_one_le_sum_rpow {s0 : ℝ} (hs0 : 1 < s0) :
    1 / (s0 - 1) ≤ ∑' k : ℕ, (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ s0) := by
  have hsum : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ s0) := by
    have h := Real.summable_one_div_nat_rpow.mpr hs0
    refine h.congr fun k => ?_
    rcases eq_or_ne k 0 with rfl | hk
    · simp [show s0 ≠ 0 by linarith]
    · simp [hk]
  have hle_N : ∀ N : ℕ, 1 ≤ N →
      (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - s0)) / (s0 - 1) ≤
        ∑' k : ℕ, (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ s0) := by
    intro N hN
    have hint_eq : ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), t ^ (-s0) =
        (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - s0)) / (s0 - 1) := by
      have h1 := integral_rpow (a := (1 : ℝ)) (b := ((N + 1 : ℕ) : ℝ)) (r := -s0)
        (Or.inr ⟨by linarith, fun h => by
          rw [Set.uIcc_of_le (by exact_mod_cast (by omega : 1 ≤ N + 1))] at h
          linarith [h.1]⟩)
      rw [h1, Real.one_rpow]
      have hne : (1 - s0 : ℝ) ≠ 0 := by linarith
      have hne' : (s0 - 1 : ℝ) ≠ 0 := by linarith
      rw [show -s0 + 1 = 1 - s0 by ring]
      field_simp [hne, hne']; ring
    have hpart : ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), t ^ (-s0) ≤
        ∑ k ∈ Finset.Ico 1 (N + 1), 1 / (k : ℝ) ^ s0 := by
      have hcont : ∀ k ∈ Finset.Ico 1 (N + 1),
          IntervalIntegrable (fun t : ℝ => t ^ (-s0)) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
        intro k hk
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by push_cast; linarith)]
        exact ContinuousOn.rpow_const continuousOn_id fun t ht =>
          Or.inl (ne_of_gt (lt_of_lt_of_le (by exact_mod_cast (Finset.mem_Ico.mp hk).1 : (0 : ℝ) < k) ht.1))
      have hadj := intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k : ℕ => (k : ℝ))
        (f := fun t : ℝ => t ^ (-s0)) (μ := volume) (by omega : 1 ≤ N + 1)
        (fun k hk => hcont k (Finset.mem_Ico.mpr hk))
      simp only [Nat.cast_one] at hadj
      rw [← hadj]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hlen : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
      have hle := intervalIntegral.integral_mono_on (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
        (by push_cast; linarith) (hcont k hk) intervalIntegrable_const
        (fun t ht => Real.rpow_le_rpow_of_nonpos hkpos ht.1 (by linarith))
      rw [intervalIntegral.integral_const, hlen, one_smul, Real.rpow_neg hkpos.le, ← one_div] at hle
      exact hle
    have hfin : ∑ k ∈ Finset.Ico 1 (N + 1), (1 / (k : ℝ) ^ s0) ≤
        ∑' k : ℕ, (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ s0) := by
      have heq : ∑ k ∈ Finset.Ico 1 (N + 1), (1 / (k : ℝ) ^ s0) =
          ∑ k ∈ Finset.Ico 1 (N + 1), (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ s0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk0 : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
        simp [hk0]
      rw [heq]
      exact hsum.sum_le_tsum _ fun k _ => by split_ifs <;> positivity
    linarith only [hint_eq, hpart, hfin]
  have htend : Tendsto (fun N : ℕ => (1 - ((N + 1 : ℕ) : ℝ) ^ (1 - s0)) / (s0 - 1))
      atTop (𝓝 (1 / (s0 - 1))) := by
    have hpow : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (1 - s0)) atTop (𝓝 0) := by
      have h1 := tendsto_rpow_neg_atTop (show 0 < s0 - 1 by linarith)
      have h2 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
      simpa [Function.comp_def, show -(s0 - 1) = 1 - s0 by ring] using h1.comp h2
    have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div_const (s0 - 1)
    simpa [sub_zero] using hsub
  exact le_of_tendsto htend (by filter_upwards [eventually_ge_atTop 1] with N hN; exact hle_N N hN)

theorem tsum_vonMangoldt_div_rpow_le {s0 : ℝ} (hs0 : 1 < s0) :
    Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s0) ∧
    ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s0 ≤
      1 / (s0 - 1) + 2 * (s0 - 1) / (Real.exp 1 * s0) := by
  have hs0pos : 0 < s0 := by linarith
  have hsumZ : Summable (fun k : ℕ => if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ s0) := by
    have h := Real.summable_one_div_nat_rpow.mpr hs0
    refine h.congr fun k => ?_
    by_cases hk : k = 0 <;> simp [hk, hs0pos.ne']
  have hsumA : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s0) := by
    have hC := ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (s0 : ℂ)) (by simp [hs0])
    have hN := hC.norm
    refine hN.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.ofReal_re]
  refine ⟨hsumA, ?_⟩
  let A : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s0
  let Z : ℝ := ∑' k : ℕ, (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ s0)
  have hAZ_le : A * Z ≤ 1 / (s0 - 1) ^ 2 + 2 / (Real.exp 1 * s0) := by
    have htA : Tendsto (fun N : ℕ => ∑ d ∈ Finset.Icc 1 N,
        ArithmeticFunction.vonMangoldt d / (d : ℝ) ^ s0) atTop (𝓝 A) := by
      have h := hsumA.hasSum.tendsto_sum_nat
      refine (h.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
      dsimp only [Function.comp_def]
      have heq : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [heq, Finset.sum_insert (by simp)]
      simp
    have htZ : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ s0)
        atTop (𝓝 Z) := by
      have h := hsumZ.hasSum.tendsto_sum_nat
      refine (h.comp (tendsto_add_atTop_nat 1)).congr fun N => ?_
      dsimp only [Function.comp_def]
      have heq : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [heq, Finset.sum_insert (by simp)]
      simp only [ite_true, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [hk0]
    apply le_of_tendsto (htA.mul htZ)
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [Finset.sum_mul_sum]
    -- Reindex (d, k) ∈ Icc 1 N × Icc 1 N by n = d * k ∈ Icc 1 (N * N)
    let f : ℕ × ℕ → ℝ := fun p =>
      (ArithmeticFunction.vonMangoldt p.1 / (p.1 : ℝ) ^ s0) * (1 / (p.2 : ℝ) ^ s0)
    have hf_eq : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N,
        f p = ArithmeticFunction.vonMangoldt p.1 / ((p.1 * p.2 : ℕ) : ℝ) ^ s0 := by
      intro p hp
      dsimp only [f]
      rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
    have hprod_le : ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, f p ≤
        ∑ n ∈ Finset.Icc 1 (N * N), Real.log (n : ℝ) / (n : ℝ) ^ s0 := by
      rw [Finset.sum_congr rfl hf_eq]
      have hmaps : ∀ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, p.1 * p.2 ∈ Finset.Icc 1 (N * N) := by
        intro p hp
        rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
        rw [Finset.mem_Icc]
        exact ⟨Nat.mul_pos hp.1.1 hp.2.1, Nat.mul_le_mul hp.1.2 hp.2.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_le_sum fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [← ArithmeticFunction.vonMangoldt_sum (n := n), Finset.sum_div]
      let F := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 = n)
      have heq_n : ∑ p ∈ F, ArithmeticFunction.vonMangoldt p.1 / ((p.1 * p.2 : ℕ) : ℝ) ^ s0 =
          ∑ p ∈ F, ArithmeticFunction.vonMangoldt p.1 / (n : ℝ) ^ s0 :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      have hinj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
        intro p hp q hq heq
        have hp' := Finset.mem_filter.mp hp
        have hq' := Finset.mem_filter.mp hq
        have hp1 : 0 < p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).1).1
        have hmul : p.1 * p.2 = p.1 * q.2 := by rw [hp'.2, ← hq'.2, heq]
        exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1 hmul)
      have hsub : F.image Prod.fst ⊆ n.divisors := by
        intro d hd
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
        have hp' := Finset.mem_filter.mp hp
        exact Nat.mem_divisors.mpr ⟨⟨p.2, hp'.2.symm⟩, by omega⟩
      rw [heq_n, ← Finset.sum_image (f := fun d => ArithmeticFunction.vonMangoldt d / (n : ℝ) ^ s0) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
        div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hprod_eq : ∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
        ArithmeticFunction.vonMangoldt i / (i : ℝ) ^ s0 * (1 / (j : ℝ) ^ s0) =
        ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, f p := (Finset.sum_product' _ _ _).symm
    rw [hprod_eq]
    exact hprod_le.trans (sum_log_div_rpow_le hs0 (N * N))
  have hZ_ge : 1 / (s0 - 1) ≤ Z := inv_sub_one_le_sum_rpow hs0
  have hA_nn : 0 ≤ A := tsum_nonneg fun n =>
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h1 : A * (1 / (s0 - 1)) ≤ A * Z := mul_le_mul_of_nonneg_left hZ_ge hA_nn
  have h2 : A * (1 / (s0 - 1)) ≤ 1 / (s0 - 1) ^ 2 + 2 / (Real.exp 1 * s0) := h1.trans hAZ_le
  have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ s0 - 1 by linarith)
  have hsm1 : s0 - 1 ≠ 0 := by linarith
  have hlhs : A * (1 / (s0 - 1)) * (s0 - 1) = A := by field_simp [hsm1]
  have hrhs : (1 / (s0 - 1) ^ 2 + 2 / (Real.exp 1 * s0)) * (s0 - 1) =
      1 / (s0 - 1) + 2 * (s0 - 1) / (Real.exp 1 * s0) := by
    field_simp [hsm1, hs0pos.ne', (Real.exp_pos 1).ne']
  linarith only [h3, hlhs, hrhs]

theorem re_logDeriv_LFunction_le_U {m : ℕ} [NeZero m] (χ : DirichletCharacter ℂ m)
    {s0 t : ℝ} (hs0 : 1 < s0) :
    let s : ℂ := (s0 : ℂ) + (t : ℂ) * I
    (deriv χ.LFunction s / χ.LFunction s).re ≤
      1 / (s0 - 1) + 2 * (s0 - 1) / (Real.exp 1 * s0) := by
  intro s
  have hsre : (1 : ℝ) < s.re := by simp [s, hs0]
  have hEq : LSeries (fun n : ℕ => χ (n : ZMod m) * (ArithmeticFunction.vonMangoldt n : ℂ)) s =
      -(deriv χ.LFunction s / χ.LFunction s) := by
    rw [χ.deriv_LFunction_eq_deriv_LSeries hsre, χ.LFunction_eq_LSeries hsre, ← neg_div]
    exact χ.LSeries_twist_vonMangoldt_eq hsre
  obtain ⟨hsumR, hbdR⟩ := tsum_vonMangoldt_div_rpow_le hs0
  have hchar : ∀ n : ℕ, ‖χ (n : ZMod m)‖ ≤ 1 := fun n => by
    by_cases hu : IsUnit (n : ZMod m)
    · obtain ⟨u, hu⟩ := hu
      rw [← hu]
      have hpow : (χ (u : ZMod m)) ^ (Fintype.card (ZMod m)ˣ) = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
      have hnorm : ‖χ (u : ZMod m)‖ ^ (Fintype.card (ZMod m)ˣ) = 1 := by
        rw [← norm_pow, hpow, norm_one]
      by_contra hlt
      have : 1 < ‖χ (u : ZMod m)‖ ^ (Fintype.card (ZMod m)ˣ) :=
        one_lt_pow₀ (lt_of_not_ge hlt) Fintype.card_pos.ne'
      linarith
    · rw [MulChar.map_nonunit χ hu, norm_zero]; norm_num
  have hterm : ∀ n : ℕ,
      ‖LSeries.term (fun k : ℕ => χ (k : ZMod m) * (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖ ≤
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ s0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      rw [LSeries.term_of_ne_zero hn, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos hnpos, show s.re = s0 by simp [s]]
      exact div_le_div_of_nonneg_right
        (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (hchar n))
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hsumN : Summable (fun n : ℕ =>
      ‖LSeries.term (fun k : ℕ => χ (k : ZMod m) * (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsumR
  have hnorm : ‖deriv χ.LFunction s / χ.LFunction s‖ ≤
      1 / (s0 - 1) + 2 * (s0 - 1) / (Real.exp 1 * s0) := by
    rw [show ‖deriv χ.LFunction s / χ.LFunction s‖ =
        ‖LSeries (fun k : ℕ => χ (k : ZMod m) * (ArithmeticFunction.vonMangoldt k : ℂ)) s‖ by
      rw [hEq, norm_neg]]
    exact (norm_tsum_le_tsum_norm hsumN).trans ((hsumN.tsum_le_tsum hterm hsumR).trans hbdR)
  exact ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans hnorm

end Conjectures.Goldbach.AlcSmoothedPrimeSeries
