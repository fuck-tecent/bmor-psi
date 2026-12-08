import Conjectures.Goldbach.DualsmaleUnivalentKoebeAndSmaleBounds.Gronwall

namespace DUKSB

open Complex Metric Set Filter MeasureTheory
open scoped Topology Interval ENNReal

/-! ## Section 3: Bieberbach a2 <= 4, Koebe 1/4, Distortion and Growth Bounds (Conjunct 2) -/

lemma bieberbach_dslope_deriv {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0) :
    let q : ℂ → ℂ := dslope f 0
    (∀ z : ℂ, f z = z * q z) ∧ q 0 = deriv f 0 ∧ deriv q 0 = deriv (deriv f) 0 / 2 := by
  intro q
  have hfq : ∀ z : ℂ, f z = z * q z := by
    intro z
    have hs := sub_smul_dslope f 0 z
    rw [sub_zero, hf0, sub_zero, smul_eq_mul] at hs
    exact hs.symm
  have hq0 : q 0 = deriv f 0 := dslope_same f 0
  have hq_an : AnalyticOnNhd ℂ q (ball (0 : ℂ) 1) := hf_an.dslope 0
  have hdf_eq : ∀ z ∈ ball (0 : ℂ) 1, deriv f z = q z + z * deriv q z := by
    intro z hz
    have hd : HasDerivAt (fun u : ℂ => u * q u) ((1 : ℂ) * q z + z * deriv q z) z :=
      (hasDerivAt_id z).mul (hq_an z hz).differentiableAt.hasDerivAt
    have hfun : f = fun u : ℂ => u * q u := funext hfq
    rw [hfun, hd.deriv, one_mul]
  have hev : deriv f =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ => q z + z * deriv q z) :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hdf_eq
  have hdq_an : AnalyticOnNhd ℂ (deriv q) (ball (0 : ℂ) 1) := hq_an.deriv
  have hd_rhs : HasDerivAt (fun z : ℂ => q z + z * deriv q z)
      (deriv q 0 + ((1 : ℂ) * deriv q 0 + 0 * deriv (deriv q) 0)) 0 := by
    have h1 := (hq_an 0 (mem_ball_self zero_lt_one)).differentiableAt.hasDerivAt
    have h2 := (hasDerivAt_id (0 : ℂ)).mul
      (hdq_an 0 (mem_ball_self zero_lt_one)).differentiableAt.hasDerivAt
    exact h1.add h2
  have hdd : deriv (deriv f) 0 = 2 * deriv q 0 := by
    rw [(hd_rhs.congr_of_eventuallyEq hev).deriv]
    ring
  refine ⟨hfq, hq0, ?_⟩
  rw [hdd]
  ring

lemma bieberbach_a2_le_four {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hf_inj : Set.InjOn f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1) :
    ‖deriv (deriv f) 0‖ ≤ 4 := by
  obtain ⟨hfq, hq0, hdq0⟩ := bieberbach_dslope_deriv hf_an hf0
  let q : ℂ → ℂ := dslope f 0
  have hq_an : AnalyticOnNhd ℂ q (ball (0 : ℂ) 1) := hf_an.dslope 0
  have hq0' : q 0 = 1 := by dsimp only [q]; rw [hq0, hf'0]
  have hq_ne : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0 := by
    intro z hz hqz
    by_cases hz0 : z = 0
    · rw [hz0, hq0'] at hqz; exact one_ne_zero hqz
    · dsimp only [q] at hqz
      have hfz : f z = f 0 := by rw [hfq z, hqz, mul_zero, hf0]
      exact hz0 (hf_inj hz (mem_ball_self zero_lt_one) hfz)
  obtain ⟨L, hL_cont, hL0, hL_exp⟩ :=
    lift_exists_convex Complex.isCoveringMapOn_exp (convex_ball (0 : ℂ) 1) isOpen_ball
      hq_an.continuousOn (fun z hz => Set.mem_compl_singleton_iff.mpr (hq_ne z hz))
      (mem_ball_self zero_lt_one) (by rw [hq0', Complex.exp_zero])
  have hL_an : AnalyticOnNhd ℂ L (ball (0 : ℂ) 1) :=
    analyticOnNhd_of_continuousOn_comp_eq isOpen_ball (fun z _ => analyticAt_id.cexp)
      hq_an hL_cont (fun _ _ => Set.mem_univ _) hL_exp
      (fun z _ => by
        rw [show Complex.exp ∘ id = Complex.exp from rfl, Complex.deriv_exp]
        exact Complex.exp_ne_zero _)
  have hdL0 : deriv L 0 = deriv (deriv f) 0 / 2 := by
    have hev : (fun z : ℂ => Complex.exp (L z)) =ᶠ[𝓝 (0 : ℂ)] q :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hL_exp
    have hd_comp : HasDerivAt (fun z : ℂ => Complex.exp (L z))
        (Complex.exp (L 0) * deriv L 0) 0 :=
      (hL_an 0 (mem_ball_self zero_lt_one)).differentiableAt.hasDerivAt.cexp
    have hderiv_eq : Complex.exp (L 0) * deriv L 0 = deriv q 0 :=
      ((hd_comp.congr_of_eventuallyEq hev.symm).deriv).symm
    rw [hL0, Complex.exp_zero, one_mul] at hderiv_eq
    rw [hderiv_eq, hdq0]
  let s : ℂ → ℂ := fun z => Complex.exp (L z / 2)
  have hs_an : AnalyticOnNhd ℂ s (ball (0 : ℂ) 1) := fun z hz =>
    ((hL_an z hz).div analyticAt_const (by norm_num)).cexp
  have hs0 : s 0 = 1 := by simp [s, hL0]
  have hs_sq : ∀ z ∈ ball (0 : ℂ) 1, (s z) ^ 2 = q z := by
    intro z hz
    dsimp [s]
    rw [← Complex.exp_nat_mul]
    push_cast
    rw [show (2 : ℂ) * (L z / 2) = L z by ring]
    exact hL_exp z hz
  let h : ℂ → ℂ := fun z => z * s (z ^ 2)
  have hzsq_ball : ∀ z ∈ ball (0 : ℂ) 1, z ^ 2 ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_pow]
    nlinarith [norm_nonneg z]
  have hsq_eq : ∀ z ∈ ball (0 : ℂ) 1, (h z) ^ 2 = f (z ^ 2) := by
    intro z hz
    dsimp [h]
    rw [mul_pow, hs_sq (z ^ 2) (hzsq_ball z hz), hfq (z ^ 2)]
  have hodd : ∀ z : ℂ, h (-z) = -h z := by
    intro z
    simp [h]
  have hh_inj : Set.InjOn h (ball (0 : ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ hheq
    have hfeq : f (z₁ ^ 2) = f (z₂ ^ 2) := by
      rw [← hsq_eq z₁ hz₁, ← hsq_eq z₂ hz₂, hheq]
    have hsq := hf_inj (hzsq_ball z₁ hz₁) (hzsq_ball z₂ hz₂) hfeq
    have hfac : (z₁ - z₂) * (z₁ + z₂) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exact sub_eq_zero.mp hsub
    · have hz₂_eq : z₂ = -z₁ := eq_neg_of_add_eq_zero_right hadd
      rw [hz₂_eq, hodd z₁] at hheq
      have hh0 : h z₁ = 0 := by
        have h2 : (2 : ℂ) * h z₁ = 0 := by linear_combination hheq
        exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
      dsimp [h, s] at hh0
      rcases mul_eq_zero.mp hh0 with rfl | hexp
      · simp [hz₂_eq]
      · exact absurd hexp (Complex.exp_ne_zero _)
  let Ψ : ℂ → ℂ := fun z => Complex.exp (-(L (z ^ 2) / 2))
  have hLsq_an : AnalyticOnNhd ℂ (fun w : ℂ => L (w ^ 2)) (ball (0 : ℂ) 1) :=
    hL_an.comp (fun _ _ => by fun_prop) fun w hw => hzsq_ball w hw
  have hΨ_an : AnalyticOnNhd ℂ Ψ (ball (0 : ℂ) 1) := fun z hz =>
    ((hLsq_an z hz).div analyticAt_const (by norm_num)).neg.cexp
  have hΨ_eq : ∀ z : ℂ, Ψ z = (s (z ^ 2))⁻¹ := by
    intro z; simp [Ψ, s, Complex.exp_neg]
  have hΨ0 : Ψ 0 = 1 := by simp [Ψ, hL0]
  have hdΨ_formula : ∀ z ∈ ball (0 : ℂ) 1,
      deriv Ψ z = (Ψ z * deriv L (z ^ 2)) * (-z) := by
    intro z hz
    have hLz : HasDerivAt (fun w : ℂ => L (w ^ 2)) (deriv L (z ^ 2) * (2 * z)) z := by
      have hp : HasDerivAt (fun w : ℂ => w ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
      have hL_d := (hL_an (z ^ 2) (hzsq_ball z hz)).differentiableAt.hasDerivAt
      exact hL_d.comp z hp
    have hu : HasDerivAt (fun w : ℂ => -(L (w ^ 2) / 2)) (-z * deriv L (z ^ 2)) z := by
      convert (hLz.div_const 2).neg using 1
      ring
    rw [show Ψ = fun w : ℂ => Complex.exp (-(L (w ^ 2) / 2)) from rfl, hu.cexp.deriv]
    dsimp [Ψ]
    ring
  have hddΨ0 : deriv (deriv Ψ) 0 = -deriv (deriv f) 0 / 2 := by
    have hev : deriv Ψ =ᶠ[𝓝 (0 : ℂ)] (fun z : ℂ => (Ψ z * deriv L (z ^ 2)) * (-z)) :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hdΨ_formula
    have hdLsq_an : AnalyticOnNhd ℂ (fun w : ℂ => deriv L (w ^ 2)) (ball (0 : ℂ) 1) :=
      hL_an.deriv.comp (fun _ _ => by fun_prop) fun w hw => hzsq_ball w hw
    have hL2_an : AnalyticOnNhd ℂ (fun z : ℂ => Ψ z * deriv L (z ^ 2)) (ball (0 : ℂ) 1) := fun z hz =>
      (hΨ_an z hz).mul (hdLsq_an z hz)
    have hd1 := (hL2_an 0 (mem_ball_self zero_lt_one)).differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (fun z : ℂ => -z) (-1) 0 := (hasDerivAt_id 0).neg
    have hprod := hd1.mul hd2
    rw [(hprod.congr_of_eventuallyEq hev).deriv]
    simp only [sq, hΨ0, one_mul, mul_neg, mul_one, mul_zero]
    rw [hdL0]
    ring
  let c : ℕ → ℂ := fun n => (Nat.factorial n : ℂ)⁻¹ * iteratedDeriv n Ψ 0
  let b : ℕ → ℂ := fun k => c (k + 1)
  have hc0 : c 0 = 1 := by simp [c, hΨ0]
  have hc2 : c 2 = -deriv (deriv f) 0 / 4 := by
    have h2 : iteratedDeriv 2 Ψ 0 = deriv (deriv Ψ) 0 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    simp only [c, Nat.factorial_two, Nat.cast_ofNat, h2, hddΨ0]
    ring
  have hΨ_hasSum : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ => c n * z ^ n) (Ψ z) := by
    intro z hz
    have hs := Complex.hasSum_taylorSeries_on_ball hΨ_an.differentiableOn hz
    refine hs.congr_fun fun n => ?_
    simp only [c, sub_zero, smul_eq_mul]
    ring
  have hb_sum : ∀ z ∈ ball (0 : ℂ) 1, Summable (fun k : ℕ => b k * z ^ k) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      refine summable_of_ne_finset_zero (s := {0}) fun k hk => ?_
      have hk0 : k ≠ 0 := by simpa using hk
      simp [hk0]
    · have htail : HasSum (fun k : ℕ => c (k + 1) * z ^ (k + 1)) (Ψ z - 1) := by
        have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ => c n * z ^ n) 1).mpr (hΨ_hasSum z hz)
        simpa [Finset.sum_range_one, hc0] using h1
      have hdiv := htail.mul_left z⁻¹
      have heq : (fun k : ℕ => z⁻¹ * (c (k + 1) * z ^ (k + 1))) = fun k : ℕ => b k * z ^ k := by
        ext k
        dsimp [b]
        rw [pow_succ']
        calc z⁻¹ * (c (k + 1) * (z * z ^ k)) = (z⁻¹ * z) * (c (k + 1) * z ^ k) := by ring
          _ = c (k + 1) * z ^ k := by rw [inv_mul_cancel₀ hz0, one_mul]
      rw [heq] at hdiv
      exact hdiv.summable
  have hg_eq : ∀ z ∈ ball (0 : ℂ) 1 \ {0},
      z⁻¹ + ∑' k : ℕ, b k * z ^ k = (h z)⁻¹ := by
    intro z hz
    have hz0 : z ≠ 0 := hz.2
    have htail : HasSum (fun k : ℕ => c (k + 1) * z ^ (k + 1)) (Ψ z - 1) := by
      have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ => c n * z ^ n) 1).mpr (hΨ_hasSum z hz.1)
      simpa [Finset.sum_range_one, hc0] using h1
    have hdiv := htail.mul_left z⁻¹
    have heq : (fun k : ℕ => z⁻¹ * (c (k + 1) * z ^ (k + 1))) = fun k : ℕ => b k * z ^ k := by
      ext k
      dsimp [b]
      rw [pow_succ']
      calc z⁻¹ * (c (k + 1) * (z * z ^ k)) = (z⁻¹ * z) * (c (k + 1) * z ^ k) := by ring
        _ = c (k + 1) * z ^ k := by rw [inv_mul_cancel₀ hz0, one_mul]
    rw [heq] at hdiv
    rw [hdiv.tsum_eq]
    dsimp [h]
    rw [mul_inv]
    calc z⁻¹ + z⁻¹ * (Ψ z - 1) = z⁻¹ * Ψ z := by ring
      _ = z⁻¹ * (s (z ^ 2))⁻¹ := by rw [hΨ_eq z]
  have hg_inj : Set.InjOn (fun z : ℂ => z⁻¹ + ∑' k : ℕ, b k * z ^ k) (ball (0 : ℂ) 1 \ {0}) := by
    intro z₁ hz₁ z₂ hz₂ hgeq
    dsimp only at hgeq
    rw [hg_eq z₁ hz₁, hg_eq z₂ hz₂] at hgeq
    exact hh_inj hz₁.1 hz₂.1 (inv_inj.mp hgeq)
  obtain ⟨hsum_g, hle1⟩ := gronwall_area_theorem b hb_sum hg_inj
  have hterm0 : ‖b 1‖ ^ 2 ≤ 1 := by
    have hle_sum : ∑ k ∈ Finset.range 1, ((k + 1 : ℕ) : ℝ) * ‖b (k + 1)‖ ^ 2 ≤ 1 :=
      (hsum_g.sum_le_tsum (Finset.range 1) (fun k _ => by positivity)).trans hle1
    simpa [Finset.sum_range_one] using hle_sum
  have hb1 : b 1 = c 2 := rfl
  rw [hb1, hc2, norm_div, norm_neg, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_cast,
    Complex.norm_real, Real.norm_of_nonneg (by norm_num)] at hterm0
  have hnorm_sq : ‖deriv (deriv f) 0‖ ^ 2 ≤ 4 ^ 2 := by
    have hdiv_sq : (‖deriv (deriv f) 0‖ / 4) ^ 2 ≤ 1 := hterm0
    linarith [show (‖deriv (deriv f) 0‖ / 4) ^ 2 = ‖deriv (deriv f) 0‖ ^ 2 / 16 by ring]
  nlinarith [norm_nonneg (deriv (deriv f) 0)]

lemma koebe_quarter {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hf_inj : Set.InjOn f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1) :
    ball (0 : ℂ) ((1 : ℝ) / 4) ⊆ f '' ball (0 : ℂ) 1 := by
  intro w hw
  by_contra hw_not
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hw_not ⟨0, mem_ball_self zero_lt_one, hf0⟩
  let fw : ℂ → ℂ := fun z => w * f z / (w - f z)
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, w - f z ≠ 0 := by
    intro z hz h0
    exact hw_not ⟨z, hz, (sub_eq_zero.mp h0).symm⟩
  have hfw_an : AnalyticOnNhd ℂ fw (ball (0 : ℂ) 1) := fun z hz =>
    (analyticAt_const.mul (hf_an z hz)).div (analyticAt_const.sub (hf_an z hz)) (hden_ne z hz)
  have hfw_inj : Set.InjOn fw (ball (0 : ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hd1 := hden_ne z₁ hz₁
    have hd2 := hden_ne z₂ hz₂
    have hcross : w * f z₁ * (w - f z₂) = w * f z₂ * (w - f z₁) := by
      dsimp [fw] at heq
      exact (div_eq_div_iff hd1 hd2).mp heq
    have hw2 : w ^ 2 * (f z₁ - f z₂) = 0 := by linear_combination hcross
    have hfeq : f z₁ = f z₂ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hw2).resolve_left (pow_ne_zero 2 hw0))
    exact hf_inj hz₁ hz₂ hfeq
  have hfw0 : fw 0 = 0 := by simp [fw, hf0]
  have heq_mul : ∀ z ∈ ball (0 : ℂ) 1, fw z * (w - f z) = w * f z := by
    intro z hz
    dsimp [fw]
    exact div_mul_cancel₀ _ (hden_ne z hz)
  have hderiv_rel : ∀ z ∈ ball (0 : ℂ) 1,
      deriv fw z * (w - f z) - fw z * deriv f z = w * deriv f z := by
    intro z hz
    have hd_lhs : HasDerivAt (fun u : ℂ => fw u * (w - f u))
        (deriv fw z * (w - f z) + fw z * (-deriv f z)) z :=
      (hfw_an z hz).differentiableAt.hasDerivAt.mul
        ((hf_an z hz).differentiableAt.hasDerivAt.const_sub w)
    have hd_rhs : HasDerivAt (fun u : ℂ => w * f u) (w * deriv f z) z :=
      (hf_an z hz).differentiableAt.hasDerivAt.const_mul w
    have hev : (fun u : ℂ => fw u * (w - f u)) =ᶠ[𝓝 z] (fun u : ℂ => w * f u) :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hz) heq_mul
    have heq_d := (hd_lhs.congr_of_eventuallyEq hev.symm).deriv
    rw [hd_rhs.deriv] at heq_d
    linear_combination -heq_d
  have hfw'0 : deriv fw 0 = 1 := by
    have h0 := hderiv_rel 0 (mem_ball_self zero_lt_one)
    rw [hf0, hfw0, hf'0, sub_zero, zero_mul, sub_zero, mul_one] at h0
    exact mul_right_cancel₀ hw0 (by linear_combination h0)
  have hfw''0 : deriv (deriv fw) 0 = deriv (deriv f) 0 + 2 / w := by
    have hev : (fun z : ℂ => w * deriv f z) =ᶠ[𝓝 (0 : ℂ)]
        ((deriv fw * fun z : ℂ => w - f z) - fw * deriv f) :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
        fun z hz => (hderiv_rel z hz).symm
    have hb0 := mem_ball_self (x := (0 : ℂ)) zero_lt_one
    have hd_l1 := (hfw_an.deriv 0 hb0).differentiableAt.hasDerivAt.mul
      ((hf_an 0 hb0).differentiableAt.hasDerivAt.const_sub w)
    have hd_l2 := (hfw_an 0 hb0).differentiableAt.hasDerivAt.mul
      (hf_an.deriv 0 hb0).differentiableAt.hasDerivAt
    have hd_r := (hf_an.deriv 0 hb0).differentiableAt.hasDerivAt.const_mul w
    have heq_d := ((hd_l1.sub hd_l2).congr_of_eventuallyEq hev).deriv
    rw [hd_r.deriv] at heq_d
    rw [hf0, hf'0, hfw0, hfw'0, sub_zero, zero_mul] at heq_d
    have hmul_w : deriv (deriv fw) 0 * w = w * deriv (deriv f) 0 + 2 := by
      linear_combination -heq_d
    have hw_mul := congrArg (· * w⁻¹) hmul_w
    rw [mul_assoc, mul_inv_cancel₀ hw0, mul_one, add_mul, mul_comm w (deriv (deriv f) 0),
      mul_assoc, mul_inv_cancel₀ hw0, mul_one, ← div_eq_mul_inv] at hw_mul
    exact hw_mul
  have h1 : ‖deriv (deriv fw) 0‖ ≤ 4 := bieberbach_a2_le_four hfw_an hfw_inj hfw0 hfw'0
  have h2 : ‖deriv (deriv f) 0‖ ≤ 4 := bieberbach_a2_le_four hf_an hf_inj hf0 hf'0
  rw [hfw''0] at h1
  have h2w : ‖2 / w‖ ≤ 8 := by
    have htri := norm_le_add_norm_add (2 / w) (deriv (deriv f) 0)
    rw [add_comm (2 / w) (deriv (deriv f) 0)] at htri
    linarith
  rw [norm_div, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_cast, Complex.norm_real,
    Real.norm_of_nonneg (by norm_num)] at h2w
  have hw_norm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hlt : ‖w‖ < 1 / 4 := mem_ball_zero_iff.mp hw
  have hge : 1 / 4 ≤ ‖w‖ := by
    have h8 : 2 ≤ 8 * ‖w‖ := (div_le_iff₀ hw_norm_pos).mp h2w
    linarith
  linarith

lemma mobius_maps_ball {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    let τ : ℂ → ℂ := fun ζ => (ζ + a) / (1 + star a * ζ)
    (∀ ζ ∈ ball (0 : ℂ) 1, 1 + star a * ζ ≠ 0) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, τ ζ ∈ ball (0 : ℂ) 1) ∧
      Set.InjOn τ (ball (0 : ℂ) 1) ∧
      AnalyticOnNhd ℂ τ (ball (0 : ℂ) 1) ∧
      τ 0 = a := by
  intro τ
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have hden_ne : ∀ ζ ∈ ball (0 : ℂ) 1, 1 + star a * ζ ≠ 0 := by
    intro ζ hζ h0
    have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have heq : ‖star a * ζ‖ = ‖(1 : ℂ)‖ := by
      have : star a * ζ = -(1 : ℂ) := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg]
    rw [norm_mul, norm_star, norm_one] at heq
    have hmul_lt : ‖a‖ * ‖ζ‖ < 1 := by
      calc ‖a‖ * ‖ζ‖ ≤ 1 * ‖ζ‖ := mul_le_mul_of_nonneg_right ha1.le (norm_nonneg ζ)
        _ = ‖ζ‖ := one_mul _
        _ < 1 := hζ1
    linarith
  have ha_sq_lt : ‖a‖ ^ 2 < 1 := by
    rw [sq]
    exact calc ‖a‖ * ‖a‖ ≤ 1 * ‖a‖ := mul_le_mul_of_nonneg_right ha1.le (norm_nonneg a)
      _ = ‖a‖ := one_mul _
      _ < 1 := ha1
  have hmaps : ∀ ζ ∈ ball (0 : ℂ) 1, τ ζ ∈ ball (0 : ℂ) 1 := by
    intro ζ hζ
    have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    have hd := hden_ne ζ hζ
    have hid : (1 + star a * ζ) * star (1 + star a * ζ) - (ζ + a) * star (ζ + a) =
        (1 - a * star a) * (1 - ζ * star ζ) := by
      simp only [Complex.star_def, map_add, map_mul, starRingEnd_self_apply, map_one]
      ring
    have hmul_c : ∀ w : ℂ, w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      intro w
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hid' : (((‖1 + star a * ζ‖ ^ 2 - ‖ζ + a‖ ^ 2 : ℝ) : ℂ)) =
        ((((1 - ‖a‖ ^ 2) * (1 - ‖ζ‖ ^ 2) : ℝ) : ℂ)) := by
      calc (((‖1 + star a * ζ‖ ^ 2 - ‖ζ + a‖ ^ 2 : ℝ) : ℂ))
          = (1 + star a * ζ) * star (1 + star a * ζ) - (ζ + a) * star (ζ + a) := by
            rw [hmul_c (1 + star a * ζ), hmul_c (ζ + a)]; push_cast; rfl
        _ = (1 - a * star a) * (1 - ζ * star ζ) := hid
        _ = ((((1 - ‖a‖ ^ 2) * (1 - ‖ζ‖ ^ 2) : ℝ) : ℂ)) := by
            rw [hmul_c a, hmul_c ζ]; push_cast; rfl
    have hre' : ‖1 + star a * ζ‖ ^ 2 - ‖ζ + a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖ζ‖ ^ 2) :=
      Complex.ofReal_injective hid'
    have hζ_sq_lt : ‖ζ‖ ^ 2 < 1 := by
      rw [sq]
      exact calc ‖ζ‖ * ‖ζ‖ ≤ 1 * ‖ζ‖ := mul_le_mul_of_nonneg_right hζ1.le (norm_nonneg ζ)
        _ = ‖ζ‖ := one_mul _
        _ < 1 := hζ1
    have hpos : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖ζ‖ ^ 2) :=
      mul_pos (sub_pos.mpr ha_sq_lt) (sub_pos.mpr hζ_sq_lt)
    have hlt_sq : ‖ζ + a‖ ^ 2 < ‖1 + star a * ζ‖ ^ 2 := by linarith
    have hlt : ‖ζ + a‖ < ‖1 + star a * ζ‖ := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hlt_sq
    rw [mem_ball_zero_iff, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr hd)).mpr hlt
  have hinj : Set.InjOn τ (ball (0 : ℂ) 1) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    have h1 := hden_ne ζ₁ hζ₁
    have h2 := hden_ne ζ₂ hζ₂
    have hcross : (ζ₁ + a) * (1 + star a * ζ₂) = (ζ₂ + a) * (1 + star a * ζ₁) :=
      (div_eq_div_iff h1 h2).mp heq
    have hfac : (1 - a * star a) * (ζ₁ - ζ₂) = 0 := by
      calc (1 - a * star a) * (ζ₁ - ζ₂)
          = (ζ₁ + a) * (1 + star a * ζ₂) - (ζ₂ + a) * (1 + star a * ζ₁) := by ring
        _ = 0 := sub_eq_zero.mpr hcross
    have h1a_ne : (1 - a * star a) ≠ 0 := by
      intro h0
      have hmul_c : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hre := congrArg Complex.re h0
      rw [hmul_c] at hre
      norm_cast at hre
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h1a_ne)
  have han : AnalyticOnNhd ℂ τ (ball (0 : ℂ) 1) := by
    refine DifferentiableOn.analyticOnNhd (fun ζ hζ => ?_) isOpen_ball
    have hd1 : HasDerivAt (fun w : ℂ => w + a) 1 ζ := (hasDerivAt_id ζ).add_const a
    have hd2 : HasDerivAt (fun w : ℂ => 1 + star a * w) (star a) ζ := by
      have h1 := (hasDerivAt_id ζ).const_mul (star a)
      simpa using h1.const_add 1
    exact (hd1.div hd2 (hden_ne ζ hζ)).differentiableAt.differentiableWithinAt
  have hτ0 : τ 0 = a := by simp [τ]
  exact ⟨hden_ne, hmaps, hinj, han, hτ0⟩

lemma mobius_derivs {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    let τ : ℂ → ℂ := fun ζ => (ζ + a) / (1 + star a * ζ)
    deriv τ 0 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ∧
      deriv (deriv τ) 0 = -2 * star a * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
  intro τ
  obtain ⟨hden_ne, -, -, -, -⟩ := mobius_maps_ball ha
  have hd_eq : ∀ ζ ∈ ball (0 : ℂ) 1,
      deriv τ ζ = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + star a * ζ) ^ 2 := by
    intro ζ hζ
    have hd1 : HasDerivAt (fun w : ℂ => w + a) 1 ζ := (hasDerivAt_id ζ).add_const a
    have hd2 : HasDerivAt (fun w : ℂ => 1 + star a * w) (star a) ζ := by
      have h1 := (hasDerivAt_id ζ).const_mul (star a)
      simpa using h1.const_add 1
    have hdiv := hd1.div hd2 (hden_ne ζ hζ)
    change deriv (fun w : ℂ => (w + a) / (1 + star a * w)) ζ = _
    rw [show (fun w : ℂ => (w + a) / (1 + star a * w)) =
        (fun w : ℂ => w + a) / (fun w : ℂ => 1 + star a * w) from rfl, hdiv.deriv]
    have ha_sq : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc (1 * (1 + star a * ζ) - (ζ + a) * star a) / (1 + star a * ζ) ^ 2
        = (1 - a * star a) / (1 + star a * ζ) ^ 2 := by ring
      _ = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + star a * ζ) ^ 2 := by rw [ha_sq]; push_cast; rfl
  have hd0 : deriv τ 0 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [hd_eq 0 (mem_ball_self zero_lt_one), mul_zero, add_zero, one_pow, div_one]
  have hdd0 : deriv (deriv τ) 0 = -2 * star a * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
    have hev : deriv τ =ᶠ[𝓝 (0 : ℂ)]
        fun ζ : ℂ => ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + star a * ζ) ^ 2 :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hd_eq
    have hlin : HasDerivAt (fun w : ℂ => 1 + star a * w) (star a) 0 := by
      have h1 := (hasDerivAt_id (0 : ℂ)).const_mul (star a)
      simpa using h1.const_add 1
    have hd_sq : HasDerivAt (fun w : ℂ => (1 + star a * w) ^ 2) (2 * (1 + star a * 0) * star a) 0 := by
      convert hlin.pow 2 using 1
      ring
    have hden0 : (1 + star a * 0) ^ 2 ≠ 0 := by norm_num
    have hd_quot := (hasDerivAt_const (0 : ℂ) ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)).div hd_sq hden0
    rw [(hd_quot.congr_of_eventuallyEq hev).deriv]
    simp only [mul_zero, add_zero, one_pow, zero_sub, mul_one, div_one]
    ring
  exact ⟨hd0, hdd0⟩

lemma mobius_distortion_bound {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hf_inj : Set.InjOn f (ball (0 : ℂ) 1)) {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    ‖a * (deriv (deriv f) a / deriv f a) - ((2 * ‖a‖ ^ 2 / (1 - ‖a‖ ^ 2) : ℝ) : ℂ)‖ ≤
      4 * ‖a‖ / (1 - ‖a‖ ^ 2) := by
  obtain ⟨hden_ne, hmaps, hτ_inj, hτ_an, hτ0⟩ := mobius_maps_ball ha
  obtain ⟨hdτ0, hddτ0⟩ := mobius_derivs ha
  let τ : ℂ → ℂ := fun ζ => (ζ + a) / (1 + star a * ζ)
  have ha1 : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
  have h1a_pos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1a_ne : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1a_pos.ne'
  have hdf_ne : deriv f a ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hf_an hf_inj ha
  let c : ℂ := ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * deriv f a
  have hc_ne : c ≠ 0 := mul_ne_zero h1a_ne hdf_ne
  let F : ℂ → ℂ := fun ζ => (f (τ ζ) - f a) / c
  have hfτ_an : AnalyticOnNhd ℂ (fun ζ => f (τ ζ)) (ball (0 : ℂ) 1) :=
    hf_an.comp hτ_an fun ζ hζ => hmaps ζ hζ
  have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) := fun ζ hζ =>
    ((hfτ_an ζ hζ).sub analyticAt_const).div analyticAt_const hc_ne
  have hF_inj : Set.InjOn F (ball (0 : ℂ) 1) := by
    intro ζ₁ hζ₁ ζ₂ hζ₂ heq
    have hf_eq : f (τ ζ₁) = f (τ ζ₂) := by
      dsimp [F] at heq
      have h1 := congrArg (· * c) heq
      rw [div_mul_cancel₀ _ hc_ne, div_mul_cancel₀ _ hc_ne] at h1
      exact sub_left_inj.mp h1
    exact hτ_inj hζ₁ hζ₂ (hf_inj (hmaps ζ₁ hζ₁) (hmaps ζ₂ hζ₂) hf_eq)
  have hτ0' : τ 0 = a := hτ0
  have hdτ0' : deriv τ 0 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := hdτ0
  have hddτ0' : deriv (deriv τ) 0 = -2 * star a * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := hddτ0
  have hF0 : F 0 = 0 := by simp [F, hτ0']
  have hd_fτ : ∀ ζ ∈ ball (0 : ℂ) 1,
      deriv (fun w => f (τ w)) ζ = deriv f (τ ζ) * deriv τ ζ := by
    intro ζ hζ
    have h1 := (hf_an (τ ζ) (hmaps ζ hζ)).differentiableAt.hasDerivAt
    have h2 := (hτ_an ζ hζ).differentiableAt.hasDerivAt
    exact (h1.comp ζ h2).deriv
  have hF_deriv_eq : ∀ ζ ∈ ball (0 : ℂ) 1,
      deriv F ζ = (deriv f (τ ζ) * deriv τ ζ) / c := by
    intro ζ hζ
    have h1 := (hfτ_an ζ hζ).differentiableAt.hasDerivAt
    have hd := (h1.sub_const (f a)).div_const c
    change deriv F ζ = _
    rw [show F = fun w => (f (τ w) - f a) / c from rfl, hd.deriv, hd_fτ ζ hζ]
  have hF'0 : deriv F 0 = 1 := by
    rw [hF_deriv_eq 0 (mem_ball_self zero_lt_one), hτ0', hdτ0']
    dsimp [c]
    field_simp [h1a_ne, hdf_ne]
  have hF''0 : deriv (deriv F) 0 =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (deriv (deriv f) a / deriv f a) - 2 * star a := by
    have hev : deriv F =ᶠ[𝓝 (0 : ℂ)] fun ζ => (deriv f (τ ζ) * deriv τ ζ) / c :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) hF_deriv_eq
    have hdfτ_d : HasDerivAt (fun w : ℂ => deriv f (τ w))
        (deriv (deriv f) a * deriv τ 0) 0 := by
      have h1 := (hf_an.deriv (τ 0) (hmaps 0 (mem_ball_self zero_lt_one))).differentiableAt.hasDerivAt
      have h2 := (hτ_an 0 (mem_ball_self zero_lt_one)).differentiableAt.hasDerivAt
      have hcomp := h1.comp 0 h2
      rw [hτ0'] at hcomp
      exact hcomp
    have hdτ_d : HasDerivAt (deriv τ) (deriv (deriv τ) 0) 0 :=
      (hτ_an.deriv 0 (mem_ball_self zero_lt_one)).differentiableAt.hasDerivAt
    have hnum := hdfτ_d.mul hdτ_d
    have hquot := hnum.div_const c
    rw [(hquot.congr_of_eventuallyEq hev).deriv, hτ0', hdτ0', hddτ0']
    dsimp [c]
    field_simp [h1a_ne, hdf_ne]
    ring
  have hbie := bieberbach_a2_le_four hF_an hF_inj hF0 hF'0
  rw [hF''0] at hbie
  have ha_mul : a * (deriv (deriv f) a / deriv f a) - ((2 * ‖a‖ ^ 2 / (1 - ‖a‖ ^ 2) : ℝ) : ℂ) =
      (a / ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) *
        (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (deriv (deriv f) a / deriv f a) - 2 * star a) := by
    have ha_sq : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hmul_sub : (a / ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) *
        (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (deriv (deriv f) a / deriv f a) - 2 * star a) =
        a * (deriv (deriv f) a / deriv f a) - 2 * (a * star a) / ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
      field_simp [h1a_ne]
    rw [hmul_sub, ha_sq]
    push_cast
    ring
  rw [ha_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg h1a_pos.le]
  calc (‖a‖ / (1 - ‖a‖ ^ 2)) *
        ‖((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (deriv (deriv f) a / deriv f a) - 2 * star a‖
      ≤ (‖a‖ / (1 - ‖a‖ ^ 2)) * 4 := mul_le_mul_of_nonneg_left hbie (div_nonneg (norm_nonneg a) h1a_pos.le)
    _ = 4 * ‖a‖ / (1 - ‖a‖ ^ 2) := by ring

lemma distortion_bounds {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hf_inj : Set.InjOn f (ball (0 : ℂ) 1)) (hf'0 : deriv f 0 = 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖) / (1 + ‖z‖) ^ 3 ≤ ‖deriv f z‖ ∧
      ‖deriv f z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) ^ 3 := by
  by_cases hz0 : z = 0
  · subst hz0
    simp [hf'0]
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hr_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let r : ℝ := ‖z‖
  let u : ℂ := z / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    exact div_self hr_pos.ne'
  have hru : (r : ℂ) * u = z := by
    dsimp [u, r]
    exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hr_pos.ne')
  have hmem : ∀ t ∈ Icc (0 : ℝ) r, (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
    intro t ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu_norm, mul_one]
    exact ht.2.trans_lt hr_lt
  let df : ℝ → ℂ := fun t => deriv f ((t : ℂ) * u)
  have hdf_ne : ∀ t ∈ Icc (0 : ℝ) r, df t ≠ 0 :=
    fun t ht => deriv_ne_zero_of_injOn isOpen_ball hf_an hf_inj (hmem t ht)
  have hdf_cont : ContinuousOn df (Icc 0 r) := by
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) * u) (Icc 0 r) := by fun_prop
    exact hf_an.deriv.continuousOn.comp hcont hmem
  have hdf_deriv : ∀ t ∈ Ioo (0 : ℝ) r,
      HasDerivAt df (deriv (deriv f) ((t : ℂ) * u) * u) t := by
    intro t ht
    have h1 := (hf_an.deriv ((t : ℂ) * u) (hmem t (Ioo_subset_Icc_self ht))).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => w * u) u (t : ℂ) := by
      have hm := (hasDerivAt_id (t : ℂ)).mul_const u
      rw [one_mul] at hm
      exact hm
    exact (h1.comp (t : ℂ) h2).comp_ofReal
  let g : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log (Complex.normSq (df t))
  have hg_eq : ∀ t ∈ Icc (0 : ℝ) r, g t = Real.log ‖df t‖ := by
    intro t ht
    have hn_pos : 0 < ‖df t‖ := norm_pos_iff.mpr (hdf_ne t ht)
    dsimp [g]
    rw [Complex.normSq_eq_norm_sq, Real.log_pow]
    push_cast
    ring
  have hg_cont : ContinuousOn g (Icc 0 r) := by
    have hns_pos : ∀ t ∈ Icc (0 : ℝ) r, Complex.normSq (df t) ≠ 0 := by
      intro t ht
      rw [Complex.normSq_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (hdf_ne t ht))
    have hns_cont : ContinuousOn (fun t => Complex.normSq (df t)) (Icc 0 r) :=
      Complex.continuous_normSq.comp_continuousOn hdf_cont
    exact continuousOn_const.mul (hns_cont.log hns_pos)
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) r,
      HasDerivAt g (t⁻¹ * ((↑t * u) * (deriv (deriv f) ((t : ℂ) * u) / df t)).re) t := by
    intro t ht
    have ht_icc := Ioo_subset_Icc_self ht
    have hne := hdf_ne t ht_icc
    have hns_pos : 0 < Complex.normSq (df t) := Complex.normSq_pos.mpr hne
    have hd_df := hdf_deriv t ht
    have hd_re : HasDerivAt (fun s => (df s).re) ((deriv (deriv f) ((t : ℂ) * u) * u).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_df
    have hd_im : HasDerivAt (fun s => (df s).im) ((deriv (deriv f) ((t : ℂ) * u) * u).im) t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd_df
    have hd_ns : HasDerivAt (fun s => Complex.normSq (df s))
        (2 * (deriv (deriv f) ((t : ℂ) * u) * u * star (df t)).re) t := by
      have hfun : (fun s => Complex.normSq (df s)) =
          ((fun s => (df s).re) ^ 2 + (fun s => (df s).im) ^ 2) := by
        ext s; rw [Complex.normSq_apply]; simp [sq]
      rw [hfun]
      convert (hd_re.pow 2).add (hd_im.pow 2) using 1
      simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hd_log := (hd_ns.log hns_pos.ne').const_mul (1 / 2 : ℝ)
    convert hd_log using 1
    have hconj : (deriv (deriv f) ((t : ℂ) * u) * u * star (df t)).re / Complex.normSq (df t) =
        (u * deriv (deriv f) ((t : ℂ) * u) / df t).re := by
      have h_eq : u * deriv (deriv f) ((t : ℂ) * u) / df t =
          (deriv (deriv f) ((t : ℂ) * u) * u * star (df t)) / ((Complex.normSq (df t) : ℝ) : ℂ) := by
        have hmul : df t * star (df t) = ((Complex.normSq (df t) : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj]
        rw [← hmul]
        field_simp [hne, star_ne_zero.mpr hne]
      rw [h_eq, Complex.div_ofReal_re]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    calc t⁻¹ * ((↑t * u) * (deriv (deriv f) ((t : ℂ) * u) / df t)).re
        = t⁻¹ * ((t : ℝ) * (u * deriv (deriv f) ((t : ℂ) * u) / df t).re) := by
          rw [mul_assoc, Complex.re_ofReal_mul, mul_div_assoc]
      _ = (u * deriv (deriv f) ((t : ℂ) * u) / df t).re := by
          rw [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul]
      _ = (deriv (deriv f) ((t : ℂ) * u) * u * star (df t)).re / Complex.normSq (df t) := hconj.symm
      _ = (1 / 2 : ℝ) * (2 * (deriv (deriv f) ((t : ℂ) * u) * u * star (df t)).re / Complex.normSq (df t)) := by
          ring
  have hg_bounds : ∀ t ∈ Ioo (0 : ℝ) r,
      (2 * t - 4) / (1 - t ^ 2) ≤ deriv g t ∧ deriv g t ≤ (2 * t + 4) / (1 - t ^ 2) := by
    intro t ht
    have ht_icc := Ioo_subset_Icc_self ht
    have ha_mem : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := hmem t ht_icc
    have ha_norm : ‖(t : ℂ) * u‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le, hu_norm, mul_one]
    have hmob := mobius_distortion_bound hf_an hf_inj ha_mem
    rw [ha_norm] at hmob
    let w : ℂ := ((t : ℂ) * u) * (deriv (deriv f) ((t : ℂ) * u) / df t)
    have hre_bd : |w.re - 2 * t ^ 2 / (1 - t ^ 2)| ≤ 4 * t / (1 - t ^ 2) := by
      have h1 : |w.re - 2 * t ^ 2 / (1 - t ^ 2)| =
          |(w - ((2 * t ^ 2 / (1 - t ^ 2) : ℝ) : ℂ)).re| := by
        rw [Complex.sub_re, Complex.ofReal_re]
      rw [h1]
      exact (Complex.abs_re_le_norm _).trans hmob
    rw [abs_le] at hre_bd
    rw [(hg_deriv t ht).deriv]
    have hlow : (2 * t ^ 2 - 4 * t) / (1 - t ^ 2) ≤ w.re := by linarith [hre_bd.1, show (2 * t ^ 2 - 4 * t) / (1 - t ^ 2) = 2 * t ^ 2 / (1 - t ^ 2) - 4 * t / (1 - t ^ 2) by ring]
    have hhigh : w.re ≤ (2 * t ^ 2 + 4 * t) / (1 - t ^ 2) := by linarith [hre_bd.2, show (2 * t ^ 2 + 4 * t) / (1 - t ^ 2) = 2 * t ^ 2 / (1 - t ^ 2) + 4 * t / (1 - t ^ 2) by ring]
    have ht_pos : 0 < t := ht.1
    refine ⟨?_, ?_⟩
    · calc (2 * t - 4) / (1 - t ^ 2) = t⁻¹ * ((2 * t ^ 2 - 4 * t) / (1 - t ^ 2)) := by field_simp [ht_pos.ne']
        _ ≤ t⁻¹ * w.re := mul_le_mul_of_nonneg_left hlow (inv_nonneg.mpr ht_pos.le)
    · calc t⁻¹ * w.re ≤ t⁻¹ * ((2 * t ^ 2 + 4 * t) / (1 - t ^ 2)) := mul_le_mul_of_nonneg_left hhigh (inv_nonneg.mpr ht_pos.le)
        _ = (2 * t + 4) / (1 - t ^ 2) := by field_simp [ht_pos.ne']
  let L₁ : ℝ → ℝ := fun t => Real.log ((1 - t) / (1 + t) ^ 3)
  let L₂ : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t) ^ 3)
  have hr_lt' : r < 1 := hr_lt
  have hL₁_cont : ContinuousOn L₁ (Icc 0 r) := by
    refine ContinuousOn.log ?_ ?_
    · have hnum : ContinuousOn (fun t : ℝ => 1 - t) (Icc 0 r) := (continuous_const.sub continuous_id).continuousOn
      have hden : ContinuousOn (fun t : ℝ => (1 + t) ^ 3) (Icc 0 r) := ((continuous_const.add continuous_id).pow 3).continuousOn
      refine hnum.div hden fun t ht => ?_
      exact pow_ne_zero 3 (by linarith [ht.1])
    · intro t ht
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hr_lt'
      exact div_ne_zero (by linarith) (pow_ne_zero 3 (by linarith [ht.1]))
  have hL₂_cont : ContinuousOn L₂ (Icc 0 r) := by
    refine ContinuousOn.log ?_ ?_
    · have hnum : ContinuousOn (fun t : ℝ => 1 + t) (Icc 0 r) := (continuous_const.add continuous_id).continuousOn
      have hden : ContinuousOn (fun t : ℝ => (1 - t) ^ 3) (Icc 0 r) := ((continuous_const.sub continuous_id).pow 3).continuousOn
      refine hnum.div hden fun t ht => ?_
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hr_lt'
      exact pow_ne_zero 3 (by linarith)
    · intro t ht
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hr_lt'
      exact div_ne_zero (by linarith [ht.1]) (pow_ne_zero 3 (by linarith))
  have hL₁_deriv : ∀ t ∈ Ioo (0 : ℝ) r, HasDerivAt L₁ ((2 * t - 4) / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : t < 1 := lt_trans ht.2 hr_lt'
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have h2 : HasDerivAt (fun s : ℝ => (1 + s) ^ 3) (3 * (1 + t) ^ 2) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
      convert ha.pow 3 using 1; ring
    have hq : HasDerivAt (fun s : ℝ => (1 - s) / (1 + s) ^ 3)
        ((-1 * (1 + t) ^ 3 - (1 - t) * (3 * (1 + t) ^ 2)) / ((1 + t) ^ 3) ^ 2) t :=
      h1.div h2 (pow_ne_zero 3 (by linarith [ht.1]))
    have hq_pos : (1 - t) / (1 + t) ^ 3 ≠ 0 := div_ne_zero (by linarith) (pow_ne_zero 3 (by linarith [ht.1]))
    have h1mt : (1 - t : ℝ) ≠ 0 := by linarith
    have h1pt : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have h1mt2 : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith [ht.1]
    convert hq.log hq_pos using 1
    field_simp [h1mt, h1pt, h1mt2]
    ring
  have hL₂_deriv : ∀ t ∈ Ioo (0 : ℝ) r, HasDerivAt L₂ ((2 * t + 4) / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : t < 1 := lt_trans ht.2 hr_lt'
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ 3) (-3 * (1 - t) ^ 2) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      convert ha.pow 3 using 1; ring
    have hq : HasDerivAt (fun s : ℝ => (1 + s) / (1 - s) ^ 3)
        ((1 * (1 - t) ^ 3 - (1 + t) * (-3 * (1 - t) ^ 2)) / ((1 - t) ^ 3) ^ 2) t :=
      h1.div h2 (pow_ne_zero 3 (by linarith))
    have hq_pos : (1 + t) / (1 - t) ^ 3 ≠ 0 := div_ne_zero (by linarith [ht.1]) (pow_ne_zero 3 (by linarith))
    have h1mt : (1 - t : ℝ) ≠ 0 := by linarith
    have h1pt : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have h1mt2 : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith [ht.1]
    convert hq.log hq_pos using 1
    field_simp [h1mt, h1pt, h1mt2]
    ring
  have hdiff₁ : DifferentiableOn ℝ (fun t => g t - L₁ t) (interior (Icc 0 r)) := by
    intro t ht
    rw [interior_Icc] at ht
    exact ((hg_deriv t ht).sub (hL₁_deriv t ht)).differentiableAt.differentiableWithinAt
  have hdiff₂ : DifferentiableOn ℝ (fun t => L₂ t - g t) (interior (Icc 0 r)) := by
    intro t ht
    rw [interior_Icc] at ht
    exact ((hL₂_deriv t ht).sub (hg_deriv t ht)).differentiableAt.differentiableWithinAt
  have hmono₁ : MonotoneOn (fun t => g t - L₁ t) (Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) (hg_cont.sub hL₁_cont) hdiff₁ ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [show (fun t => g t - L₁ t) = g - L₁ from rfl, ((hg_deriv t ht).sub (hL₁_deriv t ht)).deriv]
    rw [← (hg_deriv t ht).deriv]
    exact sub_nonneg.mpr (hg_bounds t ht).1
  have hmono₂ : MonotoneOn (fun t => L₂ t - g t) (Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) (hL₂_cont.sub hg_cont) hdiff₂ ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [show (fun t => L₂ t - g t) = L₂ - g from rfl, ((hL₂_deriv t ht).sub (hg_deriv t ht)).deriv]
    rw [← (hg_deriv t ht).deriv]
    exact sub_nonneg.mpr (hg_bounds t ht).2
  have h0_mem : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr_pos.le⟩
  have hr_mem : r ∈ Icc 0 r := ⟨hr_pos.le, le_rfl⟩
  have hg0 : g 0 = 0 := by rw [hg_eq 0 h0_mem]; simp [df, hf'0]
  have hL10 : L₁ 0 = 0 := by simp [L₁]
  have hL20 : L₂ 0 = 0 := by simp [L₂]
  have hlow_log : L₁ r ≤ g r := by
    have h := hmono₁ h0_mem hr_mem hr_pos.le
    linarith
  have hhigh_log : g r ≤ L₂ r := by
    have h := hmono₂ h0_mem hr_mem hr_pos.le
    linarith
  rw [hg_eq r hr_mem] at hlow_log hhigh_log
  have hgr_eq : df r = deriv f z := by simp [df, hru]
  rw [hgr_eq] at hlow_log hhigh_log
  have hd_pos : 0 < ‖deriv f z‖ := by rw [← hgr_eq]; exact norm_pos_iff.mpr (hdf_ne r hr_mem)
  have hl1_pos : 0 < (1 - r) / (1 + r) ^ 3 := div_pos (by linarith) (pow_pos (by linarith) 3)
  have hl2_pos : 0 < (1 + r) / (1 - r) ^ 3 := div_pos (by linarith) (pow_pos (by linarith) 3)
  refine ⟨?_, ?_⟩
  · exact (Real.log_le_log_iff hl1_pos hd_pos).mp hlow_log
  · exact (Real.log_le_log_iff hd_pos hl2_pos).mp hhigh_log

lemma growth_upper_bound {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hf_inj : Set.InjOn f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2 := by
  by_cases hz0 : z = 0
  · subst hz0; simp [hf0]
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hr_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let r : ℝ := ‖z‖
  have hr_pos' : 0 < r := hr_pos
  have hr_lt' : r < 1 := hr_lt
  let u : ℂ := z / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos'.le]
    exact div_self hr_pos'.ne'
  have hru : (r : ℂ) * u = z := by
    dsimp [u, r]
    exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr hr_pos'.ne')
  have hmem : ∀ t ∈ Icc (0 : ℝ) r, (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
    intro t ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu_norm, mul_one]
    exact lt_of_le_of_lt ht.2 hr_lt'
  let γ : ℝ → ℂ := fun t => f ((t : ℂ) * u)
  let γ' : ℝ → ℂ := fun t => deriv f ((t : ℂ) * u) * u
  have hγ_deriv : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt γ (γ' t) t := by
    intro t ht
    have h1 := (hf_an ((t : ℂ) * u) (hmem t ht)).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => w * u) u (t : ℂ) := by
      have hm := (hasDerivAt_id (t : ℂ)).mul_const u
      rw [one_mul] at hm
      exact hm
    exact (h1.comp (t : ℂ) h2).comp_ofReal
  have hγ'_cont : ContinuousOn γ' (Icc 0 r) := by
    have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) * u) (Icc 0 r) := by fun_prop
    exact (hf_an.deriv.continuousOn.comp hcont hmem).mul continuousOn_const
  have hint_γ' : IntervalIntegrable γ' volume 0 r :=
    hγ'_cont.intervalIntegrable_of_Icc hr_pos'.le
  have hftc : (∫ t in (0 : ℝ)..r, γ' t) = f z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
        rw [Set.uIcc_of_le hr_pos'.le] at ht
        exact hγ_deriv t ht) hint_γ']
    simp [γ, hru, hf0]
  have hnorm_le : ‖f z‖ ≤ ∫ t in (0 : ℝ)..r, ‖γ' t‖ := by
    rw [← hftc]
    exact intervalIntegral.norm_integral_le_integral_norm hr_pos'.le
  let ψ : ℝ → ℝ := fun t => t / (1 - t) ^ 2
  let ψ' : ℝ → ℝ := fun t => (1 + t) / (1 - t) ^ 3
  have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hr_lt'
    have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - t)) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      convert ha.pow 2 using 1; ring
    have hq := h1.div h2 (pow_ne_zero 2 (by linarith))
    have h1mt : (1 - t : ℝ) ≠ 0 := by linarith
    convert hq using 1
    dsimp [ψ']
    field_simp [h1mt]
    ring
  have hψ'_cont : ContinuousOn ψ' (Icc 0 r) := by
    have hnum : ContinuousOn (fun t : ℝ => 1 + t) (Icc 0 r) :=
      (continuous_const.add continuous_id).continuousOn
    have hden : ContinuousOn (fun t : ℝ => (1 - t) ^ 3) (Icc 0 r) :=
      ((continuous_const.sub continuous_id).pow 3).continuousOn
    refine hnum.div hden fun t ht => ?_
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hr_lt'
    exact pow_ne_zero 3 (by linarith)
  have hint_ψ' : IntervalIntegrable ψ' volume 0 r :=
    hψ'_cont.intervalIntegrable_of_Icc hr_pos'.le
  have hftc_ψ : (∫ t in (0 : ℝ)..r, ψ' t) = r / (1 - r) ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => by
        rw [Set.uIcc_of_le hr_pos'.le] at ht
        exact hψ_deriv t ht) hint_ψ']
    simp [ψ]
  have hle_pt : ∀ t ∈ Icc (0 : ℝ) r, ‖γ' t‖ ≤ ψ' t := by
    intro t ht
    have ht_norm : ‖(t : ℂ) * u‖ = t := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu_norm, mul_one]
    have hdist := (distortion_bounds hf_an hf_inj hf'0 (hmem t ht)).2
    rw [ht_norm] at hdist
    calc ‖γ' t‖ = ‖deriv f ((t : ℂ) * u)‖ * ‖u‖ := norm_mul _ _
      _ = ‖deriv f ((t : ℂ) * u)‖ := by rw [hu_norm, mul_one]
      _ ≤ (1 + t) / (1 - t) ^ 3 := hdist
  have hint_mono : (∫ t in (0 : ℝ)..r, ‖γ' t‖) ≤ ∫ t in (0 : ℝ)..r, ψ' t :=
    intervalIntegral.integral_mono_on hr_pos'.le hint_γ'.norm hint_ψ' hle_pt
  calc ‖f z‖ ≤ ∫ t in (0 : ℝ)..r, ‖γ' t‖ := hnorm_le
    _ ≤ ∫ t in (0 : ℝ)..r, ψ' t := hint_mono
    _ = r / (1 - r) ^ 2 := hftc_ψ

lemma growth_lower_bound {f : ℂ → ℂ} (hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (hf_inj : Set.InjOn f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖z‖ / (1 + ‖z‖) ^ 2 ≤ ‖f z‖ := by
  by_cases hz0 : z = 0
  · subst hz0; simp [hf0]
  by_cases hbig : 1 / 4 ≤ ‖f z‖
  · have hq : ‖z‖ / (1 + ‖z‖) ^ 2 ≤ 1 / 4 := by
      have hden_pos : 0 < (1 + ‖z‖) ^ 2 := pow_pos (by linarith [norm_nonneg z]) 2
      rw [div_le_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 4)]
      have hsq : 0 ≤ (1 - ‖z‖) ^ 2 := sq_nonneg _
      linarith
    exact hq.trans hbig
  have hlt : ‖f z‖ < 1 / 4 := not_le.mp hbig
  let w : ℂ := f z
  have hw0 : w ≠ 0 := by
    intro h0
    apply hz0
    exact hf_inj hz (mem_ball_self zero_lt_one) (by rw [hf0]; exact h0)
  have hpre : ∀ s ∈ Icc (0 : ℝ) 1, ∃ x ∈ ball (0 : ℂ) 1, f x = (s : ℂ) * w := by
    intro s hs
    have hsw : (s : ℂ) * w ∈ ball (0 : ℂ) ((1 : ℝ) / 4) := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1]
      calc s * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg w)
        _ = ‖w‖ := one_mul _
        _ < 1 / 4 := hlt
    exact koebe_quarter hf_an hf_inj hf0 hf'0 hsw
  let γ : ℝ → ℂ := fun s =>
    if hs : s ∈ Icc (0 : ℝ) 1 then Classical.choose (hpre s hs) else 0
  have hγ_spec : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ ball (0 : ℂ) 1 ∧ f (γ s) = (s : ℂ) * w := by
    intro s hs
    simp only [γ, hs, dite_true]
    exact Classical.choose_spec (hpre s hs)
  have hγ0 : γ 0 = 0 := by
    have h0 := hγ_spec 0 ⟨le_rfl, zero_le_one⟩
    refine hf_inj h0.1 (mem_ball_self zero_lt_one) ?_
    rw [h0.2, hf0]; simp
  have hγ1 : γ 1 = z := by
    have h1 := hγ_spec 1 ⟨zero_le_one, le_rfl⟩
    refine hf_inj h1.1 hz ?_
    rw [h1.2]; simp [w]
  have hγ_ne : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ≠ 0 := by
    intro s hs h0
    have hs_icc := Ioo_subset_Icc_self hs
    have hf_eq := (hγ_spec s hs_icc).2
    rw [h0, hf0] at hf_eq
    have hsw0 : (s : ℂ) * w = 0 := hf_eq.symm
    rcases mul_eq_zero.mp hsw0 with hs0 | hw0'
    · exact hs.1.ne' (Complex.ofReal_eq_zero.mp hs0)
    · exact hw0 hw0'
  have hγ_loc : ∀ s₀ ∈ Icc (0 : ℝ) 1, ∃ g_loc : ℂ → ℂ,
      HasStrictDerivAt g_loc (deriv f (γ s₀))⁻¹ (f (γ s₀)) ∧
      ∀ᶠ s in 𝓝[Icc (0 : ℝ) 1] s₀, γ s = g_loc ((s : ℂ) * w) := by
    intro s₀ hs₀
    let x₀ := γ s₀
    have hx₀ : x₀ ∈ ball (0 : ℂ) 1 := (hγ_spec s₀ hs₀).1
    have hdx₀ : deriv f x₀ ≠ 0 := deriv_ne_zero_of_injOn isOpen_ball hf_an hf_inj hx₀
    have hsd : HasStrictDerivAt f (deriv f x₀) x₀ := (hf_an x₀ hx₀).hasStrictDerivAt
    let g_loc := hsd.localInverse f (deriv f x₀) x₀ hdx₀
    have hd_gloc : HasStrictDerivAt g_loc (deriv f x₀)⁻¹ (f x₀) := hsd.to_localInverse hdx₀
    have hgloc_x₀ : g_loc (f x₀) = x₀ := mem_of_mem_nhds (hsd.eventually_left_inverse hdx₀)
    have hcont_line : ContinuousAt (fun s : ℝ => (s : ℂ) * w) s₀ := by fun_prop
    have hline_at : (fun s : ℝ => (s : ℂ) * w) s₀ = f x₀ := (hγ_spec s₀ hs₀).2.symm
    have hgloc_cont : ContinuousAt g_loc (f x₀) := hd_gloc.hasDerivAt.continuousAt
    have hev_ball : ∀ᶠ y in 𝓝 (f x₀), g_loc y ∈ ball (0 : ℂ) 1 :=
      hgloc_cont.eventually (by rw [hgloc_x₀]; exact isOpen_ball.mem_nhds hx₀)
    have hev_right : ∀ᶠ y in 𝓝 (f x₀), f (g_loc y) = y := hsd.eventually_right_inverse hdx₀
    have hev_s : ∀ᶠ s : ℝ in 𝓝 s₀,
        g_loc ((s : ℂ) * w) ∈ ball (0 : ℂ) 1 ∧ f (g_loc ((s : ℂ) * w)) = (s : ℂ) * w := by
      have h1 := hcont_line.eventually (by rw [hline_at]; exact hev_ball)
      have h2 := hcont_line.eventually (by rw [hline_at]; exact hev_right)
      exact h1.and h2
    refine ⟨g_loc, hd_gloc, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hev_s, self_mem_nhdsWithin] with s ⟨hg_ball, hfg⟩ hs_icc
    exact hf_inj (hγ_spec s hs_icc).1 hg_ball ((hγ_spec s hs_icc).2.trans hfg.symm)
  have hγ_cont : ContinuousOn γ (Icc 0 1) := by
    intro s₀ hs₀
    obtain ⟨g_loc, hd_gloc, hev⟩ := hγ_loc s₀ hs₀
    have hline_at : (fun s : ℝ => (s : ℂ) * w) s₀ = f (γ s₀) := (hγ_spec s₀ hs₀).2.symm
    have hcont_g : ContinuousWithinAt (fun s : ℝ => g_loc ((s : ℂ) * w)) (Icc 0 1) s₀ := by
      have h1 : ContinuousAt (fun s : ℝ => g_loc ((s : ℂ) * w)) s₀ :=
        (hd_gloc.hasDerivAt.continuousAt.comp_of_eq (by fun_prop) hline_at)
      exact h1.continuousWithinAt
    exact hcont_g.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin hs₀)
  have hγ_deriv : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (w / deriv f (γ s)) s := by
    intro s₀ hs₀
    obtain ⟨g_loc, hd_gloc, hev⟩ := hγ_loc s₀ (Ioo_subset_Icc_self hs₀)
    have hev_nhds : γ =ᶠ[𝓝 s₀] fun s : ℝ => g_loc ((s : ℂ) * w) := by
      have hnh : Icc (0 : ℝ) 1 ∈ 𝓝 s₀ := Icc_mem_nhds hs₀.1 hs₀.2
      rwa [nhdsWithin_eq_nhds.mpr hnh] at hev
    have hd_line : HasDerivAt (fun v : ℂ => v * w) w (s₀ : ℂ) := by
      have hm := (hasDerivAt_id (s₀ : ℂ)).mul_const w
      rw [one_mul] at hm
      exact hm
    have hfx₀ : f (γ s₀) = (s₀ : ℂ) * w := (hγ_spec s₀ (Ioo_subset_Icc_self hs₀)).2
    have hd_gloc' : HasDerivAt g_loc (deriv f (γ s₀))⁻¹ ((s₀ : ℂ) * w) := by
      rw [← hfx₀]; exact hd_gloc.hasDerivAt
    have hcomp : HasDerivAt (fun s : ℝ => g_loc ((s : ℂ) * w)) ((deriv f (γ s₀))⁻¹ * w) s₀ :=
      (hd_gloc'.comp (s₀ : ℂ) hd_line).comp_ofReal
    rw [mul_comm, ← div_eq_mul_inv] at hcomp
    exact hcomp.congr_of_eventuallyEq hev_nhds
  let n : ℝ → ℝ := fun s => Real.sqrt (Complex.normSq (γ s))
  have hn_eq : ∀ s : ℝ, n s = ‖γ s‖ := by
    intro s; dsimp [n]; rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hn_cont : ContinuousOn n (Icc 0 1) :=
    (Complex.continuous_normSq.comp_continuousOn hγ_cont).sqrt
  let Φ : ℝ → ℝ := fun s => n s / (1 + n s) ^ 2
  have hΦ_cont : ContinuousOn Φ (Icc 0 1) := by
    refine hn_cont.div (((continuousOn_const.add hn_cont).pow 2)) fun s _ => ?_
    exact pow_ne_zero 2 (by linarith [hn_eq s ▸ norm_nonneg (γ s)])
  have hΦ_deriv_bound : ∀ s ∈ Ioo (0 : ℝ) 1,
      HasDerivAt Φ ((1 - n s) / (1 + n s) ^ 3 * deriv n s) s ∧
      ((1 - n s) / (1 + n s) ^ 3 * deriv n s) ≤ ‖w‖ := by
    intro s hs
    have hs_icc := Ioo_subset_Icc_self hs
    have hγs_ne : γ s ≠ 0 := hγ_ne s hs
    have hns_pos : 0 < Complex.normSq (γ s) := Complex.normSq_pos.mpr hγs_ne
    have hn_pos : 0 < n s := by rw [hn_eq]; exact norm_pos_iff.mpr hγs_ne
    have hn_lt : n s < 1 := by rw [hn_eq]; exact mem_ball_zero_iff.mp (hγ_spec s hs_icc).1
    have hdγ := hγ_deriv s hs
    let v : ℂ := w / deriv f (γ s)
    have hd_re : HasDerivAt (fun t => (γ t).re) v.re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hdγ
    have hd_im : HasDerivAt (fun t => (γ t).im) v.im s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hdγ
    have hd_ns : HasDerivAt (fun t => Complex.normSq (γ t))
        (2 * ((γ s).re * v.re + (γ s).im * v.im)) s := by
      have hfun : (fun t => Complex.normSq (γ t)) =
          ((fun t => (γ t).re) ^ 2 + (fun t => (γ t).im) ^ 2) := by
        ext t; rw [Complex.normSq_apply]; simp [sq]
      rw [hfun]
      convert (hd_re.pow 2).add (hd_im.pow 2) using 1
      ring
    have hsqrt_pos : Real.sqrt (Complex.normSq (γ s)) ≠ 0 := hn_pos.ne'
    have hdn : HasDerivAt n (((γ s).re * v.re + (γ s).im * v.im) / n s) s := by
      have hs_d := hd_ns.sqrt hns_pos.ne'
      convert hs_d using 1
      dsimp [n]
      field_simp [hsqrt_pos]
    have hdn_val : deriv n s = ((γ s).re * v.re + (γ s).im * v.im) / n s := hdn.deriv
    have hdn_bd : deriv n s ≤ ‖v‖ := by
      rw [hdn_val, div_le_iff₀ hn_pos]
      have hcs : ((γ s).re * v.re + (γ s).im * v.im) ^ 2 ≤ (n s * ‖v‖) ^ 2 := by
        have hsq_n : n s ^ 2 = (γ s).re ^ 2 + (γ s).im ^ 2 := by
          rw [hn_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hsq_v : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        have hid : ((γ s).re * v.re + (γ s).im * v.im) ^ 2 +
            ((γ s).re * v.im - (γ s).im * v.re) ^ 2 =
            ((γ s).re ^ 2 + (γ s).im ^ 2) * (v.re ^ 2 + v.im ^ 2) := by ring
        have hnonneg : 0 ≤ ((γ s).re * v.im - (γ s).im * v.re) ^ 2 := sq_nonneg _
        rw [mul_pow, hsq_n, hsq_v]
        linarith
      have hprod_nonneg : 0 ≤ n s * ‖v‖ := mul_nonneg hn_pos.le (norm_nonneg v)
      by_cases hneg : (γ s).re * v.re + (γ s).im * v.im ≤ 0
      · exact hneg.trans (mul_nonneg (norm_nonneg v) hn_pos.le)
      · have hpos := not_le.mp hneg
        nlinarith [hpos, mul_nonneg (norm_nonneg v) hn_pos.le, hcs]
    have hΦ_d : HasDerivAt Φ ((1 - n s) / (1 + n s) ^ 3 * deriv n s) s := by
      have h1 : HasDerivAt n (deriv n s) s := by rw [hdn_val]; exact hdn
      have h2 : HasDerivAt (fun t => (1 + n t) ^ 2) (2 * (1 + n s) * deriv n s) s := by
        have ha := h1.const_add 1
        convert ha.pow 2 using 1; ring
      have hq : HasDerivAt Φ
          ((deriv n s * (1 + n s) ^ 2 - n s * (2 * (1 + n s) * deriv n s)) /
            ((1 + n s) ^ 2) ^ 2) s :=
        h1.div h2 (pow_ne_zero 2 (by linarith))
      convert hq using 1
      have h1pn : 1 + n s ≠ 0 := by linarith
      field_simp [h1pn]
      ring
    refine ⟨hΦ_d, ?_⟩
    have hcoeff_pos : 0 < (1 - n s) / (1 + n s) ^ 3 :=
      div_pos (by linarith) (pow_pos (by linarith) 3)
    have hdist : (1 - n s) / (1 + n s) ^ 3 ≤ ‖deriv f (γ s)‖ := by
      rw [hn_eq]
      exact (distortion_bounds hf_an hf_inj hf'0 (hγ_spec s hs_icc).1).1
    have hdf_pos : 0 < ‖deriv f (γ s)‖ := hcoeff_pos.trans_le hdist
    have hv_norm : ‖v‖ = ‖w‖ / ‖deriv f (γ s)‖ := norm_div w (deriv f (γ s))
    calc (1 - n s) / (1 + n s) ^ 3 * deriv n s
        ≤ (1 - n s) / (1 + n s) ^ 3 * ‖v‖ := mul_le_mul_of_nonneg_left hdn_bd hcoeff_pos.le
      _ = ‖w‖ * (((1 - n s) / (1 + n s) ^ 3) / ‖deriv f (γ s)‖) := by
          rw [hv_norm]; ring
      _ ≤ ‖w‖ * 1 := by
          refine mul_le_mul_of_nonneg_left ((div_le_one hdf_pos).mpr hdist) (norm_nonneg w)
      _ = ‖w‖ := mul_one _
  have hΦ_diff : DifferentiableOn ℝ Φ (interior (Icc 0 1)) := by
    intro s hs
    rw [interior_Icc] at hs
    exact (hΦ_deriv_bound s hs).1.differentiableAt.differentiableWithinAt
  have hΦ_le : ∀ s ∈ interior (Icc (0 : ℝ) 1), deriv Φ s ≤ ‖w‖ := by
    intro s hs
    rw [interior_Icc] at hs
    have hd := hΦ_deriv_bound s hs
    rw [hd.1.deriv]
    exact hd.2
  have hmv := (convex_Icc (0 : ℝ) 1).image_sub_le_mul_sub_of_deriv_le hΦ_cont hΦ_diff hΦ_le
    0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hΦ0 : Φ 0 = 0 := by simp [Φ, hn_eq, hγ0]
  have hΦ1 : Φ 1 = ‖z‖ / (1 + ‖z‖) ^ 2 := by simp [Φ, hn_eq, hγ1]
  rw [hΦ0, hΦ1, sub_zero, sub_zero, mul_one] at hmv
  exact hmv

/-! ## Section 4: Smale <= 4 and Dubinin-Sugawa >= 1/((n+1)*4^(n+1)) (Conjunct 3) -/

lemma smale_poly_props {n : ℕ} (ζ : Fin n → ℂ) (hζ : ∀ j : Fin n, ζ j ≠ 0) :
    let P' : Polynomial ℂ := Finset.prod Finset.univ (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X)
    let P : Polynomial ℂ := Finset.sum (Finset.range (n + 1)) (fun m => Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1))
    P'.natDegree = n ∧
      P'.leadingCoeff = Finset.prod Finset.univ (fun j : Fin n => -(ζ j)⁻¹) ∧
      P.derivative = P' ∧
      P.eval 0 = 0 ∧
      P'.eval 0 = 1 ∧
      (∀ c : ℂ, P'.eval c = 0 ↔ ∃ k : Fin n, c = ζ k) ∧
      P.natDegree = n + 1 ∧
      P.leadingCoeff = P'.leadingCoeff / ((n + 1 : ℕ) : ℂ) ∧
      ‖P.leadingCoeff‖ = (((n + 1 : ℕ) : ℝ) * Finset.prod Finset.univ (fun j : Fin n => ‖ζ j‖))⁻¹ := by
  intro P' P
  have hfac_eq : ∀ j : Fin n, (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X =
      Polynomial.C (-(ζ j)⁻¹) * Polynomial.X + Polynomial.C 1 := by
    intro j
    rw [map_neg, map_one]
    ring
  have hfac_deg : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ((1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X).natDegree = 1 := by
    intro j _
    rw [hfac_eq j, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ (neg_ne_zero.mpr (inv_ne_zero (hζ j)))]
  have hfac_ne : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X ≠ 0 := by
    intro j _ h0
    have hd := hfac_deg j (Finset.mem_univ j)
    rw [h0, Polynomial.natDegree_zero] at hd
    omega
  have hfac_lc : ∀ j : Fin n,
      ((1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X).leadingCoeff = -(ζ j)⁻¹ := by
    intro j
    have hd := hfac_deg j (Finset.mem_univ j)
    rw [Polynomial.leadingCoeff, hd, hfac_eq j, Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
      Polynomial.coeff_C]
    simp
  have hP'_deg : P'.natDegree = n := by
    dsimp [P']
    rw [Polynomial.natDegree_prod _ _ hfac_ne]
    simp [hfac_deg]
  have hP'_lc : P'.leadingCoeff = Finset.prod Finset.univ (fun j : Fin n => -(ζ j)⁻¹) := by
    dsimp [P']
    rw [Polynomial.leadingCoeff_prod]
    exact Finset.prod_congr rfl fun j _ => hfac_lc j
  have hP'_lc_ne : P'.leadingCoeff ≠ 0 := by
    rw [hP'_lc, Finset.prod_ne_zero_iff]
    intro j _
    exact neg_ne_zero.mpr (inv_ne_zero (hζ j))
  have hP_deriv : P.derivative = P' := by
    dsimp [P]
    rw [Polynomial.derivative_sum]
    have hterm : Finset.sum (Finset.range (n + 1)) (fun m =>
        (Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)).derivative) =
        Finset.sum (Finset.range (n + 1)) (fun m => Polynomial.C (P'.coeff m) * Polynomial.X ^ m) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Polynomial.derivative_C_mul_X_pow]
      have hm_ne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      simp only [Nat.add_sub_cancel, div_mul_cancel₀ _ hm_ne]
    rw [hterm]
    exact (Polynomial.as_sum_range_C_mul_X_pow' P' (by omega : P'.natDegree < n + 1)).symm
  have hP0 : P.eval 0 = 0 := by
    dsimp [P]
    change (Polynomial.evalRingHom (0 : ℂ)) (∑ m ∈ Finset.range (n + 1),
      Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun m _ => by simp
  have hP'0 : P'.eval 0 = 1 := by
    dsimp [P']
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_one fun j _ => by simp
  have hcrit_iff : ∀ c : ℂ, P'.eval c = 0 ↔ ∃ k : Fin n, c = ζ k := by
    intro c
    dsimp [P']
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨k, _, hk⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at hk
      have hc : (ζ k)⁻¹ * c = 1 := (sub_eq_zero.mp hk).symm
      refine ⟨k, ?_⟩
      calc c = ζ k * ((ζ k)⁻¹ * c) := by rw [← mul_assoc, mul_inv_cancel₀ (hζ k), one_mul]
        _ = ζ k * 1 := by rw [hc]
        _ = ζ k := mul_one _
    · rintro ⟨k, rfl⟩
      refine ⟨k, Finset.mem_univ k, ?_⟩
      simp [inv_mul_cancel₀ (hζ k)]
  have hP_coeff : ∀ k : ℕ, P.coeff k =
      if k = 0 then 0 else if k ≤ n + 1 then P'.coeff (k - 1) / (k : ℂ) else 0 := by
    intro k
    dsimp [P]
    change (Polynomial.lcoeff ℂ k) (∑ m ∈ Finset.range (n + 1),
      Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1)) = _
    rw [map_sum]
    simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    cases k with
    | zero =>
      simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_le_add_one_iff, Nat.add_sub_cancel]
      split_ifs with hk
      · rw [Finset.sum_eq_single k]
        · simp
        · intro m _ hm
          split_ifs with hmk
          · exfalso; omega
          · rfl
        · intro hk_not
          exfalso
          exact hk_not (Finset.mem_range.mpr (by omega))
      · refine Finset.sum_eq_zero fun m hm => ?_
        rw [Finset.mem_range] at hm
        split_ifs with hmk
        · exfalso; omega
        · rfl
  have hP_coeff_top : P.coeff (n + 1) = P'.leadingCoeff / ((n + 1 : ℕ) : ℂ) := by
    rw [hP_coeff (n + 1)]
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, le_rfl, Nat.add_sub_cancel]
    rw [Polynomial.leadingCoeff, hP'_deg]
  have hP_coeff_top_ne : P.coeff (n + 1) ≠ 0 := by
    rw [hP_coeff_top]
    exact div_ne_zero hP'_lc_ne (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  have hP_le : P.natDegree ≤ n + 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [hP_coeff k]
    split_ifs with h0 hle
    · rfl
    · omega
    · rfl
  have hP_deg : P.natDegree = n + 1 :=
    le_antisymm hP_le (Polynomial.le_natDegree_of_ne_zero hP_coeff_top_ne)
  have hP_lc : P.leadingCoeff = P'.leadingCoeff / ((n + 1 : ℕ) : ℂ) := by
    rw [Polynomial.leadingCoeff, hP_deg, hP_coeff_top]
  have hP_lc_norm : ‖P.leadingCoeff‖ =
      (((n + 1 : ℕ) : ℝ) * Finset.prod Finset.univ (fun j : Fin n => ‖ζ j‖))⁻¹ := by
    rw [hP_lc, norm_div, hP'_lc, norm_prod]
    simp only [norm_neg, norm_inv, Complex.norm_natCast]
    rw [Finset.prod_inv_distrib, div_eq_mul_inv, ← mul_inv, mul_comm]
  exact ⟨hP'_deg, hP'_lc, hP_deriv, hP0, hP'0, hcrit_iff, hP_deg, hP_lc, hP_lc_norm⟩

lemma poly_dvd_pow_succ_of_deriv {p : Polynomial ℂ} {c : ℂ} :
    ∀ k : ℕ, (Polynomial.X - Polynomial.C c) ^ k ∣ p.derivative → p.eval c = 0 →
      (Polynomial.X - Polynomial.C c) ^ (k + 1) ∣ p := by
  intro k hk_dvd hc
  induction k with
  | zero =>
    rw [pow_one]
    exact Polynomial.dvd_iff_isRoot.mpr hc
  | succ k ih =>
    have hk_le : (Polynomial.X - Polynomial.C c) ^ k ∣ p.derivative :=
      (pow_dvd_pow (Polynomial.X - Polynomial.C c) (Nat.le_succ k)).trans hk_dvd
    obtain ⟨q, hq⟩ := ih hk_le
    have hderiv : p.derivative =
        Polynomial.C ((k + 1 : ℕ) : ℂ) * (Polynomial.X - Polynomial.C c) ^ k * q +
          (Polynomial.X - Polynomial.C c) ^ (k + 1) * q.derivative := by
      rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
        sub_zero, mul_one, Nat.add_sub_cancel]
    have hdvd_lin : (Polynomial.X - Polynomial.C c) ^ (k + 1) ∣
        Polynomial.C ((k + 1 : ℕ) : ℂ) * (Polynomial.X - Polynomial.C c) ^ k * q := by
      have h2 : (Polynomial.X - Polynomial.C c) ^ (k + 1) ∣
          (Polynomial.X - Polynomial.C c) ^ (k + 1) * q.derivative := dvd_mul_right _ _
      have hsum : Polynomial.C ((k + 1 : ℕ) : ℂ) * (Polynomial.X - Polynomial.C c) ^ k * q =
          p.derivative - (Polynomial.X - Polynomial.C c) ^ (k + 1) * q.derivative := by
        linear_combination -hderiv
      rw [hsum]
      exact dvd_sub hk_dvd h2
    have hrearr : Polynomial.C ((k + 1 : ℕ) : ℂ) * (Polynomial.X - Polynomial.C c) ^ k * q =
        (Polynomial.X - Polynomial.C c) ^ k * (Polynomial.C ((k + 1 : ℕ) : ℂ) * q) := by
      ring
    have hpow : (Polynomial.X - Polynomial.C c) ^ (k + 1) =
        (Polynomial.X - Polynomial.C c) ^ k * (Polynomial.X - Polynomial.C c) := pow_succ _ k
    rw [hpow, hrearr] at hdvd_lin
    have hne : (Polynomial.X - Polynomial.C c) ^ k ≠ 0 :=
      pow_ne_zero k (Polynomial.X_sub_C_ne_zero c)
    have hdvd_q : (Polynomial.X - Polynomial.C c) ∣ Polynomial.C ((k + 1 : ℕ) : ℂ) * q :=
      (mul_dvd_mul_iff_left hne).mp hdvd_lin
    have heval_q : q.eval c = 0 := by
      have h0 := Polynomial.dvd_iff_isRoot.mp hdvd_q
      simp only [Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_C] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr heval_q
    refine ⟨r, ?_⟩
    calc p = (Polynomial.X - Polynomial.C c) ^ (k + 1) * q := hq
      _ = (Polynomial.X - Polynomial.C c) ^ (k + 1) * ((Polynomial.X - Polynomial.C c) * r) := by rw [hr]
      _ = (Polynomial.X - Polynomial.C c) ^ (k + 1 + 1) * r := by rw [pow_succ]; ring

lemma dubinin_sugawa_exists_pos {n : ℕ} (hn : 1 ≤ n) (ζ : Fin n → ℂ) (hζ : ∀ j : Fin n, ζ j ≠ 0) :
    let P' : Polynomial ℂ := Finset.prod Finset.univ (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X)
    let P : Polynomial ℂ := Finset.sum (Finset.range (n + 1)) (fun m => Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1))
    0 < Finset.sup' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n => ‖P.eval (ζ j)‖) := by
  intro P' P
  obtain ⟨hP'_deg, -, hP_deriv, hP0, hP'0, hcrit_iff, hP_deg, -, -⟩ := smale_poly_props ζ hζ
  let R₀ := Finset.sup' Finset.univ ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j : Fin n => ‖P.eval (ζ j)‖)
  by_contra hle0
  have hnonneg : 0 ≤ R₀ := by
    have h0 := Finset.le_sup' (fun j : Fin n => ‖P.eval (ζ j)‖) (Finset.mem_univ ⟨0, hn⟩)
    exact (norm_nonneg _).trans h0
  have hR₀ : R₀ = 0 := le_antisymm (not_lt.mp hle0) hnonneg
  have hall_zero : ∀ j : Fin n, P.eval (ζ j) = 0 := by
    intro j
    have hj : ‖P.eval (ζ j)‖ ≤ R₀ := Finset.le_sup' (fun k : Fin n => ‖P.eval (ζ k)‖) (Finset.mem_univ j)
    rw [hR₀] at hj
    exact norm_le_zero_iff.mp hj
  have hP_deg' : P.natDegree = n + 1 := hP_deg
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hP_deg'
    omega
  have hP'_eq : P' = P.derivative := hP_deriv.symm
  have hP'_ne : P' ≠ 0 := by
    rw [hP'_eq]
    exact Polynomial.derivative_ne_zero.mpr (by rw [hP_deg]; omega)
  have hP_roots_card : P.roots.card = n + 1 := by
    rw [← hP_deg]
    exact (IsAlgClosed.splits P).natDegree_eq_card_roots.symm
  have hP'_roots_card : P'.roots.card = n := by
    rw [← hP'_deg]
    exact (IsAlgClosed.splits P').natDegree_eq_card_roots.symm
  have hzero_mem : (0 : ℂ) ∈ P.roots := (Polynomial.mem_roots hP_ne).mpr hP0
  have hzero_not_P' : (0 : ℂ) ∉ P'.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP'_ne]
    simp only [Polynomial.IsRoot]
    dsimp only [P']
    rw [hP'0]
    exact one_ne_zero
  have hcount_ge : ∀ c ∈ P'.roots.toFinset, P'.roots.count c + 1 ≤ P.roots.count c := by
    intro c hc
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP'_ne] at hc
    obtain ⟨j, rfl⟩ := (hcrit_iff c).mp hc
    have hdvd : (Polynomial.X - Polynomial.C (ζ j)) ^ (P'.roots.count (ζ j)) ∣ P.derivative := by
      rw [hP_deriv, Polynomial.count_roots]
      exact Polynomial.pow_rootMultiplicity_dvd P' (ζ j)
    have hdvd_P := poly_dvd_pow_succ_of_deriv (P'.roots.count (ζ j)) hdvd (hall_zero j)
    rw [Polynomial.count_roots (a := ζ j) P]
    exact (Polynomial.le_rootMultiplicity_iff hP_ne).mpr hdvd_P
  have hsum_le : (1 : ℕ) + ∑ c ∈ P'.roots.toFinset, (P'.roots.count c + 1) ≤
      P.roots.count 0 + ∑ c ∈ P'.roots.toFinset, P.roots.count c := by
    refine Nat.add_le_add (Multiset.count_pos.mpr hzero_mem) ?_
    exact Finset.sum_le_sum fun c hc => hcount_ge c hc
  have hsub_le : P.roots.count 0 + ∑ c ∈ P'.roots.toFinset, P.roots.count c ≤ P.roots.card := by
    have heq : P.roots.count 0 + ∑ c ∈ P'.roots.toFinset, P.roots.count c =
        ∑ c ∈ insert 0 P'.roots.toFinset, P.roots.count c := by
      rw [Finset.sum_insert hzero_not_P']
    rw [heq, ← Multiset.toFinset_sum_count_eq P.roots]
    refine Finset.sum_le_sum_of_subset ?_
    intro c hc
    rcases Finset.mem_insert.mp hc with rfl | hc'
    · exact Multiset.mem_toFinset.mpr hzero_mem
    · have hpos : 0 < P.roots.count c := lt_of_lt_of_le (Nat.succ_pos _) (hcount_ge c hc')
      exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hpos)
  have hP'_toFinset_pos : 1 ≤ P'.roots.toFinset.card := by
    rw [Finset.one_le_card]
    have hcard_pos : 0 < P'.roots.card := by rw [hP'_roots_card]; omega
    obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_pos
    exact ⟨c, Multiset.mem_toFinset.mpr hc⟩
  have hP'_sum : ∑ c ∈ P'.roots.toFinset, (P'.roots.count c + 1) =
      n + P'.roots.toFinset.card := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Multiset.toFinset_sum_count_eq, hP'_roots_card]
  omega

lemma smale_upper_four {n : ℕ} (hn : 1 ≤ n) (ζ : Fin n → ℂ) (hζ : ∀ j : Fin n, ζ j ≠ 0) :
    let P' : Polynomial ℂ := Finset.prod Finset.univ (fun j : Fin n => (1 : Polynomial ℂ) - Polynomial.C (ζ j)⁻¹ * Polynomial.X)
    let P : Polynomial ℂ := Finset.sum (Finset.range (n + 1)) (fun m => Polynomial.C (P'.coeff m / ((m + 1 : ℕ) : ℂ)) * Polynomial.X ^ (m + 1))
    ∃ k : Fin n, ‖P.eval (ζ k) / ζ k‖ ≤ 4 := by
  intro P' P
  obtain ⟨-, -, hP_deriv, hP0, hP'0, hcrit_iff, -, -, -⟩ := smale_poly_props ζ hζ
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let M : ℝ := Finset.inf' Finset.univ hne (fun j : Fin n => ‖P.eval (ζ j)‖)
  obtain ⟨k₀, _, hk₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun j : Fin n => ‖P.eval (ζ j)‖)
  have hk₀ : ‖P.eval (ζ k₀)‖ = M := hk₀_eq.symm
  have hM_le : ∀ j : Fin n, M ≤ ‖P.eval (ζ j)‖ :=
    fun j => Finset.inf'_le (fun i : Fin n => ‖P.eval (ζ i)‖) (Finset.mem_univ j)
  by_cases hM0 : M ≤ 0
  · refine ⟨k₀, ?_⟩
    have hM_eq0 : M = 0 := le_antisymm hM0 (hk₀ ▸ norm_nonneg _)
    have hp0 : P.eval (ζ k₀) = 0 := norm_eq_zero.mp (hk₀.trans hM_eq0)
    simp [hp0]
  have hM_pos : 0 < M := not_le.mp hM0
  have hball_reg : ∀ w ∈ ball (0 : ℂ) M, w ∈ (P.eval '' {c : ℂ | P.derivative.eval c = 0})ᶜ := by
    intro w hw ⟨c, hc, hce⟩
    rw [hP_deriv] at hc
    obtain ⟨j, rfl⟩ := (hcrit_iff c).mp hc
    have h1 := mem_ball_zero_iff.mp hw
    have h2 := hM_le j
    dsimp only at hce
    rw [hce] at h2
    linarith
  obtain ⟨g, hg_cont, hg0, hg_eq⟩ :=
    lift_exists_convex P.isCoveringMapOn_eval (convex_ball (0 : ℂ) M) isOpen_ball
      continuousOn_id hball_reg (mem_ball_self hM_pos) (e₀ := (0 : ℂ)) (by dsimp only [id]; exact hP0)
  have hg_deriv_ne : ∀ w ∈ ball (0 : ℂ) M, deriv P.eval (g w) ≠ 0 := by
    intro w hw h0
    rw [Polynomial.deriv, hP_deriv] at h0
    obtain ⟨j, hj⟩ := (hcrit_iff (g w)).mp h0
    have h1 := mem_ball_zero_iff.mp hw
    have h2 := hM_le j
    rw [← hj, hg_eq w hw] at h2
    dsimp only [id] at h2
    linarith
  have hg_an : AnalyticOnNhd ℂ g (ball (0 : ℂ) M) :=
    analyticOnNhd_of_continuousOn_comp_eq isOpen_ball (fun z _ => P.differentiable.analyticAt z)
      (fun _ _ => analyticAt_id) hg_cont (fun _ _ => Set.mem_univ _) hg_eq hg_deriv_ne
  have hg_inj : Set.InjOn g (ball (0 : ℂ) M) := by
    intro w₁ hw₁ w₂ hw₂ heq
    calc w₁ = P.eval (g w₁) := (hg_eq w₁ hw₁).symm
      _ = P.eval (g w₂) := by rw [heq]
      _ = w₂ := hg_eq w₂ hw₂
  have hg'0 : deriv g 0 = 1 := by
    have hev : (fun w : ℂ => P.eval (g w)) =ᶠ[𝓝 (0 : ℂ)] id :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self hM_pos)) hg_eq
    have hd := (P.hasDerivAt (g 0)).comp 0 (hg_an 0 (mem_ball_self hM_pos)).differentiableAt.hasDerivAt
    have hd_id := (hd.congr_of_eventuallyEq hev.symm).deriv
    rw [hasDerivAt_id (0 : ℂ) |>.deriv] at hd_id
    rw [hg0, hP_deriv, hP'0, one_mul] at hd_id
    exact hd_id.symm
  let f : ℂ → ℂ := fun z => g ((M : ℂ) * z) / (M : ℂ)
  have hM_ne : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
  have hm_ball : ∀ z ∈ ball (0 : ℂ) 1, (M : ℂ) * z ∈ ball (0 : ℂ) M := by
    intro z hz
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
    nlinarith [mem_ball_zero_iff.mp hz]
  have hf_an : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1) := by
    intro z hz
    have hM_an : AnalyticAt ℂ (fun w : ℂ => (M : ℂ) * w) z := analyticAt_const.mul analyticAt_id
    have hcomp : AnalyticAt ℂ (fun w : ℂ => g ((M : ℂ) * w)) z :=
      AnalyticAt.comp (g := g) (f := fun w : ℂ => (M : ℂ) * w)
        (hg_an ((M : ℂ) * z) (hm_ball z hz)) hM_an
    exact hcomp.div analyticAt_const hM_ne
  have hf_inj : Set.InjOn f (ball (0 : ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 : g ((M : ℂ) * z₁) = g ((M : ℂ) * z₂) := by
      dsimp [f] at heq
      exact div_left_inj₀ hM_ne |>.mp heq
    exact mul_left_cancel₀ hM_ne (hg_inj (hm_ball z₁ hz₁) (hm_ball z₂ hz₂) h1)
  have hf0 : f 0 = 0 := by simp [f, hg0]
  have hf'0 : deriv f 0 = 1 := by
    have h1 := (hg_an ((M : ℂ) * 0) (hm_ball 0 (mem_ball_self zero_lt_one))).differentiableAt.hasDerivAt
    have h2 : HasDerivAt (fun w : ℂ => (M : ℂ) * w) (M : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (M : ℂ)
    have hd : HasDerivAt f (deriv g ((M : ℂ) * 0) * (M : ℂ) / (M : ℂ)) 0 :=
      (h1.comp 0 h2).div_const (M : ℂ)
    rw [hd.deriv, mul_zero, hg'0, one_mul, div_self hM_ne]
  have hnot_img : ζ k₀ / (M : ℂ) ∉ f '' ball (0 : ℂ) 1 := by
    rintro ⟨z, hz, hfz⟩
    have heq_g : g ((M : ℂ) * z) = ζ k₀ := by
      dsimp [f] at hfz
      have h1 := congrArg (· * (M : ℂ)) hfz
      rw [div_mul_cancel₀ _ hM_ne, div_mul_cancel₀ _ hM_ne] at h1
      exact h1
    have hp_val := hg_eq ((M : ℂ) * z) (hm_ball z hz)
    dsimp only [id] at hp_val
    rw [heq_g] at hp_val
    have hlt := mem_ball_zero_iff.mp (hm_ball z hz)
    rw [← hp_val, hk₀] at hlt
    linarith
  have hnot_ball : ζ k₀ / (M : ℂ) ∉ ball (0 : ℂ) ((1 : ℝ) / 4) :=
    fun hmem => hnot_img (koebe_quarter hf_an hf_inj hf0 hf'0 hmem)
  have hge_q : 1 / 4 ≤ ‖ζ k₀ / (M : ℂ)‖ := by
    rw [mem_ball_zero_iff, not_lt] at hnot_ball
    exact hnot_ball
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le] at hge_q
  refine ⟨k₀, ?_⟩
  rw [norm_div, hk₀]
  have hζ_pos : 0 < ‖ζ k₀‖ := norm_pos_iff.mpr (hζ k₀)
  have hM_le_4 : M ≤ 4 * ‖ζ k₀‖ := by
    have h1 := (le_div_iff₀ hM_pos).mp hge_q
    linarith
  exact (div_le_iff₀ hζ_pos).mpr hM_le_4


end DUKSB
