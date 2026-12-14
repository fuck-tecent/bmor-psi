import Mathlib

open Complex Real MeasureTheory Metric

namespace ErdosPoissonTransfer

private noncomputable def ρ0 : ℝ := 999999 / 1000000

private lemma hρ0_pos : 0 < ρ0 := by norm_num [ρ0]
private lemma hρ0_lt_one : ρ0 < 1 := by norm_num [ρ0]

private noncomputable def ζ0 (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private lemma norm_ζ0 (t : ℝ) : ‖ζ0 t‖ = 1 := by
  simp [ζ0]

private lemma ζ0_continuous : Continuous ζ0 :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)

private lemma norm_ζ0_add_ρ0_pos (t : ℝ) : 0 < ‖ζ0 t + (ρ0 : ℂ)‖ := by
  rw [norm_pos_iff]
  intro h
  have h1 : ‖ζ0 t‖ = ‖-(ρ0 : ℂ)‖ := by
    have : ζ0 t = -(ρ0 : ℂ) := eq_neg_of_add_eq_zero_left h
    rw [this]
  rw [norm_ζ0, norm_neg, Complex.norm_real, Real.norm_of_nonneg hρ0_pos.le] at h1
  linarith [hρ0_lt_one]

private lemma one_add_ρ0_mul_ζ0_ne_zero (t : ℝ) : 1 + (ρ0 : ℂ) * ζ0 t ≠ 0 := by
  intro h
  have h1 : ‖(ρ0 : ℂ) * ζ0 t‖ = ‖(-1 : ℂ)‖ := by
    have : (ρ0 : ℂ) * ζ0 t = -1 := eq_neg_of_add_eq_zero_right h
    rw [this]
  rw [norm_mul, norm_ζ0, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ0_pos.le,
    norm_neg, norm_one] at h1
  linarith [hρ0_lt_one]

private lemma one_sub_ρ0_mul_ne_zero {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) :
    1 - (ρ0 : ℂ) * w ≠ 0 := by
  intro h
  have h1 : (ρ0 : ℂ) * w = 1 := (sub_eq_zero.mp h).symm
  have h2 : ‖(ρ0 : ℂ) * w‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0_pos.le] at h2
  have hw1 : ‖w‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hw
  have hle : ρ0 * ‖w‖ ≤ ρ0 * 1 := mul_le_mul_of_nonneg_left hw1 hρ0_pos.le
  linarith [hρ0_lt_one]

private noncomputable def mobius (w : ℂ) : ℂ :=
  (w - (ρ0 : ℂ)) / (1 - (ρ0 : ℂ) * w)

private lemma mobius_zero : mobius 0 = -(ρ0 : ℂ) := by
  simp [mobius]

private lemma norm_mobius_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : ‖mobius w‖ = 1 := by
  have hne : 1 - (ρ0 : ℂ) * w ≠ 0 :=
    one_sub_ρ0_mul_ne_zero (by simp [mem_closedBall, dist_zero_right, hw])
  rw [mobius, norm_div]
  have hden : ‖1 - (ρ0 : ℂ) * w‖ = ‖w - (ρ0 : ℂ)‖ := by
    have hmul : w * (starRingEnd ℂ w - (ρ0 : ℂ)) = 1 - (ρ0 : ℂ) * w := by
      have hw2 : w * starRingEnd ℂ w = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]
        norm_num
      calc
        w * (starRingEnd ℂ w - (ρ0 : ℂ)) = w * starRingEnd ℂ w - (ρ0 : ℂ) * w := by ring
        _ = 1 - (ρ0 : ℂ) * w := by rw [hw2]
    rw [← hmul, norm_mul, hw, one_mul]
    have hconj : starRingEnd ℂ (w - (ρ0 : ℂ)) = starRingEnd ℂ w - (ρ0 : ℂ) := by
      simp [map_sub]
    rw [← hconj, Complex.norm_conj]
  rw [hden, div_self]
  rw [← hden]
  exact norm_ne_zero_iff.mpr hne

private lemma mobius_injOn_sphere : Set.InjOn mobius (sphere (0 : ℂ) 1) := by
  intro w₁ hw₁ w₂ hw₂ h
  have h1 : 1 - (ρ0 : ℂ) * w₁ ≠ 0 :=
    one_sub_ρ0_mul_ne_zero (sphere_subset_closedBall hw₁)
  have h2 : 1 - (ρ0 : ℂ) * w₂ ≠ 0 :=
    one_sub_ρ0_mul_ne_zero (sphere_subset_closedBall hw₂)
  simp only [mobius] at h
  rw [div_eq_div_iff h1 h2] at h
  have hsub : (1 - (ρ0 : ℂ) ^ 2) * (w₁ - w₂) = 0 := by linear_combination h
  have hρ2 : (1 : ℂ) - (ρ0 : ℂ) ^ 2 ≠ 0 := by
    have : (1 : ℝ) - ρ0 ^ 2 ≠ 0 := by nlinarith [hρ0_pos, hρ0_lt_one]
    exact_mod_cast this
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hρ2)

private lemma mobius_analyticOnNhd : AnalyticOnNhd ℂ mobius (closedBall (0 : ℂ) 1) := by
  intro w hw
  have hnum : AnalyticAt ℂ (fun z : ℂ => z - (ρ0 : ℂ)) w :=
    analyticAt_id.sub analyticAt_const
  have hden : AnalyticAt ℂ (fun z : ℂ => 1 - (ρ0 : ℂ) * z) w :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  exact hnum.div hden (one_sub_ρ0_mul_ne_zero hw)

private noncomputable def pkernel (t : ℝ) : ℝ :=
  (1 - ρ0 ^ 2) / ‖ζ0 t + (ρ0 : ℂ)‖ ^ 2

private lemma pkernel_pos (t : ℝ) : 0 < pkernel t := by
  unfold pkernel
  have h1 : 0 < 1 - ρ0 ^ 2 := by nlinarith [hρ0_pos, hρ0_lt_one]
  exact div_pos h1 (sq_pos_of_pos (norm_ζ0_add_ρ0_pos t))

private lemma pkernel_continuous : Continuous pkernel := by
  unfold pkernel
  refine continuous_const.div ?_ (fun t => (sq_pos_of_pos (norm_ζ0_add_ρ0_pos t)).ne')
  exact ((ζ0_continuous.add continuous_const).norm).pow 2

private noncomputable def θfun (t : ℝ) : ℝ :=
  -Real.pi + ∫ s in (-Real.pi)..t, pkernel s

private lemma θfun_hasDerivAt (t : ℝ) : HasDerivAt θfun (pkernel t) t := by
  have h1 := intervalIntegral.integral_hasDerivAt_right
    (pkernel_continuous.intervalIntegrable (-Real.pi) t)
    (pkernel_continuous.stronglyMeasurableAtFilter _ _)
    pkernel_continuous.continuousAt
  exact h1.const_add (-Real.pi)

private lemma θfun_strictMono : StrictMono θfun := by
  refine strictMono_of_deriv_pos (fun t => ?_)
  rw [(θfun_hasDerivAt t).deriv]
  exact pkernel_pos t

private lemma θfun_neg_pi : θfun (-Real.pi) = -Real.pi := by
  simp [θfun]

private lemma exp_I_θfun (t : ℝ) :
    Complex.exp ((θfun t : ℂ) * Complex.I) = (ζ0 t + (ρ0 : ℂ)) / (1 + (ρ0 : ℂ) * ζ0 t) := by
  let q : ℝ → ℂ := fun s =>
    ((ζ0 s + (ρ0 : ℂ)) / (1 + (ρ0 : ℂ) * ζ0 s)) * Complex.exp (-((θfun s : ℂ) * Complex.I))
  have hq_deriv : ∀ s : ℝ, HasDerivAt q 0 s := by
    intro s
    have hζ : HasDerivAt ζ0 (Complex.I * ζ0 s) s := by
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * Complex.I) Complex.I s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const Complex.I
      exact (h1.cexp).congr_deriv (by simp [ζ0, mul_comm])
    have hnum : HasDerivAt (fun x => ζ0 x + (ρ0 : ℂ)) (Complex.I * ζ0 s) s :=
      hζ.add_const _
    have hden : HasDerivAt (fun x => 1 + (ρ0 : ℂ) * ζ0 x) ((ρ0 : ℂ) * (Complex.I * ζ0 s)) s := by
      simpa using (hζ.const_mul (ρ0 : ℂ)).const_add (1 : ℂ)
    have hne : 1 + (ρ0 : ℂ) * ζ0 s ≠ 0 := one_add_ρ0_mul_ζ0_ne_zero s
    have hfrac := hnum.div hden hne
    have hθc : HasDerivAt (fun x : ℝ => -((θfun x : ℂ) * Complex.I))
        (-(pkernel s : ℂ) * Complex.I) s := by
      have h1 : HasDerivAt (fun x : ℝ => (θfun x : ℂ)) (pkernel s : ℂ) s :=
        (θfun_hasDerivAt s).ofReal_comp
      have h2 : HasDerivAt (fun x : ℝ => (θfun x : ℂ) * Complex.I)
          ((pkernel s : ℂ) * Complex.I) s := h1.mul_const Complex.I
      exact (h2.neg).congr_deriv (by ring)
    have hexp := hθc.cexp
    have hprod := hfrac.mul hexp
    have hnormsq : ((‖ζ0 s + (ρ0 : ℂ)‖ ^ 2 : ℝ) : ℂ) * ζ0 s =
        (ζ0 s + (ρ0 : ℂ)) * (1 + (ρ0 : ℂ) * ζ0 s) := by
      have hconj : starRingEnd ℂ (ζ0 s) * ζ0 s = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_ζ0]
        norm_num
      have h1 : ((‖ζ0 s + (ρ0 : ℂ)‖ ^ 2 : ℝ) : ℂ) =
          (ζ0 s + (ρ0 : ℂ)) * starRingEnd ℂ (ζ0 s + (ρ0 : ℂ)) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1, map_add, Complex.conj_ofReal]
      calc
        (ζ0 s + (ρ0 : ℂ)) * (starRingEnd ℂ (ζ0 s) + (ρ0 : ℂ)) * ζ0 s
            = (ζ0 s + (ρ0 : ℂ)) * (starRingEnd ℂ (ζ0 s) * ζ0 s + (ρ0 : ℂ) * ζ0 s) := by ring
        _ = (ζ0 s + (ρ0 : ℂ)) * (1 + (ρ0 : ℂ) * ζ0 s) := by rw [hconj]
    have hns_ne : ((‖ζ0 s + (ρ0 : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (sq_pos_of_pos (norm_ζ0_add_ρ0_pos s)).ne'
    have hzero :
        ((Complex.I * ζ0 s * (1 + (ρ0 : ℂ) * ζ0 s) -
            (ζ0 s + (ρ0 : ℂ)) * ((ρ0 : ℂ) * (Complex.I * ζ0 s))) /
            (1 + (ρ0 : ℂ) * ζ0 s) ^ 2) *
          Complex.exp (-((θfun s : ℂ) * Complex.I)) +
        ((ζ0 s + (ρ0 : ℂ)) / (1 + (ρ0 : ℂ) * ζ0 s)) *
          (Complex.exp (-((θfun s : ℂ) * Complex.I)) * (-(pkernel s : ℂ) * Complex.I)) = 0 := by
      have hpk : (pkernel s : ℂ) = ((1 : ℂ) - (ρ0 : ℂ) ^ 2) / ((‖ζ0 s + (ρ0 : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        unfold pkernel
        push_cast
        rfl
      rw [hpk]
      have hnum_simp :
          Complex.I * ζ0 s * (1 + (ρ0 : ℂ) * ζ0 s) -
            (ζ0 s + (ρ0 : ℂ)) * ((ρ0 : ℂ) * (Complex.I * ζ0 s)) =
          Complex.I * ζ0 s * (1 - (ρ0 : ℂ) ^ 2) := by ring
      rw [hnum_simp]
      have hden_ne : (1 + (ρ0 : ℂ) * ζ0 s) ^ 2 * ((‖ζ0 s + (ρ0 : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hne) hns_ne
      apply mul_right_cancel₀ hden_ne
      rw [zero_mul]
      set D : ℂ := 1 + (ρ0 : ℂ) * ζ0 s
      set N : ℂ := ((‖ζ0 s + (ρ0 : ℂ)‖ ^ 2 : ℝ) : ℂ)
      set E : ℂ := Complex.exp (-((θfun s : ℂ) * Complex.I))
      have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hne
      have hterm1 :
          (Complex.I * ζ0 s * (1 - (ρ0 : ℂ) ^ 2) / D ^ 2 * E) * (D ^ 2 * N) =
            Complex.I * (1 - (ρ0 : ℂ) ^ 2) * E * (N * ζ0 s) := by
        have h1 : (Complex.I * ζ0 s * (1 - (ρ0 : ℂ) ^ 2) / D ^ 2 * E) * (D ^ 2 * N) =
            ((Complex.I * ζ0 s * (1 - (ρ0 : ℂ) ^ 2)) / D ^ 2 * D ^ 2) * (E * N) := by ring
        rw [h1, div_mul_cancel₀ _ hD2]
        ring
      have hterm2 :
          ((ζ0 s + (ρ0 : ℂ)) / D * (E * (-(((1 : ℂ) - (ρ0 : ℂ) ^ 2) / N) * Complex.I))) *
              (D ^ 2 * N) =
            -(Complex.I * (1 - (ρ0 : ℂ) ^ 2) * E * ((ζ0 s + (ρ0 : ℂ)) * D)) := by
        have h1 :
            ((ζ0 s + (ρ0 : ℂ)) / D * (E * (-(((1 : ℂ) - (ρ0 : ℂ) ^ 2) / N) * Complex.I))) *
                (D ^ 2 * N) =
              -(((ζ0 s + (ρ0 : ℂ)) / D * D) * (((1 : ℂ) - (ρ0 : ℂ) ^ 2) / N * N) *
                (D * E * Complex.I)) := by ring
        rw [h1, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hns_ne]
        ring
      rw [add_mul, hterm1, hterm2]
      have hcomb :
          Complex.I * (1 - (ρ0 : ℂ) ^ 2) * E * (N * ζ0 s) +
            -(Complex.I * (1 - (ρ0 : ℂ) ^ 2) * E * ((ζ0 s + (ρ0 : ℂ)) * D)) =
          Complex.I * (1 - (ρ0 : ℂ) ^ 2) * E * (N * ζ0 s - (ζ0 s + (ρ0 : ℂ)) * D) := by ring
      rw [hcomb, hnormsq, sub_self, mul_zero]
    exact hprod.congr_deriv hzero
  have hconst : q t = q (-Real.pi) := is_const_of_deriv_eq_zero
    (fun s => (hq_deriv s).differentiableAt)
    (fun s => (hq_deriv s).deriv) t (-Real.pi)
  have hq0 : q (-Real.pi) = 1 := by
    have hζp : ζ0 (-Real.pi) = -1 := by
      simp [ζ0, Complex.exp_neg, Complex.exp_pi_mul_I]
    have hne : (1 : ℂ) - (ρ0 : ℂ) ≠ 0 := by
      have : (1 : ℝ) - ρ0 ≠ 0 := by linarith [hρ0_lt_one]
      exact_mod_cast this
    simp only [q, hζp, θfun_neg_pi]
    have hexp : Complex.exp (-(((-Real.pi : ℝ) : ℂ) * Complex.I)) = -1 := by
      simp [Complex.exp_pi_mul_I]
    rw [hexp]
    have hdiv : (-1 + (ρ0 : ℂ)) / (1 + (ρ0 : ℂ) * -1) = -1 := by
      rw [div_eq_iff (by simpa [mul_neg, mul_one, sub_eq_add_neg] using hne)]
      ring
    rw [hdiv]
    norm_num
  have hqt : q t = 1 := hconst.trans hq0
  have hinv := congrArg (fun z : ℂ => z * Complex.exp ((θfun t : ℂ) * Complex.I)) hqt
  simpa [q, mul_assoc, ← Complex.exp_add] using hinv.symm

private lemma mobius_exp_I_θfun (t : ℝ) :
    mobius (Complex.exp ((θfun t : ℂ) * Complex.I)) = ζ0 t := by
  rw [exp_I_θfun t, mobius]
  have hne : 1 + (ρ0 : ℂ) * ζ0 t ≠ 0 := one_add_ρ0_mul_ζ0_ne_zero t
  have hρ2 : (1 : ℂ) - (ρ0 : ℂ) ^ 2 ≠ 0 := by
    have : (1 : ℝ) - ρ0 ^ 2 ≠ 0 := by nlinarith [hρ0_pos, hρ0_lt_one]
    exact_mod_cast this
  have hden : 1 - (ρ0 : ℂ) * ((ζ0 t + (ρ0 : ℂ)) / (1 + (ρ0 : ℂ) * ζ0 t)) ≠ 0 := by
    rw [ne_eq, sub_eq_zero]
    intro h
    have h2 : (1 + (ρ0 : ℂ) * ζ0 t) = (ρ0 : ℂ) * (ζ0 t + (ρ0 : ℂ)) := by
      have := congrArg (fun z => z * (1 + (ρ0 : ℂ) * ζ0 t)) h
      field_simp [hne] at this
      exact this
    apply hρ2
    linear_combination h2
  rw [div_eq_iff hden]
  apply mul_right_cancel₀ hne
  have hmul_div : ∀ a : ℂ, a / (1 + (ρ0 : ℂ) * ζ0 t) * (1 + (ρ0 : ℂ) * ζ0 t) = a :=
    fun a => div_mul_cancel₀ a hne
  calc
    ((ζ0 t + (ρ0 : ℂ)) / (1 + (ρ0 : ℂ) * ζ0 t) - (ρ0 : ℂ)) * (1 + (ρ0 : ℂ) * ζ0 t)
        = (ζ0 t + (ρ0 : ℂ)) - (ρ0 : ℂ) * (1 + (ρ0 : ℂ) * ζ0 t) := by
          rw [sub_mul, hmul_div]
    _ = ζ0 t * (1 + (ρ0 : ℂ) * ζ0 t) - ζ0 t * (ρ0 : ℂ) * (ζ0 t + (ρ0 : ℂ)) := by ring
    _ = ζ0 t * (1 - (ρ0 : ℂ) * ((ζ0 t + (ρ0 : ℂ)) / (1 + (ρ0 : ℂ) * ζ0 t))) *
          (1 + (ρ0 : ℂ) * ζ0 t) := by
          rw [mul_sub, mul_one, sub_mul]
          congr 1
          have h1 := hmul_div (ζ0 t + (ρ0 : ℂ))
          linear_combination -(ζ0 t * (ρ0 : ℂ)) * h1

private lemma θfun_pi : θfun Real.pi = Real.pi := by
  have hexp_pi : Complex.exp ((θfun Real.pi : ℂ) * Complex.I) = -1 := by
    rw [exp_I_θfun Real.pi]
    have hζp : ζ0 Real.pi = -1 := by simp [ζ0]
    rw [hζp]
    have hne : (1 : ℂ) + (ρ0 : ℂ) * -1 ≠ 0 := by
      have : (1 : ℝ) - ρ0 ≠ 0 := by linarith [hρ0_lt_one]
      have : (1 : ℂ) - (ρ0 : ℂ) ≠ 0 := by exact_mod_cast this
      simpa [sub_eq_add_neg] using this
    rw [div_eq_iff hne]
    ring
  have hexp_eq : Complex.exp (((θfun Real.pi - Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    push_cast
    rw [sub_mul, Complex.exp_sub, hexp_pi, Complex.exp_pi_mul_I]
    norm_num
  rw [Complex.exp_eq_one_iff] at hexp_eq
  obtain ⟨k, hk⟩ := hexp_eq
  have hk_real : θfun Real.pi - Real.pi = (k : ℝ) * (2 * Real.pi) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    push_cast at hk
    have hk' : ((θfun Real.pi - Real.pi : ℝ) : ℂ) * Complex.I =
        (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination hk
    exact_mod_cast mul_right_cancel₀ hI hk'
  have hgt : -Real.pi < θfun Real.pi := by
    rw [← θfun_neg_pi]
    exact θfun_strictMono (by linarith [Real.pi_pos])
  have hk_ge : 0 ≤ k := by
    by_contra hlt
    push Not at hlt
    have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
    nlinarith [Real.pi_pos]
  have hk_le : k ≤ 0 := by
    by_contra hgt_k
    push Not at hgt_k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt_k
    have hpi_lt : Real.pi < θfun Real.pi := by nlinarith [Real.pi_pos]
    have hcont : ContinuousOn θfun (Set.Icc (-Real.pi) Real.pi) :=
      (continuous_iff_continuousAt.mpr (fun t => (θfun_hasDerivAt t).continuousAt)).continuousOn
    have hmem : Real.pi ∈ Set.Ioo (θfun (-Real.pi)) (θfun Real.pi) := by
      rw [θfun_neg_pi]
      exact ⟨by linarith [Real.pi_pos], hpi_lt⟩
    obtain ⟨t₀, ht₀, hval⟩ := intermediate_value_Ioo (by linarith [Real.pi_pos]) hcont hmem
    have hζ_eq : ζ0 t₀ = -1 := by
      have := mobius_exp_I_θfun t₀
      rw [hval, Complex.exp_pi_mul_I] at this
      have hmob_neg1 : mobius (-1) = -1 := by
        simp only [mobius]
        have hne : (1 : ℂ) - (ρ0 : ℂ) * -1 ≠ 0 := by
          have : (1 : ℝ) + ρ0 ≠ 0 := by linarith [hρ0_pos]
          have : (1 : ℂ) + (ρ0 : ℂ) ≠ 0 := by exact_mod_cast this
          simpa [sub_neg_eq_add] using this
        rw [div_eq_iff hne]
        ring
      rw [hmob_neg1] at this
      exact this.symm
    have hcos : Real.cos t₀ = -1 := by
      have := congrArg Complex.re hζ_eq
      simpa [ζ0, Complex.exp_ofReal_mul_I_re] using this
    have hcos_gt : -1 < Real.cos t₀ := by
      by_cases h0 : 0 ≤ t₀
      · have h1 := Real.strictAntiOn_cos (a := t₀) (b := Real.pi)
          (Set.mem_Icc.mpr ⟨h0, ht₀.2.le⟩)
          (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) ht₀.2
        simpa [Real.cos_pi] using h1
      · push Not at h0
        have h1 := Real.strictAntiOn_cos (a := -t₀) (b := Real.pi)
          (Set.mem_Icc.mpr ⟨by linarith, by linarith [ht₀.1]⟩)
          (Set.mem_Icc.mpr ⟨Real.pi_pos.le, le_rfl⟩) (by linarith [ht₀.1])
        simpa [Real.cos_neg, Real.cos_pi] using h1
    linarith
  have hk0 : k = 0 := le_antisymm hk_le hk_ge
  rw [hk0] at hk_real
  simp at hk_real
  linarith

private lemma circleAverage_eq_Icc_neg_pi_pi (h : ℂ → ℝ) :
    circleAverage h 0 1 = (2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi, h (ζ0 θ) := by
  rw [Real.circleAverage_def]
  simp only [smul_eq_mul, circleMap, zero_add, Complex.ofReal_one, one_mul]
  congr 1
  have hper : Function.Periodic (fun θ : ℝ => h (ζ0 θ)) (2 * Real.pi) := by
    intro θ
    have : ζ0 (θ + 2 * Real.pi) = ζ0 θ := by
      simp [ζ0, add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I]
    simp [this]
  have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
  have h2 : (-Real.pi) + 2 * Real.pi = Real.pi := by ring
  have h3 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
  rw [h2, h3] at h1
  exact h1.symm

private lemma poisson_change_of_vars (h : ℂ → ℝ) (hh : ContinuousOn h (sphere (0 : ℂ) 1)) :
    circleAverage (fun w => h (mobius w)) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, pkernel t * h (ζ0 t) := by
  rw [circleAverage_eq_Icc_neg_pi_pi]
  congr 1
  let H : ℝ → ℝ := fun u => h (mobius (ζ0 u))
  have hH_cont : Continuous H := by
    have h1 : Continuous (fun u : ℝ => mobius (ζ0 u)) :=
      (mobius_analyticOnNhd.continuousOn).comp_continuous ζ0_continuous (fun u => by
        rw [mem_closedBall, dist_zero_right, norm_ζ0])
    exact hh.comp_continuous h1 (fun u => by
      rw [mem_sphere, dist_zero_right]
      exact norm_mobius_of_norm_eq_one (norm_ζ0 u))
  have hcov := intervalIntegral.integral_comp_mul_deriv
    (f := θfun) (f' := pkernel) (g := H)
    (a := -Real.pi) (b := Real.pi)
    (fun t _ => θfun_hasDerivAt t)
    (pkernel_continuous.continuousOn)
    hH_cont
  rw [θfun_neg_pi, θfun_pi] at hcov
  rw [← hcov]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  change h (mobius (Complex.exp ((θfun t : ℂ) * Complex.I))) * pkernel t = pkernel t * h (ζ0 t)
  rw [mobius_exp_I_θfun, mul_comm]

private lemma poisson_kernel_avg :
    (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, pkernel t = 1 := by
  have h := poisson_change_of_vars (fun _ => (1 : ℝ)) continuousOn_const
  simpa [circleAverage_const] using h.symm

end ErdosPoissonTransfer

theorem Conjectures.Erdos.SmoothTriplesPoissonPolynomialTransfer : (by
  classical
  exact
    let ρ : ℝ := 999999 / 1000000
    let ζ := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)
    let g := fun z : ℂ => min (‖1+z‖-1) (((639 : ℝ)/1250 + ‖z‖^2)/2)
    let ok := fun f : Polynomial ℂ =>
      f.eval (-(ρ : ℂ)) = 0 ∧
      (∀ t : ℝ, ‖f.eval (ζ t)‖ ≤ 2 ∧ 1/10 ≤ ‖1 + f.eval (ζ t)‖) ∧
      (∫ t in (-Real.pi)..Real.pi,
        (1-ρ^2) * g (f.eval (ζ t)) / ‖ζ t + (ρ : ℂ)‖^2) ≤
          -2 * Real.pi / 100000000000
    ∀ (f F : Polynomial ℂ) (W A : ℝ), ok f → 0 ≤ W → 0 < A →
      (∀ z : ℂ, ‖z‖ ≤ 2 → 1/10 ≤ ‖1+z‖ → ‖F.eval z‖ ≤ A * Real.exp (W * g z)) →
      ‖F.eval 0‖ ≤ A * Real.exp (-W / 100000000000)) := by
  classical
  intro ρ ζ g ok f F W A hok hW hA hF
  rcases hok with ⟨hfρ, hf_bd, hf_int⟩
  by_cases hF0 : F.eval 0 = 0
  · rw [hF0, norm_zero]
    positivity
  let G : ℂ → ℂ := fun w => (F.comp f).eval (ErdosPoissonTransfer.mobius w)
  have hG0 : G 0 = F.eval 0 := by
    have hρeq : ErdosPoissonTransfer.ρ0 = ρ := rfl
    simp only [G, Polynomial.eval_comp, ErdosPoissonTransfer.mobius_zero, hρeq, hfρ]
  have hG0_ne : G 0 ≠ 0 := by rwa [hG0]
  have hG_an : AnalyticOnNhd ℂ G (closedBall (0 : ℂ) 1) := by
    have hpoly : AnalyticOnNhd ℂ (fun z : ℂ => (F.comp f).eval z) Set.univ := by
      have hdiff : Differentiable ℂ (fun z : ℂ => (F.comp f).eval z) :=
        fun z => (F.comp f).differentiableAt
      exact hdiff.differentiableOn.analyticOnNhd isOpen_univ
    exact hpoly.comp ErdosPoissonTransfer.mobius_analyticOnNhd (Set.mapsTo_univ _ _)
  have hjensen := hG_an.circleAverage_log_norm (c := 0) (R := 1) hG0_ne
  have hsum_nonneg :
      0 ≤ ∑ᶠ u, MeromorphicOn.divisor G (closedBall (0 : ℂ) |1|) u *
        Real.log (1 * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_nonneg (fun u => ?_)
    by_cases hu : u ∈ closedBall (0 : ℂ) |(1 : ℝ)|
    · by_cases hu0 : u = 0
      · subst hu0
        simp
      · have hdiv : 0 ≤ (MeromorphicOn.divisor G (closedBall (0 : ℂ) |1|) u : ℝ) := by
          have hG_an' : AnalyticOnNhd ℂ G (closedBall (0 : ℂ) |(1 : ℝ)|) := by
            simpa using hG_an
          exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hG_an') u
        have hu_le : ‖u‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hu
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hlog : 0 ≤ Real.log (1 * ‖(0 : ℂ) - u‖⁻¹) := by
          rw [zero_sub, norm_neg, one_mul]
          exact Real.log_nonneg (one_le_inv₀ hu_pos |>.mpr hu_le)
        exact mul_nonneg hdiv hlog
    · have h0 : MeromorphicOn.divisor G (closedBall (0 : ℂ) |1|) u = 0 :=
        Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu
      simp [h0]
  have hlog_le_avg : Real.log ‖F.eval 0‖ ≤ circleAverage (fun w => Real.log ‖G w‖) 0 1 := by
    rw [← hG0]
    linarith [hjensen]
  let h : ℂ → ℝ := fun z => Real.log A + W * g (f.eval z)
  have hh_cont : Continuous h := by
    have hf_cont : Continuous (fun z => f.eval z) := f.continuous
    have hg_cont : Continuous g := by
      unfold g
      exact (((continuous_const.add continuous_id).norm.sub continuous_const).min
        ((continuous_const.add (continuous_norm.pow 2)).div_const 2))
    exact continuous_const.add (continuous_const.mul (hg_cont.comp hf_cont))
  have hG_int : CircleIntegrable (fun w => Real.log ‖G w‖) 0 1 := by
    have h1 := (hG_an.mono sphere_subset_closedBall).meromorphicOn
    simpa using h1.circleIntegrable_log_norm
  have hh_int : CircleIntegrable (fun w => h (ErdosPoissonTransfer.mobius w)) 0 1 := by
    have hmob_cont : ContinuousOn (fun w => h (ErdosPoissonTransfer.mobius w)) (sphere (0 : ℂ) 1) := by
      refine hh_cont.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
      exact (ErdosPoissonTransfer.mobius_analyticOnNhd.continuousOn).mono sphere_subset_closedBall
    exact hmob_cont.circleIntegrable (by positivity)
  have hpoly_ne : F.comp f ≠ 0 := by
    intro h0
    apply hF0
    have := congrArg (fun P => P.eval (-(ρ : ℂ))) h0
    simpa [Polynomial.eval_comp, hfρ] using this
  have hzeros_fin : {w ∈ sphere (0 : ℂ) 1 | G w = 0}.Finite := by
    have hroots : ((F.comp f).roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
    have himg : (ErdosPoissonTransfer.mobius '' {w ∈ sphere (0 : ℂ) 1 | G w = 0}).Finite := by
      refine hroots.subset ?_
      rintro z ⟨w, ⟨_, hGw⟩, rfl⟩
      simp only [Finset.mem_coe, Multiset.mem_toFinset,
        Polynomial.mem_roots hpoly_ne, Polynomial.IsRoot.def]
      exact hGw
    exact Set.Finite.of_finite_image himg
      (ErdosPoissonTransfer.mobius_injOn_sphere.mono (fun w hw => hw.1))
  have havg_le :
      circleAverage (fun w => Real.log ‖G w‖) 0 1 ≤
        circleAverage (fun w => h (ErdosPoissonTransfer.mobius w)) 0 1 := by
    rw [Real.circleAverage_def, Real.circleAverage_def]
    simp only [smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hI1 : IntervalIntegrable (fun θ => Real.log ‖G (circleMap 0 1 θ)‖) volume 0 (2 * Real.pi) :=
      hG_int
    have hI2 : IntervalIntegrable (fun θ => h (ErdosPoissonTransfer.mobius (circleMap 0 1 θ)))
        volume 0 (2 * Real.pi) := hh_int
    refine intervalIntegral.integral_mono_ae_restrict (by positivity) hI1 hI2 ?_
    have hpre_fin : ({θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | G (circleMap 0 1 θ) = 0}).Finite := by
      have hinj : Set.InjOn (circleMap (0 : ℂ) 1) (Set.Ico 0 (2 * Real.pi)) := by
        intro θ₁ h₁ θ₂ h₂ heq
        simp only [circleMap, zero_add, Complex.ofReal_one, one_mul] at heq
        rw [Complex.exp_eq_exp_iff_exists_int] at heq
        obtain ⟨n, hn⟩ := heq
        have hn_real : θ₁ = θ₂ + (n : ℝ) * (2 * Real.pi) := by
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          have hn' : (θ₁ : ℂ) * Complex.I = ((θ₂ + (n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            push_cast
            linear_combination hn
          exact_mod_cast mul_right_cancel₀ hI hn'
        have hn0 : n = 0 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
            nlinarith [h₁.1, h₂.2, Real.pi_pos]
          · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
            nlinarith [h₁.2, h₂.1, Real.pi_pos]
        rw [hn0] at hn_real
        simp at hn_real
        exact hn_real
      have hfin_ico : {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | G (circleMap 0 1 θ) = 0}.Finite := by
        have himg : (circleMap (0 : ℂ) 1 ''
            {θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) | G (circleMap 0 1 θ) = 0}).Finite := by
          refine hzeros_fin.subset ?_
          rintro w ⟨θ, ⟨_, hGθ⟩, rfl⟩
          exact ⟨by simp [circleMap], hGθ⟩
        exact Set.Finite.of_finite_image himg (hinj.mono (fun θ hθ => hθ.1))
      refine (hfin_ico.union (Set.finite_singleton (2 * Real.pi))).subset ?_
      intro θ ⟨hθ, hGθ⟩
      by_cases htop : θ = 2 * Real.pi
      · exact Or.inr htop
      · exact Or.inl ⟨⟨hθ.1, lt_of_le_of_ne hθ.2 htop⟩, hGθ⟩
    have hnull : volume {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | G (circleMap 0 1 θ) = 0} = 0 :=
      hpre_fin.measure_zero volume
    have hae : ∀ᵐ θ ∂volume.restrict (Set.Icc 0 (2 * Real.pi)),
        G (circleMap 0 1 θ) ≠ 0 := by
      rw [ae_restrict_iff' measurableSet_Icc]
      have hcompl : ∀ᵐ θ ∂volume, θ ∉ {θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | G (circleMap 0 1 θ) = 0} :=
        compl_mem_ae_iff.mpr hnull
      filter_upwards [hcompl] with θ hθ hmem hzero
      exact hθ ⟨hmem, hzero⟩
    filter_upwards [hae] with θ hGne
    have hmob_norm : ‖ErdosPoissonTransfer.mobius (circleMap 0 1 θ)‖ = 1 :=
      ErdosPoissonTransfer.norm_mobius_of_norm_eq_one (by simp [circleMap])
    obtain ⟨t, ht⟩ : ∃ t : ℝ, ErdosPoissonTransfer.mobius (circleMap 0 1 θ) = ζ t := by
      refine ⟨Complex.arg (ErdosPoissonTransfer.mobius (circleMap 0 1 θ)), ?_⟩
      have := Complex.norm_mul_exp_arg_mul_I (ErdosPoissonTransfer.mobius (circleMap 0 1 θ))
      rw [hmob_norm, Complex.ofReal_one, one_mul] at this
      exact this.symm
    have hbd := hf_bd t
    have hle : ‖G (circleMap 0 1 θ)‖ ≤ A * Real.exp (W * g (f.eval (ζ t))) := by
      simpa [G, Polynomial.eval_comp, ht] using hF (f.eval (ζ t)) hbd.1 hbd.2
    have hpos : 0 < ‖G (circleMap 0 1 θ)‖ := norm_pos_iff.mpr hGne
    have hlog := Real.log_le_log hpos hle
    rw [Real.log_mul hA.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    simpa [h, ht] using hlog
  have hcov := ErdosPoissonTransfer.poisson_change_of_vars h hh_cont.continuousOn
  have hsplit :
      (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi,
          ErdosPoissonTransfer.pkernel t * h (ErdosPoissonTransfer.ζ0 t) =
        Real.log A + W * ((2 * Real.pi)⁻¹ *
          ∫ t in (-Real.pi)..Real.pi,
            (1 - ρ ^ 2) * g (f.eval (ζ t)) / ‖ζ t + (ρ : ℂ)‖ ^ 2) := by
    have hpk_int : IntervalIntegrable ErdosPoissonTransfer.pkernel volume (-Real.pi) Real.pi :=
      ErdosPoissonTransfer.pkernel_continuous.intervalIntegrable _ _
    have hgf_cont : Continuous (fun t => ErdosPoissonTransfer.pkernel t * g (f.eval (ζ t))) := by
      have hf_cont : Continuous (fun t => f.eval (ζ t)) :=
        f.continuous.comp ErdosPoissonTransfer.ζ0_continuous
      have hg_cont : Continuous g := by
        unfold g
        exact (((continuous_const.add continuous_id).norm.sub continuous_const).min
          ((continuous_const.add (continuous_norm.pow 2)).div_const 2))
      exact ErdosPoissonTransfer.pkernel_continuous.mul (hg_cont.comp hf_cont)
    have hgf_int : IntervalIntegrable
        (fun t => ErdosPoissonTransfer.pkernel t * g (f.eval (ζ t))) volume (-Real.pi) Real.pi :=
      hgf_cont.intervalIntegrable _ _
    have heq_fn : ∀ t : ℝ,
        ErdosPoissonTransfer.pkernel t * h (ErdosPoissonTransfer.ζ0 t) =
          Real.log A * ErdosPoissonTransfer.pkernel t +
            W * (ErdosPoissonTransfer.pkernel t * g (f.eval (ζ t))) := by
      intro t
      change ErdosPoissonTransfer.pkernel t * (Real.log A + W * g (f.eval (ζ t))) = _
      ring
    simp_rw [heq_fn]
    rw [intervalIntegral.integral_add (hpk_int.const_mul _) (hgf_int.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have havg1 : (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, ErdosPoissonTransfer.pkernel t = 1 :=
      ErdosPoissonTransfer.poisson_kernel_avg
    have hrew : ∀ t : ℝ,
        ErdosPoissonTransfer.pkernel t * g (f.eval (ζ t)) =
          (1 - ρ ^ 2) * g (f.eval (ζ t)) / ‖ζ t + (ρ : ℂ)‖ ^ 2 := by
      intro t
      simp only [ErdosPoissonTransfer.pkernel, ErdosPoissonTransfer.ρ0, ErdosPoissonTransfer.ζ0, ρ, ζ]
      ring
    simp_rw [hrew]
    calc
      (2 * Real.pi)⁻¹ * (Real.log A * (∫ t in (-Real.pi)..Real.pi, ErdosPoissonTransfer.pkernel t) +
          W * ∫ t in (-Real.pi)..Real.pi, (1 - ρ ^ 2) * g (f.eval (ζ t)) / ‖ζ t + (ρ : ℂ)‖ ^ 2)
          = Real.log A * ((2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, ErdosPoissonTransfer.pkernel t) +
            W * ((2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi,
              (1 - ρ ^ 2) * g (f.eval (ζ t)) / ‖ζ t + (ρ : ℂ)‖ ^ 2) := by ring
      _ = Real.log A + W * ((2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi,
            (1 - ρ ^ 2) * g (f.eval (ζ t)) / ‖ζ t + (ρ : ℂ)‖ ^ 2) := by rw [havg1, mul_one]
  have hbound_log : Real.log ‖F.eval 0‖ ≤ Real.log A + -W / 100000000000 := by
    have h1 : Real.log ‖F.eval 0‖ ≤
        Real.log A + W * ((2 * Real.pi)⁻¹ *
          ∫ t in (-Real.pi)..Real.pi,
            (1 - ρ ^ 2) * g (f.eval (ζ t)) / ‖ζ t + (ρ : ℂ)‖ ^ 2) := by
      calc
        Real.log ‖F.eval 0‖ ≤ circleAverage (fun w => Real.log ‖G w‖) 0 1 := hlog_le_avg
        _ ≤ circleAverage (fun w => h (ErdosPoissonTransfer.mobius w)) 0 1 := havg_le
        _ = (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi,
              ErdosPoissonTransfer.pkernel t * h (ErdosPoissonTransfer.ζ0 t) := hcov
        _ = _ := hsplit
    have h2 : (2 * Real.pi)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi,
          (1 - ρ ^ 2) * g (f.eval (ζ t)) / ‖ζ t + (ρ : ℂ)‖ ^ 2 ≤ -1 / 100000000000 := by
      have hpi : 0 < 2 * Real.pi := by positivity
      calc
        (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi,
            (1 - ρ ^ 2) * g (f.eval (ζ t)) / ‖ζ t + (ρ : ℂ)‖ ^ 2
            ≤ (2 * Real.pi)⁻¹ * (-2 * Real.pi / 100000000000) :=
          mul_le_mul_of_nonneg_left hf_int (by positivity)
        _ = -1 / 100000000000 := by field_simp [hpi.ne']
    have h3 : W * ((2 * Real.pi)⁻¹ *
        ∫ t in (-Real.pi)..Real.pi,
          (1 - ρ ^ 2) * g (f.eval (ζ t)) / ‖ζ t + (ρ : ℂ)‖ ^ 2) ≤ W * (-1 / 100000000000) :=
      mul_le_mul_of_nonneg_left h2 hW
    linarith
  have hpos0 : 0 < ‖F.eval 0‖ := norm_pos_iff.mpr hF0
  calc
    ‖F.eval 0‖ = Real.exp (Real.log ‖F.eval 0‖) := (Real.exp_log hpos0).symm
    _ ≤ Real.exp (Real.log A + -W / 100000000000) := Real.exp_le_exp.mpr hbound_log
    _ = A * Real.exp (-W / 100000000000) := by rw [Real.exp_add, Real.exp_log hA]
