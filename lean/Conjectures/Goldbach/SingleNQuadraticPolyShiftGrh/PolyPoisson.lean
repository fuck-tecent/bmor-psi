import Mathlib

/-
Generalized smooth quadratic exponential sum Poisson summation bound for
P(m) = a m^2 + b m + c (a >= 1), adapted from
Conjectures.Goldbach.SingleNSmoothQuadraticPoisson.
-/

open scoped Real FourierTransform
open Complex MeasureTheory Filter Topology

namespace Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.PolyPoisson

noncomputable section

private abbrev nmod (a b : ℕ) : ℕ := HMod.hMod a b

private lemma sum_le_sum_two {x y z w : ℝ} (h1 : x ≤ y) (h2 : z ≤ w) : x + z ≤ y + w := by
  linarith

def e (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma e_neg (x : ℝ) : e (-x) = star (e x) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

private lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  unfold e
  exact Complex.norm_exp_ofReal_mul_I (2 * Real.pi * x)

private lemma e_int (n : ℤ) : e (n : ℝ) = 1 := by
  unfold e
  have h : (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      (n : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I n

private lemma e_add_int (x : ℝ) (n : ℤ) : e (x + (n : ℝ)) = e x := by
  rw [e_add, e_int, mul_one]

private lemma e_div_eq_of_dvd {q : ℕ} (hq : 0 < q) {m₁ m₂ : ℤ}
    (h : (q : ℤ) ∣ m₁ - m₂) :
    e ((m₁ : ℝ) / (q : ℝ)) = e ((m₂ : ℝ) / (q : ℝ)) := by
  obtain ⟨k, hk⟩ := h
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h1 : (m₁ : ℝ) / (q : ℝ) = (m₂ : ℝ) / (q : ℝ) + (k : ℝ) := by
    have hk' : (m₁ : ℝ) - (m₂ : ℝ) = (q : ℝ) * (k : ℝ) := by
      exact_mod_cast hk
    field_simp [hq0]
    linarith
  rw [h1, e_add_int]

private lemma geom_sum_roots (q : ℕ) (hq : 0 < q) (m : ℤ) :
    (∑ r ∈ Finset.range q, e (((m * (r : ℤ) : ℤ) : ℝ) / (q : ℝ))) =
      if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let ω : ℂ := e ((m : ℝ) / (q : ℝ))
  have hterm : ∀ r : ℕ, e (((m * (r : ℤ) : ℤ) : ℝ) / (q : ℝ)) = ω ^ r := by
    intro r
    induction r with
    | zero =>
      simp [e]
    | succ r ih =>
      have harg : (((m * ((r + 1 : ℕ) : ℤ) : ℤ) : ℝ) / (q : ℝ)) =
          (((m * (r : ℤ) : ℤ) : ℝ) / (q : ℝ)) + (m : ℝ) / (q : ℝ) := by
        push_cast
        ring
      rw [harg, e_add, ih, pow_succ]
  simp_rw [hterm]
  split_ifs with hdvd
  · have hω : ω = 1 := by
      obtain ⟨k, hk⟩ := hdvd
      have h1 : (m : ℝ) / (q : ℝ) = (k : ℝ) := by
        have hk' : (m : ℝ) = (q : ℝ) * (k : ℝ) := by exact_mod_cast hk
        field_simp [hq0]
        linarith
      change e ((m : ℝ) / (q : ℝ)) = 1
      rw [h1, e_int]
    simp [hω]
  · have hω_ne : ω ≠ 1 := by
      intro hω
      apply hdvd
      unfold ω e at hω
      rw [Complex.exp_eq_one_iff] at hω
      obtain ⟨k, hk⟩ := hω
      have hpi : (2 * Real.pi : ℂ) * Complex.I ≠ 0 := by
        have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
          exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        exact mul_ne_zero h2pi Complex.I_ne_zero
      have h2 : (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_right_cancel₀ hpi
        calc
          (((m : ℝ) / (q : ℝ) : ℝ) : ℂ) * ((2 * Real.pi : ℂ) * Complex.I)
              = (((2 * Real.pi * ((m : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I) := by
                push_cast; ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (k : ℂ) * ((2 * Real.pi : ℂ) * Complex.I) := by ring
      have h3 : (m : ℝ) / (q : ℝ) = (k : ℝ) := by exact_mod_cast h2
      have h4 : (m : ℝ) = (q : ℝ) * (k : ℝ) := by
        field_simp [hq0] at h3
        linarith
      have h5 : m = (q : ℤ) * k := by exact_mod_cast h4
      exact ⟨k, h5⟩
    have hpow : ω ^ q = 1 := by
      have := (hterm q).symm
      rw [this]
      have harg : (((m * (q : ℤ) : ℤ) : ℝ) / (q : ℝ)) = (m : ℝ) := by
        push_cast
        field_simp [hq0]
      rw [harg, e_int]
    rw [geom_sum_eq hω_ne, hpow, sub_self, zero_div]

/-! ### Smooth bump endpoints and uniform derivative bounds -/

private lemma deriv_eq_zero_of_eq_zero_on_Iio {f : ℝ → ℝ} (hf : Continuous (deriv f))
    (h0 : ∀ x < (1 / 2 : ℝ), f x = 0) :
    (∀ x < (1 / 2 : ℝ), deriv f x = 0) ∧ deriv f (1 / 2) = 0 := by
  have hlt : ∀ x < (1 / 2 : ℝ), deriv f x = 0 := by
    intro x hx
    have hev : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact h0 y hy
    rw [hev.deriv_eq, deriv_const]
  refine ⟨hlt, ?_⟩
  have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.sub h1
  have hval : Tendsto (fun n : ℕ => deriv f ((1 / 2 : ℝ) - 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr ?_
    intro n
    symm
    apply hlt
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp htend) hval

private lemma deriv_eq_zero_of_eq_zero_on_Ioi {f : ℝ → ℝ} (hf : Continuous (deriv f))
    (h0 : ∀ x > (1 : ℝ), f x = 0) :
    (∀ x > (1 : ℝ), deriv f x = 0) ∧ deriv f 1 = 0 := by
  have hgt : ∀ x > (1 : ℝ), deriv f x = 0 := by
    intro x hx
    have hev : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact h0 y hy
    rw [hev.deriv_eq, deriv_const]
  refine ⟨hgt, ?_⟩
  have htend : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h1
  have hval : Tendsto (fun n : ℕ => deriv f ((1 : ℝ) + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr ?_
    intro n
    symm
    apply hgt
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp htend) hval

private lemma bump_endpoints {φ : ℝ → ℝ} (hφ : ∀ j : ℕ, ContDiff ℝ j φ)
    (hsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1) :
    φ (1 / 2) = 0 ∧ φ 1 = 0 ∧ deriv φ (1 / 2) = 0 ∧ deriv φ 1 = 0 := by
  have h0_lt : ∀ x < (1 / 2 : ℝ), φ x = 0 := by
    intro x hx
    by_contra hne
    have hm := hsupp (Function.mem_support.mpr hne)
    linarith [hm.1]
  have h0_gt : ∀ x > (1 : ℝ), φ x = 0 := by
    intro x hx
    by_contra hne
    have hm := hsupp (Function.mem_support.mpr hne)
    linarith [hm.2]
  have hc0 : Continuous φ := (hφ 0).continuous
  have hc1 : Continuous (deriv φ) := (hφ 1).continuous_deriv le_rfl
  have hφ_half : φ (1 / 2) = 0 := by
    have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub h1
    have hval : Tendsto (fun n : ℕ => φ ((1 / 2 : ℝ) - 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr ?_
      intro n
      symm
      apply h0_lt
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    exact tendsto_nhds_unique (hc0.continuousAt.tendsto.comp htend) hval
  have hφ_one : φ 1 = 0 := by
    have htend : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h1
    have hval : Tendsto (fun n : ℕ => φ ((1 : ℝ) + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr ?_
      intro n
      symm
      apply h0_gt
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    exact tendsto_nhds_unique (hc0.continuousAt.tendsto.comp htend) hval
  exact ⟨hφ_half, hφ_one,
    (deriv_eq_zero_of_eq_zero_on_Iio hc1 h0_lt).2,
    (deriv_eq_zero_of_eq_zero_on_Ioi hc1 h0_gt).2⟩

private lemma exists_bump_bounds {φ : ℝ → ℝ} (hφ : ∀ j : ℕ, ContDiff ℝ j φ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1,
      |φ u| ≤ K ∧ |deriv φ u| ≤ K ∧ |deriv (deriv φ) u| ≤ K := by
  have hc0 : ContinuousOn φ (Set.Icc (1 / 2 : ℝ) 1) := (hφ 0).continuous.continuousOn
  have hc1 : ContinuousOn (deriv φ) (Set.Icc (1 / 2 : ℝ) 1) :=
    ((hφ 1).continuous_deriv le_rfl).continuousOn
  have hc2 : ContinuousOn (deriv (deriv φ)) (Set.Icc (1 / 2 : ℝ) 1) := by
    have h1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp (hφ 2)).2.2
    exact (h1.continuous_deriv le_rfl).continuousOn
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn hc0
  obtain ⟨B1, hB1⟩ := isCompact_Icc.exists_bound_of_continuousOn hc1
  obtain ⟨B2, hB2⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2
  refine ⟨max 1 (max B0 (max B1 B2)), le_max_left _ _, ?_⟩
  intro u hu
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (hB0 u hu) (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact le_trans (hB1 u hu)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  · exact le_trans (hB2 u hu)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))

/-! ### Oscillatory integral J(A, B): trivial, 1x IBP / van der Corput, and 2x IBP bounds -/

private def J (φ : ℝ → ℝ) (A B : ℝ) : ℂ :=
  ∫ u in (1 / 2 : ℝ)..1, (φ u : ℂ) * e (A * u ^ 2 - B * u)

private lemma hasDerivAt_e_quad (A B u : ℝ) :
    HasDerivAt (fun t : ℝ => e (A * t ^ 2 - B * t))
      ((((2 * Real.pi * (2 * A * u - B) : ℝ) : ℂ) * Complex.I) * e (A * u ^ 2 - B * u)) u := by
  unfold e
  have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * (A * t ^ 2 - B * t))
      (2 * Real.pi * (2 * A * u - B)) u := by
    have hpoly : HasDerivAt (fun t : ℝ => A * t ^ 2 - B * t) (2 * A * u - B) u := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u)
      have hsub : HasDerivAt (fun t : ℝ => A * t ^ 2 - B * t) (A * (2 * u) - B * 1) u :=
        (hsq.const_mul A).sub ((hasDerivAt_id u).const_mul B)
      convert hsub using 1
      ring
    exact hpoly.const_mul (2 * Real.pi)
  have h2 : HasDerivAt (fun t : ℝ => ((2 * Real.pi * (A * t ^ 2 - B * t) : ℝ) : ℂ) * Complex.I)
      (((2 * Real.pi * (2 * A * u - B) : ℝ) : ℂ) * Complex.I) u :=
    h1.ofReal_comp.mul_const Complex.I
  simpa [mul_comm] using h2.cexp

private lemma J_trivial_bound {φ : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hbound : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1, |φ u| ≤ K) (A B : ℝ) :
    ‖J φ A B‖ ≤ K := by
  unfold J
  have hle : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hnorm : ∀ u ∈ Set.Ioc (1 / 2 : ℝ) 1,
      ‖(φ u : ℂ) * e (A * u ^ 2 - B * u)‖ ≤ K := by
    intro u hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one]
    exact hbound u ⟨le_of_lt hu.1, hu.2⟩
  calc
    ‖∫ u in (1 / 2 : ℝ)..1, (φ u : ℂ) * e (A * u ^ 2 - B * u)‖
        ≤ K * |(1 : ℝ) - 1 / 2| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (fun u hu => by
            rw [Set.uIoc_of_le hle] at hu
            exact hnorm u hu)
    _ ≤ K := by
          have habs : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
          rw [habs]
          linarith

private lemma osc_ibp1_subinterval {φ : ℝ → ℝ} (hφ : ∀ j : ℕ, ContDiff ℝ j φ)
    {K : ℝ} (hK : 1 ≤ K)
    (hbound : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1, |φ u| ≤ K ∧ |deriv φ u| ≤ K)
    {A B a b : ℝ} (hA : 0 < |A|) (ha : (1 / 2 : ℝ) ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hphase : ∀ u ∈ Set.Icc a b, 2 * Real.sqrt |A| ≤ |2 * A * u - B|) :
    ‖∫ u in a..b, (φ u : ℂ) * e (A * u ^ 2 - B * u)‖ ≤ 3 * K / Real.sqrt |A| := by
  have hsqrt_pos : 0 < Real.sqrt |A| := Real.sqrt_pos.mpr hA
  have hne : ∀ u ∈ Set.Icc a b, 2 * A * u - B ≠ 0 := by
    intro u hu h0
    have h1 := hphase u hu
    rw [h0, abs_zero] at h1
    linarith
  have h2pi_ge : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  let c : ℂ := ((2 * Real.pi : ℝ) : ℂ) * Complex.I
  have hc_ne : c ≠ 0 := by
    have h2pi0 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    exact mul_ne_zero h2pi0 Complex.I_ne_zero
  have hc_norm : ‖c‖ = 2 * Real.pi := by
    dsimp only [c]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), Complex.norm_I, mul_one]
  let g : ℝ → ℂ := fun u => (φ u : ℂ) / (c * ((2 * A * u - B : ℝ) : ℂ))
  let g' : ℝ → ℂ := fun u =>
    (((deriv φ u : ℝ) : ℂ) / ((2 * A * u - B : ℝ) : ℂ) -
      (2 * A * φ u : ℂ) / (((2 * A * u - B : ℝ) : ℂ) ^ 2)) / c
  let F : ℝ → ℂ := fun u => e (A * u ^ 2 - B * u)
  let F' : ℝ → ℂ := fun u => (c * ((2 * A * u - B : ℝ) : ℂ)) * F u
  have hF_deriv : ∀ u ∈ Set.uIcc a b, HasDerivAt F (F' u) u := by
    intro u _
    have hd := hasDerivAt_e_quad A B u
    convert hd using 1
    dsimp only [F', c, F]
    push_cast
    ring
  have hg_deriv : ∀ u ∈ Set.uIcc a b, HasDerivAt g (g' u) u := by
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hne_u : ((2 * A * u - B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne u hu)
    have hφu : HasDerivAt (fun t : ℝ => (φ t : ℂ)) ((deriv φ u : ℝ) : ℂ) u :=
      HasDerivAt.ofReal_comp (f := φ) (((hφ 1).differentiable (by decide) u).hasDerivAt)
    have hlin : HasDerivAt (fun t : ℝ => ((2 * A * t - B : ℝ) : ℂ)) ((2 * A : ℝ) : ℂ) u := by
      have hr : HasDerivAt (fun t : ℝ => 2 * A * t - B) (2 * A) u := by
        simpa using ((hasDerivAt_id u).const_mul (2 * A)).sub_const B
      exact hr.ofReal_comp
    have hden : HasDerivAt (fun t : ℝ => c * ((2 * A * t - B : ℝ) : ℂ)) (c * ((2 * A : ℝ) : ℂ)) u :=
      hlin.const_mul c
    have hq := hφu.div hden (mul_ne_zero hc_ne hne_u)
    convert hq using 1
    dsimp only [g']
    push_cast
    field_simp [hc_ne, hne_u]
  have hcont_g' : ContinuousOn g' (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    have hc1 : Continuous (fun u : ℝ => ((deriv φ u : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hφ 1).continuous_deriv le_rfl)
    have hc0 : Continuous (fun u : ℝ => (φ u : ℂ)) :=
      Complex.continuous_ofReal.comp (hφ 0).continuous
    have hlin : Continuous (fun u : ℝ => ((2 * A * u - B : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (by fun_prop)
    refine ContinuousOn.div_const ?_ c
    refine ContinuousOn.sub ?_ ?_
    · exact hc1.continuousOn.div hlin.continuousOn (fun u hu => Complex.ofReal_ne_zero.mpr (hne u hu))
    · exact (continuous_const.mul hc0).continuousOn.div (hlin.pow 2).continuousOn
        (fun u hu => pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hne u hu)))
  have hcont_F' : ContinuousOn F' (Set.uIcc a b) := by
    have hF_cont : Continuous F := by
      unfold F e
      fun_prop
    have hlin : Continuous (fun u : ℝ => c * ((2 * A * u - B : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))
    exact (hlin.mul hF_cont).continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hg_deriv hF_deriv (hcont_g'.intervalIntegrable) (hcont_F'.intervalIntegrable)
  have hrew : (∫ u in a..b, (φ u : ℂ) * e (A * u ^ 2 - B * u)) =
      ∫ u in a..b, g u * F' u := by
    refine intervalIntegral.integral_congr ?_
    intro u hu
    rw [Set.uIcc_of_le hab] at hu
    have hne_u : ((2 * A * u - B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne u hu)
    dsimp only [g, F', F]
    rw [← mul_assoc ((φ u : ℂ) / (c * ((2 * A * u - B : ℝ) : ℂ))),
      div_mul_cancel₀ _ (mul_ne_zero hc_ne hne_u)]
  rw [hrew, hibp]
  have hbd_pt : ∀ u ∈ Set.Icc a b, ‖g u * F u‖ ≤ K / (2 * Real.sqrt |A|) := by
    intro u hu
    dsimp only [g, F]
    rw [norm_mul, norm_div, norm_mul, hc_norm, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, norm_e, mul_one]
    have hφu : |φ u| ≤ K := (hbound u ⟨le_trans ha hu.1, le_trans hu.2 hb⟩).1
    have hpu : 2 * Real.sqrt |A| ≤ |2 * A * u - B| := hphase u hu
    have hden_ge : 2 * Real.sqrt |A| ≤ 2 * Real.pi * |2 * A * u - B| := by
      nlinarith
    exact div_le_div₀ (by linarith) hφu (by positivity) hden_ge
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hbd_diff : ‖g b * F b - g a * F a‖ ≤ K / Real.sqrt |A| := by
    calc
      ‖g b * F b - g a * F a‖ ≤ ‖g b * F b‖ + ‖g a * F a‖ := norm_sub_le _ _
      _ ≤ K / (2 * Real.sqrt |A|) + K / (2 * Real.sqrt |A|) :=
            sum_le_sum_two (hbd_pt b hb_mem) (hbd_pt a ha_mem)
      _ = K / Real.sqrt |A| := by ring
  have hint_bound : ‖∫ u in a..b, g' u * F u‖ ≤ 2 * K / Real.sqrt |A| := by
    have hpt : ∀ u ∈ Set.Icc a b,
        ‖g' u * F u‖ ≤ K / (2 * Real.sqrt |A|) +
          K * (2 * |A| / (2 * A * u - B) ^ 2) := by
      intro u hu
      dsimp only [g', F]
      rw [norm_mul, norm_e, mul_one, norm_div, hc_norm]
      have htri : ‖((deriv φ u : ℝ) : ℂ) / ((2 * A * u - B : ℝ) : ℂ) -
          (2 * A * φ u : ℂ) / (((2 * A * u - B : ℝ) : ℂ) ^ 2)‖ ≤
          |deriv φ u| / |2 * A * u - B| + 2 * |A| * |φ u| / (2 * A * u - B) ^ 2 := by
        calc
          ‖((deriv φ u : ℝ) : ℂ) / ((2 * A * u - B : ℝ) : ℂ) -
              (2 * A * φ u : ℂ) / (((2 * A * u - B : ℝ) : ℂ) ^ 2)‖
              ≤ ‖((deriv φ u : ℝ) : ℂ) / ((2 * A * u - B : ℝ) : ℂ)‖ +
                ‖(2 * A * φ u : ℂ) / (((2 * A * u - B : ℝ) : ℂ) ^ 2)‖ := norm_sub_le _ _
          _ = |deriv φ u| / |2 * A * u - B| + 2 * |A| * |φ u| / (2 * A * u - B) ^ 2 := by
              rw [norm_div, norm_div, norm_pow, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs, sq_abs]
              have h2a : ‖(2 * A * φ u : ℂ)‖ = 2 * |A| * |φ u| := by
                have : (2 * A * φ u : ℂ) = ((2 * A * φ u : ℝ) : ℂ) := by push_cast; ring
                rw [this, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_two]
              rw [h2a]
      have hφu := hbound u ⟨le_trans ha hu.1, le_trans hu.2 hb⟩
      have hpu := hphase u hu
      have hterm1 : |deriv φ u| / |2 * A * u - B| ≤ K / (2 * Real.sqrt |A|) :=
        div_le_div₀ (by linarith) hφu.2 (by positivity) hpu
      have hterm2 : 2 * |A| * |φ u| / (2 * A * u - B) ^ 2 ≤
          K * (2 * |A| / (2 * A * u - B) ^ 2) := by
        have hsq_pos : 0 < (2 * A * u - B) ^ 2 := sq_pos_of_ne_zero (hne u hu)
        have : 2 * |A| * |φ u| / (2 * A * u - B) ^ 2 = |φ u| * (2 * |A| / (2 * A * u - B) ^ 2) := by
          ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hφu.1 (by positivity)
      have hsum_nn : 0 ≤ K / (2 * Real.sqrt |A|) + K * (2 * |A| / (2 * A * u - B) ^ 2) := by
        positivity
      calc
        ‖((deriv φ u : ℝ) : ℂ) / ((2 * A * u - B : ℝ) : ℂ) -
            (2 * A * φ u : ℂ) / (((2 * A * u - B : ℝ) : ℂ) ^ 2)‖ / (2 * Real.pi)
            ≤ (K / (2 * Real.sqrt |A|) + K * (2 * |A| / (2 * A * u - B) ^ 2)) / (2 * Real.pi) :=
              div_le_div_of_nonneg_right (le_trans htri (sum_le_sum_two hterm1 hterm2)) (by positivity)
        _ ≤ K / (2 * Real.sqrt |A|) + K * (2 * |A| / (2 * A * u - B) ^ 2) :=
              div_le_self hsum_nn h2pi_ge
    have hcont_rhs : ContinuousOn (fun u : ℝ => 2 * |A| / (2 * A * u - B) ^ 2) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact continuousOn_const.div ((by fun_prop : Continuous fun u => (2 * A * u - B) ^ 2).continuousOn)
        (fun u hu => pow_ne_zero 2 (hne u hu))
    have hcont_lhs : ContinuousOn (fun u : ℝ => ‖g' u * F u‖) (Set.uIcc a b) := by
      have hF_cont : Continuous F := by unfold F e; fun_prop
      exact (hcont_g'.mul hF_cont.continuousOn).norm
    have hle_int : ‖∫ u in a..b, g' u * F u‖ ≤
        ∫ u in a..b, (K / (2 * Real.sqrt |A|) + K * (2 * |A| / (2 * A * u - B) ^ 2)) := by
      calc
        ‖∫ u in a..b, g' u * F u‖ ≤ ∫ u in a..b, ‖g' u * F u‖ :=
          intervalIntegral.norm_integral_le_integral_norm hab
        _ ≤ ∫ u in a..b, (K / (2 * Real.sqrt |A|) + K * (2 * |A| / (2 * A * u - B) ^ 2)) :=
          intervalIntegral.integral_mono_on hab hcont_lhs.intervalIntegrable
            ((continuousOn_const.add (continuousOn_const.mul hcont_rhs)).intervalIntegrable)
            hpt
    have hantideriv : ∫ u in a..b, (2 * A) / (2 * A * u - B) ^ 2 =
        1 / (2 * A * a - B) - 1 / (2 * A * b - B) := by
      have hd : ∀ u ∈ Set.uIcc a b,
          HasDerivAt (fun t : ℝ => -(1 / (2 * A * t - B))) ((2 * A) / (2 * A * u - B) ^ 2) u := by
        intro u hu
        rw [Set.uIcc_of_le hab] at hu
        have hlin : HasDerivAt (fun t : ℝ => 2 * A * t - B) (2 * A) u := by
          simpa using ((hasDerivAt_id u).const_mul (2 * A)).sub_const B
        have hinv := (hlin.inv (hne u hu)).neg
        convert hinv using 1
        · ext t; simp [one_div]
        · ring
      have hc : ContinuousOn (fun u : ℝ => (2 * A) / (2 * A * u - B) ^ 2) (Set.uIcc a b) := by
        rw [Set.uIcc_of_le hab]
        exact continuousOn_const.div ((by fun_prop : Continuous fun u => (2 * A * u - B) ^ 2).continuousOn)
          (fun u hu => pow_ne_zero 2 (hne u hu))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
      ring
    have habs_int : ∫ u in a..b, (2 * |A|) / (2 * A * u - B) ^ 2 ≤ 1 / Real.sqrt |A| := by
      have hsign : (∫ u in a..b, (2 * |A|) / (2 * A * u - B) ^ 2) =
          |∫ u in a..b, (2 * A) / (2 * A * u - B) ^ 2| := by
        rcases le_or_gt 0 A with hA0 | hA0
        · rw [abs_of_nonneg hA0, abs_of_nonneg]
          exact intervalIntegral.integral_nonneg hab (fun u _ => by positivity)
        · rw [abs_of_neg hA0]
          have hneg : (fun u : ℝ => (2 * -A) / (2 * A * u - B) ^ 2) =
              fun u : ℝ => -((2 * A) / (2 * A * u - B) ^ 2) := by
            ext u; ring
          rw [hneg, intervalIntegral.integral_neg, abs_of_nonpos]
          have : 0 ≤ ∫ u in a..b, -((2 * A) / (2 * A * u - B) ^ 2) :=
            intervalIntegral.integral_nonneg hab (fun u _ => by
              have hnum : 0 ≤ -(2 * A) := by linarith
              have hden : 0 ≤ (2 * A * u - B) ^ 2 := sq_nonneg _
              have : -((2 * A) / (2 * A * u - B) ^ 2) = (-(2 * A)) / (2 * A * u - B) ^ 2 := by ring
              rw [this]
              exact div_nonneg hnum hden)
          rw [intervalIntegral.integral_neg] at this
          linarith
      rw [hsign, hantideriv]
      calc
        |1 / (2 * A * a - B) - 1 / (2 * A * b - B)|
            ≤ |1 / (2 * A * a - B)| + |1 / (2 * A * b - B)| := abs_sub _ _
        _ = 1 / |2 * A * a - B| + 1 / |2 * A * b - B| := by simp
        _ ≤ 1 / (2 * Real.sqrt |A|) + 1 / (2 * Real.sqrt |A|) := by
              apply sum_le_sum_two
              · exact one_div_le_one_div_of_le (by positivity) (hphase a ha_mem)
              · exact one_div_le_one_div_of_le (by positivity) (hphase b hb_mem)
        _ = 1 / Real.sqrt |A| := by ring
    have hsplit : (∫ u in a..b, (K / (2 * Real.sqrt |A|) + K * (2 * |A| / (2 * A * u - B) ^ 2))) =
        (b - a) * (K / (2 * Real.sqrt |A|)) + K * (∫ u in a..b, (2 * |A|) / (2 * A * u - B) ^ 2) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        (hcont_rhs.intervalIntegrable.const_mul K),
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul]
    have hba : b - a ≤ 1 := by linarith
    calc
      ‖∫ u in a..b, g' u * F u‖
          ≤ (b - a) * (K / (2 * Real.sqrt |A|)) +
              K * (∫ u in a..b, (2 * |A|) / (2 * A * u - B) ^ 2) := by
            rw [← hsplit]; exact hle_int
      _ ≤ 1 * (K / (2 * Real.sqrt |A|)) + K * (1 / Real.sqrt |A|) := by
            apply sum_le_sum_two
            · exact mul_le_mul_of_nonneg_right hba (by positivity)
            · exact mul_le_mul_of_nonneg_left habs_int (by linarith)
      _ ≤ 2 * K / Real.sqrt |A| := by
            have hnn : 0 ≤ K / Real.sqrt |A| := by positivity
            have heq : 1 * (K / (2 * Real.sqrt |A|)) + K * (1 / Real.sqrt |A|) =
                (3 / 2 : ℝ) * (K / Real.sqrt |A|) := by ring
            have hrhs : 2 * K / Real.sqrt |A| = 2 * (K / Real.sqrt |A|) := by ring
            linarith
  calc
    ‖(g b * F b - g a * F a) - ∫ u in a..b, g' u * F u‖
        ≤ ‖g b * F b - g a * F a‖ + ‖∫ u in a..b, g' u * F u‖ := norm_sub_le _ _
    _ ≤ K / Real.sqrt |A| + 2 * K / Real.sqrt |A| := sum_le_sum_two hbd_diff hint_bound
    _ = 3 * K / Real.sqrt |A| := by ring

private lemma J_vdc_bound {φ : ℝ → ℝ} (hφ : ∀ j : ℕ, ContDiff ℝ j φ)
    {K : ℝ} (hK : 1 ≤ K)
    (hbound : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1, |φ u| ≤ K ∧ |deriv φ u| ≤ K)
    (A B : ℝ) :
    ‖J φ A B‖ ≤ 12 * K / Real.sqrt (1 + |A|) := by
  by_cases hA1 : |A| ≤ 1
  · have htriv : ‖J φ A B‖ ≤ K := J_trivial_bound (by linarith) (fun u hu => (hbound u hu).1) A B
    have hsq : Real.sqrt (1 + |A|) ≤ 2 := by
      have : 1 + |A| ≤ 4 := by linarith
      calc Real.sqrt (1 + |A|) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt this
        _ = 2 := by norm_num
    have hpos : 0 < Real.sqrt (1 + |A|) := Real.sqrt_pos.mpr (by linarith [abs_nonneg A])
    rw [le_div_iff₀ hpos]
    nlinarith
  · push Not at hA1
    have hA_pos : 0 < |A| := by linarith
    have hA_ne : A ≠ 0 := abs_pos.mp hA_pos
    have hsqrt_pos : 0 < Real.sqrt |A| := Real.sqrt_pos.mpr hA_pos
    let u₀ : ℝ := B / (2 * A)
    let δ : ℝ := 1 / Real.sqrt |A|
    let p : ℝ := min 1 (max (1 / 2 : ℝ) (u₀ - δ))
    let qpt : ℝ := min 1 (max (1 / 2 : ℝ) (u₀ + δ))
    have hp_lo : (1 / 2 : ℝ) ≤ p := le_min (by norm_num) (le_max_left _ _)
    have hp_hi : p ≤ 1 := min_le_left _ _
    have hq_lo : (1 / 2 : ℝ) ≤ qpt := le_min (by norm_num) (le_max_left _ _)
    have hq_hi : qpt ≤ 1 := min_le_left _ _
    have hpq : p ≤ qpt := by
      apply min_le_min le_rfl
      apply max_le_max le_rfl
      have : 0 < δ := by positivity
      linarith
    have hcont : Continuous (fun u : ℝ => (φ u : ℂ) * e (A * u ^ 2 - B * u)) := by
      have hc0 : Continuous (fun u : ℝ => (φ u : ℂ)) := Complex.continuous_ofReal.comp (hφ 0).continuous
      have hce : Continuous (fun u : ℝ => e (A * u ^ 2 - B * u)) := by unfold e; fun_prop
      exact hc0.mul hce
    have hsplit : J φ A B =
        (∫ u in (1 / 2 : ℝ)..p, (φ u : ℂ) * e (A * u ^ 2 - B * u)) +
        (∫ u in p..qpt, (φ u : ℂ) * e (A * u ^ 2 - B * u)) +
        (∫ u in qpt..1, (φ u : ℂ) * e (A * u ^ 2 - B * u)) := by
      unfold J
      have h1 := (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) (1 / 2) p)
        (hcont.intervalIntegrable (μ := volume) p qpt)).symm
      have h2 := (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) (1 / 2) qpt)
        (hcont.intervalIntegrable (μ := volume) qpt 1)).symm
      rw [h2, h1]
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hL : ‖∫ u in (1 / 2 : ℝ)..p, (φ u : ℂ) * e (A * u ^ 2 - B * u)‖ ≤ 3 * K / Real.sqrt |A| := by
      by_cases hp_eq : p = 1 / 2
      · rw [hp_eq, intervalIntegral.integral_same, norm_zero]; positivity
      · have hp_gt : (1 / 2 : ℝ) < p := lt_of_le_of_ne hp_lo (Ne.symm hp_eq)
        have hp_le_u : p ≤ u₀ - δ := by
          have : max (1 / 2 : ℝ) (u₀ - δ) = u₀ - δ := by
            by_contra hne
            have hle : u₀ - δ ≤ 1 / 2 := le_of_not_gt (fun h => hne (max_eq_right (le_of_lt h)))
            have : p = 1 / 2 := by dsimp only [p]; rw [max_eq_left hle]; norm_num
            exact hp_eq this
          calc p ≤ max (1 / 2 : ℝ) (u₀ - δ) := min_le_right _ _
            _ = u₀ - δ := this
        apply osc_ibp1_subinterval hφ hK hbound hA_pos le_rfl hp_lo hp_hi
        intro u hu
        have hdiff : δ ≤ |u - u₀| := by
          have : u ≤ u₀ - δ := le_trans hu.2 hp_le_u
          rw [abs_of_nonpos (by linarith)]
          linarith
        have hfac : |2 * A * u - B| = 2 * |A| * |u - u₀| := by
          have : 2 * A * u - B = 2 * A * (u - u₀) := by dsimp only [u₀]; field_simp [hA_ne]
          rw [this, abs_mul, abs_mul, abs_two]
        rw [hfac]
        calc
          2 * Real.sqrt |A| = 2 * |A| * δ := by
            dsimp only [δ]
            rw [mul_one_div, eq_div_iff hsqrt_pos.ne']
            nlinarith [Real.mul_self_sqrt hA_pos.le]
          _ ≤ 2 * |A| * |u - u₀| := mul_le_mul_of_nonneg_left hdiff (by positivity)
    have hR : ‖∫ u in qpt..1, (φ u : ℂ) * e (A * u ^ 2 - B * u)‖ ≤ 3 * K / Real.sqrt |A| := by
      by_cases hq_eq : qpt = 1
      · rw [hq_eq, intervalIntegral.integral_same, norm_zero]; positivity
      · have hq_lt : qpt < 1 := lt_of_le_of_ne hq_hi hq_eq
        have hq_ge_u : u₀ + δ ≤ qpt := by
          have hq_eq_max : qpt = max (1 / 2 : ℝ) (u₀ + δ) := by
            dsimp only [qpt]
            by_contra hne
            have : 1 ≤ max (1 / 2 : ℝ) (u₀ + δ) := le_of_not_gt (fun h => hne (min_eq_right (le_of_lt h)))
            have : qpt = 1 := by dsimp only [qpt]; exact min_eq_left this
            exact hq_eq this
          rw [hq_eq_max]
          exact le_max_right _ _
        apply osc_ibp1_subinterval hφ hK hbound hA_pos hq_lo hq_hi le_rfl
        intro u hu
        have hdiff : δ ≤ |u - u₀| := by
          have : u₀ + δ ≤ u := le_trans hq_ge_u hu.1
          rw [abs_of_nonneg (by linarith)]
          linarith
        have hfac : |2 * A * u - B| = 2 * |A| * |u - u₀| := by
          have : 2 * A * u - B = 2 * A * (u - u₀) := by dsimp only [u₀]; field_simp [hA_ne]
          rw [this, abs_mul, abs_mul, abs_two]
        rw [hfac]
        calc
          2 * Real.sqrt |A| = 2 * |A| * δ := by
            dsimp only [δ]
            rw [mul_one_div, eq_div_iff hsqrt_pos.ne']
            nlinarith [Real.mul_self_sqrt hA_pos.le]
          _ ≤ 2 * |A| * |u - u₀| := mul_le_mul_of_nonneg_left hdiff (by positivity)
    have hM : ‖∫ u in p..qpt, (φ u : ℂ) * e (A * u ^ 2 - B * u)‖ ≤ 2 * K / Real.sqrt |A| := by
      have hlen : qpt - p ≤ 2 * δ := by
        have h1 : qpt ≤ max (1 / 2 : ℝ) (u₀ + δ) := min_le_right _ _
        have h2 : max (1 / 2 : ℝ) (u₀ + δ) - max (1 / 2 : ℝ) (u₀ - δ) ≤ 2 * δ := by
          have hδ : 0 < δ := by positivity
          by_cases h1' : u₀ + δ ≤ 1 / 2
          · rw [max_eq_left h1', max_eq_left (by linarith)]; linarith
          · push Not at h1'
            rw [max_eq_right h1'.le]
            have : u₀ - δ ≤ max (1 / 2 : ℝ) (u₀ - δ) := le_max_right _ _
            linarith
        by_cases hq1 : 1 ≤ max (1 / 2 : ℝ) (u₀ + δ)
        · have : qpt = 1 := min_eq_left hq1
          by_cases hp1 : 1 ≤ max (1 / 2 : ℝ) (u₀ - δ)
          · have : p = 1 := min_eq_left hp1
            linarith [show (0 : ℝ) < δ by positivity]
          · push Not at hp1
            have : p = max (1 / 2 : ℝ) (u₀ - δ) := min_eq_right hp1.le
            linarith
        · push Not at hq1
          have hq_eq' : qpt = max (1 / 2 : ℝ) (u₀ + δ) := min_eq_right hq1.le
          have hp_eq' : p = max (1 / 2 : ℝ) (u₀ - δ) := by
            apply min_eq_right
            have : max (1 / 2 : ℝ) (u₀ - δ) ≤ max (1 / 2 : ℝ) (u₀ + δ) :=
              max_le_max le_rfl (by linarith [show (0 : ℝ) < δ by positivity])
            linarith
          rw [hq_eq', hp_eq']
          exact h2
      have hnorm : ∀ u ∈ Set.uIoc p qpt, ‖(φ u : ℂ) * e (A * u ^ 2 - B * u)‖ ≤ K := by
        intro u hu
        rw [Set.uIoc_of_le hpq] at hu
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_e, mul_one]
        exact (hbound u ⟨le_trans hp_lo (le_of_lt hu.1), le_trans hu.2 hq_hi⟩).1
      calc
        ‖∫ u in p..qpt, (φ u : ℂ) * e (A * u ^ 2 - B * u)‖
            ≤ K * |qpt - p| := intervalIntegral.norm_integral_le_of_norm_le_const hnorm
        _ = K * (qpt - p) := by rw [abs_of_nonneg (by linarith)]
        _ ≤ K * (2 * δ) := mul_le_mul_of_nonneg_left hlen (by linarith)
        _ = 2 * K / Real.sqrt |A| := by dsimp only [δ]; ring
    have htotal : ‖J φ A B‖ ≤ 8 * K / Real.sqrt |A| := by
      rw [hsplit]
      calc
        ‖(∫ u in (1 / 2 : ℝ)..p, (φ u : ℂ) * e (A * u ^ 2 - B * u)) +
            (∫ u in p..qpt, (φ u : ℂ) * e (A * u ^ 2 - B * u)) +
            (∫ u in qpt..1, (φ u : ℂ) * e (A * u ^ 2 - B * u))‖
            ≤ ‖∫ u in (1 / 2 : ℝ)..p, (φ u : ℂ) * e (A * u ^ 2 - B * u)‖ +
              ‖∫ u in p..qpt, (φ u : ℂ) * e (A * u ^ 2 - B * u)‖ +
              ‖∫ u in qpt..1, (φ u : ℂ) * e (A * u ^ 2 - B * u)‖ :=
            le_trans (norm_add_le _ _) (sum_le_sum_two (norm_add_le _ _) le_rfl)
        _ ≤ 3 * K / Real.sqrt |A| + 2 * K / Real.sqrt |A| + 3 * K / Real.sqrt |A| :=
            sum_le_sum_two (sum_le_sum_two hL hM) hR
        _ = 8 * K / Real.sqrt |A| := by ring
    have hsq_ratio : Real.sqrt (1 + |A|) ≤ 3 / 2 * Real.sqrt |A| := by
      have h1 : 1 + |A| ≤ (9 / 4 : ℝ) * |A| := by linarith
      calc
        Real.sqrt (1 + |A|) ≤ Real.sqrt ((9 / 4 : ℝ) * |A|) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (9 / 4 : ℝ) * Real.sqrt |A| := Real.sqrt_mul (by norm_num) |A|
        _ = 3 / 2 * Real.sqrt |A| := by
            have : Real.sqrt (9 / 4 : ℝ) = 3 / 2 := by
              rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [this]
    have hpos1 : 0 < Real.sqrt (1 + |A|) := Real.sqrt_pos.mpr (by linarith)
    calc
      ‖J φ A B‖ ≤ 8 * K / Real.sqrt |A| := htotal
      _ ≤ 12 * K / Real.sqrt (1 + |A|) := by
          rw [div_le_div_iff₀ hsqrt_pos hpos1]
          nlinarith

private lemma J_ibp2_bound {φ : ℝ → ℝ} (hφ : ∀ j : ℕ, ContDiff ℝ j φ)
    (hsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1)
    {K : ℝ} (hK : 1 ≤ K)
    (hbound : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1,
      |φ u| ≤ K ∧ |deriv φ u| ≤ K ∧ |deriv (deriv φ) u| ≤ K)
    {A B lam : ℝ} (hlam : 0 < lam) (hA_le : |2 * A| ≤ 4 * lam)
    (hphase : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1, lam ≤ |2 * A * u - B|) :
    ‖J φ A B‖ ≤ 32 * K / lam ^ 2 := by
  have hle : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hne : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1, 2 * A * u - B ≠ 0 := by
    intro u hu h0
    have h1 := hphase u hu
    rw [h0, abs_zero] at h1
    linarith
  obtain ⟨hφ_half, hφ_one, hφ'_half, hφ'_one⟩ := bump_endpoints hφ hsupp
  let c : ℂ := ((2 * Real.pi : ℝ) : ℂ) * Complex.I
  have hc_ne : c ≠ 0 := by
    have h2pi0 : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    exact mul_ne_zero h2pi0 Complex.I_ne_zero
  have hc_norm : ‖c‖ = 2 * Real.pi := by
    dsimp only [c]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), Complex.norm_I, mul_one]
  let F : ℝ → ℂ := fun u => e (A * u ^ 2 - B * u)
  let F' : ℝ → ℂ := fun u => (c * ((2 * A * u - B : ℝ) : ℂ)) * F u
  have hF_deriv : ∀ u ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt F (F' u) u := by
    intro u _
    convert hasDerivAt_e_quad A B u using 1
    dsimp only [F', c, F]; push_cast; ring
  have hcont_F' : ContinuousOn F' (Set.uIcc (1 / 2 : ℝ) 1) := by
    have hF_cont : Continuous F := by unfold F e; fun_prop
    have hlin : Continuous (fun u : ℝ => c * ((2 * A * u - B : ℝ) : ℂ)) :=
      continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))
    exact (hlin.mul hF_cont).continuousOn
  let g₁ : ℝ → ℂ := fun u => (φ u : ℂ) / (c * ((2 * A * u - B : ℝ) : ℂ))
  let ψ₁ : ℝ → ℂ := fun u =>
    (((deriv φ u : ℝ) : ℂ) / ((2 * A * u - B : ℝ) : ℂ) -
      (2 * A * φ u : ℂ) / (((2 * A * u - B : ℝ) : ℂ) ^ 2)) / c
  have hg₁_deriv : ∀ u ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt g₁ (ψ₁ u) u := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hne_u : ((2 * A * u - B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne u hu)
    have hφu : HasDerivAt (fun t : ℝ => (φ t : ℂ)) ((deriv φ u : ℝ) : ℂ) u :=
      HasDerivAt.ofReal_comp (f := φ) (((hφ 1).differentiable (by decide) u).hasDerivAt)
    have hlin : HasDerivAt (fun t : ℝ => ((2 * A * t - B : ℝ) : ℂ)) ((2 * A : ℝ) : ℂ) u := by
      have hr : HasDerivAt (fun t : ℝ => 2 * A * t - B) (2 * A) u := by
        simpa using ((hasDerivAt_id u).const_mul (2 * A)).sub_const B
      exact hr.ofReal_comp
    have hq := hφu.div (hlin.const_mul c) (mul_ne_zero hc_ne hne_u)
    convert hq using 1
    dsimp only [ψ₁]
    push_cast
    field_simp [hc_ne, hne_u]
  have hcont_ψ₁ : ContinuousOn ψ₁ (Set.uIcc (1 / 2 : ℝ) 1) := by
    rw [Set.uIcc_of_le hle]
    have hc1 : Continuous (fun u : ℝ => ((deriv φ u : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hφ 1).continuous_deriv le_rfl)
    have hc0 : Continuous (fun u : ℝ => (φ u : ℂ)) :=
      Complex.continuous_ofReal.comp (hφ 0).continuous
    have hlin : Continuous (fun u : ℝ => ((2 * A * u - B : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (by fun_prop)
    refine ContinuousOn.div_const (ContinuousOn.sub ?_ ?_) c
    · exact hc1.continuousOn.div hlin.continuousOn (fun u hu => Complex.ofReal_ne_zero.mpr (hne u hu))
    · exact (continuous_const.mul hc0).continuousOn.div (hlin.pow 2).continuousOn
        (fun u hu => pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hne u hu)))
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hg₁_deriv hF_deriv hcont_ψ₁.intervalIntegrable hcont_F'.intervalIntegrable
  have hg₁_zero : g₁ 1 * F 1 - g₁ (1 / 2) * F (1 / 2) = 0 := by
    simp only [g₁, hφ_one, hφ_half, Complex.ofReal_zero, zero_div, zero_mul, sub_self]
  have hJ1 : J φ A B = -(∫ u in (1 / 2 : ℝ)..1, ψ₁ u * F u) := by
    have hrew : J φ A B = ∫ u in (1 / 2 : ℝ)..1, g₁ u * F' u := by
      unfold J
      refine intervalIntegral.integral_congr ?_
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hne_u : ((2 * A * u - B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne u hu)
      dsimp only [g₁, F', F]
      rw [← mul_assoc ((φ u : ℂ) / (c * ((2 * A * u - B : ℝ) : ℂ))),
        div_mul_cancel₀ _ (mul_ne_zero hc_ne hne_u)]
    rw [hrew, hibp1, hg₁_zero, zero_sub]
  -- Second integration by parts on ψ₁ * F
  let g₂ : ℝ → ℂ := fun u => ψ₁ u / (c * ((2 * A * u - B : ℝ) : ℂ))
  let ψ₂ : ℝ → ℂ := fun u =>
    (((deriv (deriv φ) u : ℝ) : ℂ) / (((2 * A * u - B : ℝ) : ℂ) ^ 2) -
      (6 * A * ((deriv φ u : ℝ) : ℂ)) / (((2 * A * u - B : ℝ) : ℂ) ^ 3) +
      (12 * A ^ 2 * φ u : ℂ) / (((2 * A * u - B : ℝ) : ℂ) ^ 4)) / (c ^ 2)
  have hg₂_deriv : ∀ u ∈ Set.uIcc (1 / 2 : ℝ) 1, HasDerivAt g₂ (ψ₂ u) u := by
    intro u hu
    rw [Set.uIcc_of_le hle] at hu
    have hne_u : ((2 * A * u - B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne u hu)
    have hφu : HasDerivAt (fun t : ℝ => (φ t : ℂ)) ((deriv φ u : ℝ) : ℂ) u :=
      HasDerivAt.ofReal_comp (f := φ) (((hφ 1).differentiable (by decide) u).hasDerivAt)
    have hφ'u : HasDerivAt (fun t : ℝ => ((deriv φ t : ℝ) : ℂ)) ((deriv (deriv φ) u : ℝ) : ℂ) u := by
      have h1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp (hφ 2)).2.2
      exact HasDerivAt.ofReal_comp (f := deriv φ) ((h1.differentiable (by decide) u).hasDerivAt)
    have hlin : HasDerivAt (fun t : ℝ => ((2 * A * t - B : ℝ) : ℂ)) ((2 * A : ℝ) : ℂ) u := by
      have hr : HasDerivAt (fun t : ℝ => 2 * A * t - B) (2 * A) u := by
        simpa using ((hasDerivAt_id u).const_mul (2 * A)).sub_const B
      exact hr.ofReal_comp
    have hlin2 : HasDerivAt (fun t : ℝ => ((2 * A * t - B : ℝ) : ℂ) ^ 2)
        (2 * ((2 * A * u - B : ℝ) : ℂ) * ((2 * A : ℝ) : ℂ)) u := by
      have hp := hlin.pow 2
      convert hp using 1
      ring
    have hlin3 : HasDerivAt (fun t : ℝ => ((2 * A * t - B : ℝ) : ℂ) ^ 3)
        (3 * ((2 * A * u - B : ℝ) : ℂ) ^ 2 * ((2 * A : ℝ) : ℂ)) u := by
      have hp := hlin.pow 3
      convert hp using 1
    have ht1 := hφ'u.div hlin2 (pow_ne_zero 2 hne_u)
    have ht2 := (hφu.const_mul ((2 * A : ℝ) : ℂ)).div hlin3 (pow_ne_zero 3 hne_u)
    have hcomb := (ht1.sub ht2).div_const (c ^ 2)
    have hg₂_eq : g₂ = fun t : ℝ =>
        (((deriv φ t : ℝ) : ℂ) / ((2 * A * t - B : ℝ) : ℂ) ^ 2 -
          ((2 * A : ℝ) : ℂ) * (φ t : ℂ) / ((2 * A * t - B : ℝ) : ℂ) ^ 3) / (c ^ 2) := by
      ext t
      dsimp only [g₂, ψ₁]
      push_cast
      simp only [sub_div, div_div, pow_succ]
      ring
    rw [hg₂_eq]
    convert hcomb using 1
    dsimp only [ψ₂]
    push_cast
    field_simp [hc_ne, hne_u]
    ring
  have hcont_ψ₂ : ContinuousOn ψ₂ (Set.uIcc (1 / 2 : ℝ) 1) := by
    rw [Set.uIcc_of_le hle]
    have hc0 : Continuous (fun u : ℝ => (φ u : ℂ)) :=
      Complex.continuous_ofReal.comp (hφ 0).continuous
    have hc1 : Continuous (fun u : ℝ => ((deriv φ u : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hφ 1).continuous_deriv le_rfl)
    have hc2 : Continuous (fun u : ℝ => ((deriv (deriv φ) u : ℝ) : ℂ)) := by
      have h1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp (hφ 2)).2.2
      exact Complex.continuous_ofReal.comp (h1.continuous_deriv le_rfl)
    have hlin : Continuous (fun u : ℝ => ((2 * A * u - B : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (by fun_prop)
    refine ContinuousOn.div_const (ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_) (c ^ 2)
    · exact hc2.continuousOn.div (hlin.pow 2).continuousOn
        (fun u hu => pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hne u hu)))
    · exact (continuous_const.mul hc1).continuousOn.div (hlin.pow 3).continuousOn
        (fun u hu => pow_ne_zero 3 (Complex.ofReal_ne_zero.mpr (hne u hu)))
    · exact (continuous_const.mul hc0).continuousOn.div (hlin.pow 4).continuousOn
        (fun u hu => pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr (hne u hu)))
  have hibp2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hg₂_deriv hF_deriv hcont_ψ₂.intervalIntegrable hcont_F'.intervalIntegrable
  have hg₂_zero : g₂ 1 * F 1 - g₂ (1 / 2) * F (1 / 2) = 0 := by
    simp only [g₂, ψ₁, hφ_one, hφ_half, hφ'_one, hφ'_half,
      Complex.ofReal_zero, mul_zero, zero_div, sub_self, zero_mul]
  have hJ2 : J φ A B = ∫ u in (1 / 2 : ℝ)..1, ψ₂ u * F u := by
    have hrew : (∫ u in (1 / 2 : ℝ)..1, ψ₁ u * F u) = ∫ u in (1 / 2 : ℝ)..1, g₂ u * F' u := by
      refine intervalIntegral.integral_congr ?_
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hne_u : ((2 * A * u - B : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne u hu)
      dsimp only [g₂, F', F]
      rw [← mul_assoc (ψ₁ u / (c * ((2 * A * u - B : ℝ) : ℂ))),
        div_mul_cancel₀ _ (mul_ne_zero hc_ne hne_u)]
    rw [hJ1, hrew, hibp2, hg₂_zero, zero_sub, neg_neg]
  rw [hJ2]
  have h2pi_sq : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by
    have : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    nlinarith
  have hA_bound : |A| ≤ 2 * lam := by
    rw [abs_mul, abs_two] at hA_le
    linarith
  have hpt : ∀ u ∈ Set.uIoc (1 / 2 : ℝ) 1, ‖ψ₂ u * F u‖ ≤ 64 * K / lam ^ 2 := by
    intro u hu
    rw [Set.uIoc_of_le hle] at hu
    have hu' : u ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨le_of_lt hu.1, hu.2⟩
    have hφu := hbound u hu'
    have hpu : lam ≤ |2 * A * u - B| := hphase u hu'
    dsimp only [ψ₂, F]
    rw [norm_mul, norm_e, mul_one, norm_div, norm_pow, hc_norm]
    have h1 : ‖((deriv (deriv φ) u : ℝ) : ℂ) / ((2 * A * u - B : ℝ) : ℂ) ^ 2‖ ≤ K / lam ^ 2 := by
      rw [norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      exact div_le_div₀ (by linarith) hφu.2.2 (by positivity) (pow_le_pow_left₀ hlam.le hpu 2)
    have h2 : ‖(6 * A * ((deriv φ u : ℝ) : ℂ)) / ((2 * A * u - B : ℝ) : ℂ) ^ 3‖ ≤ 12 * K / lam ^ 2 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hnum : ‖(6 * A * ((deriv φ u : ℝ) : ℂ))‖ = 6 * |A| * |deriv φ u| := by
        have : (6 * A * ((deriv φ u : ℝ) : ℂ)) = ((6 * A * deriv φ u : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      rw [hnum]
      calc
        6 * |A| * |deriv φ u| / |2 * A * u - B| ^ 3
            ≤ 12 * lam * K / lam ^ 3 := by
              apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ hlam.le hpu 3)
              have h6a : 6 * |A| ≤ 12 * lam := by linarith
              exact mul_le_mul h6a hφu.2.1 (abs_nonneg _) (by positivity)
        _ = 12 * K / lam ^ 2 := by field_simp [hlam.ne']
    have h3 : ‖(12 * A ^ 2 * φ u : ℂ) / ((2 * A * u - B : ℝ) : ℂ) ^ 4‖ ≤ 48 * K / lam ^ 2 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have hnum : ‖(12 * A ^ 2 * φ u : ℂ)‖ = 12 * |A| ^ 2 * |φ u| := by
        have : (12 * A ^ 2 * φ u : ℂ) = ((12 * A ^ 2 * φ u : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_pow]
      rw [hnum]
      calc
        12 * |A| ^ 2 * |φ u| / |2 * A * u - B| ^ 4
            ≤ 48 * lam ^ 2 * K / lam ^ 4 := by
              apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ hlam.le hpu 4)
              have h12a : 12 * |A| ^ 2 ≤ 48 * lam ^ 2 := by
                have := pow_le_pow_left₀ (abs_nonneg A) hA_bound 2
                nlinarith
              exact mul_le_mul h12a hφu.1 (abs_nonneg _) (by positivity)
        _ = 48 * K / lam ^ 2 := by field_simp [hlam.ne']
    have htri : ‖((deriv (deriv φ) u : ℝ) : ℂ) / ((2 * A * u - B : ℝ) : ℂ) ^ 2 -
        (6 * A * ((deriv φ u : ℝ) : ℂ)) / ((2 * A * u - B : ℝ) : ℂ) ^ 3 +
        (12 * A ^ 2 * φ u : ℂ) / ((2 * A * u - B : ℝ) : ℂ) ^ 4‖ ≤ 61 * K / lam ^ 2 := by
      calc
        _ ≤ ‖((deriv (deriv φ) u : ℝ) : ℂ) / ((2 * A * u - B : ℝ) : ℂ) ^ 2‖ +
            ‖(6 * A * ((deriv φ u : ℝ) : ℂ)) / ((2 * A * u - B : ℝ) : ℂ) ^ 3‖ +
            ‖(12 * A ^ 2 * φ u : ℂ) / ((2 * A * u - B : ℝ) : ℂ) ^ 4‖ :=
          le_trans (norm_add_le _ _) (sum_le_sum_two (norm_sub_le _ _) le_rfl)
        _ ≤ K / lam ^ 2 + 12 * K / lam ^ 2 + 48 * K / lam ^ 2 :=
          sum_le_sum_two (sum_le_sum_two h1 h2) h3
        _ = 61 * K / lam ^ 2 := by ring
    calc
      _ ≤ (61 * K / lam ^ 2) / (2 * Real.pi) ^ 2 :=
          div_le_div_of_nonneg_right htri (by positivity)
      _ ≤ 61 * K / lam ^ 2 := div_le_self (by positivity) h2pi_sq
      _ ≤ 64 * K / lam ^ 2 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith
  calc
    ‖∫ u in (1 / 2 : ℝ)..1, ψ₂ u * F u‖
        ≤ (64 * K / lam ^ 2) * |(1 : ℝ) - 1 / 2| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ = 32 * K / lam ^ 2 := by
          have : |(1 : ℝ) - 1 / 2| = 1 / 2 := by norm_num
          rw [this]; ring

/-! ### Poisson summation identity and master bound -/

private lemma summable_inv_sq_int_ne_zero :
    Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else (1 : ℝ) / (k : ℝ) ^ 2) := by
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num : 1 < 2)
    simpa [one_div] using (summable_nat_add_iff 1).mpr h
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · rw [← summable_nat_add_iff 1]
    refine hnat.congr (fun n => ?_)
    have hne : ((n : ℤ) + 1) ≠ 0 := by omega
    simp only [Nat.cast_add, Nat.cast_one, hne, ite_false, Int.cast_add, Int.cast_natCast, Int.cast_one]
  · rw [← summable_nat_add_iff 1]
    refine hnat.congr (fun n => ?_)
    have hne : -((n : ℤ) + 1) ≠ 0 := by omega
    simp only [Nat.cast_add, Nat.cast_one, hne, ite_false, Int.cast_neg, Int.cast_add,
      Int.cast_natCast, Int.cast_one, neg_sq]

private lemma tsum_inv_sq_int_ne_zero :
    (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2) ≤ 4 := by
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num : 1 < 2)
    simpa [one_div] using (summable_nat_add_iff 1).mpr h
  have hsum_tele : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2))) =
      1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hbound_nat : (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2) ≤ 2 := by
    have htele : ∀ N : ℕ, (∑ n ∈ Finset.range N, (1 : ℝ) / ((n : ℝ) + 1) ^ 2) ≤ 2 := by
      intro N
      cases N with
      | zero => simp
      | succ N =>
        rw [Finset.sum_range_succ']
        have htail : (∑ n ∈ Finset.range N, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ^ 2) ≤
            ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) := by
          refine Finset.sum_le_sum ?_
          intro n _
          have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have h3 : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by push_cast; ring
          rw [h3]
          have hsub : (1 : ℝ) / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) =
              1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
            field_simp [h1.ne', h2.ne']; ring
          rw [hsub]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        have hlast : (0 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by positivity
        have hst := hsum_tele N
        simp only [Nat.cast_zero, zero_add, one_pow, div_one]
        linarith
    exact Real.tsum_le_of_sum_range_le (fun n => by positivity) htele
  have hsum_int : (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2) =
      2 * (∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have hsplit := tsum_of_add_one_of_neg_add_one
      (f := fun k : ℤ => if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2)
    have hpos_s : Summable (fun n : ℕ =>
        if ((n : ℤ) + 1) = 0 then (0 : ℝ) else 1 / (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2) := by
      refine hnat.congr (fun n => ?_)
      have hne : ((n : ℤ) + 1) ≠ 0 := by omega
      simp [hne]
    have hneg_s : Summable (fun n : ℕ =>
        if (-((n : ℤ) + 1)) = 0 then (0 : ℝ) else 1 / ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2) := by
      refine hnat.congr (fun n => ?_)
      have hne : -((n : ℤ) + 1) ≠ 0 := by omega
      simp only [hne, ite_false, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_sq]
    rw [hsplit hpos_s hneg_s]
    simp only [ite_true]
    have h1 : (∑' n : ℕ, if ((n : ℤ) + 1) = 0 then (0 : ℝ) else 1 / (((n : ℤ) + 1 : ℤ) : ℝ) ^ 2) =
        ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
      congr 1; ext n
      have hne : ((n : ℤ) + 1) ≠ 0 := by omega
      simp [hne]
    have h2 : (∑' n : ℕ, if (-((n : ℤ) + 1)) = 0 then (0 : ℝ) else 1 / ((-((n : ℤ) + 1) : ℤ) : ℝ) ^ 2) =
        ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ^ 2 := by
      congr 1; ext n
      have hne : -((n : ℤ) + 1) ≠ 0 := by omega
      simp only [hne, ite_false, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_sq]
    rw [h1, h2]
    ring
  rw [hsum_int]
  linarith



/-! ### Generalized quadratic Gauss sum for period `a * q` -/

private lemma card_dvd_two_mul_poly_le (a q : ℕ) (_ha : 1 ≤ a) (hq : 1 ≤ q) :
    ((Finset.range (a * q)).filter (fun h : ℕ => (q : ℤ) ∣ 2 * (h : ℤ))).card ≤ 2 * a := by
  have hq0 : 0 < q := hq
  let S := (Finset.range (a * q)).filter (fun h : ℕ => (q : ℤ) ∣ 2 * (h : ℤ))
  let B := Finset.product (Finset.range a) ({0, q / 2} : Finset ℕ)
  have hcard : S.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun h => (h / q, nmod h q)) ?_ ?_
    · intro h hh
      obtain ⟨h1, ⟨k, hk⟩⟩ := Finset.mem_filter.mp hh
      have hlt : h < a * q := Finset.mem_range.mp h1
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by rwa [mul_comm])), ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      set r := nmod h q
      have hrlt : r < q := Nat.mod_lt h hq0
      have hdm : h = q * (h / q) + r := (Nat.div_add_mod h q).symm
      have hr_dvd : (q : ℤ) ∣ 2 * (r : ℤ) := by
        refine ⟨k - 2 * ((h / q : ℕ) : ℤ), ?_⟩
        have hdmz : (h : ℤ) = (q : ℤ) * ((h / q : ℕ) : ℤ) + (r : ℤ) := by exact_mod_cast hdm
        linarith
      obtain ⟨t, ht⟩ := hr_dvd
      have ht0 : 0 ≤ t := by nlinarith
      have ht2 : t < 2 := by nlinarith
      have ht_cases : t = 0 ∨ t = 1 := by omega
      rcases ht_cases with rfl | rfl
      · left; omega
      · right; omega
    · intro h₁ _ h₂ _ heq
      simp only [Prod.mk.injEq] at heq
      have h1 : h₁ = q * (h₁ / q) + nmod h₁ q := (Nat.div_add_mod h₁ q).symm
      have h2 : h₂ = q * (h₂ / q) + nmod h₂ q := (Nat.div_add_mod h₂ q).symm
      rw [h1, h2, heq.1, heq.2]
  calc
    S.card ≤ B.card := hcard
    _ = (Finset.range a).card * ({0, q / 2} : Finset ℕ).card := Finset.card_product _ _
    _ = a * ({0, q / 2} : Finset ℕ).card := by rw [Finset.card_range]
    _ ≤ a * 2 := Nat.mul_le_mul_left a Finset.card_le_two
    _ = 2 * a := Nat.mul_comm a 2

private lemma quadratic_gauss_sum_bound_poly (a q : ℕ) (ha : 1 ≤ a) (hq : 1 ≤ q)
    (r_num k_lin : ℤ) (hcop : Int.gcd r_num q = 1) :
    ‖∑ j ∈ Finset.range (a * q),
        e (((((a : ℤ) * r_num) * (j : ℤ) ^ 2 + k_lin * (j : ℤ) : ℤ) : ℝ) / ((a * q : ℕ) : ℝ))‖ ≤
      (a : ℝ) * Real.sqrt (2 * (q : ℝ)) := by
  set Q : ℕ := a * q
  have hQ : 0 < Q := Nat.mul_pos ha hq
  set A : ℤ := (a : ℤ) * r_num
  let G : ℂ := ∑ j ∈ Finset.range Q,
    e (((A * (j : ℤ) ^ 2 + k_lin * (j : ℤ) : ℤ) : ℝ) / (Q : ℝ))
  have hsq : ‖G‖ ^ 2 = ‖G * star G‖ := by rw [norm_mul, norm_star, sq]
  have hGstar : star G =
      ∑ j ∈ Finset.range Q, e (((-(A * (j : ℤ) ^ 2 + k_lin * (j : ℤ)) : ℤ) : ℝ) / (Q : ℝ)) := by
    dsimp only [G]
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← e_neg]; congr 1; push_cast; ring
  have hprod : G * star G =
      ∑ h ∈ Finset.range Q,
        e (((A * (h : ℤ) ^ 2 + k_lin * (h : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
          ∑ j₂ ∈ Finset.range Q, e (((2 * A * (h : ℤ) * (j₂ : ℤ) : ℤ) : ℝ) / (Q : ℝ)) := by
    have hlhs_prod : G * star G =
        ∑ j₁ ∈ Finset.range Q, ∑ j₂ ∈ Finset.range Q,
          e (((A * (j₁ : ℤ) ^ 2 + k_lin * (j₁ : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
            e (((-(A * (j₂ : ℤ) ^ 2 + k_lin * (j₂ : ℤ)) : ℤ) : ℝ) / (Q : ℝ)) := by
      rw [hGstar, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    rw [hlhs_prod]
    have hshift : ∀ j₂ ∈ Finset.range Q,
        (∑ j₁ ∈ Finset.range Q,
          e (((A * (j₁ : ℤ) ^ 2 + k_lin * (j₁ : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
            e (((-(A * (j₂ : ℤ) ^ 2 + k_lin * (j₂ : ℤ)) : ℤ) : ℝ) / (Q : ℝ))) =
        ∑ h ∈ Finset.range Q,
          e (((A * (h : ℤ) ^ 2 + k_lin * (h : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
            e (((2 * A * (h : ℤ) * (j₂ : ℤ) : ℤ) : ℝ) / (Q : ℝ)) := by
      intro j₂ hj₂
      refine Finset.sum_bij (fun j₁ _ => nmod (j₁ + Q - j₂) Q) ?_ ?_ ?_ ?_
      · intro j₁ _; exact Finset.mem_range.mpr (Nat.mod_lt _ hQ)
      · intro j₁ hj₁ j₁' hj₁' heq
        have hj₁lt : j₁ < Q := Finset.mem_range.mp hj₁
        have hj₁'lt : j₁' < Q := Finset.mem_range.mp hj₁'
        have hj₂lt : j₂ < Q := Finset.mem_range.mp hj₂
        have hcase : ∀ x < Q, nmod (x + Q - j₂) Q = if x < j₂ then x + Q - j₂ else x - j₂ := by
          intro x hx
          dsimp only [nmod]
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt (by omega)
          · have h1 : x + Q - j₂ = (x - j₂) + Q := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hcase j₁ hj₁lt, hcase j₁' hj₁'lt] at heq
        split_ifs at heq <;> omega
      · intro h hh
        have hlt : h < Q := Finset.mem_range.mp hh
        have hj₂lt : j₂ < Q := Finset.mem_range.mp hj₂
        refine ⟨nmod (j₂ + h) Q, Finset.mem_range.mpr (Nat.mod_lt _ hQ), ?_⟩
        dsimp only [nmod]
        by_cases hsum : j₂ + h < Q
        · rw [Nat.mod_eq_of_lt hsum]
          have h1 : j₂ + h + Q - j₂ = h + Q := by omega
          rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        · have hsub : nmod (j₂ + h) Q = j₂ + h - Q := by
            dsimp only [nmod]
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [show HMod.hMod (j₂ + h) Q = j₂ + h - Q from hsub]
          have h1 : j₂ + h - Q + Q - j₂ = h := by omega
          rw [h1, Nat.mod_eq_of_lt hlt]
      · intro j₁ hj₁
        have hj₁lt : j₁ < Q := Finset.mem_range.mp hj₁
        have hj₂lt : j₂ < Q := Finset.mem_range.mp hj₂
        set h := nmod (j₁ + Q - j₂) Q
        have hcong : (Q : ℤ) ∣ ((j₁ : ℤ) - ((j₂ : ℤ) + (h : ℤ))) := by
          have hm : j₁ + Q - j₂ = Q * ((j₁ + Q - j₂) / Q) + h :=
            (Nat.div_add_mod (j₁ + Q - j₂) Q).symm
          refine ⟨(((j₁ + Q - j₂) / Q : ℕ) : ℤ) - 1, ?_⟩
          have h1 : (j₁ : ℤ) + (Q : ℤ) - (j₂ : ℤ) =
              (Q : ℤ) * (((j₁ + Q - j₂) / Q : ℕ) : ℤ) + (h : ℤ) := by omega
          linarith
        rw [← e_add, ← e_add]
        have hlhs : (((A * (j₁ : ℤ) ^ 2 + k_lin * (j₁ : ℤ) : ℤ) : ℝ) / (Q : ℝ)) +
            (((-(A * (j₂ : ℤ) ^ 2 + k_lin * (j₂ : ℤ)) : ℤ) : ℝ) / (Q : ℝ)) =
            (((A * (j₁ : ℤ) ^ 2 + k_lin * (j₁ : ℤ) - (A * (j₂ : ℤ) ^ 2 + k_lin * (j₂ : ℤ)) : ℤ) : ℝ) /
              (Q : ℝ)) := by push_cast; ring
        have hrhs : (((A * (h : ℤ) ^ 2 + k_lin * (h : ℤ) : ℤ) : ℝ) / (Q : ℝ)) +
            (((2 * A * (h : ℤ) * (j₂ : ℤ) : ℤ) : ℝ) / (Q : ℝ)) =
            (((A * ((j₂ : ℤ) + (h : ℤ)) ^ 2 + k_lin * ((j₂ : ℤ) + (h : ℤ)) -
              (A * (j₂ : ℤ) ^ 2 + k_lin * (j₂ : ℤ)) : ℤ) : ℝ) / (Q : ℝ)) := by push_cast; ring
        rw [hlhs, hrhs]
        apply e_div_eq_of_dvd hQ
        obtain ⟨t, ht⟩ := hcong
        refine ⟨t * (A * ((j₁ : ℤ) + ((j₂ : ℤ) + (h : ℤ))) + k_lin), ?_⟩
        linear_combination (A * ((j₁ : ℤ) + ((j₂ : ℤ) + (h : ℤ))) + k_lin) * ht
    calc
      (∑ j₁ ∈ Finset.range Q, ∑ j₂ ∈ Finset.range Q,
          e (((A * (j₁ : ℤ) ^ 2 + k_lin * (j₁ : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
            e (((-(A * (j₂ : ℤ) ^ 2 + k_lin * (j₂ : ℤ)) : ℤ) : ℝ) / (Q : ℝ)))
          = ∑ j₂ ∈ Finset.range Q, ∑ j₁ ∈ Finset.range Q,
              e (((A * (j₁ : ℤ) ^ 2 + k_lin * (j₁ : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
                e (((-(A * (j₂ : ℤ) ^ 2 + k_lin * (j₂ : ℤ)) : ℤ) : ℝ) / (Q : ℝ)) := Finset.sum_comm
      _ = ∑ j₂ ∈ Finset.range Q, ∑ h ∈ Finset.range Q,
              e (((A * (h : ℤ) ^ 2 + k_lin * (h : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
                e (((2 * A * (h : ℤ) * (j₂ : ℤ) : ℤ) : ℝ) / (Q : ℝ)) := Finset.sum_congr rfl hshift
      _ = ∑ h ∈ Finset.range Q, ∑ j₂ ∈ Finset.range Q,
              e (((A * (h : ℤ) ^ 2 + k_lin * (h : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
                e (((2 * A * (h : ℤ) * (j₂ : ℤ) : ℤ) : ℝ) / (Q : ℝ)) := Finset.sum_comm
      _ = ∑ h ∈ Finset.range Q,
            e (((A * (h : ℤ) ^ 2 + k_lin * (h : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
              ∑ j₂ ∈ Finset.range Q, e (((2 * A * (h : ℤ) * (j₂ : ℤ) : ℤ) : ℝ) / (Q : ℝ)) :=
          Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
  have hnorm_sq : ‖G‖ ^ 2 ≤ 2 * (a : ℝ) ^ 2 * (q : ℝ) := by
    rw [hsq, hprod]
    calc
      ‖∑ h ∈ Finset.range Q,
          e (((A * (h : ℤ) ^ 2 + k_lin * (h : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
            ∑ j₂ ∈ Finset.range Q, e (((2 * A * (h : ℤ) * (j₂ : ℤ) : ℤ) : ℝ) / (Q : ℝ))‖
          ≤ ∑ h ∈ Finset.range Q,
              ‖e (((A * (h : ℤ) ^ 2 + k_lin * (h : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
                ∑ j₂ ∈ Finset.range Q, e (((2 * A * (h : ℤ) * (j₂ : ℤ) : ℤ) : ℝ) / (Q : ℝ))‖ :=
            norm_sum_le _ _
      _ = ∑ h ∈ Finset.range Q, if (q : ℤ) ∣ 2 * (h : ℤ) then (Q : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun h _ => ?_
          rw [norm_mul, norm_e, one_mul, geom_sum_roots Q hQ (2 * A * (h : ℤ))]
          have hdvd_iff : ((Q : ℤ) ∣ 2 * A * (h : ℤ)) ↔ ((q : ℤ) ∣ 2 * (h : ℤ)) := by
            have ha0 : (a : ℤ) ≠ 0 := by omega
            have h1 : (Q : ℤ) = (a : ℤ) * (q : ℤ) := by push_cast [Q]; rfl
            have h2 : 2 * A * (h : ℤ) = (a : ℤ) * (r_num * (2 * (h : ℤ))) := by dsimp only [A]; ring
            rw [h1, h2, mul_dvd_mul_iff_left ha0]
            have hcop' : IsCoprime (q : ℤ) r_num := by
              rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
              simpa [Int.natAbs_natCast] using hcop
            constructor
            · intro hd
              exact hcop'.dvd_of_dvd_mul_left hd
            · intro hd
              exact dvd_mul_of_dvd_right hd r_num
          simp only [hdvd_iff]
          split_ifs <;> simp
      _ = (((Finset.range Q).filter (fun h : ℕ => (q : ℤ) ∣ 2 * (h : ℤ))).card : ℝ) * (Q : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * a : ℕ) : ℝ) * (Q : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg Q)
          exact_mod_cast card_dvd_two_mul_poly_le a q ha hq
      _ = 2 * (a : ℝ) ^ 2 * (q : ℝ) := by dsimp only [Q]; push_cast; ring
  have htarget_nn : 0 ≤ (a : ℝ) * Real.sqrt (2 * (q : ℝ)) := by positivity
  have htarget_sq : ((a : ℝ) * Real.sqrt (2 * (q : ℝ))) ^ 2 = 2 * (a : ℝ) ^ 2 * (q : ℝ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  nlinarith [norm_nonneg G]

/-! ### Generalized Fourier transform & Poisson master bound for `a m^2 + b m` -/

private lemma fourier_scaled_bump_eq_poly {φ : ℝ → ℝ} (hφ : ∀ j : ℕ, ContDiff ℝ j φ)
    (hsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1)
    {M Q : ℕ} (hM : 2 ≤ M) (hQ : 1 ≤ Q) (β γ : ℝ) (k : ℤ) :
    𝓕 (fun y : ℝ => (φ ((Q : ℝ) * y / (M : ℝ)) : ℂ) *
        e (β * ((Q : ℝ) * y) ^ 2 + γ * ((Q : ℝ) * y))) (k : ℝ) =
      (((M : ℝ) / (Q : ℝ) : ℝ) : ℂ) *
        J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / (Q : ℝ) - (M : ℝ) * γ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ ℝ)
    (fun y : ℝ => (φ ((Q : ℝ) * y / (M : ℝ)) : ℂ) *
      e (β * ((Q : ℝ) * y) ^ 2 + γ * ((Q : ℝ) * y))) (k : ℝ) = _
  rw [Real.vector_fourierIntegral_eq_integral_exp_smul]
  have hsub' : (∫ y : ℝ, Complex.exp (↑(-2 * Real.pi * innerₗ ℝ y (k : ℝ)) * Complex.I) •
      ((φ ((Q : ℝ) * y / (M : ℝ)) : ℂ) * e (β * ((Q : ℝ) * y) ^ 2 + γ * ((Q : ℝ) * y)))) =
      ∫ y : ℝ, (φ ((Q : ℝ) * y / (M : ℝ)) : ℂ) *
        e (β * ((Q : ℝ) * y) ^ 2 + γ * ((Q : ℝ) * y) - (k : ℝ) * y) := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hinner_val : innerₗ ℝ y (k : ℝ) = (k : ℝ) * y := rfl
    simp only [smul_eq_mul, hinner_val, e]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hsub']
  let c₀ : ℝ := (Q : ℝ) / (M : ℝ)
  have hc₀ : 0 < c₀ := by positivity
  let F : ℝ → ℂ := fun u =>
    (φ u : ℂ) * e ((M : ℝ) ^ 2 * β * u ^ 2 - ((M : ℝ) * (k : ℝ) / (Q : ℝ) - (M : ℝ) * γ) * u)
  have hcomp : (fun y : ℝ => (φ ((Q : ℝ) * y / (M : ℝ)) : ℂ) *
      e (β * ((Q : ℝ) * y) ^ 2 + γ * ((Q : ℝ) * y) - (k : ℝ) * y)) = fun y : ℝ => F (c₀ * y) := by
    ext y
    dsimp only [F]
    have h1 : (Q : ℝ) * y / (M : ℝ) = c₀ * y := by dsimp only [c₀]; ring
    have h2 : β * ((Q : ℝ) * y) ^ 2 + γ * ((Q : ℝ) * y) - (k : ℝ) * y =
        (M : ℝ) ^ 2 * β * (c₀ * y) ^ 2 - ((M : ℝ) * (k : ℝ) / (Q : ℝ) - (M : ℝ) * γ) * (c₀ * y) := by
      dsimp only [c₀]; field_simp [hMpos.ne', hQpos.ne']; ring
    rw [h1, h2]
  rw [hcomp, Measure.integral_comp_mul_left F c₀]
  have hinv : |c₀⁻¹| = (M : ℝ) / (Q : ℝ) := by
    dsimp only [c₀]; rw [inv_div, abs_of_pos (by positivity)]
  rw [hinv, Complex.real_smul]
  congr 1
  have hrest : (∫ u : ℝ, F u) = ∫ u in Set.Ioc (1 / 2 : ℝ) 1, F u := by
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero ?_
    intro u hu
    have hφ0 : φ u = 0 := by
      by_cases hu' : u = 1 / 2
      · rw [hu']; exact (bump_endpoints hφ hsupp).1
      · by_contra hne
        have hm := hsupp (Function.mem_support.mpr hne)
        exact hu ⟨lt_of_le_of_ne hm.1 (Ne.symm hu'), hm.2⟩
    simp [F, hφ0]
  rw [hrest, ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  rfl

private lemma poisson_summable_poly {φ : ℝ → ℝ} (hφ : ∀ j : ℕ, ContDiff ℝ j φ)
    (hsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1)
    {K : ℝ} (hK : 1 ≤ K)
    (hbound : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1,
      |φ u| ≤ K ∧ |deriv φ u| ≤ K ∧ |deriv (deriv φ) u| ≤ K)
    {M Q : ℕ} (hM : 2 ≤ M) (hQ : 1 ≤ Q) (β γ : ℝ) :
    Summable (fun k : ℤ => ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / (Q : ℝ) - (M : ℝ) * γ)‖) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  let Ncut : ℕ := Nat.ceil (4 * (Q : ℝ) * (M : ℝ) * |β| + 2 * (Q : ℝ) * |γ|) + 4
  have hbase : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else
      (128 * K * (Q : ℝ) ^ 2 / (M : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2)) := by
    refine (summable_inv_sq_int_ne_zero.mul_left (128 * K * (Q : ℝ) ^ 2 / (M : ℝ) ^ 2)).congr (fun k => ?_)
    split_ifs <;> simp
  have hfin : (Finset.Icc (-(Ncut : ℤ)) (Ncut : ℤ) : Set ℤ).Finite := Finset.finite_toSet _
  refine Summable.of_norm_bounded_eventually (g := fun k : ℤ =>
      if k = 0 then (0 : ℝ) else (128 * K * (Q : ℝ) ^ 2 / (M : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2))
      hbase ?_
  rw [Filter.eventually_cofinite]
  refine hfin.subset ?_
  intro k hk
  simp only [Set.mem_ofPred_eq, not_le] at hk
  by_contra hnot
  simp only [Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le] at hnot
  have hk_abs : (Ncut : ℝ) < |(k : ℝ)| := by
    rcases hnot with hlt | hgt
    · have : (k : ℝ) < -(Ncut : ℝ) := by exact_mod_cast hlt
      rw [abs_of_neg (by linarith)]; linarith
    · have : (Ncut : ℝ) < (k : ℝ) := by exact_mod_cast hgt
      rw [abs_of_pos (by linarith)]; linarith
  have hk_ne : k ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, abs_zero] at hk_abs
    have : (0 : ℝ) ≤ (Ncut : ℝ) := by positivity
    linarith
  let lam : ℝ := (M : ℝ) * |(k : ℝ)| / (2 * (Q : ℝ))
  have hlam_pos : 0 < lam := by
    dsimp only [lam]
    have : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk_ne)
    positivity
  have h2A_gamma_le : |2 * ((M : ℝ) ^ 2 * β)| + (M : ℝ) * |γ| ≤ lam := by
    have hceil : 4 * (Q : ℝ) * (M : ℝ) * |β| + 2 * (Q : ℝ) * |γ| ≤ (Ncut : ℝ) := by
      dsimp only [Ncut]; push_cast
      linarith [Nat.le_ceil (4 * (Q : ℝ) * (M : ℝ) * |β| + 2 * (Q : ℝ) * |γ|)]
    have h1 : 4 * (Q : ℝ) * (M : ℝ) * |β| + 2 * (Q : ℝ) * |γ| ≤ |(k : ℝ)| := le_trans hceil hk_abs.le
    rw [abs_mul, abs_mul, abs_two, abs_pow, abs_of_pos hMpos]
    dsimp only [lam]
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h2A_le : |2 * ((M : ℝ) ^ 2 * β)| ≤ lam := by
    have : 0 ≤ (M : ℝ) * |γ| := by positivity
    linarith
  have hphase : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1,
      lam ≤ |2 * ((M : ℝ) ^ 2 * β) * u - ((M : ℝ) * (k : ℝ) / (Q : ℝ) - (M : ℝ) * γ)| := by
    intro u hu
    have hrew : 2 * ((M : ℝ) ^ 2 * β) * u - ((M : ℝ) * (k : ℝ) / (Q : ℝ) - (M : ℝ) * γ) =
        (2 * ((M : ℝ) ^ 2 * β) * u + (M : ℝ) * γ) - (M : ℝ) * (k : ℝ) / (Q : ℝ) := by ring
    rw [hrew]
    have h1 : |2 * ((M : ℝ) ^ 2 * β) * u + (M : ℝ) * γ| ≤ lam := by
      calc |2 * ((M : ℝ) ^ 2 * β) * u + (M : ℝ) * γ|
          ≤ |2 * ((M : ℝ) ^ 2 * β) * u| + |(M : ℝ) * γ| := abs_add_le _ _
        _ = |2 * ((M : ℝ) ^ 2 * β)| * u + (M : ℝ) * |γ| := by
            rw [abs_mul (2 * ((M : ℝ) ^ 2 * β)) u, abs_mul (M : ℝ) γ, abs_of_nonneg (a := u) (by linarith [hu.1]), abs_of_pos hMpos]
        _ ≤ |2 * ((M : ℝ) ^ 2 * β)| * 1 + (M : ℝ) * |γ| := by
            gcongr; exact hu.2
        _ ≤ lam := by linarith
    have h2 : |(M : ℝ) * (k : ℝ) / (Q : ℝ)| = 2 * lam := by
      rw [abs_div, abs_mul, abs_of_pos hMpos, abs_of_pos hQpos]
      dsimp only [lam]; ring
    have htri := abs_sub_abs_le_abs_sub ((M : ℝ) * (k : ℝ) / (Q : ℝ)) (2 * ((M : ℝ) ^ 2 * β) * u + (M : ℝ) * γ)
    rw [abs_sub_comm] at htri
    linarith
  have hbd := J_ibp2_bound hφ hsupp hK hbound hlam_pos (by linarith) hphase
  have heq_rhs : 32 * K / lam ^ 2 = (128 * K * (Q : ℝ) ^ 2 / (M : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2) := by
    dsimp only [lam]
    have hk0 : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk_ne
    rw [div_pow, mul_pow, sq_abs]
    field_simp [hMpos.ne', hQpos.ne', hk0]; ring
  simp only [hk_ne, ite_false, norm_norm] at hk
  linarith

private lemma poisson_split_sum_poly {φ : ℝ → ℝ}
    (hsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1)
    {a M q : ℕ} {b r_num : ℤ} {α : ℝ}
    (ha : 1 ≤ a) (hM : 2 ≤ M) (hq : 1 ≤ q) :
    let Q : ℕ := a * q
    let θ : ℝ := 2 * (a : ℝ) * α
    let β : ℝ := θ - (r_num : ℝ) / (q : ℝ)
    let γ : ℝ := ((b : ℝ) / (a : ℝ)) * β
    let gFun : ℝ → ℂ := fun y =>
      (φ ((Q : ℝ) * y / (M : ℝ)) : ℂ) * e (β * ((Q : ℝ) * y) ^ 2 + γ * ((Q : ℝ) * y))
    Finset.sum (Finset.Icc 1 M)
      (fun m => (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
        e (2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ)) * α)) =
    ∑ j ∈ Finset.range Q,
      e (((((a : ℤ) * r_num) * (j : ℤ) ^ 2 + (b * r_num) * (j : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
        (∑' n : ℤ, gFun ((j : ℝ) / (Q : ℝ) + (n : ℝ))) := by
  intro Q θ β γ gFun
  have hQ : 1 ≤ Q := Nat.mul_pos ha hq
  have hapos : (0 : ℝ) < (a : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  let S : ℂ := Finset.sum (Finset.Icc 1 M)
    (fun m => (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
      e (2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ)) * α))
  change S = _
  have hS_eq : S = ∑ j ∈ Finset.range Q,
      e (((((a : ℤ) * r_num) * (j : ℤ) ^ 2 + (b * r_num) * (j : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
        (∑' n : ℤ, gFun ((j : ℝ) / (Q : ℝ) + (n : ℝ))) := by
    have hinner : ∀ j ∈ Finset.range Q,
        e (((((a : ℤ) * r_num) * (j : ℤ) ^ 2 + (b * r_num) * (j : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
          (∑' n : ℤ, gFun ((j : ℝ) / (Q : ℝ) + (n : ℝ))) =
        ∑ m ∈ (Finset.Icc 1 M).filter (fun m => nmod m Q = j),
          (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            e (2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ)) * α) := by
      intro j hj
      have hjlt : j < Q := Finset.mem_range.mp hj
      rw [← tsum_mul_left]
      have hsupp_n : ∀ n : ℤ, n ∉ Finset.Icc (0 : ℤ) (M : ℤ) →
          e (((((a : ℤ) * r_num) * (j : ℤ) ^ 2 + (b * r_num) * (j : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
            gFun ((j : ℝ) / (Q : ℝ) + (n : ℝ)) = 0 := by
        intro n hn
        simp only [Finset.mem_Icc, not_and_or, not_le] at hn
        have harg : (Q : ℝ) * ((j : ℝ) / (Q : ℝ) + (n : ℝ)) / (M : ℝ) =
            ((j : ℝ) + (Q : ℝ) * (n : ℝ)) / (M : ℝ) := by field_simp [hQpos.ne']
        have hnot : ((j : ℝ) + (Q : ℝ) * (n : ℝ)) / (M : ℝ) ∉ Set.Icc (1 / 2 : ℝ) 1 := by
          intro hm
          rcases hn with hlt | hgt
          · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
            have hj1 : (j : ℝ) < (Q : ℝ) := by exact_mod_cast hjlt
            have : (j : ℝ) + (Q : ℝ) * (n : ℝ) < 0 := by nlinarith
            have : ((j : ℝ) + (Q : ℝ) * (n : ℝ)) / (M : ℝ) < 0 := div_neg_of_neg_of_pos this hMpos
            linarith [hm.1]
          · have hn1 : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show (M : ℤ) + 1 ≤ n by omega)
            have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
            have : (M : ℝ) < (j : ℝ) + (Q : ℝ) * (n : ℝ) := by nlinarith
            have : 1 < ((j : ℝ) + (Q : ℝ) * (n : ℝ)) / (M : ℝ) := (one_lt_div hMpos).mpr this
            linarith [hm.2]
        have hφ0 : φ ((Q : ℝ) * ((j : ℝ) / (Q : ℝ) + (n : ℝ)) / (M : ℝ)) = 0 := by
          rw [harg]; by_contra hne; exact hnot (hsupp (Function.mem_support.mpr hne))
        simp [gFun, hφ0]
      rw [tsum_eq_sum hsupp_n]
      have hterm_eq : ∀ n : ℤ,
          e (((((a : ℤ) * r_num) * (j : ℤ) ^ 2 + (b * r_num) * (j : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
            gFun ((j : ℝ) / (Q : ℝ) + (n : ℝ)) =
          (φ (((j : ℝ) + (Q : ℝ) * (n : ℝ)) / (M : ℝ)) : ℂ) *
            e (2 * ((a : ℝ) * ((j : ℝ) + (Q : ℝ) * (n : ℝ)) ^ 2 +
              (b : ℝ) * ((j : ℝ) + (Q : ℝ) * (n : ℝ))) * α) := by
        intro n
        dsimp only [gFun]
        have h1 : (Q : ℝ) * ((j : ℝ) / (Q : ℝ) + (n : ℝ)) = (j : ℝ) + (Q : ℝ) * (n : ℝ) := by
          field_simp [hQpos.ne']
        rw [h1, mul_left_comm, ← e_add]
        congr 1
        have hphase_diff :
            2 * ((a : ℝ) * ((j : ℝ) + (Q : ℝ) * (n : ℝ)) ^ 2 +
              (b : ℝ) * ((j : ℝ) + (Q : ℝ) * (n : ℝ))) * α =
            (((((a : ℤ) * r_num) * (j : ℤ) ^ 2 + (b * r_num) * (j : ℤ) : ℤ) : ℝ) / (Q : ℝ) +
              (β * ((j : ℝ) + (Q : ℝ) * (n : ℝ)) ^ 2 + γ * ((j : ℝ) + (Q : ℝ) * (n : ℝ)))) +
            ((r_num * n * (2 * (a : ℤ) * (j : ℤ) + (a : ℤ) * (Q : ℤ) * n + b) : ℤ) : ℝ) := by
          dsimp only [β, γ, θ, Q]
          push_cast
          field_simp [hapos.ne', hqpos.ne']
          ring
        rw [hphase_diff, e_add_int]
      simp_rw [hterm_eq]
      let subIcc : Finset ℤ := (Finset.Icc (0 : ℤ) (M : ℤ)).filter
        (fun n => 1 ≤ j + Q * n.toNat ∧ j + Q * n.toNat ≤ M)
      have hsub_eq : (∑ n ∈ Finset.Icc (0 : ℤ) (M : ℤ),
            (φ (((j : ℝ) + (Q : ℝ) * (n : ℝ)) / (M : ℝ)) : ℂ) *
              e (2 * ((a : ℝ) * ((j : ℝ) + (Q : ℝ) * (n : ℝ)) ^ 2 +
                (b : ℝ) * ((j : ℝ) + (Q : ℝ) * (n : ℝ))) * α)) =
          ∑ n ∈ subIcc,
            (φ (((j : ℝ) + (Q : ℝ) * (n : ℝ)) / (M : ℝ)) : ℂ) *
              e (2 * ((a : ℝ) * ((j : ℝ) + (Q : ℝ) * (n : ℝ)) ^ 2 +
                (b : ℝ) * ((j : ℝ) + (Q : ℝ) * (n : ℝ))) * α) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnot => ?_
        simp only [Finset.mem_Icc] at hn
        simp only [subIcc, Finset.mem_filter, Finset.mem_Icc] at hnot
        have hncast : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn.1
        have hbad : ¬(1 ≤ j + Q * n.toNat ∧ j + Q * n.toNat ≤ M) := fun h => hnot ⟨hn, h⟩
        have hnot_mem : ((j : ℝ) + (Q : ℝ) * (n : ℝ)) / (M : ℝ) ∉ Set.Icc (1 / 2 : ℝ) 1 := by
          intro hm; apply hbad; constructor
          · by_contra hlt
            have h0 : j + Q * n.toNat = 0 := by omega
            have h0r : (j : ℝ) + (Q : ℝ) * (n : ℝ) = 0 := by rw [← hncast]; exact_mod_cast h0
            rw [h0r, zero_div] at hm; linarith [hm.1]
          · by_contra hgt
            have h1 : M < j + Q * n.toNat := by omega
            have h1r : (M : ℝ) < (j : ℝ) + (Q : ℝ) * (n : ℝ) := by rw [← hncast]; exact_mod_cast h1
            have : 1 < ((j : ℝ) + (Q : ℝ) * (n : ℝ)) / (M : ℝ) := (one_lt_div hMpos).mpr h1r
            linarith [hm.2]
        have hφ0 : φ (((j : ℝ) + (Q : ℝ) * (n : ℝ)) / (M : ℝ)) = 0 := by
          by_contra hne; exact hnot_mem (hsupp (Function.mem_support.mpr hne))
        simp [hφ0]
      rw [hsub_eq]; symm
      refine Finset.sum_nbij' (fun m => ((m / Q : ℕ) : ℤ)) (fun n => j + Q * n.toNat) ?_ ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        simp only [subIcc, Finset.mem_filter, Finset.mem_Icc, Int.toNat_natCast]
        have hdiv : j + Q * (m / Q) = m := by
          have hdm := Nat.div_add_mod m Q
          have hm2 : nmod m Q = j := hm.2
          dsimp only [nmod] at hm2; omega
        exact ⟨⟨Int.natCast_nonneg _, by exact_mod_cast le_trans (Nat.div_le_self m Q) hm.1.2⟩,
          by omega, by omega⟩
      · intro n hn
        simp only [subIcc, Finset.mem_filter, Finset.mem_Icc] at hn
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨hn.2.1, hn.2.2⟩, ?_⟩
        dsimp only [nmod]; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hjlt]
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc, Int.toNat_natCast] at hm ⊢
        have hdm := Nat.div_add_mod m Q
        have hm2 : nmod m Q = j := hm.2
        dsimp only [nmod] at hm2; omega
      · intro n hn
        simp only [subIcc, Finset.mem_filter, Finset.mem_Icc] at hn
        have hdiv : (j + Q * n.toNat) / Q = n.toNat := by
          rw [Nat.add_mul_div_left _ _ hQ, Nat.div_eq_of_lt hjlt, zero_add]
        rw [hdiv, Int.toNat_of_nonneg hn.1.1]
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        have hdiv : j + Q * (m / Q) = m := by
          have hdm := Nat.div_add_mod m Q
          have hm2 : nmod m Q = j := hm.2
          dsimp only [nmod] at hm2; omega
        have hcast : (j : ℝ) + (Q : ℝ) * (((m / Q : ℕ) : ℤ) : ℝ) = (m : ℝ) := by
          push_cast; exact_mod_cast hdiv
        rw [hcast]
    rw [Finset.sum_congr rfl hinner]
    dsimp only [S]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun m => nmod m Q) (t := Finset.range Q)]
    intro m _; exact Finset.mem_range.mpr (Nat.mod_lt m hQ)
  exact hS_eq

private lemma poisson_master_bound_poly {φ : ℝ → ℝ} (hφ : ∀ j : ℕ, ContDiff ℝ j φ)
    (hsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1)
    {K : ℝ} (hK : 1 ≤ K)
    (hbound : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1,
      |φ u| ≤ K ∧ |deriv φ u| ≤ K ∧ |deriv (deriv φ) u| ≤ K)
    {a M q : ℕ} {b r_num : ℤ} {α : ℝ}
    (ha : 1 ≤ a) (hM : 2 ≤ M) (hq : 1 ≤ q) (hcop : Int.gcd r_num q = 1) :
    let θ : ℝ := 2 * (a : ℝ) * α
    let β : ℝ := θ - (r_num : ℝ) / (q : ℝ)
    let γ : ℝ := ((b : ℝ) / (a : ℝ)) * β
    let S : ℂ := Finset.sum (Finset.Icc 1 M)
      (fun m => (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
        e (2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ)) * α))
    Summable (fun k : ℤ => ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖) ∧
    ‖S‖ ≤ Real.sqrt 2 * ((M : ℝ) / Real.sqrt (q : ℝ)) *
      ∑' k : ℤ, ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖ := by
  intro θ β γ S
  set Q : ℕ := a * q
  have hQ : 1 ≤ Q := Nat.mul_pos ha hq
  have hapos : (0 : ℝ) < (a : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hQpos : (0 : ℝ) < (Q : ℝ) := by positivity
  let gFun : ℝ → ℂ := fun y =>
    (φ ((Q : ℝ) * y / (M : ℝ)) : ℂ) * e (β * ((Q : ℝ) * y) ^ 2 + γ * ((Q : ℝ) * y))
  have hg_cont : Continuous gFun := by
    have h1 : Continuous (fun y : ℝ => (φ ((Q : ℝ) * y / (M : ℝ)) : ℂ)) :=
      Complex.continuous_ofReal.comp ((hφ 0).continuous.comp (by fun_prop))
    have h2 : Continuous (fun y : ℝ => e (β * ((Q : ℝ) * y) ^ 2 + γ * ((Q : ℝ) * y))) := by
      unfold e; fun_prop
    exact h1.mul h2
  let g : C(ℝ, ℂ) := ⟨gFun, hg_cont⟩
  have h𝓕g : ∀ k : ℤ, 𝓕 (g : ℝ → ℂ) (k : ℝ) =
      (((M : ℝ) / (Q : ℝ) : ℝ) : ℂ) *
        J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / (Q : ℝ) - (M : ℝ) * γ) :=
    fun k => fourier_scaled_bump_eq_poly hφ hsupp hM hQ β γ k
  have hJ_summ : Summable (fun k : ℤ =>
      ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / (Q : ℝ) - (M : ℝ) * γ)‖) :=
    poisson_summable_poly hφ hsupp hK hbound hM hQ β γ
  refine ⟨hJ_summ, ?_⟩
  have h_norm : ∀ Ck : TopologicalSpace.Compacts ℝ,
      Summable fun n : ℤ => ‖(g.comp (ContinuousMap.addRight (n : ℝ))).restrict Ck‖ := by
    intro Ck
    obtain ⟨R, hR⟩ := Ck.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let B : ℕ := Nat.ceil (|R| + (M : ℝ) / (Q : ℝ)) + 2
    refine summable_of_ne_finset_zero (s := Finset.Icc (-(B : ℤ)) (B : ℤ)) ?_
    intro n hn
    simp only [Finset.mem_Icc, not_and_or, not_le] at hn
    have hn_abs : (B : ℝ) < |(n : ℝ)| := by
      rcases hn with hlt | hgt
      · have : (n : ℝ) < -(B : ℝ) := by exact_mod_cast hlt
        rw [abs_of_neg (by linarith)]; linarith
      · have : (B : ℝ) < (n : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    have hzero : (g.comp (ContinuousMap.addRight (n : ℝ))).restrict Ck = 0 := by
      ext ⟨y, hy⟩
      have hy_le : |y| ≤ |R| := by
        have hmem := hR hy
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
        exact hmem.trans (le_abs_self R)
      have harg_not : (Q : ℝ) * (y + (n : ℝ)) / (M : ℝ) ∉ Set.Icc (1 / 2 : ℝ) 1 := by
        intro hm
        have hyn : |y + (n : ℝ)| ≥ |(n : ℝ)| - |y| := by
          have := abs_sub_abs_le_abs_sub (n : ℝ) (-y)
          rw [sub_neg_eq_add, add_comm, abs_neg] at this
          exact this
        have hceil : |R| + (M : ℝ) / (Q : ℝ) ≤ (B : ℝ) := by
          dsimp only [B]; push_cast
          linarith [Nat.le_ceil (|R| + (M : ℝ) / (Q : ℝ))]
        have hbig : (M : ℝ) / (Q : ℝ) < |y + (n : ℝ)| := by linarith
        have hle : |y + (n : ℝ)| ≤ (M : ℝ) / (Q : ℝ) := by
          have hpos : 0 ≤ y + (n : ℝ) := by
            have : 0 ≤ (Q : ℝ) * (y + (n : ℝ)) / (M : ℝ) := by linarith [hm.1]
            have hmul : 0 ≤ (Q : ℝ) * (y + (n : ℝ)) := by
              have := mul_nonneg this hMpos.le
              rwa [div_mul_cancel₀ _ hMpos.ne'] at this
            exact nonneg_of_mul_nonneg_right hmul hQpos
          rw [abs_of_nonneg hpos, le_div_iff₀ hQpos, mul_comm]
          have := mul_le_mul_of_nonneg_right hm.2 hMpos.le
          rwa [div_mul_cancel₀ _ hMpos.ne', one_mul] at this
        linarith
      have hφ0 : φ ((Q : ℝ) * (y + (n : ℝ)) / (M : ℝ)) = 0 := by
        by_contra hne
        exact harg_not (hsupp (Function.mem_support.mpr hne))
      change gFun (y + (n : ℝ)) = 0
      simp [gFun, hφ0]
    rw [hzero, norm_zero]
  have h_sum : Summable (fun k : ℤ => 𝓕 (g : ℝ → ℂ) (k : ℝ)) := by
    refine Summable.of_norm ?_
    have hscaled := hJ_summ.mul_left ((M : ℝ) / (Q : ℝ))
    refine hscaled.congr (fun k => ?_)
    rw [h𝓕g k, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hpois : ∀ j : ℕ,
      (∑' n : ℤ, gFun ((j : ℝ) / (Q : ℝ) + (n : ℝ))) =
        ∑' k : ℤ, 𝓕 (g : ℝ → ℂ) (k : ℝ) * e (((k : ℝ) * (j : ℝ)) / (Q : ℝ)) := by
    intro j
    have hp := Real.tsum_eq_tsum_fourier (f := g) h_norm h_sum ((j : ℝ) / (Q : ℝ))
    refine hp.trans (tsum_congr fun k => ?_)
    congr 1; rw [fourier_coe_apply]; unfold e; congr 1; push_cast; ring
  have hS_eq : S = ∑ j ∈ Finset.range Q,
      e (((((a : ℤ) * r_num) * (j : ℤ) ^ 2 + (b * r_num) * (j : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
        (∑' n : ℤ, gFun ((j : ℝ) / (Q : ℝ) + (n : ℝ))) :=
    poisson_split_sum_poly hsupp ha hM hq
  have hS_fourier : S = ∑' k : ℤ,
      (∑ j ∈ Finset.range Q,
        e (((((a : ℤ) * r_num) * (j : ℤ) ^ 2 + (b * r_num + k) * (j : ℤ) : ℤ) : ℝ) / (Q : ℝ))) *
          𝓕 (g : ℝ → ℂ) (k : ℝ) := by
    rw [hS_eq]
    have hrew : ∀ j ∈ Finset.range Q,
        e (((((a : ℤ) * r_num) * (j : ℤ) ^ 2 + (b * r_num) * (j : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
          (∑' n : ℤ, gFun ((j : ℝ) / (Q : ℝ) + (n : ℝ))) =
        ∑' k : ℤ,
          e (((((a : ℤ) * r_num) * (j : ℤ) ^ 2 + (b * r_num + k) * (j : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
            𝓕 (g : ℝ → ℂ) (k : ℝ) := by
      intro j _
      rw [hpois j, ← tsum_mul_left]
      refine tsum_congr fun k => ?_
      rw [mul_left_comm, ← e_add, mul_comm]
      congr 1; congr 1; push_cast; ring
    rw [Finset.sum_congr rfl hrew]
    have hsumm_j : ∀ j ∈ Finset.range Q,
        Summable (fun k : ℤ =>
          e (((((a : ℤ) * r_num) * (j : ℤ) ^ 2 + (b * r_num + k) * (j : ℤ) : ℤ) : ℝ) / (Q : ℝ)) *
            𝓕 (g : ℝ → ℂ) (k : ℝ)) := by
      intro j _
      refine Summable.of_norm ?_
      have hscaled := hJ_summ.mul_left ((M : ℝ) / (Q : ℝ))
      refine hscaled.congr fun k => ?_
      rw [norm_mul, norm_e, one_mul, h𝓕g k, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [← Summable.tsum_finsetSum hsumm_j]
    exact tsum_congr fun k => (Finset.sum_mul _ _ _).symm
  rw [hS_fourier]
  have hGbd : ∀ k : ℤ,
      ‖∑ j ∈ Finset.range Q,
        e (((((a : ℤ) * r_num) * (j : ℤ) ^ 2 + (b * r_num + k) * (j : ℤ) : ℤ) : ℝ) / (Q : ℝ))‖ ≤
      (a : ℝ) * Real.sqrt (2 * (q : ℝ)) :=
    fun k => quadratic_gauss_sum_bound_poly a q ha hq r_num (b * r_num + k) hcop
  have hmaj_summ : Summable (fun k : ℤ =>
      ((a : ℝ) * Real.sqrt (2 * (q : ℝ))) * ((M : ℝ) / (Q : ℝ)) *
        ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / (Q : ℝ) - (M : ℝ) * γ)‖) := by
    simpa [mul_assoc] using hJ_summ.mul_left (((a : ℝ) * Real.sqrt (2 * (q : ℝ))) * ((M : ℝ) / (Q : ℝ)))
  have hnorm_summ : Summable (fun k : ℤ =>
      ‖(∑ j ∈ Finset.range Q,
          e (((((a : ℤ) * r_num) * (j : ℤ) ^ 2 + (b * r_num + k) * (j : ℤ) : ℤ) : ℝ) / (Q : ℝ))) *
          𝓕 (g : ℝ → ℂ) (k : ℝ)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hmaj_summ
    rw [norm_mul, h𝓕g k, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hGbd k) (by positivity)) (norm_nonneg _)
  calc
    ‖∑' k : ℤ,
        (∑ j ∈ Finset.range Q,
          e (((((a : ℤ) * r_num) * (j : ℤ) ^ 2 + (b * r_num + k) * (j : ℤ) : ℤ) : ℝ) / (Q : ℝ))) *
          𝓕 (g : ℝ → ℂ) (k : ℝ)‖
        ≤ ∑' k : ℤ,
            ‖(∑ j ∈ Finset.range Q,
              e (((((a : ℤ) * r_num) * (j : ℤ) ^ 2 + (b * r_num + k) * (j : ℤ) : ℤ) : ℝ) / (Q : ℝ))) *
              𝓕 (g : ℝ → ℂ) (k : ℝ)‖ := norm_tsum_le_tsum_norm hnorm_summ
    _ ≤ ∑' k : ℤ,
          ((a : ℝ) * Real.sqrt (2 * (q : ℝ))) * ((M : ℝ) / (Q : ℝ)) *
            ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / (Q : ℝ) - (M : ℝ) * γ)‖ := by
        refine Summable.tsum_le_tsum (fun k => ?_) hnorm_summ hmaj_summ
        rw [norm_mul, h𝓕g k, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by positivity), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hGbd k) (by positivity)) (norm_nonneg _)
    _ = ((a : ℝ) * Real.sqrt (2 * (q : ℝ))) * ((M : ℝ) / (Q : ℝ)) *
          ∑' k : ℤ, ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / (Q : ℝ) - (M : ℝ) * γ)‖ :=
        tsum_mul_left
    _ = Real.sqrt 2 * ((M : ℝ) / Real.sqrt (q : ℝ)) *
          ∑' k : ℤ, ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / (Q : ℝ) - (M : ℝ) * γ)‖ := by
        congr 1
        dsimp only [Q]
        push_cast
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hsq : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
        have hqq : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hqpos.le
        field_simp [hapos.ne', hqpos.ne', hsq]
        nlinarith [hqq]

/-! ### Public API: `F_poly` and generalized smooth quadratic Poisson bounds -/

def F_poly (a : ℕ) (b c : ℤ) (φ : ℝ → ℝ) (M : ℕ) (α : ℝ) : ℂ :=
  Finset.sum (Finset.Icc 1 M) (fun m =>
    (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
      e (2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) + (c : ℝ)) * α))

lemma F_poly_eq_mul_S (a : ℕ) (b c : ℤ) (φ : ℝ → ℝ) (M : ℕ) (α : ℝ) :
    F_poly a b c φ M α =
      e (2 * (c : ℝ) * α) *
        Finset.sum (Finset.Icc 1 M) (fun m =>
          (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            e (2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ)) * α)) := by
  unfold F_poly
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_left_comm, ← e_add]
  congr 2; ring

lemma norm_F_poly_eq_norm_S (a : ℕ) (b c : ℤ) (φ : ℝ → ℝ) (M : ℕ) (α : ℝ) :
    ‖F_poly a b c φ M α‖ =
      ‖Finset.sum (Finset.Icc 1 M) (fun m =>
        (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
          e (2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ)) * α))‖ := by
  rw [F_poly_eq_mul_S, norm_mul, norm_e, one_mul]

lemma F_poly_continuous (a : ℕ) (b c : ℤ) (φ : ℝ → ℝ) (M : ℕ) :
    Continuous (F_poly a b c φ M) := by
  unfold F_poly
  classical
  have hgen : ∀ s : Finset ℕ, Continuous (fun α : ℝ =>
      ∑ m ∈ s, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
        e (2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) + (c : ℝ)) * α)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert m s hms ih =>
      simp_rw [Finset.sum_insert hms]
      exact (continuous_const.mul (by unfold e; fun_prop)).add ih
  exact hgen (Finset.Icc 1 M)

lemma F_poly_half_periodic (a : ℕ) (b c : ℤ) (φ : ℝ → ℝ) (M : ℕ) (α : ℝ) :
    F_poly a b c φ M (α + 1 / 2) = F_poly a b c φ M α := by
  unfold F_poly
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  have harg : 2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) + (c : ℝ)) * (α + 1 / 2) =
      2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) + (c : ℝ)) * α +
        (((a : ℤ) * (m : ℤ) ^ 2 + b * (m : ℤ) + c : ℤ) : ℝ) := by
    push_cast; ring
  rw [harg, e_add_int]

lemma F_poly_periodic (a : ℕ) (b c : ℤ) (φ : ℝ → ℝ) (M : ℕ) :
    Function.Periodic (F_poly a b c φ M) 1 := by
  intro α
  have h1 : α + 1 = (α + 1 / 2) + 1 / 2 := by ring
  rw [h1, F_poly_half_periodic, F_poly_half_periodic]

lemma norm_F_poly_le {a : ℕ} {b c : ℤ} {φ : ℝ → ℝ} {Kφ0 : ℝ} (_hKφ0 : 0 ≤ Kφ0)
    (hφbdd : ∀ x, |φ x| ≤ Kφ0) (M : ℕ) (α : ℝ) :
    ‖F_poly a b c φ M α‖ ≤ Kφ0 * (M : ℝ) := by
  unfold F_poly
  calc
    ‖∑ m ∈ Finset.Icc 1 M, (φ ((m : ℝ) / (M : ℝ)) : ℂ) *
        e (2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) + (c : ℝ)) * α)‖
        ≤ ∑ m ∈ Finset.Icc 1 M, ‖(φ ((m : ℝ) / (M : ℝ)) : ℂ) *
            e (2 * ((a : ℝ) * (m : ℝ) ^ 2 + (b : ℝ) * (m : ℝ) + (c : ℝ)) * α)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 M, Kφ0 := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact hφbdd _
    _ = Kφ0 * (M : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]

private lemma poly_poisson_case1 {a M q : ℕ} {b c r : ℤ} {α : ℝ}
    {φ : ℝ → ℝ} (hφ : ∀ j : ℕ, ContDiff ℝ j φ)
    (hsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1)
    {K : ℝ} (hK : 1 ≤ K)
    (hbound : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1,
      |φ u| ≤ K ∧ |deriv φ u| ≤ K ∧ |deriv (deriv φ) u| ≤ K)
    (ha : 1 ≤ a) (hMmin : max 2 (4 * (b.natAbs + 1)) ≤ M)
    (hq : 1 ≤ q) (hqle : q ≤ M) (hcop : Int.gcd r q = 1)
    (hβ : |2 * (a : ℝ) * α - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) * (M : ℝ))) :
    ‖F_poly a b c φ M α‖ ≤
      2000 * (a : ℝ) ^ 2 * K *
        ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |2 * (a : ℝ) * α - (r : ℝ) / (q : ℝ)|)) +
          Real.sqrt (M : ℝ)) := by
  have hM : 2 ≤ M := le_trans (le_max_left _ _) hMmin
  have hMb : 4 * (b.natAbs + 1) ≤ M := le_trans (le_max_right _ _) hMmin
  have hapos : (0 : ℝ) < (a : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hqleM : (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast hqle
  have hQpos : (0 : ℝ) < ((a * q : ℕ) : ℝ) := by positivity
  set β : ℝ := 2 * (a : ℝ) * α - (r : ℝ) / (q : ℝ)
  set γ : ℝ := ((b : ℝ) / (a : ℝ)) * β
  have hbaM : |(b : ℝ)| / ((a : ℝ) * (M : ℝ)) ≤ 1 / 4 := by
    have hb_le : |(b : ℝ)| ≤ (b.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact le_rfl
    have hM4 : 4 * ((b.natAbs : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hMb
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hlin_bound : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1,
      |2 * ((M : ℝ) ^ 2 * β) * u + (M : ℝ) * γ| ≤ (9 / 4 : ℝ) * ((M : ℝ) ^ 2 * |β|) := by
    intro u hu
    have habs : |(b : ℝ) / ((a : ℝ) * (M : ℝ))| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (a := (a : ℝ) * (M : ℝ)) (by positivity)]; exact hbaM
    have hlo : -(1 / 4 : ℝ) ≤ (b : ℝ) / ((a : ℝ) * (M : ℝ)) := (abs_le.mp habs).1
    have hhi : (b : ℝ) / ((a : ℝ) * (M : ℝ)) ≤ 1 / 4 := (abs_le.mp habs).2
    have hfac : 2 * ((M : ℝ) ^ 2 * β) * u + (M : ℝ) * γ =
        ((M : ℝ) ^ 2 * β) * (2 * u + (b : ℝ) / ((a : ℝ) * (M : ℝ))) := by
      dsimp only [γ]; field_simp [hapos.ne', hMpos.ne']
    rw [hfac, abs_mul ((M : ℝ) ^ 2 * β), abs_mul ((M : ℝ) ^ 2) β, abs_pow, abs_of_pos hMpos,
      abs_of_nonneg (a := 2 * u + (b : ℝ) / ((a : ℝ) * (M : ℝ))) (by linarith [hu.1, hlo])]
    have hle94 : 2 * u + (b : ℝ) / ((a : ℝ) * (M : ℝ)) ≤ 9 / 4 := by linarith [hu.2, hhi]
    calc (M : ℝ) ^ 2 * |β| * (2 * u + (b : ℝ) / ((a : ℝ) * (M : ℝ)))
        ≤ (M : ℝ) ^ 2 * |β| * (9 / 4) := mul_le_mul_of_nonneg_left hle94 (by positivity)
      _ = (9 / 4 : ℝ) * ((M : ℝ) ^ 2 * |β|) := by ring
  obtain ⟨hJ_summ, hmaster_raw⟩ := poisson_master_bound_poly hφ hsupp hK hbound ha hM hq hcop (b := b) (α := α)
  have hmaster : ‖F_poly a b c φ M α‖ ≤
      Real.sqrt 2 * ((M : ℝ) / Real.sqrt (q : ℝ)) *
        ∑' k : ℤ, ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖ := by
    rw [norm_F_poly_eq_norm_S]; exact hmaster_raw
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  let Ssmall : Finset ℤ := Finset.Icc (-(5 * (a : ℤ))) (5 * (a : ℤ))
  have hsplit : (∑' k : ℤ, ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖) =
      (∑ k ∈ Ssmall, ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖) +
      (∑' k : ℤ, if k ∈ Ssmall then (0 : ℝ) else
        ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖) := by
    have h1 : (∑ k ∈ Ssmall, ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖) =
        ∑' k : ℤ, if k ∈ Ssmall then
          ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖ else 0 := by
      rw [tsum_eq_sum (s := Ssmall)]
      · exact Finset.sum_congr rfl fun k hk => by simp [hk]
      · intro k hk; simp [hk]
    rw [h1, ← Summable.tsum_add]
    · exact tsum_congr fun k => by split_ifs <;> ring
    · exact summable_of_ne_finset_zero (s := Ssmall) (fun k hk => by simp [hk])
    · exact Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) hJ_summ
  have hsmall : (∑ k ∈ Ssmall, ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖) ≤
      132 * (a : ℝ) * K / Real.sqrt (1 + (M : ℝ) ^ 2 * |β|) := by
    have hcard_small : (Ssmall.card : ℝ) ≤ 11 * (a : ℝ) := by
      have h1 : Ssmall.card = 10 * a + 1 := by
        dsimp only [Ssmall]; rw [Int.card_Icc]; omega
      rw [h1]; push_cast
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    calc
      (∑ k ∈ Ssmall, ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖)
          ≤ ∑ _k ∈ Ssmall, (12 * K / Real.sqrt (1 + (M : ℝ) ^ 2 * |β|)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hv := J_vdc_bound hφ hK (fun u hu => ⟨(hbound u hu).1, (hbound u hu).2.1⟩)
              ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)
            rwa [abs_mul, abs_pow, abs_of_pos hMpos] at hv
      _ = (Ssmall.card : ℝ) * (12 * K / Real.sqrt (1 + (M : ℝ) ^ 2 * |β|)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (11 * (a : ℝ)) * (12 * K / Real.sqrt (1 + (M : ℝ) ^ 2 * |β|)) :=
            mul_le_mul_of_nonneg_right hcard_small (by positivity)
      _ = 132 * (a : ℝ) * K / Real.sqrt (1 + (M : ℝ) ^ 2 * |β|) := by ring
  have htail : (∑' k : ℤ, if k ∈ Ssmall then (0 : ℝ) else
        ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖) ≤
      512 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2 := by
    have hterm : ∀ k : ℤ,
        (if k ∈ Ssmall then (0 : ℝ) else
          ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖) ≤
        (128 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2) *
          (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2) := by
      intro k
      by_cases hk : k ∈ Ssmall
      · simp only [hk, ite_true]; split_ifs <;> positivity
      · simp only [hk, ite_false]
        have hk_ge : 5 * (a : ℝ) < |(k : ℝ)| := by
          simp only [Ssmall, Finset.mem_Icc, not_and_or, not_le] at hk
          rcases hk with hlt | hgt
          · have : (k : ℝ) < -(5 * (a : ℝ)) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith)]; linarith
          · have : 5 * (a : ℝ) < (k : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith)]; linarith
        have hk0 : k ≠ 0 := by
          intro h0; rw [h0, Int.cast_zero, abs_zero] at hk_ge; linarith
        simp only [hk0, ite_false]
        let lam : ℝ := (M : ℝ) * |(k : ℝ)| / (2 * ((a * q : ℕ) : ℝ))
        have hlam_pos : 0 < lam := by
          dsimp only [lam]; have : 0 < |(k : ℝ)| := by linarith
          positivity
        have hM2β : (M : ℝ) ^ 2 * |β| ≤ (M : ℝ) / (q : ℝ) := by
          have := mul_le_mul_of_nonneg_left hβ (sq_nonneg (M : ℝ))
          have hsimp : (M : ℝ) ^ 2 * (1 / ((q : ℝ) * (M : ℝ))) = (M : ℝ) / (q : ℝ) := by
            field_simp [hMpos.ne', hqpos.ne']
          linarith
        have h94_le_lam : (9 / 4 : ℝ) * ((M : ℝ) ^ 2 * |β|) ≤ lam := by
          dsimp only [lam]; push_cast
          rw [le_div_iff₀ (by positivity)]
          have h2 : (9 / 4 : ℝ) * ((M : ℝ) ^ 2 * |β|) * (2 * ((a : ℝ) * (q : ℝ))) ≤
              (9 / 4 : ℝ) * ((M : ℝ) / (q : ℝ)) * (2 * ((a : ℝ) * (q : ℝ))) := by gcongr
          have h3 : (9 / 4 : ℝ) * ((M : ℝ) / (q : ℝ)) * (2 * ((a : ℝ) * (q : ℝ))) =
              (9 / 2 : ℝ) * (a : ℝ) * (M : ℝ) := by field_simp [hqpos.ne']; ring
          nlinarith [hk_ge, hMpos]
        have h2A_le_lam : |2 * ((M : ℝ) ^ 2 * β)| ≤ lam := by
          rw [abs_mul, abs_mul, abs_two, abs_pow, abs_of_pos hMpos]
          linarith [mul_nonneg (sq_nonneg (M : ℝ)) (abs_nonneg β)]
        have hphase : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1,
            lam ≤ |2 * ((M : ℝ) ^ 2 * β) * u - ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)| := by
          intro u hu
          have hrew : 2 * ((M : ℝ) ^ 2 * β) * u - ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ) =
              (2 * ((M : ℝ) ^ 2 * β) * u + (M : ℝ) * γ) - (M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) := by ring
          rw [hrew]
          have h1 : |2 * ((M : ℝ) ^ 2 * β) * u + (M : ℝ) * γ| ≤ lam :=
            (hlin_bound u hu).trans h94_le_lam
          have h2 : |(M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ)| = 2 * lam := by
            rw [abs_div, abs_mul, abs_of_pos hMpos, abs_of_pos hQpos]
            dsimp only [lam]; ring
          have htri := abs_sub_abs_le_abs_sub ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ))
            (2 * ((M : ℝ) ^ 2 * β) * u + (M : ℝ) * γ)
          rw [abs_sub_comm] at htri; linarith
        have hbd := J_ibp2_bound hφ hsupp hK hbound hlam_pos (by linarith) hphase
        have heq : 32 * K / lam ^ 2 =
            (128 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2) := by
          dsimp only [lam]
          have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk0
          rw [div_pow, mul_pow, sq_abs]; push_cast
          field_simp [hMpos.ne', hapos.ne', hqpos.ne', hk_ne]; ring
        linarith
    have hsumm_lhs : Summable (fun k : ℤ => if k ∈ Ssmall then (0 : ℝ) else
        ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) hJ_summ
    calc
      (∑' k : ℤ, if k ∈ Ssmall then (0 : ℝ) else
          ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖)
          ≤ ∑' k : ℤ, (128 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2) *
              (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2) :=
            Summable.tsum_le_tsum hterm hsumm_lhs (summable_inv_sq_int_ne_zero.mul_left _)
      _ = (128 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2) *
            (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2) := tsum_mul_left
      _ ≤ (128 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2) * 4 :=
            mul_le_mul_of_nonneg_left tsum_inv_sq_int_ne_zero (by positivity)
      _ = 512 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2 := by ring
  have hq_half : ((M : ℝ) / Real.sqrt (q : ℝ)) * ((q : ℝ) ^ 2 / (M : ℝ) ^ 2) ≤ Real.sqrt (M : ℝ) := by
    have hsq_q : Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) = (q : ℝ) := Real.mul_self_sqrt hqpos.le
    have hsq_le : Real.sqrt (q : ℝ) ≤ Real.sqrt (M : ℝ) := Real.sqrt_le_sqrt hqleM
    have h1 : ((M : ℝ) / Real.sqrt (q : ℝ)) * ((q : ℝ) ^ 2 / (M : ℝ) ^ 2) =
        (q : ℝ) * Real.sqrt (q : ℝ) / (M : ℝ) := by
      have hsq0 : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
      field_simp [hMpos.ne', hsq0]; nlinarith [hsq_q]
    rw [h1, div_le_iff₀ hMpos]
    calc (q : ℝ) * Real.sqrt (q : ℝ) ≤ (M : ℝ) * Real.sqrt (M : ℝ) :=
          mul_le_mul hqleM hsq_le (Real.sqrt_nonneg _) hMpos.le
      _ = Real.sqrt (M : ℝ) * (M : ℝ) := mul_comm _ _
  have hsqrt_prod : Real.sqrt (q : ℝ) * Real.sqrt (1 + (M : ℝ) ^ 2 * |β|) =
      Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) := (Real.sqrt_mul hqpos.le _).symm
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha_le_sq : (a : ℝ) ≤ (a : ℝ) ^ 2 := by nlinarith
  have hterm1 : 264 * (a : ℝ) * K * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|))) ≤
      264 * (a : ℝ) ^ 2 * K * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|))) := by
    gcongr
  calc
    ‖F_poly a b c φ M α‖
        ≤ Real.sqrt 2 * ((M : ℝ) / Real.sqrt (q : ℝ)) *
            (132 * (a : ℝ) * K / Real.sqrt (1 + (M : ℝ) ^ 2 * |β|) +
             512 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2) := by
          refine le_trans hmaster ?_
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left (sum_le_sum_two hsmall htail) (by positivity)
    _ ≤ 2 * ((M : ℝ) / Real.sqrt (q : ℝ)) *
            (132 * (a : ℝ) * K / Real.sqrt (1 + (M : ℝ) ^ 2 * |β|) +
             512 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hsqrt2 (by positivity)
    _ = 264 * (a : ℝ) * K * ((M : ℝ) / (Real.sqrt (q : ℝ) * Real.sqrt (1 + (M : ℝ) ^ 2 * |β|))) +
        1024 * (a : ℝ) ^ 2 * K * (((M : ℝ) / Real.sqrt (q : ℝ)) * ((q : ℝ) ^ 2 / (M : ℝ) ^ 2)) := by ring
    _ ≤ 264 * (a : ℝ) ^ 2 * K * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|))) +
        1024 * (a : ℝ) ^ 2 * K * Real.sqrt (M : ℝ) := by
          rw [hsqrt_prod]
          exact sum_le_sum_two hterm1 (mul_le_mul_of_nonneg_left hq_half (by positivity))
    _ ≤ 2000 * (a : ℝ) ^ 2 * K *
          ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ)) := by
          have h1 : 0 ≤ (M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) := by positivity
          have h2 : 0 ≤ Real.sqrt (M : ℝ) := Real.sqrt_nonneg _
          have h3 : 0 ≤ (a : ℝ) ^ 2 * K := by positivity
          nlinarith

private lemma poly_poisson_case2_tail {a M q : ℕ} {b : ℤ} {β : ℝ}
    {φ : ℝ → ℝ} (hφ : ∀ j : ℕ, ContDiff ℝ j φ)
    (hsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1)
    {K : ℝ} (hK : 1 ≤ K)
    (hbound : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1,
      |φ u| ≤ K ∧ |deriv φ u| ≤ K ∧ |deriv (deriv φ) u| ≤ K)
    (ha : 1 ≤ a) (hM : 2 ≤ M) (hq : 1 ≤ q)
    (hβ : |β| ≤ 1 / (10 * (a : ℝ) * (q : ℝ) * (M : ℝ)))
    (hlin_bound : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1,
      |2 * ((M : ℝ) ^ 2 * β) * u + (M : ℝ) * (((b : ℝ) / (a : ℝ)) * β)| ≤ (9 / 4 : ℝ) * ((M : ℝ) ^ 2 * |β|))
    (hJ_summ : Summable (fun k : ℤ =>
      ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * (((b : ℝ) / (a : ℝ)) * β))‖)) :
    (∑' k : ℤ, if k = 0 then (0 : ℝ) else
      ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * (((b : ℝ) / (a : ℝ)) * β))‖) ≤
    512 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2 := by
  have hapos : (0 : ℝ) < (a : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hQpos : (0 : ℝ) < ((a * q : ℕ) : ℝ) := by positivity
  set γ : ℝ := ((b : ℝ) / (a : ℝ)) * β
  have htail : (∑' k : ℤ, if k = 0 then (0 : ℝ) else
        ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖) ≤
      512 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2 := by
    have hterm : ∀ k : ℤ,
        (if k = 0 then (0 : ℝ) else
          ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖) ≤
        (128 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2) *
          (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2) := by
      intro k
      by_cases hk : k = 0
      · simp [hk]
      · simp only [hk, ite_false]
        have hk_ge1 : (1 : ℝ) ≤ |(k : ℝ)| := by
          have : (1 : ℤ) ≤ |k| := Int.one_le_abs hk
          exact_mod_cast this
        let lam : ℝ := (M : ℝ) * |(k : ℝ)| / (2 * ((a * q : ℕ) : ℝ))
        have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
        have hM2β : (M : ℝ) ^ 2 * |β| ≤ (M : ℝ) / (10 * (a : ℝ) * (q : ℝ)) := by
          have := mul_le_mul_of_nonneg_left hβ (sq_nonneg (M : ℝ))
          have hsimp : (M : ℝ) ^ 2 * (1 / (10 * (a : ℝ) * (q : ℝ) * (M : ℝ))) =
              (M : ℝ) / (10 * (a : ℝ) * (q : ℝ)) := by
            field_simp [hMpos.ne', hapos.ne', hqpos.ne']
          linarith
        have h94_le_lam : (9 / 4 : ℝ) * ((M : ℝ) ^ 2 * |β|) ≤ lam := by
          dsimp only [lam]; push_cast
          rw [le_div_iff₀ (by positivity)]
          have h2 : (9 / 4 : ℝ) * ((M : ℝ) ^ 2 * |β|) * (2 * ((a : ℝ) * (q : ℝ))) ≤
              (9 / 4 : ℝ) * ((M : ℝ) / (10 * (a : ℝ) * (q : ℝ))) * (2 * ((a : ℝ) * (q : ℝ))) := by gcongr
          have h3 : (9 / 4 : ℝ) * ((M : ℝ) / (10 * (a : ℝ) * (q : ℝ))) * (2 * ((a : ℝ) * (q : ℝ))) =
              (9 / 20 : ℝ) * (M : ℝ) := by field_simp [hapos.ne', hqpos.ne']; ring
          nlinarith [hk_ge1, hMpos]
        have h2A_le_lam : |2 * ((M : ℝ) ^ 2 * β)| ≤ lam := by
          rw [abs_mul, abs_mul, abs_two, abs_pow, abs_of_pos hMpos]
          linarith [mul_nonneg (sq_nonneg (M : ℝ)) (abs_nonneg β)]
        have hphase : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1,
            lam ≤ |2 * ((M : ℝ) ^ 2 * β) * u - ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)| := by
          intro u hu
          have hrew : 2 * ((M : ℝ) ^ 2 * β) * u - ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ) =
              (2 * ((M : ℝ) ^ 2 * β) * u + (M : ℝ) * γ) - (M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) := by ring
          rw [hrew]
          have h1 : |2 * ((M : ℝ) ^ 2 * β) * u + (M : ℝ) * γ| ≤ lam :=
            (hlin_bound u hu).trans h94_le_lam
          have h2 : |(M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ)| = 2 * lam := by
            rw [abs_div, abs_mul, abs_of_pos hMpos, abs_of_pos hQpos]
            dsimp only [lam]; ring
          have htri := abs_sub_abs_le_abs_sub ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ))
            (2 * ((M : ℝ) ^ 2 * β) * u + (M : ℝ) * γ)
          rw [abs_sub_comm] at htri; linarith
        have hbd := J_ibp2_bound hφ hsupp hK hbound hlam_pos (by linarith) hphase
        have heq : 32 * K / lam ^ 2 =
            (128 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2) * (1 / (k : ℝ) ^ 2) := by
          dsimp only [lam]
          have hk_ne : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
          rw [div_pow, mul_pow, sq_abs]; push_cast
          field_simp [hMpos.ne', hapos.ne', hqpos.ne', hk_ne]; ring
        linarith
    have hsumm_lhs : Summable (fun k : ℤ => if k = 0 then (0 : ℝ) else
        ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖) :=
      Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) hJ_summ
    calc
      (∑' k : ℤ, if k = 0 then (0 : ℝ) else
          ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖)
          ≤ ∑' k : ℤ, (128 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2) *
              (if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2) :=
            Summable.tsum_le_tsum hterm hsumm_lhs (summable_inv_sq_int_ne_zero.mul_left _)
      _ = (128 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2) *
            (∑' k : ℤ, if k = 0 then (0 : ℝ) else 1 / (k : ℝ) ^ 2) := tsum_mul_left
      _ ≤ (128 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2) * 4 :=
            mul_le_mul_of_nonneg_left tsum_inv_sq_int_ne_zero (by positivity)
      _ = 512 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2 := by ring
  exact htail

private lemma poly_poisson_case2 {a M q : ℕ} {b c r : ℤ} {α : ℝ}
    {φ : ℝ → ℝ} (hφ : ∀ j : ℕ, ContDiff ℝ j φ)
    (hsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1)
    {K : ℝ} (hK : 1 ≤ K)
    (hbound : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1,
      |φ u| ≤ K ∧ |deriv φ u| ≤ K ∧ |deriv (deriv φ) u| ≤ K)
    (ha : 1 ≤ a) (hMmin : max 2 (4 * (b.natAbs + 1)) ≤ M)
    (hq : 1 ≤ q) (hcop : Int.gcd r q = 1)
    (h10aq : 10 * a * q ≤ M)
    (hβ : |2 * (a : ℝ) * α - (r : ℝ) / (q : ℝ)| ≤ 1 / (10 * (a : ℝ) * (q : ℝ) * (M : ℝ))) :
    ‖F_poly a b c φ M α‖ ≤
      2000 * (a : ℝ) ^ 2 * K *
        ((M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |2 * (a : ℝ) * α - (r : ℝ) / (q : ℝ)|) ^ 2)) := by
  have hM : 2 ≤ M := le_trans (le_max_left _ _) hMmin
  have hMb : 4 * (b.natAbs + 1) ≤ M := le_trans (le_max_right _ _) hMmin
  have hapos : (0 : ℝ) < (a : ℝ) := by positivity
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := by positivity
  have hQpos : (0 : ℝ) < ((a * q : ℕ) : ℝ) := by positivity
  set β : ℝ := 2 * (a : ℝ) * α - (r : ℝ) / (q : ℝ)
  set γ : ℝ := ((b : ℝ) / (a : ℝ)) * β
  have hbaM : |(b : ℝ)| / ((a : ℝ) * (M : ℝ)) ≤ 1 / 4 := by
    have hb_le : |(b : ℝ)| ≤ (b.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact le_rfl
    have hM4 : 4 * ((b.natAbs : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hMb
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have h2u_range : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1,
      3 / 4 ≤ 2 * u + (b : ℝ) / ((a : ℝ) * (M : ℝ)) ∧
      2 * u + (b : ℝ) / ((a : ℝ) * (M : ℝ)) ≤ 9 / 4 := by
    intro u hu
    have habs : |(b : ℝ) / ((a : ℝ) * (M : ℝ))| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (a := (a : ℝ) * (M : ℝ)) (by positivity)]; exact hbaM
    have hlo : -(1 / 4 : ℝ) ≤ (b : ℝ) / ((a : ℝ) * (M : ℝ)) := (abs_le.mp habs).1
    have hhi : (b : ℝ) / ((a : ℝ) * (M : ℝ)) ≤ 1 / 4 := (abs_le.mp habs).2
    constructor <;> linarith [hu.1, hu.2]
  have hlin_bound : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1,
      |2 * ((M : ℝ) ^ 2 * β) * u + (M : ℝ) * γ| ≤ (9 / 4 : ℝ) * ((M : ℝ) ^ 2 * |β|) := by
    intro u hu
    have hfac : 2 * ((M : ℝ) ^ 2 * β) * u + (M : ℝ) * γ =
        ((M : ℝ) ^ 2 * β) * (2 * u + (b : ℝ) / ((a : ℝ) * (M : ℝ))) := by
      dsimp only [γ]; field_simp [hapos.ne', hMpos.ne']
    rw [hfac, abs_mul ((M : ℝ) ^ 2 * β), abs_mul ((M : ℝ) ^ 2) β, abs_pow, abs_of_pos hMpos]
    have hr := h2u_range u hu
    rw [abs_of_nonneg (a := 2 * u + (b : ℝ) / ((a : ℝ) * (M : ℝ))) (by linarith [hr.1])]
    calc (M : ℝ) ^ 2 * |β| * (2 * u + (b : ℝ) / ((a : ℝ) * (M : ℝ)))
        ≤ (M : ℝ) ^ 2 * |β| * (9 / 4) := mul_le_mul_of_nonneg_left hr.2 (by positivity)
      _ = (9 / 4 : ℝ) * ((M : ℝ) ^ 2 * |β|) := by ring
  obtain ⟨hJ_summ, hmaster_raw⟩ := poisson_master_bound_poly hφ hsupp hK hbound ha hM hq hcop (b := b) (α := α)
  have hmaster : ‖F_poly a b c φ M α‖ ≤
      Real.sqrt 2 * ((M : ℝ) / Real.sqrt (q : ℝ)) *
        ∑' k : ℤ, ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖ := by
    rw [norm_F_poly_eq_norm_S]; exact hmaster_raw
  have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsplit : (∑' k : ℤ, ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖) =
      ‖J φ ((M : ℝ) ^ 2 * β) (-(M : ℝ) * γ)‖ +
      (∑' k : ℤ, if k = 0 then (0 : ℝ) else
        ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖) := by
    have h1 : ‖J φ ((M : ℝ) ^ 2 * β) (-(M : ℝ) * γ)‖ =
        ∑' k : ℤ, if k = 0 then
          ‖J φ ((M : ℝ) ^ 2 * β) ((M : ℝ) * (k : ℝ) / ((a * q : ℕ) : ℝ) - (M : ℝ) * γ)‖ else 0 := by
      rw [tsum_eq_single (0 : ℤ)]
      · simp [neg_mul]
      · intro k hk; simp [hk]
    rw [h1, ← Summable.tsum_add]
    · exact tsum_congr fun k => by split_ifs <;> ring
    · exact summable_of_ne_finset_zero (s := {0}) (fun k hk => by simp [Finset.mem_singleton.not.mp hk])
    · exact Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
        (fun k => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]) hJ_summ
  have hk0_bound : ‖J φ ((M : ℝ) ^ 2 * β) (-(M : ℝ) * γ)‖ ≤
      240 * K / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 := by
    by_cases hbig : 1 ≤ (M : ℝ) ^ 2 * |β|
    · let lam : ℝ := (3 / 4 : ℝ) * ((M : ℝ) ^ 2 * |β|)
      have hlam_pos : 0 < lam := by dsimp only [lam]; linarith
      have h2A_le : |2 * ((M : ℝ) ^ 2 * β)| ≤ 4 * lam := by
        rw [abs_mul, abs_mul, abs_two, abs_pow, abs_of_pos hMpos]
        dsimp only [lam]; linarith
      have hphase : ∀ u ∈ Set.Icc (1 / 2 : ℝ) 1,
          lam ≤ |2 * ((M : ℝ) ^ 2 * β) * u - (-(M : ℝ) * γ)| := by
        intro u hu
        have hfac : 2 * ((M : ℝ) ^ 2 * β) * u - (-(M : ℝ) * γ) =
            ((M : ℝ) ^ 2 * β) * (2 * u + (b : ℝ) / ((a : ℝ) * (M : ℝ))) := by
          dsimp only [γ]; field_simp [hapos.ne', hMpos.ne']; ring
        rw [hfac, abs_mul ((M : ℝ) ^ 2 * β), abs_mul ((M : ℝ) ^ 2) β, abs_pow, abs_of_pos hMpos]
        have hr := h2u_range u hu
        rw [abs_of_nonneg (a := 2 * u + (b : ℝ) / ((a : ℝ) * (M : ℝ))) (by linarith [hr.1])]
        dsimp only [lam]
        calc (3 / 4 : ℝ) * ((M : ℝ) ^ 2 * |β|)
            = (M : ℝ) ^ 2 * |β| * (3 / 4) := by ring
          _ ≤ (M : ℝ) ^ 2 * |β| * (2 * u + (b : ℝ) / ((a : ℝ) * (M : ℝ))) :=
              mul_le_mul_of_nonneg_left hr.1 (by positivity)
      have hbd := J_ibp2_bound hφ hsupp hK hbound hlam_pos h2A_le hphase
      have h12 : (1 + (M : ℝ) ^ 2 * |β|) ^ 2 ≤ 4 * ((M : ℝ) ^ 2 * |β|) ^ 2 := by nlinarith
      have hlam_sq : lam ^ 2 = (9 / 16 : ℝ) * ((M : ℝ) ^ 2 * |β|) ^ 2 := by dsimp only [lam]; ring
      have hden_pos : 0 < (M : ℝ) ^ 2 * |β| := by linarith
      calc
        ‖J φ ((M : ℝ) ^ 2 * β) (-(M : ℝ) * γ)‖ ≤ 32 * K / lam ^ 2 := hbd
        _ = (512 / 9 : ℝ) * K / ((M : ℝ) ^ 2 * |β|) ^ 2 := by
            rw [hlam_sq]; field_simp [hden_pos.ne']; ring
        _ ≤ 240 * K / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [h12, hK, sq_nonneg ((M : ℝ) ^ 2 * |β|)]
    · push Not at hbig
      have htriv : ‖J φ ((M : ℝ) ^ 2 * β) (-(M : ℝ) * γ)‖ ≤ K :=
        J_trivial_bound (by linarith : 0 ≤ K) (fun u hu => (hbound u hu).1)
          ((M : ℝ) ^ 2 * β) (-(M : ℝ) * γ)
      have h12 : (1 + (M : ℝ) ^ 2 * |β|) ^ 2 ≤ 4 := by
        have : 0 ≤ (M : ℝ) ^ 2 * |β| := by positivity
        nlinarith
      calc
        ‖J φ ((M : ℝ) ^ 2 * β) (-(M : ℝ) * γ)‖ ≤ K := htriv
        _ ≤ 240 * K / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 := by
            rw [le_div_iff₀ (by positivity)]
            nlinarith [h12, hK]
  have htail := poly_poisson_case2_tail hφ hsupp hK hbound ha hM hq hβ hlin_bound hJ_summ
  have haqM_comp : (a : ℝ) ^ 2 * (q : ℝ) ^ 2 / (M : ℝ) ^ 2 ≤ 1 / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 := by
    have h10r : 10 * (a : ℝ) * (q : ℝ) ≤ (M : ℝ) := by exact_mod_cast h10aq
    have hM2β : (M : ℝ) ^ 2 * |β| ≤ (M : ℝ) / (10 * (a : ℝ) * (q : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hβ (sq_nonneg (M : ℝ))
      have hsimp : (M : ℝ) ^ 2 * (1 / (10 * (a : ℝ) * (q : ℝ) * (M : ℝ))) =
          (M : ℝ) / (10 * (a : ℝ) * (q : ℝ)) := by
        field_simp [hMpos.ne', hapos.ne', hqpos.ne']
      linarith
    have hbase : 1 + (M : ℝ) ^ 2 * |β| ≤ (M : ℝ) / ((a : ℝ) * (q : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (M : ℝ) / (10 * (a : ℝ) * (q : ℝ)) :=
        (one_le_div (by positivity)).mpr h10r
      have h2 : (M : ℝ) / (10 * (a : ℝ) * (q : ℝ)) + (M : ℝ) / (10 * (a : ℝ) * (q : ℝ)) =
          (1 / 5 : ℝ) * ((M : ℝ) / ((a : ℝ) * (q : ℝ))) := by ring
      have h3 : (0 : ℝ) ≤ (M : ℝ) / ((a : ℝ) * (q : ℝ)) := by positivity
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hbase 2
    rw [div_pow, mul_pow] at hsq
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ (a : ℝ) ^ 2 * (q : ℝ) ^ 2)
    rwa [mul_div_cancel₀ _ (by positivity : (a : ℝ) ^ 2 * (q : ℝ) ^ 2 ≠ 0)] at this
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have ha2 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by nlinarith
  have htail2 : 512 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2 ≤
      512 * K / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 := by
    calc 512 * (a : ℝ) ^ 2 * K * (q : ℝ) ^ 2 / (M : ℝ) ^ 2
        = (512 * K) * ((a : ℝ) ^ 2 * (q : ℝ) ^ 2 / (M : ℝ) ^ 2) := by ring
      _ ≤ (512 * K) * (1 / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) :=
          mul_le_mul_of_nonneg_left haqM_comp (by positivity)
      _ = 512 * K / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 := by ring
  have hstep1 : ‖F_poly a b c φ M α‖ ≤
      Real.sqrt 2 * ((M : ℝ) / Real.sqrt (q : ℝ)) *
        (240 * K / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 + 512 * K / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) := by
    refine le_trans hmaster ?_
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_two hk0_bound (htail.trans htail2)) (by positivity)
  have hstep2 : Real.sqrt 2 * ((M : ℝ) / Real.sqrt (q : ℝ)) *
      (240 * K / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 + 512 * K / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) ≤
      2 * ((M : ℝ) / Real.sqrt (q : ℝ)) *
        (240 * K / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 + 512 * K / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hsqrt2 (by positivity)
  have hstep3 : 2 * ((M : ℝ) / Real.sqrt (q : ℝ)) *
      (240 * K / (1 + (M : ℝ) ^ 2 * |β|) ^ 2 + 512 * K / (1 + (M : ℝ) ^ 2 * |β|) ^ 2) =
      1504 * K * ((M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2)) := by
    have hsq0 : Real.sqrt (q : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hqpos).ne'
    have hden0 : (1 + (M : ℝ) ^ 2 * |β|) ^ 2 ≠ 0 := by positivity
    field_simp [hsq0, hden0]; ring
  have hstep4 : 1504 * K * ((M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2)) ≤
      2000 * (a : ℝ) ^ 2 * K * ((M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2)) := by
    have h1 : 0 ≤ (M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2) := by positivity
    have h2 : 1504 * K ≤ 2000 * (a : ℝ) ^ 2 * K := by nlinarith [ha2, hK]
    exact mul_le_mul_of_nonneg_right h2 h1
  exact (hstep1.trans hstep2).trans (hstep3.le.trans hstep4)

theorem poly_poisson_bound (a : ℕ) (b c : ℤ) (ha : 1 ≤ a)
    (φ : ℝ → ℝ) (hφ : ∀ j : ℕ, ContDiff ℝ j φ) (_hφnn : ∀ x : ℝ, 0 ≤ φ x)
    (hsupp : Function.support φ ⊆ Set.Icc (1 / 2 : ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M q : ℕ) (r : ℤ) (α : ℝ),
        max 2 (4 * (b.natAbs + 1)) ≤ M → 1 ≤ q → q ≤ M → Int.gcd r q = 1 →
        let θ : ℝ := 2 * (a : ℝ) * α
        let β : ℝ := θ - (r : ℝ) / (q : ℝ)
        (|β| ≤ 1 / ((q : ℝ) * (M : ℝ)) →
          ‖F_poly a b c φ M α‖ ≤
            C * ((M : ℝ) / Real.sqrt ((q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|)) + Real.sqrt (M : ℝ))) ∧
        (10 * a * q ≤ M → |β| ≤ 1 / (10 * (a : ℝ) * (q : ℝ) * (M : ℝ)) →
          ‖F_poly a b c φ M α‖ ≤
            C * ((M : ℝ) / (Real.sqrt (q : ℝ) * (1 + (M : ℝ) ^ 2 * |β|) ^ 2))) := by
  obtain ⟨K, hK, hbound⟩ := exists_bump_bounds hφ
  have hapos : (0 : ℝ) < (a : ℝ) := by positivity
  refine ⟨2000 * (a : ℝ) ^ 2 * K, by positivity, ?_⟩
  intro M q r α hMmin hq hqle hcop
  exact ⟨fun hβ => poly_poisson_case1 hφ hsupp hK hbound ha hMmin hq hqle hcop hβ,
    fun h10aq hβ => poly_poisson_case2 hφ hsupp hK hbound ha hMmin hq hcop h10aq hβ⟩

end

end Conjectures.Goldbach.SingleNQuadraticPolyShiftGrh.PolyPoisson
