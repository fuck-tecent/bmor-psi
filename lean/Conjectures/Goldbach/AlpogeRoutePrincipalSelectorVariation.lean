import Mathlib

namespace AlpogePrincipalSelectorVar

noncomputable section

private def sincFn (u : ℝ) : ℝ :=
  if u = 1 then 1 else Real.sin (Real.pi * (u - 1)) / (Real.pi * (u - 1))

private def wFn (u : ℝ) : ℝ :=
  Real.exp (20 * (1 - u)) * (sincFn u) ^ 2

private lemma sincFn_eq (u : ℝ) : sincFn u = Real.sinc (Real.pi * (u - 1)) := by
  unfold sincFn
  by_cases hu : u = 1
  · simp [hu, Real.sinc_zero]
  · have h0 : Real.pi * (u - 1) ≠ 0 :=
      mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hu)
    simp [hu, Real.sinc_of_ne_zero h0]

private lemma sin_sub_self_nonpos {s : ℝ} (hs : 0 ≤ s) : Real.sin s ≤ s := by
  have h : |Real.sin s| ≤ |s| := Real.abs_sin_le_abs
  rw [abs_of_nonneg hs] at h
  exact (abs_le.mp h).2

private lemma one_sub_cos_le_sq_div_two {s : ℝ} (hs : 0 ≤ s) :
    1 - Real.cos s ≤ s ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => t ^ 2 / 2 - (1 - Real.cos t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (t - Real.sin t) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => 1 - Real.cos x) (Real.sin t) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (Real.hasDerivAt_cos t)).congr_deriv (by ring)
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Differentiable.continuous fun t => (hderiv t).differentiableAt).continuousOn
    · intro t _
      exact (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      rw [(hderiv t).deriv]
      linarith [sin_sub_self_nonpos ht0.le]
  have h0 : g 0 ≤ g s := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hs) hs
  dsimp [g] at h0
  rw [Real.cos_zero] at h0
  linarith

private lemma abs_sin_sub_le_cube {x : ℝ} : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  suffices hnonneg : ∀ s : ℝ, 0 ≤ s → |Real.sin s - s| ≤ s ^ 3 / 6 by
    by_cases hx : 0 ≤ x
    · simpa [abs_of_nonneg hx] using hnonneg x hx
    · have hnx : 0 ≤ -x := by linarith
      have hh := hnonneg (-x) hnx
      rw [Real.sin_neg, show -Real.sin x - -x = -(Real.sin x - x) by ring, abs_neg] at hh
      simpa [abs_of_neg (lt_of_not_ge hx)] using hh
  intro s hs
  have hge : 0 ≤ s - Real.sin s := by linarith [sin_sub_self_nonpos hs]
  rw [abs_sub_comm, abs_of_nonneg hge]
  let g : ℝ → ℝ := fun t => t ^ 3 / 6 - (t - Real.sin t)
  have hderiv : ∀ t : ℝ, HasDerivAt g (t ^ 2 / 2 - (1 - Real.cos t)) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (t ^ 2 / 2) t :=
      ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℝ => y - Real.sin y) (1 - Real.cos t) t :=
      (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Differentiable.continuous fun t => (hderiv t).differentiableAt).continuousOn
    · intro t _
      exact (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 < t := ht
      rw [(hderiv t).deriv]
      linarith [one_sub_cos_le_sq_div_two ht0.le]
  have h0 : g 0 ≤ g s := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hs) hs
  dsimp [g] at h0
  rw [Real.sin_zero] at h0
  linarith

private lemma abs_x_cos_sub_sin_le (x : ℝ) : |x * Real.cos x - Real.sin x| ≤ x ^ 2 / 2 := by
  suffices hnonneg : ∀ s : ℝ, 0 ≤ s → |s * Real.cos s - Real.sin s| ≤ s ^ 2 / 2 by
    by_cases hx : 0 ≤ x
    · exact hnonneg x hx
    · have hnx : 0 ≤ -x := by linarith
      have hh := hnonneg (-x) hnx
      rw [Real.cos_neg, Real.sin_neg,
        show -x * Real.cos x - -Real.sin x = -(x * Real.cos x - Real.sin x) by ring,
        abs_neg] at hh
      simpa using hh
  intro s hs
  rw [abs_le]
  constructor
  · let g : ℝ → ℝ := fun t => t ^ 2 / 2 + (t * Real.cos t - Real.sin t)
    have hderiv : ∀ t : ℝ, HasDerivAt g (t * (1 - Real.sin t)) t := by
      intro t
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y : ℝ => y * Real.cos y - Real.sin y) (-t * Real.sin t) t :=
        (((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)
      exact (h1.add h2).congr_deriv (by ring)
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Differentiable.continuous fun t => (hderiv t).differentiableAt).continuousOn
      · intro t _
        exact (hderiv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht0 : 0 < t := ht
        rw [(hderiv t).deriv]
        have hsin : Real.sin t ≤ 1 := Real.sin_le_one t
        nlinarith
    have h0 : g 0 ≤ g s := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hs) hs
    dsimp [g] at h0
    rw [Real.cos_zero, Real.sin_zero] at h0
    linarith
  · let g : ℝ → ℝ := fun t => t ^ 2 / 2 - (t * Real.cos t - Real.sin t)
    have hderiv : ∀ t : ℝ, HasDerivAt g (t * (1 + Real.sin t)) t := by
      intro t
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) t t :=
        ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      have h2 : HasDerivAt (fun y : ℝ => y * Real.cos y - Real.sin y) (-t * Real.sin t) t :=
        (((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)).sub (Real.hasDerivAt_sin t)).congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact (Differentiable.continuous fun t => (hderiv t).differentiableAt).continuousOn
      · intro t _
        exact (hderiv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have ht0 : 0 < t := ht
        rw [(hderiv t).deriv]
        have hsin : -1 ≤ Real.sin t := Real.neg_one_le_sin t
        nlinarith
    have h0 : g 0 ≤ g s := hmono (Set.mem_Ici.mpr (le_refl (0 : ℝ))) (Set.mem_Ici.mpr hs) hs
    dsimp [g] at h0
    rw [Real.cos_zero, Real.sin_zero] at h0
    linarith

private def sincDeriv (x : ℝ) : ℝ :=
  if x = 0 then 0 else (x * Real.cos x - Real.sin x) / x ^ 2

private lemma hasDerivAt_real_sinc (x : ℝ) : HasDerivAt Real.sinc (sincDeriv x) x := by
  by_cases hx : x = 0
  · subst hx
    unfold sincDeriv
    simp only [ite_true]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
        ‖t⁻¹ • (Real.sinc (0 + t) - Real.sinc 0)‖ ≤ |t| / 6 := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : t ≠ 0 := ht
      rw [zero_add, Real.sinc_of_ne_zero ht0, Real.sinc_zero, smul_eq_mul, Real.norm_eq_abs]
      have heq : t⁻¹ * (Real.sin t / t - 1) = (Real.sin t - t) / t ^ 2 := by
        field_simp [ht0]
      rw [heq, abs_div, abs_of_pos (sq_pos_of_ne_zero ht0), ← sq_abs]
      have ht2 : 0 < |t| ^ 2 := sq_pos_of_ne_zero (abs_ne_zero.mpr ht0)
      rw [div_le_iff₀ ht2]
      have hcube : |Real.sin t - t| ≤ |t| ^ 3 / 6 := abs_sin_sub_le_cube
      nlinarith
    have htend : Filter.Tendsto (fun t : ℝ => |t| / 6) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have hc : Continuous (fun t : ℝ => |t| / 6) := continuous_abs.div_const 6
      have hc0 : Filter.Tendsto (fun t : ℝ => |t| / 6) (nhds 0) (nhds (|(0 : ℝ)| / 6)) :=
        (hc.continuousAt (x := 0)).tendsto
      have h00 : |(0 : ℝ)| / 6 = 0 := by norm_num
      rw [h00] at hc0
      exact hc0.mono_left nhdsWithin_le_nhds
    exact squeeze_zero_norm' hbound htend
  · unfold sincDeriv
    simp only [hx, ite_false]
    have hquot : HasDerivAt (fun y : ℝ => Real.sin y / y)
        ((x * Real.cos x - Real.sin x) / x ^ 2) x :=
      ((Real.hasDerivAt_sin x).div (hasDerivAt_id' x) hx).congr_deriv (by ring)
    refine hquot.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact Real.sinc_of_ne_zero hy

private lemma abs_sincDeriv_le_half (x : ℝ) : |sincDeriv x| ≤ 1 / 2 := by
  unfold sincDeriv
  by_cases hx : x = 0
  · simp [hx]
  · simp only [hx, ite_false, abs_div, abs_of_pos (sq_pos_of_ne_zero hx)]
    have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    rw [div_le_div_iff₀ hx2 (by norm_num)]
    linarith [abs_x_cos_sub_sin_le x]

private lemma abs_sincFn_le_two_mul {u : ℝ} (hu : 0 < u) : |sincFn u| ≤ 2 * u := by
  rw [sincFn_eq]
  by_cases h1 : (1 / 2 : ℝ) ≤ u
  · refine (Real.abs_sinc_le_one _).trans ?_
    linarith
  · have hu_lt : u < 1 / 2 := lt_of_not_ge h1
    have hne : Real.pi * (u - 1) ≠ 0 :=
      mul_ne_zero Real.pi_ne_zero (by linarith)
    rw [Real.sinc_of_ne_zero hne, abs_div, abs_mul, abs_of_pos Real.pi_pos]
    have hsin_eq : Real.sin (Real.pi * (u - 1)) = -Real.sin (Real.pi * u) := by
      rw [mul_sub, mul_one, Real.sin_sub_pi]
    rw [hsin_eq, abs_neg]
    have hsin_le : |Real.sin (Real.pi * u)| ≤ Real.pi * u := by
      have hh : |Real.sin (Real.pi * u)| ≤ |Real.pi * u| := Real.abs_sin_le_abs
      rwa [abs_of_pos (mul_pos Real.pi_pos hu)] at hh
    have habs_sub : |u - 1| = 1 - u := by
      rw [abs_of_neg (by linarith)]
      ring
    rw [habs_sub]
    have hden : 0 < Real.pi * (1 - u) := mul_pos Real.pi_pos (by linarith)
    rw [div_le_iff₀ hden]
    have hsub_half : (1 / 2 : ℝ) ≤ 1 - u := by linarith
    calc
      |Real.sin (Real.pi * u)| ≤ Real.pi * u := hsin_le
      _ = 2 * (Real.pi * u) * (1 / 2) := by ring
      _ ≤ 2 * (Real.pi * u) * (1 - u) := mul_le_mul_of_nonneg_left hsub_half (by positivity)
      _ = 2 * u * (Real.pi * (1 - u)) := by ring

private lemma hasDerivAt_wFn (u : ℝ) :
    HasDerivAt wFn
      (Real.exp (20 * (1 - u)) *
        (-20 * (sincFn u) ^ 2 + 2 * sincFn u * (Real.pi * sincDeriv (Real.pi * (u - 1))))) u := by
  unfold wFn
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (20 * (1 - x)))
      (-20 * Real.exp (20 * (1 - u))) u := by
    have hlin : HasDerivAt (fun x : ℝ => 20 * (1 - x)) (-20) u :=
      (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).const_mul 20).congr_deriv (by ring)
    exact hlin.exp.congr_deriv (by ring)
  have hsinc : HasDerivAt sincFn (Real.pi * sincDeriv (Real.pi * (u - 1))) u := by
    have hfun : sincFn = fun x => Real.sinc (Real.pi * (x - 1)) := funext sincFn_eq
    rw [hfun]
    have hlin : HasDerivAt (fun x : ℝ => Real.pi * (x - 1)) Real.pi u :=
      (((hasDerivAt_id' u).sub (hasDerivAt_const u (1 : ℝ))).const_mul Real.pi).congr_deriv (by ring)
    have hcomp : HasDerivAt (Real.sinc ∘ fun x : ℝ => Real.pi * (x - 1))
        (sincDeriv (Real.pi * (u - 1)) * Real.pi) u :=
      HasDerivAt.comp u (hasDerivAt_real_sinc (Real.pi * (u - 1))) hlin
    exact hcomp.congr_deriv (by ring)
  have hsq : HasDerivAt (fun x : ℝ => (sincFn x) ^ 2)
      (2 * sincFn u * (Real.pi * sincDeriv (Real.pi * (u - 1)))) u :=
    (hsinc.pow 2).congr_deriv (by ring)
  exact (hexp.mul hsq).congr_deriv (by ring)

private lemma deriv_wFn_bound {u : ℝ} (hu : 0 < u) :
    |deriv wFn u| ≤ Real.exp (20 * (1 - u)) * (80 * u ^ 2 + 2 * Real.pi * u) := by
  rw [(hasDerivAt_wFn u).deriv, abs_mul, abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hs : |sincFn u| ≤ 2 * u := abs_sincFn_le_two_mul hu
  have hd : |sincDeriv (Real.pi * (u - 1))| ≤ 1 / 2 := abs_sincDeriv_le_half _
  have h1 : |-20 * (sincFn u) ^ 2| ≤ 80 * u ^ 2 := by
    rw [abs_mul, show |(-20 : ℝ)| = 20 by norm_num, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hsq : |sincFn u| ^ 2 ≤ (2 * u) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) hs 2
    linarith
  have h2 : |2 * sincFn u * (Real.pi * sincDeriv (Real.pi * (u - 1)))| ≤ 2 * Real.pi * u := by
    rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos Real.pi_pos]
    have hpi0 : 0 ≤ Real.pi := Real.pi_pos.le
    have hprod1 : |sincFn u| * |sincDeriv (Real.pi * (u - 1))| ≤ (2 * u) * (1 / 2) :=
      mul_le_mul hs hd (abs_nonneg _) (by positivity)
    nlinarith
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma gamma_moment {a : ℝ} (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (a - 1) * Real.exp (-(20 * u))) (Set.Ioi 0) ∧
    (∫ u : ℝ in Set.Ioi 0, u ^ (a - 1) * Real.exp (-(20 * u))) =
      (1 / 20 : ℝ) ^ a * Real.Gamma a := by
  constructor
  · have hconv : MeasureTheory.IntegrableOn
        (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) (Set.Ioi (20 * (0 : ℝ))) := by
      simpa only [mul_zero] using Real.GammaIntegral_convergent ha
    have hcomp : MeasureTheory.IntegrableOn
        (fun u : ℝ => Real.exp (-(20 * u)) * (20 * u) ^ (a - 1)) (Set.Ioi 0) :=
      (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
        (fun x : ℝ => Real.exp (-x) * x ^ (a - 1)) 0 (by norm_num : (0 : ℝ) < 20)).mpr hconv
    have hpos : (20 : ℝ) ^ (a - 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hmul : MeasureTheory.IntegrableOn
        (fun u : ℝ => ((20 : ℝ) ^ (a - 1))⁻¹ * (Real.exp (-(20 * u)) * (20 * u) ^ (a - 1))) (Set.Ioi 0) :=
      hcomp.const_mul ((20 : ℝ) ^ (a - 1))⁻¹
    refine MeasureTheory.IntegrableOn.congr_fun hmul ?_ measurableSet_Ioi
    intro u hu
    have hu0 : 0 < u := hu
    dsimp
    rw [Real.mul_rpow (by norm_num) hu0.le]
    field_simp [hpos]
  · exact Real.integral_rpow_mul_exp_neg_mul_Ioi ha (by norm_num : (0 : ℝ) < 20)

private lemma exp20_le : Real.exp 20 ≤ 486000000 := by
  have he1 : Real.exp 1 ≤ 2.7182818286 := le_of_lt Real.exp_one_lt_d9
  have he20 : Real.exp 20 = (Real.exp 1) ^ (20 : ℕ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he20]
  have hpow : (Real.exp 1) ^ (20 : ℕ) ≤ (2.7182818286 : ℝ) ^ (20 : ℕ) :=
    pow_le_pow_left₀ (Real.exp_pos 1).le he1 20
  refine hpow.trans ?_
  norm_num

private lemma pi_le_frac : Real.pi ≤ 31416 / 10000 := by
  have h := Real.pi_lt_d4
  linarith

private lemma sqrt_pi_div_20_le : (1 / 20 : ℝ) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) ≤ 397 / 1000 := by
  rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  have hmul : Real.sqrt (1 / 20 : ℝ) * Real.sqrt Real.pi = Real.sqrt (Real.pi / 20) := by
    rw [← Real.sqrt_mul (by norm_num)]
    ring_nf
  rw [hmul]
  have hsq : Real.pi / 20 ≤ (397 / 1000 : ℝ) ^ 2 := by
    have hpi := pi_le_frac
    linarith
  exact (Real.sqrt_le_iff).mpr ⟨by norm_num, hsq⟩

private lemma moment1_bound :
    (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ 2 * u ^ (3 / 2 : ℝ) * |deriv wFn u|) ≤ 1400000 := by
  let g7 := fun u : ℝ => u ^ ((7 / 2 : ℝ) - 1) * Real.exp (-(20 * u))
  let g9 := fun u : ℝ => u ^ ((9 / 2 : ℝ) - 1) * Real.exp (-(20 * u))
  let g11 := fun u : ℝ => u ^ ((11 / 2 : ℝ) - 1) * Real.exp (-(20 * u))
  let g13 := fun u : ℝ => u ^ ((13 / 2 : ℝ) - 1) * Real.exp (-(20 * u))
  have hm7 := gamma_moment (a := 7 / 2) (by norm_num)
  have hm9 := gamma_moment (a := 9 / 2) (by norm_num)
  have hm11 := gamma_moment (a := 11 / 2) (by norm_num)
  have hm13 := gamma_moment (a := 13 / 2) (by norm_num)
  let f1 := fun u : ℝ => (2 * Real.pi) * g7 u
  let f2 := fun u : ℝ => (80 + 4 * Real.pi) * g9 u
  let f3 := fun u : ℝ => (160 + 2 * Real.pi) * g11 u
  let f4 := fun u : ℝ => 80 * g13 u
  have hi1 : MeasureTheory.IntegrableOn f1 (Set.Ioi 0) := hm7.1.const_mul _
  have hi2 : MeasureTheory.IntegrableOn f2 (Set.Ioi 0) := hm9.1.const_mul _
  have hi3 : MeasureTheory.IntegrableOn f3 (Set.Ioi 0) := hm11.1.const_mul _
  have hi4 : MeasureTheory.IntegrableOn f4 (Set.Ioi 0) := hm13.1.const_mul _
  let rhs : ℝ → ℝ := fun u => Real.exp 20 * (f1 u + f2 u + f3 u + f4 u)
  have hrhs_int : MeasureTheory.IntegrableOn rhs (Set.Ioi 0) :=
    (((hi1.add hi2).add hi3).add hi4).const_mul _
  have hmono :
      (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ 2 * u ^ (3 / 2 : ℝ) * |deriv wFn u|) ≤
      ∫ u in Set.Ioi (0 : ℝ), rhs u := by
    apply MeasureTheory.integral_mono_of_nonneg
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      positivity
    · exact hrhs_int
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hdw := deriv_wFn_bound hu0
      have h1 : (1 + u) ^ 2 * u ^ (3 / 2 : ℝ) * |deriv wFn u| ≤
          (1 + u) ^ 2 * u ^ (3 / 2 : ℝ) * (Real.exp (20 * (1 - u)) * (80 * u ^ 2 + 2 * Real.pi * u)) :=
        mul_le_mul_of_nonneg_left hdw (by positivity)
      refine h1.trans_eq ?_
      dsimp [rhs, f1, f2, f3, f4, g7, g9, g11, g13]
      have hexp : Real.exp (20 * (1 - u)) = Real.exp 20 * Real.exp (-(20 * u)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hp5 : u ^ ((7 / 2 : ℝ) - 1) = u ^ (3 / 2 : ℝ) * u := by
        rw [show (7 / 2 : ℝ) - 1 = (3 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hu0, Real.rpow_one]
      have hp7 : u ^ ((9 / 2 : ℝ) - 1) = u ^ (3 / 2 : ℝ) * u ^ 2 := by
        rw [show (9 / 2 : ℝ) - 1 = (3 / 2 : ℝ) + (2 : ℕ) by norm_num, Real.rpow_add hu0, Real.rpow_natCast]
      have hp9 : u ^ ((11 / 2 : ℝ) - 1) = u ^ (3 / 2 : ℝ) * u ^ 3 := by
        rw [show (11 / 2 : ℝ) - 1 = (3 / 2 : ℝ) + (3 : ℕ) by norm_num, Real.rpow_add hu0, Real.rpow_natCast]
      have hp11 : u ^ ((13 / 2 : ℝ) - 1) = u ^ (3 / 2 : ℝ) * u ^ 4 := by
        rw [show (13 / 2 : ℝ) - 1 = (3 / 2 : ℝ) + (4 : ℕ) by norm_num, Real.rpow_add hu0, Real.rpow_natCast]
      rw [hexp, hp5, hp7, hp9, hp11]
      ring
  refine hmono.trans ?_
  have heval :
      (∫ u in Set.Ioi (0 : ℝ), rhs u) =
      Real.exp 20 * ((2 * Real.pi) * ((1 / 20 : ℝ) ^ (7 / 2 : ℝ) * Real.Gamma (7 / 2 : ℝ)) +
        (80 + 4 * Real.pi) * ((1 / 20 : ℝ) ^ (9 / 2 : ℝ) * Real.Gamma (9 / 2 : ℝ)) +
        (160 + 2 * Real.pi) * ((1 / 20 : ℝ) ^ (11 / 2 : ℝ) * Real.Gamma (11 / 2 : ℝ)) +
        80 * ((1 / 20 : ℝ) ^ (13 / 2 : ℝ) * Real.Gamma (13 / 2 : ℝ))) := by
    dsimp [rhs]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    rw [MeasureTheory.integral_add (f := fun u => f1 u + f2 u + f3 u) (g := f4) ((hi1.add hi2).add hi3) hi4,
      MeasureTheory.integral_add (f := fun u => f1 u + f2 u) (g := f3) (hi1.add hi2) hi3,
      MeasureTheory.integral_add (f := f1) (g := f2) hi1 hi2]
    dsimp [f1, f2, f3, f4]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      hm7.2, hm9.2, hm11.2, hm13.2]
  rw [heval]
  have hg3 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num]
    exact Real.Gamma_add_one (by norm_num)
  have hg5 : Real.Gamma (5 / 2 : ℝ) = (3 / 4 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    rw [show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hg3]
    ring
  have hg7 : Real.Gamma (7 / 2 : ℝ) = (15 / 8 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    rw [show (7 / 2 : ℝ) = (5 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hg5]
    ring
  have hg9 : Real.Gamma (9 / 2 : ℝ) = (105 / 16 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    rw [show (9 / 2 : ℝ) = (7 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hg7]
    ring
  have hg11 : Real.Gamma (11 / 2 : ℝ) = (945 / 32 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    rw [show (11 / 2 : ℝ) = (9 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hg9]
    ring
  have hg13 : Real.Gamma (13 / 2 : ℝ) = (10395 / 64 : ℝ) * Real.Gamma (1 / 2 : ℝ) := by
    rw [show (13 / 2 : ℝ) = (11 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hg11]
    ring
  have hr7 : (1 / 20 : ℝ) ^ (7 / 2 : ℝ) = (1 / 20 : ℝ) ^ (3 : ℕ) * (1 / 20 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (7 / 2 : ℝ) = (3 : ℕ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast]
  have hr9 : (1 / 20 : ℝ) ^ (9 / 2 : ℝ) = (1 / 20 : ℝ) ^ (4 : ℕ) * (1 / 20 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (9 / 2 : ℝ) = (4 : ℕ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast]
  have hr11 : (1 / 20 : ℝ) ^ (11 / 2 : ℝ) = (1 / 20 : ℝ) ^ (5 : ℕ) * (1 / 20 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (11 / 2 : ℝ) = (5 : ℕ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast]
  have hr13 : (1 / 20 : ℝ) ^ (13 / 2 : ℝ) = (1 / 20 : ℝ) ^ (6 : ℕ) * (1 / 20 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [show (13 / 2 : ℝ) = (6 : ℕ) + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast]
  rw [hg7, hg9, hg11, hg13, hr7, hr9, hr11, hr13]
  set K := (1 / 20 : ℝ) ^ (1 / 2 : ℝ) * Real.Gamma (1 / 2 : ℝ)
  set P := (2 * Real.pi) * ((1 / 20 : ℝ) ^ 3 * (15 / 8)) +
    (80 + 4 * Real.pi) * ((1 / 20 : ℝ) ^ 4 * (105 / 16)) +
    (160 + 2 * Real.pi) * ((1 / 20 : ℝ) ^ 5 * (945 / 32)) +
    80 * ((1 / 20 : ℝ) ^ 6 * (10395 / 64))
  have hfactor :
      (2 * Real.pi) * ((1 / 20 : ℝ) ^ (3 : ℕ) * (1 / 20 : ℝ) ^ (1 / 2 : ℝ) * ((15 / 8 : ℝ) * Real.Gamma (1 / 2 : ℝ))) +
      (80 + 4 * Real.pi) * ((1 / 20 : ℝ) ^ (4 : ℕ) * (1 / 20 : ℝ) ^ (1 / 2 : ℝ) * ((105 / 16 : ℝ) * Real.Gamma (1 / 2 : ℝ))) +
      (160 + 2 * Real.pi) * ((1 / 20 : ℝ) ^ (5 : ℕ) * (1 / 20 : ℝ) ^ (1 / 2 : ℝ) * ((945 / 32 : ℝ) * Real.Gamma (1 / 2 : ℝ))) +
      80 * ((1 / 20 : ℝ) ^ (6 : ℕ) * (1 / 20 : ℝ) ^ (1 / 2 : ℝ) * ((10395 / 64 : ℝ) * Real.Gamma (1 / 2 : ℝ))) =
      K * P := by
    dsimp [K, P]
    ring
  rw [hfactor]
  have hP_le : P ≤ (2 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 3 * (15 / 8)) +
      (80 + 4 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 4 * (105 / 16)) +
      (160 + 2 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 5 * (945 / 32)) +
      80 * ((1 / 20 : ℝ) ^ 6 * (10395 / 64)) := by
    dsimp [P]
    linarith [pi_le_frac]
  have hP_nn : 0 ≤ P := by dsimp [P]; positivity
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hKP_le : K * P ≤ (397 / 1000 : ℝ) *
      ((2 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 3 * (15 / 8)) +
      (80 + 4 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 4 * (105 / 16)) +
      (160 + 2 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 5 * (945 / 32)) +
      80 * ((1 / 20 : ℝ) ^ 6 * (10395 / 64))) :=
    mul_le_mul sqrt_pi_div_20_le hP_le hP_nn (by norm_num)
  have htot_le : Real.exp 20 * (K * P) ≤ 486000000 * ((397 / 1000 : ℝ) *
      ((2 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 3 * (15 / 8)) +
      (80 + 4 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 4 * (105 / 16)) +
      (160 + 2 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 5 * (945 / 32)) +
      80 * ((1 / 20 : ℝ) ^ 6 * (10395 / 64)))) :=
    mul_le_mul exp20_le hKP_le (mul_nonneg hK_nn hP_nn) (by norm_num)
  refine htot_le.trans ?_
  norm_num

private lemma int_pow_moment (n : ℕ) :
    MeasureTheory.IntegrableOn (fun u : ℝ => u ^ n * Real.exp (-(20 * u))) (Set.Ioi 0) ∧
    (∫ u : ℝ in Set.Ioi 0, u ^ n * Real.exp (-(20 * u))) =
      (1 / 20 : ℝ) ^ (n + 1) * (n.factorial : ℝ) := by
  have hm := gamma_moment (a := (n : ℝ) + 1) (by positivity)
  have hcongr : ∀ u ∈ Set.Ioi (0 : ℝ),
      u ^ (((n : ℝ) + 1) - 1) * Real.exp (-(20 * u)) = u ^ n * Real.exp (-(20 * u)) := by
    intro u _
    rw [add_sub_cancel_right, Real.rpow_natCast]
  constructor
  · exact MeasureTheory.IntegrableOn.congr_fun hm.1 hcongr measurableSet_Ioi
  · rw [← MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hcongr, hm.2,
      Real.Gamma_nat_eq_factorial,
      show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]

private lemma moment2_bound :
    (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ 4 * u * |deriv wFn u|) ≤ 4700000 := by
  let h2 := fun u : ℝ => u ^ (2 : ℕ) * Real.exp (-(20 * u))
  let h3 := fun u : ℝ => u ^ (3 : ℕ) * Real.exp (-(20 * u))
  let h4 := fun u : ℝ => u ^ (4 : ℕ) * Real.exp (-(20 * u))
  let h5 := fun u : ℝ => u ^ (5 : ℕ) * Real.exp (-(20 * u))
  let h6 := fun u : ℝ => u ^ (6 : ℕ) * Real.exp (-(20 * u))
  let h7 := fun u : ℝ => u ^ (7 : ℕ) * Real.exp (-(20 * u))
  have hm2 := int_pow_moment 2
  have hm3 := int_pow_moment 3
  have hm4 := int_pow_moment 4
  have hm5 := int_pow_moment 5
  have hm6 := int_pow_moment 6
  have hm7 := int_pow_moment 7
  let f2 := fun u : ℝ => (2 * Real.pi) * h2 u
  let f3 := fun u : ℝ => (80 + 8 * Real.pi) * h3 u
  let f4 := fun u : ℝ => (320 + 12 * Real.pi) * h4 u
  let f5 := fun u : ℝ => (480 + 8 * Real.pi) * h5 u
  let f6 := fun u : ℝ => (320 + 2 * Real.pi) * h6 u
  let f7 := fun u : ℝ => 80 * h7 u
  have hi2 : MeasureTheory.IntegrableOn f2 (Set.Ioi 0) := hm2.1.const_mul _
  have hi3 : MeasureTheory.IntegrableOn f3 (Set.Ioi 0) := hm3.1.const_mul _
  have hi4 : MeasureTheory.IntegrableOn f4 (Set.Ioi 0) := hm4.1.const_mul _
  have hi5 : MeasureTheory.IntegrableOn f5 (Set.Ioi 0) := hm5.1.const_mul _
  have hi6 : MeasureTheory.IntegrableOn f6 (Set.Ioi 0) := hm6.1.const_mul _
  have hi7 : MeasureTheory.IntegrableOn f7 (Set.Ioi 0) := hm7.1.const_mul _
  let rhs : ℝ → ℝ := fun u => Real.exp 20 * (f2 u + f3 u + f4 u + f5 u + f6 u + f7 u)
  have hrhs_int : MeasureTheory.IntegrableOn rhs (Set.Ioi 0) :=
    (((((hi2.add hi3).add hi4).add hi5).add hi6).add hi7).const_mul _
  have hmono :
      (∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ 4 * u * |deriv wFn u|) ≤
      ∫ u in Set.Ioi (0 : ℝ), rhs u := by
    apply MeasureTheory.integral_mono_of_nonneg
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      positivity
    · exact hrhs_int
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      have hdw := deriv_wFn_bound hu0
      have h1 : (1 + u) ^ 4 * u * |deriv wFn u| ≤
          (1 + u) ^ 4 * u * (Real.exp (20 * (1 - u)) * (80 * u ^ 2 + 2 * Real.pi * u)) :=
        mul_le_mul_of_nonneg_left hdw (by positivity)
      refine h1.trans_eq ?_
      dsimp [rhs, f2, f3, f4, f5, f6, f7, h2, h3, h4, h5, h6, h7]
      have hexp : Real.exp (20 * (1 - u)) = Real.exp 20 * Real.exp (-(20 * u)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      ring
  refine hmono.trans ?_
  have heval :
      (∫ u in Set.Ioi (0 : ℝ), rhs u) =
      Real.exp 20 * ((2 * Real.pi) * ((1 / 20 : ℝ) ^ 3 * (Nat.factorial 2 : ℝ)) +
        (80 + 8 * Real.pi) * ((1 / 20 : ℝ) ^ 4 * (Nat.factorial 3 : ℝ)) +
        (320 + 12 * Real.pi) * ((1 / 20 : ℝ) ^ 5 * (Nat.factorial 4 : ℝ)) +
        (480 + 8 * Real.pi) * ((1 / 20 : ℝ) ^ 6 * (Nat.factorial 5 : ℝ)) +
        (320 + 2 * Real.pi) * ((1 / 20 : ℝ) ^ 7 * (Nat.factorial 6 : ℝ)) +
        80 * ((1 / 20 : ℝ) ^ 8 * (Nat.factorial 7 : ℝ))) := by
    dsimp [rhs]
    rw [MeasureTheory.integral_const_mul]
    congr 1
    rw [MeasureTheory.integral_add (f := fun u => f2 u + f3 u + f4 u + f5 u + f6 u) (g := f7)
          ((((hi2.add hi3).add hi4).add hi5).add hi6) hi7,
      MeasureTheory.integral_add (f := fun u => f2 u + f3 u + f4 u + f5 u) (g := f6)
          (((hi2.add hi3).add hi4).add hi5) hi6,
      MeasureTheory.integral_add (f := fun u => f2 u + f3 u + f4 u) (g := f5)
          ((hi2.add hi3).add hi4) hi5,
      MeasureTheory.integral_add (f := fun u => f2 u + f3 u) (g := f4)
          (hi2.add hi3) hi4,
      MeasureTheory.integral_add (f := f2) (g := f3) hi2 hi3]
    dsimp [f2, f3, f4, f5, f6, f7]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      hm2.2, hm3.2, hm4.2, hm5.2, hm6.2, hm7.2]
    norm_num [Nat.factorial]
  rw [heval]
  set Q := (2 * Real.pi) * ((1 / 20 : ℝ) ^ 3 * (Nat.factorial 2 : ℝ)) +
    (80 + 8 * Real.pi) * ((1 / 20 : ℝ) ^ 4 * (Nat.factorial 3 : ℝ)) +
    (320 + 12 * Real.pi) * ((1 / 20 : ℝ) ^ 5 * (Nat.factorial 4 : ℝ)) +
    (480 + 8 * Real.pi) * ((1 / 20 : ℝ) ^ 6 * (Nat.factorial 5 : ℝ)) +
    (320 + 2 * Real.pi) * ((1 / 20 : ℝ) ^ 7 * (Nat.factorial 6 : ℝ)) +
    80 * ((1 / 20 : ℝ) ^ 8 * (Nat.factorial 7 : ℝ))
  have hQ_nn : 0 ≤ Q := by dsimp [Q]; positivity
  have hQ_le : Q ≤ (2 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 3 * 2) +
      (80 + 8 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 4 * 6) +
      (320 + 12 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 5 * 24) +
      (480 + 8 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 6 * 120) +
      (320 + 2 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 7 * 720) +
      80 * ((1 / 20 : ℝ) ^ 8 * 5040) := by
    dsimp [Q]
    simp only [Nat.factorial]
    push_cast
    linarith [pi_le_frac]
  have htot : Real.exp 20 * Q ≤ 486000000 * ((2 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 3 * 2) +
      (80 + 8 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 4 * 6) +
      (320 + 12 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 5 * 24) +
      (480 + 8 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 6 * 120) +
      (320 + 2 * (31416 / 10000)) * ((1 / 20 : ℝ) ^ 7 * 720) +
      80 * ((1 / 20 : ℝ) ^ 8 * 5040)) :=
    mul_le_mul exp20_le hQ_le hQ_nn (by norm_num)
  refine htot.trans ?_
  norm_num

end

end AlpogePrincipalSelectorVar

theorem Conjectures.Goldbach.AlpogeRoutePrincipalSelectorVariation : (by
  exact
    let sinc : ℝ → ℝ := fun u =>
      if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
    let w : ℝ → ℝ := fun u => Real.exp (20*(1-u))*(sinc u)^2
    (∀ u : ℝ, 0 < u → DifferentiableAt ℝ w u) ∧
    (∀ u : ℝ, 0 < u →
      |deriv w u| ≤ Real.exp (20*(1-u))*(80*u^2+2*Real.pi*u)) ∧
    (∫ u in Set.Ioi (0 : ℝ), (1+u)^2 * u^(3/2 : ℝ) * |deriv w u|) ≤ 1400000 ∧
    (∫ u in Set.Ioi (0 : ℝ), (1+u)^4 * u * |deriv w u|) ≤ 4700000) := by
  refine ⟨?_, ?_, AlpogePrincipalSelectorVar.moment1_bound, AlpogePrincipalSelectorVar.moment2_bound⟩
  · intro u _
    exact (AlpogePrincipalSelectorVar.hasDerivAt_wFn u).differentiableAt
  · intro u hu
    exact AlpogePrincipalSelectorVar.deriv_wFn_bound hu
