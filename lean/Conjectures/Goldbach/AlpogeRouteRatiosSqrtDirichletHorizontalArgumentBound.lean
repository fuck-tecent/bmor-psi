import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredZeroWindow
import Conjectures.Goldbach.ZetaZeroCountExplicit

namespace DirichletHorizontalArgAux

open Complex Filter Topology Set MeasureTheory Real

private noncomputable def pt (u y : ℝ) : ℂ :=
  ((1 / 2 + u : ℝ) : ℂ) + (y : ℂ) * Complex.I

private lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · simp
  · have hcont : ContinuousOn Real.arctan (Icc 0 x) := Real.continuous_arctan.continuousOn
    have hderiv : ∀ y ∈ Ioo (0 : ℝ) x, HasDerivAt Real.arctan (1 / (1 + y ^ 2)) y := fun y _ =>
      Real.hasDerivAt_arctan y
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun y => 1 / (1 + y ^ 2))
      hxpos hcont hderiv
    have hle : 1 / (1 + c ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by positivity)
    rw [hc, Real.arctan_zero, sub_zero, sub_zero] at hle
    exact (div_le_one hxpos).mp hle

private lemma kernel_integral_aux {r : ℝ} (hr : 0 < r) :
    Real.arctan ((3 / 2) / r) - (3 / 2) * r / ((5 / 2) ^ 2 + r ^ 2) ≤
      10 / (2 ^ 2 + r ^ 2) := by
  by_cases h : r ≤ 3 / 2
  · have harctan : Real.arctan ((3 / 2) / r) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
    have hsub : 0 ≤ (3 / 2) * r / ((5 / 2) ^ 2 + r ^ 2) := by positivity
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hden : 0 < 2 ^ 2 + r ^ 2 := by positivity
    have hstep : Real.pi / 2 ≤ 10 / (2 ^ 2 + r ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) hden]
      nlinarith
    linarith
  · have hr' : 3 / 2 < r := lt_of_not_ge h
    have harctan : Real.arctan ((3 / 2) / r) ≤ (3 / 2) / r :=
      arctan_le_self_of_nonneg (by positivity)
    have hden1 : 0 < (5 / 2) ^ 2 + r ^ 2 := by positivity
    have hden2 : 0 < 2 ^ 2 + r ^ 2 := by positivity
    have heq : (3 / 2) / r - (3 / 2) * r / ((5 / 2) ^ 2 + r ^ 2) =
        75 / (8 * r * ((5 / 2) ^ 2 + r ^ 2)) := by
      field_simp [hr.ne', hden1.ne']
      ring
    have hstep : 75 / (8 * r * ((5 / 2) ^ 2 + r ^ 2)) ≤ 10 / (2 ^ 2 + r ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) hden2]
      nlinarith
    linarith

private lemma hasDerivAt_arctan_div {r u : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => Real.arctan (x / r)) (r / (u ^ 2 + r ^ 2)) u := by
  have h1 : HasDerivAt (fun x : ℝ => x / r) (1 / r) u := (hasDerivAt_id u).div_const r
  have h2 : HasDerivAt (fun x : ℝ => Real.arctan (x / r)) (1 / (1 + (u / r) ^ 2) * (1 / r)) u :=
    by simpa [Function.comp_def] using (Real.hasDerivAt_arctan (u / r)).comp u h1
  refine h2.congr_deriv ?_
  have hden : u ^ 2 + r ^ 2 ≠ 0 := by positivity
  have hden' : 1 + (u / r) ^ 2 ≠ 0 := by positivity
  field_simp [hr.ne', hden, hden']
  ring

private lemma kernel_im_eq (m : ℕ) (u t γ : ℝ) :
    ((m : ℂ) * ((pt u t - pt 0 γ)⁻¹ - (pt (5 / 2) t - pt 0 γ)⁻¹)).im =
      (m : ℝ) * (-(t - γ) / (u ^ 2 + (t - γ) ^ 2) -
        (-(t - γ) / ((5 / 2) ^ 2 + (t - γ) ^ 2))) := by
  have hsub : ∀ v : ℝ, pt v t - pt 0 γ = (v : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I := by
    intro v
    apply Complex.ext
    · simp [pt]
    · simp [pt]
  rw [hsub u, hsub (5 / 2)]
  have him_inv : ∀ v : ℝ, (((v : ℂ) + ((t - γ : ℝ) : ℂ) * Complex.I)⁻¹).im =
      -(t - γ) / (v ^ 2 + (t - γ) ^ 2) := by
    intro v
    rw [Complex.inv_im, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add]
    ring
  rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
    Complex.sub_im, him_inv u, him_inv (5 / 2)]

private lemma kernel_abs_im_integral_le (m : ℕ) (t γ : ℝ) :
    let k (u : ℝ) : ℂ := (m : ℂ) * ((pt u t - pt 0 γ)⁻¹ - (pt (5 / 2) t - pt 0 γ)⁻¹)
    IntegrableOn (fun u => (k u).im) (Ioc (0 : ℝ) (3 / 2)) ∧
      (∫ u in Ioc (0 : ℝ) (3 / 2), |(k u).im|) ≤
        5 * ((m : ℝ) * 2 / (2 ^ 2 + (t - γ) ^ 2)) := by
  intro k
  by_cases hΔ : t - γ = 0
  · have hzero : ∀ u : ℝ, (k u).im = 0 := fun u => by
      rw [kernel_im_eq, hΔ]
      simp
    simp_rw [hzero]
    refine ⟨integrableOn_zero, ?_⟩
    simp only [abs_zero, integral_zero]
    positivity
  · set r : ℝ := |t - γ|
    have hr : 0 < r := abs_pos.mpr hΔ
    have hr2 : r ^ 2 = (t - γ) ^ 2 := sq_abs (t - γ)
    have hcont : Continuous (fun u : ℝ => (k u).im) := by
      have hfun : (fun u : ℝ => (k u).im) = fun u : ℝ =>
          (m : ℝ) * (-(t - γ) / (u ^ 2 + (t - γ) ^ 2) -
            (-(t - γ) / ((5 / 2) ^ 2 + (t - γ) ^ 2))) := by
        funext u
        exact kernel_im_eq m u t γ
      rw [hfun]
      refine continuous_const.mul ((continuous_const.div ?_ ?_).sub continuous_const)
      · exact (continuous_pow 2).add continuous_const
      · intro u
        have : 0 < u ^ 2 + (t - γ) ^ 2 := by
          have : 0 < (t - γ) ^ 2 := sq_pos_of_ne_zero hΔ
          positivity
        exact this.ne'
    refine ⟨hcont.integrableOn_Ioc, ?_⟩
    have habs_eq : ∀ u ∈ Ioc (0 : ℝ) (3 / 2),
        |(k u).im| = (m : ℝ) * (r / (u ^ 2 + r ^ 2) - r / ((5 / 2) ^ 2 + r ^ 2)) := by
      intro u hu
      rw [kernel_im_eq, ← hr2]
      have hdiff_nonneg : 0 ≤ 1 / (u ^ 2 + r ^ 2) - 1 / ((5 / 2) ^ 2 + r ^ 2) := by
        rw [sub_nonneg]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hu0 : 0 ≤ u := hu.1.le
        have hu1 : u ≤ 3 / 2 := hu.2
        nlinarith
      have hfac : (m : ℝ) * (-(t - γ) / (u ^ 2 + r ^ 2) - (-(t - γ) / ((5 / 2) ^ 2 + r ^ 2))) =
          -(t - γ) * ((m : ℝ) * (1 / (u ^ 2 + r ^ 2) - 1 / ((5 / 2) ^ 2 + r ^ 2))) := by ring
      rw [hfac, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) hdiff_nonneg)]
      change r * ((m : ℝ) * (1 / (u ^ 2 + r ^ 2) - 1 / ((5 / 2) ^ 2 + r ^ 2))) = _
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc habs_eq]
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    rw [intervalIntegral.integral_const_mul]
    have hcont1 : ContinuousOn (fun u : ℝ => r / (u ^ 2 + r ^ 2)) (uIcc 0 (3 / 2)) := by
      refine (continuous_const.div ((continuous_pow 2).add continuous_const) fun u => ?_).continuousOn
      have : 0 < u ^ 2 + r ^ 2 := by positivity
      exact this.ne'
    have hcont2 : ContinuousOn (fun _ : ℝ => r / ((5 / 2) ^ 2 + r ^ 2)) (uIcc 0 (3 / 2)) :=
      continuousOn_const
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable) (hcont2.intervalIntegrable)]
    have hint1 : (∫ u in (0 : ℝ)..(3 / 2), r / (u ^ 2 + r ^ 2)) =
        Real.arctan ((3 / 2) / r) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => Real.arctan (u / r))
        (f' := fun u : ℝ => r / (u ^ 2 + r ^ 2))
        (fun u _ => hasDerivAt_arctan_div hr) hcont1.intervalIntegrable
      simpa using hftc
    have hint2 : (∫ _u in (0 : ℝ)..(3 / 2), r / ((5 / 2) ^ 2 + r ^ 2)) =
        (3 / 2) * r / ((5 / 2) ^ 2 + r ^ 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hint1, hint2]
    calc
      (m : ℝ) * (Real.arctan ((3 / 2) / r) - (3 / 2) * r / ((5 / 2) ^ 2 + r ^ 2))
          ≤ (m : ℝ) * (10 / (2 ^ 2 + r ^ 2)) :=
        mul_le_mul_of_nonneg_left (kernel_integral_aux hr) (Nat.cast_nonneg m)
      _ = 5 * ((m : ℝ) * 2 / (2 ^ 2 + (t - γ) ^ 2)) := by
        rw [hr2]
        ring

private lemma digamma_diff_norm_le (u t : ℝ) (a : ℂ) (hu0 : 0 ≤ u) (hu1 : u ≤ 3 / 2)
    (ha : a = 0 ∨ a = 1) :
    let G (w : ℂ) : ℂ := deriv Complex.Gamma w / Complex.Gamma w
    ‖(G ((pt (5 / 2) t + a) / 2) - G ((pt u t + a) / 2)) / 2‖ ≤ 4 := by
  intro G
  have haR : 0 ≤ a.re ∧ a.re ≤ 1 ∧ a.im = 0 := by
    rcases ha with rfl | rfl <;> norm_num
  set w₁ : ℂ := (pt (5 / 2) t + a) / 2
  set w₂ : ℂ := (pt u t + a) / 2
  have hw₁_re : 3 / 2 ≤ w₁.re := by
    simp only [w₁, pt, Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_zero, add_zero]
    linarith [haR.1]
  have hw₂_re : 1 / 4 ≤ w₂.re := by
    simp only [w₂, pt, Complex.div_ofNat_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
      sub_zero, add_zero]
    linarith [haR.1]
  have hne₁ : ∀ n : ℕ, w₁ ≠ -(n : ℂ) := fun n h => by
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hne₂ : ∀ n : ℕ, w₂ ≠ -(n : ℂ) := fun n h => by
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hrec₁ : Complex.digamma (w₁ + 1) = Complex.digamma w₁ + w₁⁻¹ :=
    Complex.digamma_apply_add_one w₁ hne₁
  have hrec₂ : Complex.digamma (w₂ + 1) = Complex.digamma w₂ + w₂⁻¹ :=
    Complex.digamma_apply_add_one w₂ hne₂
  have hG_eq : G w₁ - G w₂ =
      (Complex.digamma (w₁ + 1) - Complex.digamma (w₂ + 1)) + (w₂⁻¹ - w₁⁻¹) := by
    change Complex.digamma w₁ - Complex.digamma w₂ = _
    linear_combination hrec₂ - hrec₁
  have hshift := Conjectures.Goldbach.ZetaZeroCountExplicitAux.TernaryGoldbach.RSBounds.BacklundGammaPhase.norm_digamma_sub_le_of_re_ge
    (N := 1) le_rfl (z₁ := w₁ + 1) (z₂ := w₂ + 1)
    (by simp only [Complex.add_re, Complex.one_re]; linarith)
    (by simp only [Complex.add_re, Complex.one_re]; linarith)
  have hw_sub : (w₁ + 1) - (w₂ + 1) = (((5 / 2 - u) / 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [w₁, w₂, pt]; ring
    · simp [w₁, w₂, pt]
  have hnorm_sub : ‖(w₁ + 1) - (w₂ + 1)‖ ≤ 5 / 4 := by
    rw [hw_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    linarith
  have hnorm_dig : ‖Complex.digamma (w₁ + 1) - Complex.digamma (w₂ + 1)‖ ≤ 5 / 2 := by
    linarith [div_one (2 * ‖(w₁ + 1) - (w₂ + 1)‖)]
  have hnorm_w₁_inv : ‖w₁⁻¹‖ ≤ 2 / 3 := by
    rw [norm_inv]
    have hre : 3 / 2 ≤ ‖w₁‖ := hw₁_re.trans (Complex.re_le_norm w₁)
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) hre
    linarith
  have hnorm_w₂_inv : ‖w₂⁻¹‖ ≤ 4 := by
    rw [norm_inv]
    have hre : 1 / 4 ≤ ‖w₂‖ := hw₂_re.trans (Complex.re_le_norm w₂)
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) hre
    linarith
  rw [norm_div, Complex.norm_ofNat, hG_eq]
  have htri : ‖(Complex.digamma (w₁ + 1) - Complex.digamma (w₂ + 1)) + (w₂⁻¹ - w₁⁻¹)‖ ≤
      ‖Complex.digamma (w₁ + 1) - Complex.digamma (w₂ + 1)‖ + ‖w₂⁻¹‖ + ‖w₁⁻¹‖ := by
    calc
      ‖(Complex.digamma (w₁ + 1) - Complex.digamma (w₂ + 1)) + (w₂⁻¹ - w₁⁻¹)‖
          ≤ ‖Complex.digamma (w₁ + 1) - Complex.digamma (w₂ + 1)‖ + ‖w₂⁻¹ - w₁⁻¹‖ :=
        norm_add_le _ _
      _ ≤ ‖Complex.digamma (w₁ + 1) - Complex.digamma (w₂ + 1)‖ + (‖w₂⁻¹‖ + ‖w₁⁻¹‖) := by
        exact add_le_add le_rfl (norm_sub_le _ _)
      _ = _ := by ring
  linarith

private lemma log_div_pi_add_log_four_add_abs_le {q : ℕ} (hq : 3 ≤ q) (t : ℝ) :
    Real.log ((q : ℝ) / Real.pi) + Real.log (4 + |t|) ≤
      Real.log ((q : ℝ) * (|t| + 2)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have ht0 : 0 < 4 + |t| := by positivity
  rw [← Real.log_mul (div_pos hq0 hpi).ne' ht0.ne']
  refine Real.log_le_log (by positivity) ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hpi]
  have hpi2 : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  have h4 : 4 + |t| ≤ 2 * (|t| + 2) := by linarith [abs_nonneg t]
  have hmul : (q : ℝ) * (4 + |t|) ≤ (q : ℝ) * (2 * (|t| + 2)) :=
    mul_le_mul_of_nonneg_left h4 hq0.le
  nlinarith [mul_pos hq0 (show (0 : ℝ) < |t| + 2 by positivity)]

end DirichletHorizontalArgAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDirichletHorizontalArgumentBound : (by
  classical
  exact
    let z := fun (x t : ℝ) => (x : ℂ)+(t : ℂ)*Complex.I
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1/2
    let S := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) =>
      (Complex.arg (χ.LFunction (z 2 t))-
        (∫ x in (1/2 : ℝ)..2, deriv χ.LFunction (z x t)/χ.LFunction (z x t)).im)/Real.pi
    GRH → ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ t : ℝ, χ.LFunction (z (1/2) t) ≠ 0 →
        abs (S q χ t) ≤ 24*Real.log ((q : ℝ)*(abs t+2))) := by
  classical
  intro z GRH S hGRH q _ hq χ hprim t hL_half
  have hχ : χ ≠ 1 := by
    intro he
    have hh := hprim
    rw [he, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hh
    omega
  let D : ℂ → ℂ := fun w => deriv χ.LFunction w / χ.LFunction w
  let G : ℂ → ℂ := fun w => deriv Complex.Gamma w / Complex.Gamma w
  let a : ℂ := if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
  have ha : a = 0 ∨ a = 1 := by dsimp [a]; split_ifs <;> simp
  let pt := DirichletHorizontalArgAux.pt
  let M : ℝ → ℕ := fun γ => (analyticOrderAt χ.completedLFunction (pt 0 γ)).toNat
  let K : ℝ → ℝ → ℂ := fun u γ =>
    (M γ : ℂ) * ((pt u t - pt 0 γ)⁻¹ - (pt (5 / 2) t - pt 0 γ)⁻¹)
  let Z : ℝ → ℝ := fun γ => (M γ : ℝ) * 2 / (2 ^ 2 + (t - γ) ^ 2)
  have hL_ne : ∀ x ∈ Set.Icc (1 / 2 : ℝ) 2, χ.LFunction (z x t) ≠ 0 := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hxgt
    · exact hL_half
    · by_cases hx1 : x < 1
      · intro h0
        have hre := hGRH q χ (z x t) (by simp [z]; linarith) (by simp [z]; linarith) h0
        simp [z] at hre
        linarith
      · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (by simp [z]; linarith)
  have hL_diff : Differentiable ℂ χ.LFunction := DirichletCharacter.differentiable_LFunction hχ
  have hD_cont : ContinuousOn (fun x : ℝ => D (z x t)) (Set.Icc (1 / 2 : ℝ) 2) := by
    have hz_cont : Continuous (fun x : ℝ => z x t) :=
      Complex.continuous_ofReal.add continuous_const
    have hnum : ContinuousOn (fun x : ℝ => deriv χ.LFunction (z x t)) (Set.Icc (1 / 2 : ℝ) 2) :=
      (hL_diff.differentiableOn.deriv isOpen_univ).continuousOn.comp
        hz_cont.continuousOn (Set.mapsTo_univ _ _)
    have hden : ContinuousOn (fun x : ℝ => χ.LFunction (z x t)) (Set.Icc (1 / 2 : ℝ) 2) :=
      (hL_diff.continuous.comp hz_cont).continuousOn
    exact hnum.div hden hL_ne
  have hD_int : IntervalIntegrable (fun x : ℝ => D (z x t)) MeasureTheory.volume (1 / 2 : ℝ) 2 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)]
    exact hD_cont.integrableOn_Icc
  have hIm_int_eq : (∫ x in (1 / 2 : ℝ)..2, D (z x t)).im =
      ∫ u in Set.Ioc (0 : ℝ) (3 / 2), (D (pt u t)).im := by
    have h1 : (∫ x in (1 / 2 : ℝ)..2, D (z x t)).im =
        ∫ x in (1 / 2 : ℝ)..2, (D (z x t)).im := by
      simpa using (Complex.imCLM.intervalIntegral_comp_comm hD_int).symm
    rw [h1]
    have hshift := intervalIntegral.integral_comp_add_left
      (f := fun x : ℝ => (D (z x t)).im) (a := (0 : ℝ)) (b := (3 / 2 : ℝ)) (d := (1 / 2 : ℝ))
    have heq_fn : (fun u : ℝ => (D (z (1 / 2 + u) t)).im) = fun u : ℝ => (D (pt u t)).im := rfl
    rw [heq_fn] at hshift
    norm_num at hshift
    rw [← hshift, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hH2 := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
    hGRH q hq χ hprim 2 t (by norm_num : (0 : ℝ) < 2)
  have hZ_sum : Summable Z := hH2.2.2.1
  have hZ_eq : (∑' γ : ℝ, Z γ) = (D (pt 2 t)).re + Real.log ((q : ℝ) / Real.pi) / 2 +
      (G ((pt 2 t + a) / 2)).re / 2 := hH2.2.2.2
  have hZ_bound : (∑' γ : ℝ, Z γ) ≤ 7 / 2 + Real.log ((q : ℝ) * (|t| + 2)) / 2 := by
    rw [hZ_eq]
    have hD2 : (D (pt 2 t)).re ≤ 2 := by
      apply WindowEuler.re_le χ (pt 2 t)
      norm_num [pt, DirichletHorizontalArgAux.pt]
    have hG2 : (G ((pt 2 t + a) / 2)).re ≤ Real.log (4 + |t|) + 3 := by
      simpa [pt, DirichletHorizontalArgAux.pt, show (2 : ℝ) + 2 = 4 by norm_num] using
        AnchoredWindowGamma.gamma_bound 2 t a le_rfl ha
    have hlog := DirichletHorizontalArgAux.log_div_pi_add_log_four_add_abs_le hq t
    linarith
  let S0 : Set ℝ := Function.support Z
  have hS0_cnt : S0.Countable := hZ_sum.countable_support
  have : Countable S0 := hS0_cnt.to_subtype
  have hM_zero_outside : ∀ γ : ℝ, γ ∉ S0 → M γ = 0 := by
    intro γ hγ
    have hZ0 : Z γ = 0 := by
      simpa [S0, Function.mem_support] using hγ
    dsimp [Z] at hZ0
    have hpos : (0 : ℝ) < 2 / (2 ^ 2 + (t - γ) ^ 2) := by positivity
    have hmul : (M γ : ℝ) * (2 / (2 ^ 2 + (t - γ) ^ 2)) = 0 := by
      linarith [mul_div_assoc (M γ : ℝ) 2 (2 ^ 2 + (t - γ) ^ 2)]
    rcases mul_eq_zero.mp hmul with hM0 | h0
    · exact_mod_cast hM0
    · exact absurd h0 hpos.ne'
  have hK_tsum_sub : ∀ u : ℝ, (∑' γ : ℝ, (K u γ).im) = ∑' γ : S0, (K u γ.1).im := by
    intro u
    refine (tsum_subtype_eq_of_support_subset (s := S0) (f := fun γ : ℝ => (K u γ).im) ?_).symm
    intro γ hγ
    by_contra hnot
    have hM0 := hM_zero_outside γ hnot
    simp [Function.mem_support, K, hM0] at hγ
  have hZ_tsum_sub : (∑' γ : ℝ, Z γ) = ∑' γ : S0, Z γ.1 :=
    (tsum_subtype_eq_of_support_subset (s := S0) (f := Z) subset_rfl).symm
  have hdecomp : ∀ u ∈ Set.Ioc (0 : ℝ) (3 / 2),
      (D (pt u t)).im =
        (D (pt (5 / 2) t)).im +
          ((G ((pt (5 / 2) t + a) / 2) - G ((pt u t + a) / 2)) / 2).im +
          (∑' γ : S0, (K u γ.1).im) := by
    intro u hu
    have hHu := Conjectures.Goldbach.AlpogeRouteRatiosSqrtAnchoredHadamardZeroIdentity
      hGRH q hq χ hprim u t hu.1
    have htsum_im : (∑' γ : ℝ, K u γ).im = ∑' γ : ℝ, (K u γ).im :=
      Complex.imCLM.map_tsum hHu.1.of_norm
    have hEq_c : D (pt u t) - D (pt (5 / 2) t) =
        (∑' γ : ℝ, K u γ) + (G ((pt (5 / 2) t + a) / 2) - G ((pt u t + a) / 2)) / 2 := hHu.2.1
    have hEq := congrArg Complex.im hEq_c
    simp only [Complex.sub_im, Complex.add_im] at hEq
    rw [htsum_im, hK_tsum_sub u] at hEq
    linarith
  have hInt_D : MeasureTheory.IntegrableOn (fun u : ℝ => (D (pt u t)).im)
      (Set.Ioc (0 : ℝ) (3 / 2)) := by
    have hcont_u : ContinuousOn (fun u : ℝ => (D (pt u t)).im) (Set.Icc (0 : ℝ) (3 / 2)) := by
      have hcomp : (fun u : ℝ => D (pt u t)) = (fun x : ℝ => D (z x t)) ∘ (fun u : ℝ => 1 / 2 + u) := rfl
      have h1 : ContinuousOn (fun u : ℝ => D (pt u t)) (Set.Icc (0 : ℝ) (3 / 2)) := by
        rw [hcomp]
        refine hD_cont.comp (continuousOn_const.add continuousOn_id) ?_
        intro u hu
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact Complex.continuous_im.comp_continuousOn h1
    exact hcont_u.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hInt_C : MeasureTheory.IntegrableOn (fun _ : ℝ => (D (pt (5 / 2) t)).im)
      (Set.Ioc (0 : ℝ) (3 / 2)) :=
    continuousOn_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hInt_G : MeasureTheory.IntegrableOn
      (fun u : ℝ => ((G ((pt (5 / 2) t + a) / 2) - G ((pt u t + a) / 2)) / 2).im)
      (Set.Ioc (0 : ℝ) (3 / 2)) := by
    have hG_cont : ContinuousOn (fun u : ℝ => G ((pt u t + a) / 2)) (Set.Icc (0 : ℝ) (3 / 2)) := by
      have hmap : ContinuousOn (fun u : ℝ => (pt u t + a) / 2) (Set.Icc (0 : ℝ) (3 / 2)) := by
        have hcont : Continuous (fun u : ℝ => (pt u t + a) / 2) :=
          (((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).add
            continuous_const).add continuous_const).div_const 2
        exact hcont.continuousOn
      have hmaps : Set.MapsTo (fun u : ℝ => (pt u t + a) / 2) (Set.Icc (0 : ℝ) (3 / 2))
          Conjectures.Goldbach.ZetaZeroCountExplicitAux.GammaSolution.rightHalfPlane := by
        intro u hu
        rw [Conjectures.Goldbach.ZetaZeroCountExplicitAux.GammaSolution.mem_rightHalfPlane_iff]
        have haR : 0 ≤ a.re := by rcases ha with h | h <;> simp [h]
        simp only [pt, DirichletHorizontalArgAux.pt, Complex.div_ofNat_re, Complex.add_re,
          Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
          Complex.I_im, mul_one, sub_zero, add_zero]
        linarith [hu.1]
      exact Conjectures.Goldbach.ZetaZeroCountExplicitAux.GammaSolution.differentiableOn_digamma.continuousOn.comp
        hmap hmaps
    have hcont_im : ContinuousOn
        (fun u : ℝ => ((G ((pt (5 / 2) t + a) / 2) - G ((pt u t + a) / 2)) / 2).im)
        (Set.Icc (0 : ℝ) (3 / 2)) :=
      Complex.continuous_im.comp_continuousOn ((continuousOn_const.sub hG_cont).div_const 2)
    exact hcont_im.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hK_each : ∀ γ : S0,
      MeasureTheory.IntegrableOn (fun u : ℝ => (K u γ.1).im) (Set.Ioc (0 : ℝ) (3 / 2)) ∧
      (∫ u in Set.Ioc (0 : ℝ) (3 / 2), |(K u γ.1).im|) ≤ 5 * Z γ.1 := fun γ =>
    DirichletHorizontalArgAux.kernel_abs_im_integral_le (M γ.1) t γ.1
  have hZ_sub_sum : Summable (fun γ : S0 => 5 * Z γ.1) :=
    (hZ_sum.comp_injective Subtype.val_injective).mul_left 5
  have hK_tsum_ne_top :
      (∑' γ : S0, ∫⁻ u in Set.Ioc (0 : ℝ) (3 / 2), ‖(K u γ.1).im‖ₑ) ≠ ⊤ := by
    have hle : (∑' γ : S0, ∫⁻ u in Set.Ioc (0 : ℝ) (3 / 2), ‖(K u γ.1).im‖ₑ) ≤
        ∑' γ : S0, ENNReal.ofReal (5 * Z γ.1) := by
      refine tsum_le_tsum fun γ => ?_
      have hi := (hK_each γ).1
      rw [← MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm hi]
      exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using (hK_each γ).2)
    have hlt : (∑' γ : S0, ENNReal.ofReal (5 * Z γ.1)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun γ => by dsimp [Z]; positivity) hZ_sub_sum]
      exact ENNReal.ofReal_lt_top
    exact (lt_of_le_of_lt hle hlt).ne
  have hK_swap :
      (∫ u in Set.Ioc (0 : ℝ) (3 / 2), ∑' γ : S0, (K u γ.1).im) =
        ∑' γ : S0, ∫ u in Set.Ioc (0 : ℝ) (3 / 2), (K u γ.1).im :=
    MeasureTheory.integral_tsum (fun γ => (hK_each γ).1.aestronglyMeasurable) hK_tsum_ne_top
  have hInt_K : MeasureTheory.IntegrableOn (fun u : ℝ => ∑' γ : S0, (K u γ.1).im)
      (Set.Ioc (0 : ℝ) (3 / 2)) := by
    have hsub_eq : Set.EqOn (fun u : ℝ => ∑' γ : S0, (K u γ.1).im)
        (fun u : ℝ => (D (pt u t)).im - (D (pt (5 / 2) t)).im -
          ((G ((pt (5 / 2) t + a) / 2) - G ((pt u t + a) / 2)) / 2).im)
        (Set.Ioc (0 : ℝ) (3 / 2)) := by
      intro u hu
      linarith [hdecomp u hu]
    exact ((hInt_D.sub hInt_C).sub hInt_G).congr_fun hsub_eq.symm measurableSet_Ioc
  have hInt_split :
      (∫ u in Set.Ioc (0 : ℝ) (3 / 2), (D (pt u t)).im) =
        (∫ _u in Set.Ioc (0 : ℝ) (3 / 2), (D (pt (5 / 2) t)).im) +
        (∫ u in Set.Ioc (0 : ℝ) (3 / 2),
          ((G ((pt (5 / 2) t + a) / 2) - G ((pt u t + a) / 2)) / 2).im) +
        (∫ u in Set.Ioc (0 : ℝ) (3 / 2), ∑' γ : S0, (K u γ.1).im) := by
    have hInt_CG : MeasureTheory.IntegrableOn
        (fun u : ℝ => (D (pt (5 / 2) t)).im +
          ((G ((pt (5 / 2) t + a) / 2) - G ((pt u t + a) / 2)) / 2).im)
        (Set.Ioc (0 : ℝ) (3 / 2)) := hInt_C.add hInt_G
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hdecomp]
    rw [MeasureTheory.integral_add hInt_CG hInt_K,
      MeasureTheory.integral_add hInt_C hInt_G]
  have hTerm1 : |∫ _u in Set.Ioc (0 : ℝ) (3 / 2), (D (pt (5 / 2) t)).im| ≤ 3 := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real,
      Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2 - 0)]
    have hD3 : |(D (pt (5 / 2) t)).im| ≤ 2 := by
      refine (Complex.abs_im_le_norm _).trans ?_
      apply WindowEuler.norm_le χ (pt (5 / 2) t)
      norm_num [pt, DirichletHorizontalArgAux.pt]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2 - 0)]
    linarith
  have hTerm2 : |∫ u in Set.Ioc (0 : ℝ) (3 / 2),
      ((G ((pt (5 / 2) t + a) / 2) - G ((pt u t + a) / 2)) / 2).im| ≤ 6 := by
    have hbd : ∀ u ∈ Set.Ioc (0 : ℝ) (3 / 2),
        ‖((G ((pt (5 / 2) t + a) / 2) - G ((pt u t + a) / 2)) / 2).im‖ ≤ 4 := by
      intro u hu
      rw [Real.norm_eq_abs]
      exact (Complex.abs_im_le_norm _).trans
        (DirichletHorizontalArgAux.digamma_diff_norm_le u t a hu.1.le hu.2 ha)
    have hnorm := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (μ := MeasureTheory.volume) (s := Set.Ioc (0 : ℝ) (3 / 2))
      (C := (4 : ℝ)) (by simp [Real.volume_Ioc]) hbd
    rw [Real.norm_eq_abs, MeasureTheory.Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 2 - 0)] at hnorm
    linarith
  have hTerm3 : |∫ u in Set.Ioc (0 : ℝ) (3 / 2), ∑' γ : S0, (K u γ.1).im| ≤
      5 * (7 / 2 + Real.log ((q : ℝ) * (|t| + 2)) / 2) := by
    rw [hK_swap]
    have hterm_le : ∀ γ : S0, ‖∫ u in Set.Ioc (0 : ℝ) (3 / 2), (K u γ.1).im‖ ≤ 5 * Z γ.1 := by
      intro γ
      calc
        ‖∫ u in Set.Ioc (0 : ℝ) (3 / 2), (K u γ.1).im‖
            ≤ ∫ u in Set.Ioc (0 : ℝ) (3 / 2), ‖(K u γ.1).im‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
        _ = ∫ u in Set.Ioc (0 : ℝ) (3 / 2), |(K u γ.1).im| := by simp [Real.norm_eq_abs]
        _ ≤ 5 * Z γ.1 := (hK_each γ).2
    have hsum_norm : Summable (fun γ : S0 => ‖∫ u in Set.Ioc (0 : ℝ) (3 / 2), (K u γ.1).im‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hZ_sub_sum
    calc
      |∑' γ : S0, ∫ u in Set.Ioc (0 : ℝ) (3 / 2), (K u γ.1).im|
          = ‖∑' γ : S0, ∫ u in Set.Ioc (0 : ℝ) (3 / 2), (K u γ.1).im‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' γ : S0, ‖∫ u in Set.Ioc (0 : ℝ) (3 / 2), (K u γ.1).im‖ :=
        norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' γ : S0, 5 * Z γ.1 := hsum_norm.tsum_le_tsum hterm_le hZ_sub_sum
      _ = 5 * ∑' γ : ℝ, Z γ := by rw [tsum_mul_left, ← hZ_tsum_sub]
      _ ≤ 5 * (7 / 2 + Real.log ((q : ℝ) * (|t| + 2)) / 2) :=
        mul_le_mul_of_nonneg_left hZ_bound (by norm_num)
  have hInt_total : |(∫ x in (1 / 2 : ℝ)..2, D (z x t)).im| ≤
      53 / 2 + 5 / 2 * Real.log ((q : ℝ) * (|t| + 2)) := by
    rw [hIm_int_eq, hInt_split]
    have htri := abs_add_le
      ((∫ _u in Set.Ioc (0 : ℝ) (3 / 2), (D (pt (5 / 2) t)).im) +
        ∫ u in Set.Ioc (0 : ℝ) (3 / 2),
          ((G ((pt (5 / 2) t + a) / 2) - G ((pt u t + a) / 2)) / 2).im)
      (∫ u in Set.Ioc (0 : ℝ) (3 / 2), ∑' γ : S0, (K u γ.1).im)
    have htri2 := abs_add_le
      (∫ _u in Set.Ioc (0 : ℝ) (3 / 2), (D (pt (5 / 2) t)).im)
      (∫ u in Set.Ioc (0 : ℝ) (3 / 2),
        ((G ((pt (5 / 2) t + a) / 2) - G ((pt u t + a) / 2)) / 2).im)
    linarith
  have harg : |Complex.arg (χ.LFunction (z 2 t))| ≤ Real.pi := Complex.abs_arg_le_pi _
  have hlog_ge_one : 1 ≤ Real.log ((q : ℝ) * (|t| + 2)) := by
    have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
    have h6 : (6 : ℝ) ≤ (q : ℝ) * (|t| + 2) := by nlinarith [abs_nonneg t]
    have hexp : Real.exp 1 ≤ (q : ℝ) * (|t| + 2) := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi0 : (0 : ℝ) < Real.pi := Real.pi_pos
  change |(Complex.arg (χ.LFunction (z 2 t)) -
    (∫ x in (1 / 2 : ℝ)..2, D (z x t)).im) / Real.pi| ≤
    24 * Real.log ((q : ℝ) * (|t| + 2))
  rw [abs_div, abs_of_pos hpi0, div_le_iff₀ hpi0]
  have hnum : |Complex.arg (χ.LFunction (z 2 t)) - (∫ x in (1 / 2 : ℝ)..2, D (z x t)).im| ≤
      Real.pi + (53 / 2 + 5 / 2 * Real.log ((q : ℝ) * (|t| + 2))) := by
    calc
      |Complex.arg (χ.LFunction (z 2 t)) - (∫ x in (1 / 2 : ℝ)..2, D (z x t)).im|
          ≤ |Complex.arg (χ.LFunction (z 2 t))| + |(∫ x in (1 / 2 : ℝ)..2, D (z x t)).im| :=
        abs_sub _ _
      _ ≤ _ := add_le_add harg hInt_total
  nlinarith
