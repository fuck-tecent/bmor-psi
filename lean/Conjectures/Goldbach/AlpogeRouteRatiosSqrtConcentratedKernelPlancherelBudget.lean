import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMellinKernel

/- The rate and density estimates are adapted from rayzhang3, b564aee40,
   AlpogeRouteRatiosSqrtConcentratedMellinKernel, density_bound and gamma_rise. -/
open Complex MeasureTheory Set
open Finset (range prod_empty range_zero)
open ConcentratedKernel84 (kernel norm_kernel transform transform_eq triangle_integral)

namespace ConcentratedKernelBudget

noncomputable section

private theorem triangle_set :
    (∫ ξ : ℝ in Icc (-1 : ℝ) 1, 1 - |ξ|) = 1 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  exact triangle_integral

private def freq (θ : ℝ) : ℝ := 2 * Real.pi * θ
private def tri (θ : ℝ) : ℂ := ((1 - |θ| : ℝ) : ℂ)
private def rate (v : ℝ) : ℂ := 84-(v:ℂ)*Complex.I

private theorem rate_re (v : ℝ) : (rate v).re=84 := by simp [rate]
private theorem rate_im (v : ℝ) : (rate v).im = -v := by simp [rate]

private theorem abs_arctan (x : ℝ) : |Real.arctan x| = Real.arctan |x| := by
  by_cases hx : 0≤x
  · rw [abs_of_nonneg hx,abs_of_nonneg (Real.arctan_nonneg.mpr hx)]
  · have hx' : x≤0 := le_of_lt (lt_of_not_ge hx)
    have hg : Real.arctan x≤0 := by simpa using Real.arctan_mono hx'
    rw [abs_of_nonpos hx',Real.arctan_neg,abs_of_nonpos hg]

private theorem rate_arg {v : ℝ} (hv : |v|≤2*Real.pi) :
    |(rate v).arg| ≤ Real.arctan (Real.pi/42) := by
  have h : 0<(rate v).re := by rw [rate_re]; norm_num
  have h0 : |(rate v).arg| < Real.pi/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h)
  have h' := abs_lt.mp h0
  have he := Real.arctan_tan h'.1 h'.2
  rw [Complex.tan_arg,rate_re,rate_im] at he
  rw [← he,abs_arctan,abs_div,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤84)]
  apply Real.arctan_mono
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<84)]
  linarith

private theorem rate_pow {v : ℝ} (hv : |v|≤2*Real.pi) (s : ℂ) (hs : 0 ≤ s.re) :
    ‖(rate v)^(-s)‖ ≤ (84:ℝ)^(-s.re) * Real.exp (Real.arctan (Real.pi/42)*|s.im|) := by
  have hn : 84≤‖rate v‖ := (rate_re v).symm ▸ Complex.re_le_norm (rate v)
  have hn0 : 0<‖rate v‖ := (by norm_num : (0:ℝ)<84).trans_le hn
  have hnz : rate v ≠ 0 := norm_pos_iff.mp hn0
  rw [Complex.norm_cpow_of_ne_zero hnz,Complex.neg_re,Complex.neg_im,
    mul_neg,Real.exp_neg,div_inv_eq_mul]
  apply mul_le_mul (Real.rpow_le_rpow_of_nonpos (by norm_num) hn (neg_nonpos.mpr hs))
    ?_ (Real.exp_pos _).le (by positivity)
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ |(rate v).arg*s.im| := le_abs_self _
    _ = |(rate v).arg| * |s.im| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right (rate_arg hv) (abs_nonneg _)


private def density (s : ℂ) (θ : ℝ) : ℂ :=
  tri θ * Complex.exp (-(freq θ : ℂ) * I) * (rate (freq θ)) ^ (-s)

private theorem density_bound (s : ℂ) (hs : 0 ≤ s.re) :
    ‖∫ θ : ℝ in Icc (-1 : ℝ) 1, density s θ‖ ≤
      (84 : ℝ)^(-s.re) * Real.exp (Real.arctan (Real.pi/42)*|s.im|) := by
  let C := (84 : ℝ)^(-s.re) * Real.exp (Real.arctan (Real.pi/42)*|s.im|)
  have hi : IntegrableOn (fun θ : ℝ => (1 - |θ|) * C) (Icc (-1 : ℝ) 1) :=
    (show Continuous (fun θ : ℝ => (1 - |θ|) * C) by fun_prop).integrableOn_Icc
  refine (MeasureTheory.norm_integral_le_of_norm_le hi ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    have ha : |θ| ≤ 1 := abs_le.mpr hθ
    have hv : |freq θ| ≤ 2 * Real.pi := by
      rw [freq, abs_mul, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
      exact mul_le_of_le_one_right (by positivity) ha
    have hphase : ‖Complex.exp (-(freq θ : ℂ) * I)‖ = 1 := by
      simp [Complex.norm_exp, Complex.mul_re]
    rw [density, norm_mul, norm_mul, hphase, mul_one, tri, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ha)]
    exact mul_le_mul_of_nonneg_left (rate_pow hv s hs) (sub_nonneg.mpr ha)
  · rw [MeasureTheory.integral_mul_const, triangle_set, one_mul]

private theorem gamma_rise (z : ℂ) (hz : 0 < z.re) (n : ℕ) :
    Complex.Gamma (z + (n : ℂ)) = Complex.Gamma z *
      ∏ j ∈ Finset.range n, (z + (j : ℂ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : z + (n : ℂ) ≠ 0 := by
      intro hzero
      have hh := congrArg Complex.re hzero
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hh
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ h, ih, Finset.prod_range_succ]
    ring


private theorem tilted_gamma (z : ℂ) (hz : 0 < z.re) :
    ‖Gamma z‖ ≤ Real.Gamma z.re * (49 / 50 : ℝ) ^ (-z.re) *
      Real.exp (-(1 / 5) * |z.im|) := by
  let θ : ℝ := if 0 ≤ z.im then 1 / 5 else -(1 / 5)
  let r : ℂ := Complex.exp ((θ : ℂ) * I)
  have hθ : |θ| = 1 / 5 := by dsimp [θ]; split <;> norm_num
  have hθy : θ * z.im = (1 / 5) * |z.im| := by
    dsimp [θ]
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos (le_of_not_ge h)]
      ring
  have hre : r.re = Real.cos θ := by simp [r, Complex.exp_re, Complex.mul_re, Complex.mul_im]
  have hr₀ : 49 / 50 ≤ r.re := by
    rw [hre]
    have h := Real.one_sub_sq_div_two_le_cos (x := θ)
    rw [← sq_abs θ, hθ] at h
    norm_num at h ⊢
    exact h
  have hr : 0 < r.re := (by norm_num : (0 : ℝ) < 49 / 50).trans_le hr₀
  have hrarg : r.arg = θ := by
    have h : |θ| < Real.pi := by rw [hθ]; linarith [Real.pi_gt_three]
    dsimp only [r]
    rw [Complex.arg_exp_mul_I, toIocMod_eq_self Real.two_pi_pos]
    exact ⟨(abs_lt.mp h).1, by linarith [(abs_lt.mp h).2]⟩
  have hrnorm : ‖r‖ = 1 := by simp [r, Complex.norm_exp, Complex.mul_re]
  have hnorm : ‖r ^ (-z)‖ = Real.exp ((1 / 5) * |z.im|) := by
    rw [Complex.norm_cpow_of_ne_zero (by simp [r]), hrnorm, hrarg]
    simp only [Real.one_rpow, Complex.neg_im, mul_neg, one_div, Real.exp_neg, inv_inv]
    rw [hθy]
    norm_num
  let a : ℂ := (z.re : ℂ)
  let b : ℂ := (r.re : ℂ)
  have hab : transform a b = ((r.re ^ (-z.re) * Real.Gamma z.re : ℝ) : ℂ) := by
    rw [transform_eq (by simpa [a] using hz) (by simpa [b] using hr)]
    simp only [a, b, Complex.Gamma_ofReal, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_cpow hr.le]
  have heq : (∫ x : ℝ in Ioi 0, ‖kernel z r x‖) = r.re ^ (-z.re) * Real.Gamma z.re := by
    have he : (∫ x : ℝ in Ioi 0, (‖kernel z r x‖ : ℂ)) = transform a b := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      have hx₀ : 0 < x := hx
      change ((‖kernel z r x‖ : ℝ) : ℂ) = kernel a b x
      rw [norm_kernel z r hx₀, Complex.ofReal_mul, Complex.ofReal_cpow hx₀.le]
      simp [a, b, kernel, Complex.ofReal_exp]
    rw [integral_complex_ofReal, hab] at he
    exact Complex.ofReal_injective he
  have h := norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) (kernel z r)
  change ‖transform z r‖ ≤ _ at h
  rw [heq, transform_eq hz hr, norm_mul, hnorm] at h
  have hb := (le_div_iff₀ (Real.exp_pos ((1 / 5) * |z.im|))).2 (by simpa [mul_comm] using h)
  rw [div_eq_mul_inv, ← Real.exp_neg] at hb
  calc
    _ ≤ _ := hb
    _ ≤ _ := by
      have hc := Real.rpow_le_rpow_of_nonpos (by norm_num : 0 < (49 / 50 : ℝ)) hr₀
        (neg_nonpos.mpr hz.le)
      rw [show -((1 / 5) * |z.im|) = -(1 / 5) * |z.im| by ring, mul_comm (r.re ^ (-z.re))]
      gcongr

private def pair (n : ℕ) (u v : ℂ) : ℂ :=
  Gamma u * Gamma v * ∏ j ∈ range n, (u + v + (j : ℂ))

private theorem pair_succ (n : ℕ) (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    pair (n+1) u v = pair n (u+1) v + pair n u (v+1) := by
  simp only [pair, Finset.prod_range_succ', Gamma_add_one _ hu, Gamma_add_one _ hv, Nat.cast_succ,
    Nat.cast_zero, add_zero]
  simp_rw [show ∀ j : ℕ, u + 1 + v + (j : ℂ) = u + v + ((j : ℂ) + 1) by intro; ring,
    show ∀ j : ℕ, u + (v + 1) + (j : ℂ) = u + v + ((j : ℂ) + 1) by intro; ring]
  ring

private def damping (n : ℕ) (u v : ℂ) : ℝ :=
  (49 / 50 : ℝ) ^ (-(u.re + v.re + n)) * Real.exp (-(1 / 5) * (|u.im| + |v.im|))

private theorem pair_decay (n : ℕ) (u v : ℂ) (hu : 0 < u.re) (hv : 0 < v.re) :
    ‖pair n u v‖ ≤ (pair n (u.re : ℂ) (v.re : ℂ)).re * damping n u v := by
  induction n generalizing u v with
  | zero =>
    simp only [pair, range_zero, Finset.prod_empty, mul_one, norm_mul, Complex.Gamma_ofReal,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    have hGu := Real.Gamma_pos_of_pos hu
    have h := mul_le_mul (tilted_gamma u hu) (tilted_gamma v hv) (norm_nonneg _) (by positivity)
    refine h.trans_eq ?_
    unfold damping
    push_cast
    rw [add_zero, neg_add, Real.rpow_add (by norm_num : 0 < (49 / 50 : ℝ)),
      mul_add, Real.exp_add]
    ring
  | succ n ih =>
    have hne {z : ℂ} (hz : 0 < z.re) : z ≠ 0 := by
      intro he
      simp [he] at hz
    have hu' : 0 < (u + 1).re := by simp; linarith
    have hv' : 0 < (v + 1).re := by simp; linarith
    have hd₁ : damping n (u+1) v = damping (n+1) u v := by
      simp [damping, add_assoc, add_comm, add_left_comm]
    have hd₂ : damping n u (v+1) = damping (n+1) u v := by
      simp [damping, add_assoc, add_comm, add_left_comm]
    rw [pair_succ n u v (hne hu) (hne hv),
      pair_succ n (u.re : ℂ) (v.re : ℂ) (Complex.ofReal_ne_zero.mpr hu.ne')
        (Complex.ofReal_ne_zero.mpr hv.ne'), Complex.add_re, add_mul]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · simpa only [Complex.add_re, Complex.one_re, Complex.ofReal_add, Complex.ofReal_one, hd₁]
        using ih (u+1) v hu' hv
    · simpa only [Complex.add_re, Complex.one_re, Complex.ofReal_add, Complex.ofReal_one, hd₂]
        using ih u (v+1) hu hv'

private theorem real_beta_bound {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    ‖Complex.betaIntegral (u : ℂ) (v : ℂ)‖ ≤ 1 := by
  unfold Complex.betaIntegral
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_Ioc_eq_integral_Ioo]
  refine (norm_integral_le_of_norm_le (g := fun _ => (1 : ℝ)) ?_ ?_).trans_eq ?_
  · exact integrableOn_const (by simp)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
      Complex.norm_cpow_eq_rpow_re_of_pos (sub_pos.mpr hx.2)]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    have hx₀ : 0 < x := hx.1
    have hx₁ : x < 1 := hx.2
    have ha := Real.rpow_le_one hx₀.le hx₁.le (sub_nonneg.mpr hu)
    have hb := Real.rpow_le_one (sub_nonneg.mpr hx₁.le) (by linarith) (sub_nonneg.mpr hv)
    exact (mul_le_mul_of_nonneg_right ha
      (Real.rpow_nonneg (sub_nonneg.mpr hx₁.le) _)).trans (by simpa only [one_mul] using hb)
  · simp [Real.volume_Ioo]

private theorem pair_real_bound (n : ℕ) {u v : ℝ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (pair n (u : ℂ) (v : ℂ)).re ≤ Real.Gamma (u + v + n) := by
  let z := (u : ℂ) + (v : ℂ)
  have hz : 0 < z.re := by simp [z]; linarith
  have hne := Complex.Gamma_ne_zero_of_re_pos hz
  have h : pair n (u : ℂ) (v : ℂ) =
      Complex.betaIntegral (u : ℂ) (v : ℂ) * Complex.Gamma (z + (n : ℂ)) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp; linarith) (by simp; linarith),
      gamma_rise z hz n]
    unfold pair
    change Gamma (u : ℂ) * Gamma (v : ℂ) * _ =
      Gamma (u : ℂ) * Gamma (v : ℂ) / Gamma z * (Gamma z * _)
    field_simp
    rfl
  have hG : Gamma (z + (n : ℂ)) = (Real.Gamma (u + v + (n : ℝ)) : ℂ) := by
    rw [show z + (n : ℂ) = ((u + v + (n : ℝ) : ℝ) : ℂ) by simp [z],
      Complex.Gamma_ofReal]
  calc
    _ ≤ ‖pair n (u : ℂ) (v : ℂ)‖ := Complex.re_le_norm _
    _ ≤ _ := by
      have hpos := (Real.Gamma_pos_of_pos (show 0 < u + v + (n : ℝ) by positivity)).le
      rw [h, hG, norm_mul, Complex.norm_of_nonneg hpos]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (real_beta_bound hu hv) hpos

set_option maxRecDepth 6000 in
private theorem moment_scalar {a : ℝ} (ha : 66 ≤ a) (ha' : a ≤ 67) :
    Real.exp 84 * Real.Gamma a * (49 / 50 : ℝ) ^ (-a) * (84 : ℝ) ^ (-a) ≤ 1000 := by
  have hB := Real.convexOn_Gamma.2 (show (66 : ℝ) ∈ Ioi 0 by norm_num)
    (show (67 : ℝ) ∈ Ioi 0 by norm_num) (sub_nonneg.mpr ha') (sub_nonneg.mpr ha)
    (show 67 - a + (a - 66) = 1 by ring)
  simp only [smul_eq_mul, show (67 - a) * 66 + (a - 66) * 67 = a by ring] at hB
  have hn : (Nat.factorial 65 : ℝ) ≤ (Nat.factorial 66 : ℝ) := by
    exact_mod_cast Nat.factorial_le (by decide : 65 ≤ 66)
  have hG : Real.Gamma a ≤ (Nat.factorial 66 : ℝ) := by
    rw [show Real.Gamma 66 = (Nat.factorial 65 : ℝ) by
          simpa only [Nat.cast_ofNat, show (65 : ℝ) + 1 = 66 by norm_num] using Real.Gamma_nat_eq_factorial 65,
      show Real.Gamma 67 = (Nat.factorial 66 : ℝ) by
          simpa only [Nat.cast_ofNat, show (66 : ℝ) + 1 = 67 by norm_num] using Real.Gamma_nat_eq_factorial 66] at hB
    exact hB.trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hn)])
  have h49 : (49 / 50 : ℝ) ^ (-a) ≤ (50 / 49 : ℝ) ^ (67 : ℕ) := by
    calc
      _ ≤ (49 / 50 : ℝ) ^ (-(67 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge
        (by norm_num) (by norm_num) (neg_le_neg ha')
      _ = _ := by
        rw [Real.rpow_neg (by norm_num), show (67 : ℝ) = (67 : ℕ) by norm_num,
          Real.rpow_natCast, ← inv_pow]
        norm_num
  have h84 : (84 : ℝ) ^ (-a) ≤ ((84 : ℝ) ^ (66 : ℕ))⁻¹ := by
    calc
      _ ≤ (84 : ℝ) ^ (-(66 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ha)
      _ = _ := by rw [Real.rpow_neg (by norm_num)]; norm_num
  have hE : Real.exp 84 ≤ (68 / 25 : ℝ) ^ (84 : ℕ) := by
    rw [show (84 : ℝ) = (84 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  calc
    _ ≤ (68 / 25 : ℝ) ^ (84 : ℕ) * (Nat.factorial 66 : ℝ) * (50 / 49 : ℝ) ^ (67 : ℕ) *
        ((84 : ℝ) ^ (66 : ℕ))⁻¹ := by
      have hGa := (Real.Gamma_pos_of_pos (show 0 < a by linarith)).le
      have hE₀ : 0 ≤ (68 / 25 : ℝ) ^ (84 : ℕ) := pow_nonneg (by norm_num) _
      have hG₀ : 0 ≤ (Nat.factorial 66 : ℝ) := Nat.cast_nonneg _
      exact mul_le_mul
        (mul_le_mul (mul_le_mul hE hG hGa hE₀) h49 (Real.rpow_nonneg (by norm_num) _)
          (mul_nonneg hE₀ hG₀))
        h84 (Real.rpow_nonneg (by norm_num) _)
        (mul_nonneg (mul_nonneg hE₀ hG₀) (pow_nonneg (by norm_num) _))
    _ ≤ _ := by norm_num [Nat.factorial]

private def profile (x : ℝ) := Real.exp (-(1 / 10) * |x|)

private theorem profile_integral : Integrable profile ∧ (∫ x, profile x) = 20 := by
  have hpos : IntegrableOn profile (Ioi 0) := by
    exact (integrableOn_exp_mul_Ioi (a := -(1 / 10 : ℝ)) (by norm_num) 0).congr_fun
      (fun x hx => by rw [profile, abs_of_pos hx]) measurableSet_Ioi
  have hneg : IntegrableOn profile (Iic 0) := by
    exact (integrableOn_exp_mul_Iic (a := (1 / 10 : ℝ)) (by norm_num) 0).congr_fun
      (fun x hx => by rw [profile, abs_of_nonpos hx]; ring_nf) measurableSet_Iic
  have hi : Integrable profile := by
    have h := hpos.union hneg
    rwa [Ioi_union_Iic, integrableOn_univ] at h
  refine ⟨hi, ?_⟩
  rw [← integral_add_compl measurableSet_Ioi hi, compl_Ioi]
  have h₁ : (∫ x in Ioi (0 : ℝ), profile x) = 10 := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (fun x hx => show profile x = Real.exp (-(1 / 10 : ℝ) * x) by rw [profile, abs_of_pos hx]),
      integral_exp_mul_Ioi (by norm_num)]
    norm_num
  have h₂ : (∫ x in Iic (0 : ℝ), profile x) = 10 := by
    rw [setIntegral_congr_fun measurableSet_Iic
      (fun x hx => show profile x = Real.exp ((1 / 10 : ℝ) * x) by rw [profile, abs_of_nonpos hx]; ring_nf),
      integral_exp_mul_Iic (by norm_num)]
    norm_num
  linarith

private def line (η y : ℝ) : ℂ := ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
private def densityArg (η : ℝ) (p : ℝ × ℝ) : ℂ := line η p.1 + line η p.2 + 1 + 64
private def frequencyKernel (η : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Real.exp 84 : ℂ) * pair 64 (line η p.1 + 1/2) (line η p.2 + 1/2) *
    ∫ θ in Icc (-1 : ℝ) 1, density (densityArg η p) θ

private theorem line_re (η y : ℝ) : (line η y).re = 1/2 + η := by simp [line, Complex.mul_re]
private theorem line_im (η y : ℝ) : (line η y).im = y := by simp [line, Complex.mul_im]
private theorem frequency_meas (η : ℝ) (he : 0 < η) : Measurable (frequencyKernel η) := by
  have hG (f : ℝ × ℝ → ℂ) (hf : Continuous f) (hp : ∀ p, 0 < (f p).re) :
      Continuous (fun p => Gamma (f p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    refine (Complex.continuousAt_Gamma _ (fun n hn => ?_)).comp hf.continuousAt
    have h := hp p
    rw [hn] at h
    simp at h
    exact (not_lt_of_ge (Nat.cast_nonneg n)) h
  have ha : Continuous (fun p : ℝ × ℝ => line η p.1 + 1/2) := by unfold line; fun_prop
  have hb : Continuous (fun p : ℝ × ℝ => line η p.2 + 1/2) := by unfold line; fun_prop
  have hc : Continuous fun p : ℝ × ℝ => pair 64 (line η p.1 + 1/2) (line η p.2 + 1/2) := by
    unfold pair
    refine ((hG _ ha (fun p => by simp [line_re]; linarith)).mul
      (hG _ hb (fun p => by simp [line_re]; linarith))).mul ?_
    exact continuous_finsetProd _ fun j _ => (ha.add hb).add continuous_const
  have hd : Measurable fun p : (ℝ × ℝ) × ℝ => density (densityArg η p.1) p.2 := by
    have hn (t : ℝ) : rate (freq t) ≠ 0 := by
      intro h
      have hr := congrArg Complex.re h
      norm_num [rate_re] at hr
    simp_rw [density, Complex.cpow_def_of_ne_zero (hn _)]
    unfold tri freq rate densityArg line
    fun_prop
  exact (measurable_const.mul hc.measurable).mul
    ((hd.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Icc (-1 : ℝ) 1))).measurable)

private theorem frequency_bound (η : ℝ) (he : 0 < η) (he' : η ≤ 1/16) (p : ℝ × ℝ) :
    ‖frequencyKernel η p‖ ≤ 1000 * (profile p.1 * profile p.2) := by
  let u := line η p.1 + 1/2
  let v := line η p.2 + 1/2
  let a := u.re + v.re + 64
  let R := |p.1| + |p.2|
  have hu : u.re = 1 + η := by simp [u, line_re]; ring
  have hv : v.re = 1 + η := by simp [v, line_re]; ring
  have huma : u.im = p.1 := by simp [u, line_im]
  have hvma : v.im = p.2 := by simp [v, line_im]
  have hA : (densityArg η p).re = a := by simp [densityArg, a, hu, hv, line_re]; ring
  have hI : (densityArg η p).im = p.1 + p.2 := by simp [densityArg, line_im]
  have ha : 66 ≤ a := by simp [a, hu, hv]; linarith
  have ha' : a ≤ 67 := by simp [a, hu, hv]; linarith
  have hp := (pair_decay 64 u v (by rw [hu]; positivity) (by rw [hv]; positivity)).trans
    (mul_le_mul_of_nonneg_right (pair_real_bound 64 (by rw [hu]; linarith) (by rw [hv]; linarith))
      (by unfold damping; positivity))
  have hp' : ‖pair 64 u v‖ ≤ Real.Gamma a * ((49 / 50 : ℝ) ^ (-a) * Real.exp (-(1/5) * R)) := by
    simpa [damping, a, R, huma, hvma] using hp
  have hd := density_bound (densityArg η p) (by rw [hA]; linarith)
  have hd' : ‖∫ θ in Icc (-1 : ℝ) 1, density (densityArg η p) θ‖ ≤
      (84 : ℝ) ^ (-a) * Real.exp ((1 / 10) * R) := by
    refine hd.trans ?_
    rw [hA, hI]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hθ := Real.arctan_le_self (show 0 ≤ Real.pi / 42 by positivity)
    have hθ' : Real.arctan (Real.pi / 42) ≤ 1 / 10 := by linarith [Real.pi_lt_four]
    exact mul_le_mul hθ' (abs_add_le _ _) (abs_nonneg _) (by norm_num)
  unfold frequencyKernel
  change ‖(Real.exp 84 : ℂ) * pair 64 u v * _‖ ≤ _
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ Real.exp 84 * (Real.Gamma a * ((49 / 50 : ℝ) ^ (-a) * Real.exp (-(1/5)*R))) *
        ((84 : ℝ) ^ (-a) * Real.exp ((1/10)*R)) := by gcongr
    _ = (Real.exp 84 * Real.Gamma a * (49/50 : ℝ)^(-a) * (84 : ℝ)^(-a)) *
        (profile p.1 * profile p.2) := by
      unfold profile R
      rw [← Real.exp_add]
      have hx : Real.exp (-(1/5 : ℝ) * (|p.1| + |p.2|)) *
          Real.exp (1/10 * (|p.1| + |p.2|)) =
          Real.exp (-(1/10) * |p.1| + -(1/10) * |p.2|) := by
        rw [← Real.exp_add]
        congr 1
        ring
      linear_combination (Real.exp 84 * Real.Gamma a * (49/50 : ℝ)^(-a) * (84 : ℝ)^(-a)) * hx
    _ ≤ _ := mul_le_mul_of_nonneg_right (moment_scalar ha ha') (by unfold profile; positivity)

private theorem frequency_integral (η : ℝ) (he : 0 < η) (he' : η ≤ 1/16) :
    Integrable (frequencyKernel η) ∧
      (∫ p : ℝ × ℝ, ‖frequencyKernel η p‖) / (2 * Real.pi)^2 ≤ (2 : ℝ)^16 := by
  have hI : Integrable (fun p : ℝ × ℝ => 1000 * (profile p.1 * profile p.2)) :=
    (profile_integral.1.mul_prod profile_integral.1).const_mul 1000
  have hJ := hI.mono' (frequency_meas η he).aestronglyMeasurable
    (Filter.Eventually.of_forall (frequency_bound η he he'))
  refine ⟨hJ, (div_le_iff₀ (by positivity)).mpr ?_⟩
  have hK := integral_mono hJ.norm hI (frequency_bound η he he')
  rw [integral_const_mul, Measure.volume_eq_prod, integral_prod_mul, profile_integral.2] at hK
  exact hK.trans (by nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)])

private theorem kernel_eq (η : ℝ) (he : 0 < η) (he' : η ≤ 1/16) (p : ℝ × ℝ) :
    let w : ℝ → ℝ := fun u => u^64*Real.exp (84*(1-u))*
      (if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1)))^2
    let s := line η p.1
    let t := line η p.2
    Gamma (s+1/2)*Gamma (t+1/2)/Gamma (s+t+1) *
      mellin (fun u => (w u : ℂ)) (s+t+1) = frequencyKernel η p := by
  dsimp only
  have hs (y : ℝ) : 1/2 ≤ (line η y).re := by rw [line_re]; linarith
  have ht (y : ℝ) : (line η y).re ≤ 3/2 := by rw [line_re]; linarith
  have h := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMellinKernel
    (line η p.1) (line η p.2) (hs _) (ht _) (hs _) (ht _)).1
  dsimp only at h
  rw [h]
  unfold frequencyKernel pair densityArg density tri freq rate
  simp_rw [show line η p.1 + 1/2 + (line η p.2 + 1/2) = line η p.1 + line η p.2 + 1 by ring,
    show -(line η p.1 + line η p.2 + 1 + 64) = -(line η p.1 + line η p.2 + 1) - 64 by ring,
    show ∀ θ : ℝ, ((2 * Real.pi * θ : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * (θ : ℂ) by
      intro θ
      push_cast
      rfl]
  simp_rw [neg_mul]
  ring

end
end ConcentratedKernelBudget

set_option maxRecDepth 6000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedKernelPlancherelBudget : (by
  classical
  exact
    let sinc : ℝ → ℝ := fun u =>
      if u=1 then 1 else Real.sin (Real.pi*(u-1))/(Real.pi*(u-1))
    let w : ℝ → ℝ := fun u => u^64*Real.exp (84*(1-u))*(sinc u)^2
    let W := fun s t : ℂ =>
      Complex.Gamma (s+1/2)*Complex.Gamma (t+1/2)/Complex.Gamma (s+t+1) *
        mellin (fun u => (w u : ℂ)) (s+t+1)
    let point := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    ∀ η : ℝ, 0 < η → η ≤ 1/16 →
      let f := fun p : ℝ × ℝ => W (point η p.1) (point η p.2)
      MeasureTheory.Integrable f ∧
      (∫ p : ℝ × ℝ, ‖f p‖)/(2*Real.pi)^2 ≤ (2 : ℝ)^16) := by
  dsimp only
  intro η he he'
  suffices h : ∀ f : ℝ × ℝ → ℂ, (∀ p, f p = ConcentratedKernelBudget.frequencyKernel η p) →
      MeasureTheory.Integrable f ∧ (∫ p, ‖f p‖) / (2 * Real.pi)^2 ≤ (2 : ℝ)^16 from
    h _ (fun p => ConcentratedKernelBudget.kernel_eq η he he' p)
  intro f hf
  rw [funext hf]
  exact ConcentratedKernelBudget.frequency_integral η he he'
