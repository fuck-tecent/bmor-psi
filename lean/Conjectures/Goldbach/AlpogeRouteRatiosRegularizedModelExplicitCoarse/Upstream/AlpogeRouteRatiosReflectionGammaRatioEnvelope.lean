import Mathlib

/- Adapted from Goldbach-Proofs/goldbach-proofs, revision e2cca9593b78168ebcf790f9d0c976cf1b43b1fe,
lean/Conjectures/Goldbach/AlpogeRouteRatiosReflectionGammaRatioEnvelope.lean, git blob db459f252fead9a4e2d6e6debffc0e2832fb0f66.
Original declarations: reflection_beta_norm, reflection_gamma_compare, reflection_gamma_upper, reflection_gamma_lower, Conjectures.Goldbach.AlpogeRouteRatiosReflectionGammaRatioEnvelope. -/


open Complex MeasureTheory Set
open scoped ComplexConjugate

/-- The beta-integral bound is unchanged by discarding the imaginary part of
its first argument when the second argument is real and positive. -/
private theorem reflection_beta_norm {z : ℂ} {d : ℝ} (hz : 0 < z.re) (hd : 0 < d) :
    ‖Complex.betaIntegral z (d : ℂ)‖ ≤
      ‖Complex.betaIntegral (z.re : ℂ) (d : ℂ)‖ := by
  let f (s : ℂ) (x : ℝ) : ℂ :=
    (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ ((d : ℂ) - 1)
  have hD : 0 < (d : ℂ).re := by simpa using hd
  have hi (s : ℂ) (hs : 0 < s.re) : IntegrableOn (f s) (Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (zero_le_one : (0 : ℝ) ≤ 1)).mp
      (Complex.betaIntegral_convergent hs hD)
  have hI (s : ℂ) : Complex.betaIntegral s (d : ℂ) = ∫ x in Ioo (0 : ℝ) 1, f s x := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hr : 0 < (z.re : ℂ).re := by simpa using hz
  have hn (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : ‖f z x‖ = (f (z.re : ℂ) x).re := by
    have h₁ : (1 : ℂ) - ↑x = ((1 - x : ℝ) : ℂ) := by push_cast; rfl
    have h₂ : (z.re : ℂ) - 1 = ((z.re - 1 : ℝ) : ℂ) := by push_cast; rfl
    have h₃ : (d : ℂ) - 1 = ((d - 1 : ℝ) : ℂ) := by push_cast; rfl
    have hx' : 0 < 1 - x := sub_pos.mpr hx.2
    simp only [f, norm_mul, h₁, h₂, h₃, norm_cpow_eq_rpow_re_of_pos hx.1,
      norm_cpow_eq_rpow_re_of_pos hx', sub_re, one_re, ofReal_re]
    rw [← ofReal_cpow hx.1.le, ← ofReal_cpow hx'.le, ← ofReal_mul, ofReal_re]
  calc
    _ ≤ ∫ x in Ioo (0 : ℝ) 1, ‖f z x‖ := by
      rw [hI]
      exact norm_integral_le_integral_norm _
    _ = (Complex.betaIntegral (z.re : ℂ) (d : ℂ)).re := by
      rw [hI, ← RCLike.re_to_complex, ← integral_re (hi _ hr)]
      exact setIntegral_congr_fun measurableSet_Ioo hn
    _ ≤ _ := Complex.re_le_norm _

private theorem reflection_gamma_compare {z : ℂ} {d : ℝ}
    (hz : 0 < z.re) (hd : 0 < d) :
    ‖Complex.Gamma z‖ / ‖Complex.Gamma (z + (d : ℂ))‖ ≤
      Real.Gamma z.re / Real.Gamma (z.re + d) := by
  have hD : 0 < (d : ℂ).re := by simpa using hd
  have hzd : 0 < (z + (d : ℂ)).re := by simpa only [add_re, ofReal_re] using add_pos hz hd
  have hreal : 0 < (z.re : ℂ).re := by simpa using hz
  have hreal' : 0 < ((z.re : ℂ) + (d : ℂ)).re := by
    simpa only [add_re, ofReal_re] using add_pos hz hd
  have hcomplex (s : ℂ) (hs : 0 < s.re) (hsd : 0 < (s + (d : ℂ)).re) :
      ‖Complex.Gamma s‖ / ‖Complex.Gamma (s + (d : ℂ))‖ =
        ‖Complex.betaIntegral s (d : ℂ)‖ / Real.Gamma d := by
    have h := congrArg norm (Complex.Gamma_mul_Gamma_eq_betaIntegral hs hD)
    rw [norm_mul, norm_mul, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos hd)] at h
    exact (div_eq_div_iff (norm_ne_zero_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hsd))
      (Real.Gamma_pos_of_pos hd).ne').mpr (by rw [h, mul_comm])
  rw [hcomplex z hz hzd]
  have hbound := div_le_div_of_nonneg_right (reflection_beta_norm hz hd)
    (Real.Gamma_pos_of_pos hd).le
  rw [← hcomplex _ hreal hreal', ← Complex.ofReal_add] at hbound
  simpa only [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.Gamma_pos_of_pos hz), abs_of_pos (Real.Gamma_pos_of_pos (add_pos hz hd))]
    using hbound

private theorem reflection_gamma_upper {x : ℝ} (hx : 1/8 ≤ x) (hx' : x ≤ 7/8) :
    Real.Gamma x ≤ 8 := by
  have hx0 : 0 < x := by linarith
  have h := Real.convexOn_Gamma.2 (show (1 : ℝ) ∈ Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Ioi 0 by norm_num) (sub_nonneg.mpr (show x ≤ 1 by linarith))
    hx0.le (show (1-x)+x = 1 by ring)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two, mul_one, sub_add_cancel] at h
  have h' : Real.Gamma (x+1) ≤ 1 := by
    convert h using 2
    ring
  rw [Real.Gamma_add_one hx0.ne'] at h'
  nlinarith [Real.Gamma_pos_of_pos hx0, mul_nonneg (show 0 ≤ x-1/8 by linarith)
    (Real.Gamma_pos_of_pos hx0).le]

private theorem reflection_gamma_lower {b : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 2) :
    1/2 ≤ Real.Gamma b := by
  have hb0 : 0 < b := by linarith
  have h := Real.Gamma_strictMonoOn_Ici.monotoneOn (show (2 : ℝ) ∈ Ici 2 by simp)
    (show b+1 ∈ Ici 2 by simp; linarith) (show (2 : ℝ) ≤ b+1 by linarith)
  rw [Real.Gamma_two, Real.Gamma_add_one hb0.ne'] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr hb') (Real.Gamma_pos_of_pos hb0).le]

theorem RegularizedModelCoarseSource.AlpogeRouteRatiosReflectionGammaRatioEnvelope : (∀ (q e : ℕ), 0 < q → e ≤ 1 → ∀ a : ℂ, 1/4 ≤ a.re → a.re ≤ 3/4 →
      let X := ((q : ℂ)/(Real.pi : ℂ))^(1/2-a)*
        Complex.Gamma ((1-a+(e : ℂ))/2)/Complex.Gamma ((a+(e : ℂ))/2)
      ‖X‖ ≤ 72*((q : ℝ)/Real.pi)^(1/2-a.re)*(1+|a.im|)) := by
  intro q e hq he a ha ha'
  let u : ℂ := (a+(e : ℂ))/2
  let z : ℂ := (1-a+(e : ℂ))/2
  let v := conj z
  let d := (u+1).re - v.re
  have hE : (e : ℝ) ≤ 1 := by exact_mod_cast he
  have hE0 : (0 : ℝ) ≤ e := by positivity
  have hur : u.re = (a.re+(e : ℝ))/2 := by
    dsimp [u]
    rw [show ((2 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
    simp
  have hui : u.im = a.im/2 := by
    dsimp [u]
    rw [show ((2 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
    simp
  have hvr : v.re = (1-a.re+(e : ℝ))/2 := by
    dsimp [v, z]
    rw [show ((2 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
    simp
  have hvi : v.im = u.im := by
    rw [hui]
    dsimp [v, z]
    rw [show ((2 : ℂ)) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
    simp [neg_div]
  have hu0 : 0 < u.re := by rw [hur]; linarith
  have hvr0 : 0 < v.re := by rw [hvr]; linarith
  have hd : 0 < d := by
    change 0 < u.re + 1 - v.re
    rw [hur, hvr]
    linarith
  have hvd : v+(d : ℂ) = u+1 := by
    apply Complex.ext
    · simp [d]
    · simp [hvi]
  have hcmp := reflection_gamma_compare hvr0 hd
  rw [hvd] at hcmp
  have hre : v.re+d = (u+1).re := by dsimp [d]; ring
  rw [hre] at hcmp
  have hGv := reflection_gamma_upper (x := v.re) (by rw [hvr]; linarith)
    (by rw [hvr]; linarith)
  have hGu := reflection_gamma_lower (b := (u+1).re)
    (by simp only [add_re,one_re]; linarith)
    (by simp only [add_re,one_re]; rw [hur]; linarith)
  have hratio : ‖Complex.Gamma v‖ / ‖Complex.Gamma (u+1)‖ ≤ 16 := by
    apply hcmp.trans
    exact (div_le_iff₀ (by linarith :
      0 < Real.Gamma (u+1).re)).mpr (by linarith)
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu0
  have hconj : ‖Complex.Gamma z‖ = ‖Complex.Gamma v‖ := by
    simp [v, Complex.Gamma_conj]
  have hu_norm : ‖u‖ ≤ 1+|a.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im u).trans ?_
    rw [abs_of_pos hu0, hui, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hur]
    linarith [abs_nonneg a.im]
  have hγ0 := norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hu0)
  have hΓ : ‖Complex.Gamma z‖ / ‖Complex.Gamma u‖ ≤ 16 * (1+|a.im|) := by
    rw [hconj]
    calc
      _ = ‖u‖ * (‖Complex.Gamma v‖ / ‖Complex.Gamma (u+1)‖) := by
        rw [Complex.Gamma_add_one u hu_ne, norm_mul]
        field_simp [norm_ne_zero_iff.mpr hu_ne, hγ0.ne']
      _ ≤ _ := by
        simpa only [mul_comm] using mul_le_mul hu_norm hratio
          (div_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity : (0 : ℝ) ≤ 1+|a.im|)
  have hbase : (0 : ℝ) < (q : ℝ)/Real.pi := div_pos (by exact_mod_cast hq) Real.pi_pos
  have hb : ((q : ℂ)/(Real.pi : ℂ)) = (((q : ℝ)/Real.pi : ℝ) : ℂ) := by push_cast; rfl
  change ‖((q : ℂ)/(Real.pi : ℂ))^(1/2-a)*Complex.Gamma z/Complex.Gamma u‖ ≤ _
  rw [norm_div, norm_mul, hb, Complex.norm_cpow_eq_rpow_re_of_pos hbase,
    Complex.sub_re, show (1/2 : ℂ).re = 1/2 by norm_num, mul_div_assoc]
  calc
    _ ≤ ((q : ℝ)/Real.pi)^(1/2-a.re) * (16*(1+|a.im|)) :=
      mul_le_mul_of_nonneg_left hΓ (by positivity)
    _ ≤ _ := by
      have hpos : 0 ≤ ((q : ℝ)/Real.pi)^(1/2-a.re) * (1+|a.im|) := by positivity
      nlinarith
