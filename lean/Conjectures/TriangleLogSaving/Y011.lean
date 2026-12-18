import Mathlib

open Real
open scoped ComplexConjugate

private lemma gammaHalf (x : ℝ) :
    ‖Complex.Gamma (1/2 + Complex.I * (x:ℂ))‖ ^ 2 = π / cosh (π*x) := by
  let z : ℂ := 1/2 + Complex.I * (x:ℂ)
  have hc : conj z = 1-z := by simp [z,map_ofNat]; ring
  have hs : Complex.sin (π * z) = (cosh (π*x) : ℂ) := by
    rw [show (π:ℂ)*z = π/2 + ((π*x:ℝ):ℂ)*Complex.I by unfold z; push_cast; ring,
      Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      Complex.cos_mul_I, Complex.ofReal_cosh]
    ring
  apply Complex.ofReal_injective
  change ((‖Complex.Gamma z‖^2 : ℝ) : ℂ) = _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.Gamma_conj, hc,
    Complex.Gamma_mul_Gamma_one_sub, hs, Complex.ofReal_div]

private lemma gammaOne (x : ℝ) (hx : 0 < x) :
    ‖Complex.Gamma (Complex.I * (x:ℂ) + 1)‖ ^ 2 = x * π / sinh (π*x) := by
  let z : ℂ := Complex.I * (x:ℂ)
  have hz : z ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hx.ne')
  have hc : conj (z+1) = 1-z := by simp [z]; ring
  have hs : Complex.sin (π * z) = (sinh (π*x) : ℂ)*Complex.I := by
    rw [show (π:ℂ)*z = ((π*x:ℝ):ℂ)*Complex.I by unfold z; push_cast; ring,
      Complex.sin_mul_I, Complex.ofReal_sinh]
  apply Complex.ofReal_injective
  change ((‖Complex.Gamma (z+1)‖^2 : ℝ) : ℂ) = _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.Gamma_conj, hc,
    Complex.Gamma_add_one _ hz, mul_assoc, Complex.Gamma_mul_Gamma_one_sub, hs,
    Complex.ofReal_div, Complex.ofReal_mul]
  have h0 : (sinh (π*x) : ℂ) ≠ 0 := by
    exact_mod_cast (sinh_pos_iff.mpr (by positivity : 0 < π*x)).ne'
  unfold z
  have hi := Complex.I_ne_zero
  field_simp

private lemma gammaTwo (x : ℝ) (hx : 0 < x) :
    ‖Complex.Gamma (Complex.I * (x:ℂ) + 1 + 1)‖ ^ 2 =
    (1+x^2) * (x * π / sinh (π*x)) := by
  have hz : Complex.I * (x:ℂ) + 1 ≠ 0 := by
    intro h
    have ht := congrArg Complex.re h
    simp at ht
  rw [Complex.Gamma_add_one _ hz, norm_mul, mul_pow, gammaOne _ hx,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

private lemma smallSinh (x : ℝ) (hx : 0 ≤ x) : sinh x ≤ 2*x*cosh x := by
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (-x + -x)) (exp_pos x).le
  rw [← exp_add, show x + (-x + -x) = -x by ring] at ht
  rw [sinh_eq, cosh_eq]
  nlinarith [exp_pos (-x)]

private lemma decayBound (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    π / cosh (π*x) * (π / cosh (π*y)) /
    ((1+(x+y)^2) * ((x+y) * π / sinh (π*(x+y)))) ≤
      4*π*(2*π+1) / (1+x+y)^3 := by
  let t := x+y
  have pt : 0 < t := by unfold t; positivity
  have px := cosh_pos (π*x)
  have py := cosh_pos (π*y)
  have ps := sinh_pos_iff.mpr (by positivity : 0 < π*t)
  have hu : cosh (π*t) ≤ 2*cosh (π*x)*cosh (π*y) := by
    unfold t
    rw [mul_add, cosh_add]
    linarith [mul_le_mul (sinh_lt_cosh (π*x)).le (sinh_lt_cosh (π*y)).le
      (sinh_nonneg_iff.mpr (by positivity)) px.le]
  have hv : sinh (π*t)*(1+t) ≤ (2*π+1)*t*(2*cosh (π*x)*cosh (π*y)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2*π+1)*t))
    linarith only [smallSinh (π*t) (by positivity),
      mul_le_mul_of_nonneg_right (sinh_lt_cosh (π*t)).le pt.le]
  have hw : (1+t)^2 ≤ 2*(1+t^2) := by nlinarith [sq_nonneg (1-t)]
  have h := mul_le_mul hv hw (sq_nonneg _) (by positivity)
  rw [add_assoc 1 x y]
  change π / cosh (π*x) * (π / cosh (π*y)) / ((1+t^2) * (t*π / sinh (π*t))) ≤
    4*π*(2*π+1) / (1+t)^3
  field_simp
  linarith only [h]

theorem Conjectures.TriangleLogSaving.Y011 : (∃ C : ℝ, 0 < C ∧
  ∀ γ γ' : ℝ, 0 < γ → 0 < γ' →
    let ρ : ℂ := (1 / 2 : ℂ) + Complex.I * (γ : ℂ)
    let ρ' : ℂ := (1 / 2 : ℂ) + Complex.I * (γ' : ℂ)
    ‖Complex.Gamma ρ * Complex.Gamma ρ' / Complex.Gamma (ρ + ρ' + 1)‖
      ≤ C * Real.rpow (1 + γ + γ') (-3 / 2 : ℝ)) := by

  refine ⟨√(4*π*(2*π+1)), by positivity, ?_⟩
  intro x y hx hy z w
  have hp : 0 < 1+x+y := by positivity
  have hz : z+w = Complex.I * ((x+y:ℝ):ℂ) + 1 := by
    unfold z w
    push_cast
    ring
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) (rpow_nonneg hp.le _))
  rw [norm_div, div_pow, norm_mul, mul_pow, hz, gammaTwo _ (by positivity), mul_pow,
    Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hp.le,
    show (-3/2:ℝ)*(↑(2:ℕ):ℝ) = -(↑(3:ℕ):ℝ) by norm_num, Real.rpow_neg hp.le,
    Real.rpow_natCast, ← div_eq_mul_inv]
  unfold z w
  rw [gammaHalf, gammaHalf]
  exact decayBound x y hx hy