import Conjectures.TriangleLogSaving.SM24.Defs

noncomputable section

namespace Mesh24

open Filter Complex
open scoped ComplexConjugate

private def angle (a c : ℝ) (z : ℂ) : ℂ :=
  ((Real.pi / (2*a) : ℝ) : ℂ) * (z - (c : ℂ))

private theorem test_eq (a c L : ℝ) (z : ℂ) :
    test a c L z = (Complex.cos (angle a c z))^2 * Complex.exp (Complex.I*(L:ℂ)*z) := by
  unfold test angle
  have hh : ((Real.pi / (2 * a) : ℝ) : ℂ) = (Real.pi : ℂ) / (2 * (a : ℂ)) := by
    push_cast
    rfl
  rw [hh]
  simp only [div_mul_eq_mul_div]


theorem test_analytic (a c L : ℝ) (z : ℂ) : AnalyticAt ℂ (test a c L) z := by
  have hh : test a c L = fun t => (Complex.cos (angle a c t))^2 *
      Complex.exp (I*(L:ℂ)*t) := funext (test_eq a c L)
  rw [hh]
  unfold angle
  fun_prop

private theorem angle_im (a c : ℝ) (z : ℂ) :
    (angle a c z).im = (Real.pi / (2*a)) * z.im := by
  simp only [angle, Complex.mul_im, Complex.sub_im, Complex.ofReal_im,
    Complex.ofReal_re, sub_zero, zero_mul, add_zero]

private theorem angle_conj (a c : ℝ) (z : ℂ) :
    conj (angle a c z) = angle a c (conj z) := by
  simp only [angle, map_mul, map_sub, Complex.conj_ofReal]

private theorem scale_bounds {a : ℝ} (ha : 4 ≤ a) :
    0 ≤ Real.pi / (2*a) ∧ Real.pi / (2*a) ≤ 1 := by
  have hap : 0 < a := by linarith
  constructor
  · positivity
  · exact (div_le_iff₀ (by positivity : 0 < 2*a)).2 (by nlinarith [Real.pi_lt_four])

private theorem norm_exp_mul_I_le (z : ℂ) :
    ‖Complex.exp (z * I)‖ ≤ Real.exp |z.im| := by
  rw [Complex.norm_exp_mul_I]
  exact Real.exp_le_exp.mpr (neg_le_abs _)

private theorem cos_sin_norm (z : ℂ) (hz : |z.im| ≤ 1) :
    ‖Complex.cos z‖ ≤ 3 ∧ ‖Complex.sin z‖ ≤ 3 := by
  have he₁ := (norm_exp_mul_I_le z).trans (Real.exp_le_exp.mpr hz)
  have he₂ := (norm_exp_mul_I_le (-z)).trans (Real.exp_le_exp.mpr (by simpa using hz))
  rw [neg_mul] at he₂
  constructor
  · rw [Complex.cos, norm_div]
    norm_num
    linarith [norm_add_le (Complex.exp (z*I)) (Complex.exp (-(z*I))), Real.exp_one_lt_three]
  · rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
    norm_num
    linarith [norm_sub_le (Complex.exp (-(z*I))) (Complex.exp (z*I)), Real.exp_one_lt_three]

private theorem angle_derivative (a c : ℝ) (z : ℂ) :
    HasDerivAt (angle a c) ((Real.pi / (2*a) : ℝ) : ℂ) z := by
  unfold angle
  simpa only [id_eq, mul_one] using ((hasDerivAt_id z).sub_const (c : ℂ)).const_mul
    ((Real.pi / (2*a) : ℝ) : ℂ)

private theorem test_derivative_norm {a c L : ℝ} (ha : 4 ≤ a) (z : ℂ)
    (hz : |z.im| ≤ 1) :
    ‖deriv (test a c L) z‖ ≤ (18 + 9 * |L|) * Real.exp (|L| * |z.im|) := by
  let k : ℝ := Real.pi / (2*a)
  let p : ℂ := angle a c z
  let e : ℂ := Complex.exp (Complex.I * (L : ℂ) * z)
  have hk : 0 ≤ k ∧ k ≤ 1 := scale_bounds ha
  have hp : |p.im| ≤ 1 := by
    rw [show p.im = k*z.im from angle_im a c z, abs_mul, abs_of_nonneg hk.1]
    exact (mul_le_mul_of_nonneg_right hk.2 (abs_nonneg _)).trans (by simpa using hz)
  have hcs := cos_sin_norm p hp
  have hA : HasDerivAt (fun t : ℂ => Complex.cos (angle a c t))
      (-Complex.sin p * (k : ℂ)) z := by
    simpa only [Function.comp_def] using
      (Complex.hasDerivAt_cos (angle a c z)).comp z (angle_derivative a c z)
  have hB : HasDerivAt (fun t : ℂ => Complex.exp (I * (L : ℂ) * t))
      (e * (I * (L : ℂ))) z := by
    exact (Complex.hasDerivAt_exp (I * (L : ℂ) * z)).comp z (by
      simpa using (hasDerivAt_id z).const_mul (I * (L : ℂ)))
  have hC : HasDerivAt (test a c L)
      ((2 : ℂ) * Complex.cos p * (-Complex.sin p * (k : ℂ)) * e +
        Complex.cos p ^ 2 * (e * (I * (L : ℂ)))) z := by
    have hf : test a c L = (fun t : ℂ => Complex.cos (angle a c t)) ^ 2 *
        (fun t : ℂ => Complex.exp (I*(L:ℂ)*t)) := funext (test_eq a c L)
    rw [hf]
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, p, e]
      using (hA.pow 2).mul hB
  rw [hC.deriv]
  have he : ‖e‖ ≤ Real.exp (|L| * |z.im|) := by
    rw [show e = Complex.exp (I * (L : ℂ) * z) from rfl, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp [Complex.mul_re, Complex.mul_im]
    exact (neg_le_abs (L * z.im)).trans (by rw [abs_mul])
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, one_mul, norm_pow,
    norm_ofNat, Real.norm_eq_abs, abs_of_nonneg hk.1]
  calc
    2 * ‖Complex.cos p‖ * (‖Complex.sin p‖ * k) * ‖e‖ +
        ‖Complex.cos p‖ ^ 2 * (‖e‖ * |L|)
      ≤ 2 * 3 * (3 * 1) * Real.exp (|L| * |z.im|) +
        3 ^ 2 * (Real.exp (|L| * |z.im|) * |L|) := by
          have ⟨hcos, hsin⟩ := hcs
          have hscale := hk.2
          gcongr
    _ = _ := by ring

private theorem exp_buf {q L : ℝ} (hq : 100 ≤ q) (hL : |L| ≤ 3*q^16)
    {y : ℝ} (hy : |y| ≤ 1/10000) :
    (18 + 9*|L|) * Real.exp (|L| * |y|) ≤ Real.exp (q^16/100) := by
  have hq0 : 0 ≤ q := by linarith
  have hq16 : (10^9:ℝ) ≤ q^16 := calc
    _ ≤ (100:ℝ)^16 := by norm_num
    _ ≤ _ := by gcongr
  have hexp := Real.quadratic_le_exp_of_nonneg
    (show (0:ℝ) ≤ q^16/200 by positivity)
  have hpoly : 18 + 9*|L| ≤ Real.exp (q^16/200) := by
    refine (show 18+9*|L| ≤ 18+27*q^16 by linarith).trans ?_
    refine le_trans ?_ hexp
    have hprod := mul_nonneg (show 0 ≤ q^16 - 10^9 by linarith) (pow_nonneg hq0 16)
    nlinarith
  calc
    _ ≤ Real.exp (q^16/200)*Real.exp (q^16/200) := by
      refine mul_le_mul hpoly (Real.exp_le_exp.mpr ?_) (by positivity) (by positivity)
      calc
        |L| * |y| ≤ (3*q^16)*(1/10000) :=
          mul_le_mul hL hy (abs_nonneg _) (by positivity)
        _ ≤ q^16/200 := by nlinarith
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

private theorem cos_shift {v : ℝ} (u : ℝ) (hv : |v| ≤ 1) :
    ‖Complex.cos ((u : ℂ)+(v : ℂ)*I) - Complex.cos (u : ℂ)‖ ≤ 2*|v| := by
  have hh : ∀ t : ℝ, |t| ≤ 1 → ‖Complex.exp (t : ℂ)-1‖ ≤ 2*|t| := by
    intro t ht
    simpa [Complex.norm_real] using
      (Complex.norm_exp_sub_one_le (x := (t : ℂ)) (by simpa [Complex.norm_real] using ht))
  have e₁ : (((u : ℂ)+(v : ℂ)*I)*I) = (u : ℂ)*I + (-v : ℝ) := by
    rw [Complex.ofReal_neg, add_mul, mul_assoc, Complex.I_mul_I]
    ring
  have e₂ : (-((u : ℂ)+(v : ℂ)*I)*I) = (-(u : ℂ))*I + (v : ℝ) := by
    rw [neg_mul, add_mul, mul_assoc, Complex.I_mul_I]
    ring
  rw [Complex.cos, Complex.cos, e₁, e₂, Complex.exp_add, Complex.exp_add]
  have he : ∀ (a b d f : ℂ), (a*d+b*f)/2 - (a+b)/2 =
      (a*(d-1)+b*(f-1))/2 := by intros; ring
  rw [he, norm_div]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_mul, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_exp_ofReal_mul_I]
  norm_num
  have hhneg := hh (-v) (by simpa using hv)
  rw [Complex.ofReal_neg, abs_neg] at hhneg
  linarith [hh v hv, hhneg]

private theorem angle_shift {a c : ℝ} (ha : 4 ≤ a) (z : ℂ) (hz : |z.im| ≤ 1) :
    ‖Complex.cos (angle a c z)^2 - ((Real.cos (Real.pi*(z.re-c)/(2*a)))^2:ℝ)‖
      ≤ 8*|z.im| := by
  let k := Real.pi/(2*a)
  let u := Real.pi*(z.re-c)/(2*a)
  let v := k*z.im
  have hk : 0 ≤ k ∧ k ≤ 1 := scale_bounds ha
  have hv : |v| ≤ |z.im| := by
    rw [show v = k*z.im from rfl, abs_mul, abs_of_nonneg hk.1]
    simpa using mul_le_mul_of_nonneg_right hk.2 (abs_nonneg z.im)
  have hap : 0 < a := by linarith
  have harg : angle a c z = (u : ℂ) + (v : ℂ)*I := by
    apply Complex.ext <;> simp only [angle, u, v, k, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero,
      zero_add, mul_one]
    ring
  have hd : ‖Complex.cos (angle a c z) - Complex.cos (u:ℂ)‖ ≤ 2*|z.im| := by
    rw [harg]
    exact (cos_shift u (hv.trans hz)).trans (by gcongr)
  have hc₁ : ‖Complex.cos (angle a c z)‖ ≤ 3 :=
    (cos_sin_norm _ (by rw [angle_im]; exact hv.trans hz)).1
  have hc₂ : ‖Complex.cos (u:ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_cos, Complex.norm_real]
    exact Real.abs_cos_le_one _
  rw [show (((Real.cos (Real.pi*(z.re-c)/(2*a)))^2:ℝ) : ℂ) =
      Complex.cos (u:ℂ)^2 by rw [Complex.ofReal_pow, Complex.ofReal_cos]]
  rw [show ∀ x y : ℂ, x^2-y^2=(x-y)*(x+y) by intros; ring, norm_mul]
  calc
    _ ≤ (2*|z.im|) * (3+1) :=
      mul_le_mul hd ((norm_add_le _ _).trans (add_le_add hc₁ hc₂))
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem smooth_eq (a c L : ℝ) (z : ℂ) :
    smooth a c L z = Complex.exp (I * ((L*z.re:ℝ):ℂ)) *
      (Complex.cos (angle a c z)^2 * (Real.exp (-L*z.im):ℂ) +
        Complex.cos (angle a c (conj z))^2 * (Real.exp (L*z.im):ℂ)) / 2 := by
  have hexp (t : ℂ) : I * (L : ℂ) * t =
      I * ((L*t.re:ℝ):ℂ) + ((-L*t.im:ℝ):ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hstar : conj (I * ((-L:ℝ) : ℂ) * z) = I * (L : ℂ) * conj z := by
    simp
  unfold smooth
  simp only [test_eq]
  change (_ + conj _) / 2 = _
  simp only [map_mul, map_pow, ← Complex.cos_conj, angle_conj, ← Complex.exp_conj,
    hstar, hexp z, hexp (conj z), Complex.conj_re, Complex.conj_im]
  rw [Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp]
  simp only [show -L * -z.im = L * z.im by ring]
  ring

private theorem small_window {t : ℝ} (ht : |t| ≤ 1/2) : h t = Real.cosh t := by
  have hm : max 0 (2*|t|-1) = 0 := max_eq_left (by linarith)
  simp [h, hm, g]

private theorem horizontal_zero {a c L : ℝ} (ha : 4 ≤ a) {z : ℂ}
    (hz : a < |z.re-c|) : w a c L z = 0 := by
  have ha' : 0 < a := by linarith
  have hd : ¬ |(z.re-c)/a| ≤ 1 := by
    rw [abs_div, abs_of_pos ha', div_le_iff₀ ha']
    simpa using not_le.mpr hz
  simp [w, g, hd]

private theorem edge_cos {a c r C : ℝ} (ha : 4 ≤ a) (_hC : 0 ≤ C)
    (h₀ : a < |r-c|) (h₁ : |r-c| ≤ a+C) :
    |Real.cos (Real.pi*(r-c)/(2*a))| ≤ C := by
  let k := Real.pi/(2*a)
  have hk := scale_bounds ha
  have hkap : k*a = Real.pi/2 := by
    dsimp [k]
    have ha' : a ≠ 0 := by linarith
    field_simp
  have htrig : |Real.cos (Real.pi*(r-c)/(2*a))| = |Real.sin (k*(|r-c|-a))| := by
    rw [show Real.pi*(r-c)/(2*a) = k*(r-c) by dsimp [k]; ring]
    rw [← Real.cos_abs, abs_mul, abs_of_nonneg hk.1]
    rw [show k*|r-c| = k*(|r-c|-a)+Real.pi/2 by linarith,
      Real.cos_add_pi_div_two, abs_neg]
  rw [htrig]
  refine Real.abs_sin_le_abs.trans ?_
  rw [abs_mul, abs_of_nonneg hk.1, abs_of_nonneg (by linarith : 0 ≤ |r-c|-a)]
  exact (mul_le_mul_of_nonneg_right hk.2 (by linarith)).trans (by linarith)

set_option maxHeartbeats 700000 in
private theorem weight_error {a c L Y C : ℝ} (ha : 4 ≤ a) {z : ℂ}
    (hY : |z.im| ≤ Y) (hY₁ : Y ≤ 1) (hVert : |L*z.im| ≤ 1/2)
    (hCap : |z.re-c| ≤ a+C) (hC : 0 ≤ C) :
    ‖w a c L z - smooth a c L z‖ ≤ 24*Y+3*C^2 := by
  let u := Real.pi*(z.re-c)/(2*a)
  let p := Complex.exp (I*((L*z.re:ℝ):ℂ))
  let y := L*z.im
  let W := ((Real.cos u)^2 * Real.cosh y : ℝ)
  have hp : ‖p‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hy₀ : Real.exp y ≤ 3 :=
    (Real.exp_le_exp.mpr ((le_abs_self y).trans (hVert.trans (by norm_num)))).trans
      Real.exp_one_lt_three.le
  have hy₁ : Real.exp (-y) ≤ 3 :=
    (Real.exp_le_exp.mpr ((neg_le_abs y).trans (hVert.trans (by norm_num)))).trans
      Real.exp_one_lt_three.le
  have hcosh : 0 ≤ Real.cosh y ∧ Real.cosh y ≤ 3 := by
    exact ⟨(Real.cosh_pos _).le, by rw [Real.cosh_eq]; linarith⟩
  have hYn : 0 ≤ Y := (abs_nonneg _).trans hY
  have hs₁ := angle_shift (c := c) ha z (hY.trans hY₁)
  have hs₂ := angle_shift (c := c) ha (conj z) (by simpa using hY.trans hY₁)
  simp only [Complex.conj_re, Complex.conj_im, abs_neg] at hs₂
  have hs : ‖(W:ℂ)*p - smooth a c L z‖ ≤ 24*Y := by
    rw [smooth_eq]
    have heq : (W:ℂ)*p -
        Complex.exp (I * ((L*z.re:ℝ):ℂ)) *
          (Complex.cos (angle a c z)^2 * (Real.exp (-L*z.im):ℂ) +
            Complex.cos (angle a c (conj z))^2 * (Real.exp (L*z.im):ℂ)) / 2 =
        -(p * ((Complex.cos (angle a c z)^2 - ((Real.cos u)^2:ℝ)) * (Real.exp (-y):ℂ) +
           (Complex.cos (angle a c (conj z))^2 - ((Real.cos u)^2:ℝ)) * (Real.exp y:ℂ)) / 2) := by
      have hp' : Complex.exp (I * ((L*z.re:ℝ):ℂ)) = p := rfl
      have hy' : L*z.im = y := rfl
      rw [hp', show -L*z.im = -y by dsimp [y]; ring, hy']
      have hW : (W:ℂ) = ((Real.cos u)^2:ℝ) *
          ((Real.exp y:ℂ) + (Real.exp (-y):ℂ))/2 := by
        dsimp only [W]
        rw [Real.cosh_eq]
        push_cast
        ring
      rw [hW]
      ring
    rw [heq, norm_neg, norm_div, norm_mul, hp, one_mul]
    rw [show ‖(2:ℂ)‖ = 2 by norm_num]
    have hE (r : ℝ) : ‖(Real.exp r:ℂ)‖ = Real.exp r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hj₁ : ‖(Complex.cos (angle a c z)^2 - ((Real.cos u)^2:ℝ)) *
        (Real.exp (-y):ℂ)‖ ≤ (8*Y)*3 := by
      rw [norm_mul, hE]
      exact mul_le_mul (hs₁.trans (by gcongr)) hy₁ (Real.exp_pos _).le (by positivity)
    have hj₂ : ‖(Complex.cos (angle a c (conj z))^2 - ((Real.cos u)^2:ℝ)) *
        (Real.exp y:ℂ)‖ ≤ (8*Y)*3 := by
      rw [norm_mul, hE]
      exact mul_le_mul (hs₂.trans (by gcongr)) hy₀ (Real.exp_pos _).le (by positivity)
    linarith [norm_add_le
      ((Complex.cos (angle a c z)^2 - ((Real.cos u)^2:ℝ)) * (Real.exp (-y):ℂ))
      ((Complex.cos (angle a c (conj z))^2 - ((Real.cos u)^2:ℝ)) * (Real.exp y:ℂ))]
  have hw : ‖w a c L z - (W:ℂ)*p‖ ≤ 3*C^2 := by
    by_cases hL : |z.re-c| ≤ a
    · have ha' : 0 < a := by linarith
      have hg : |(z.re-c)/a| ≤ 1 := by
        rw [abs_div, abs_of_pos ha', div_le_iff₀ ha', one_mul]
        exact hL
      have hm : Real.pi * ((z.re - c) / a) / 2 = u := by dsimp [u]; ring
      have he : w a c L z = (W:ℂ)*p := by
        unfold w
        rw [small_window hVert, show g ((z.re-c)/a) = (Real.cos u)^2 by simp [g, hg, hm]]
      rw [he, sub_self, norm_zero]
      positivity
    · rw [horizontal_zero ha (lt_of_not_ge hL), zero_sub, norm_neg, norm_mul, hp, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hcosh.1)]
      have hb := edge_cos ha hC (lt_of_not_ge hL) hCap
      have hsq : (Real.cos u)^2 ≤ C^2 := by
        rw [← sq_abs (Real.cos u)]
        gcongr
      calc
        _ ≤ C^2*3 := mul_le_mul hsq hcosh.2 hcosh.1 (sq_nonneg _)
        _ = _ := by ring
  calc
    _ = ‖(w a c L z - (W:ℂ)*p) + ((W:ℂ)*p - smooth a c L z)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

theorem weight_bounds :
    ∀ᶠ q : ℝ in atTop, ∀ a c L : ℝ, 4 ≤ a → a ≤ 6 → q^16 ≤ L → L ≤ 3*q^16 →
      ∀ z : ℂ,
        (|z.im| ≤ 1/10000 → ‖deriv (test a c L) z‖ ≤ Real.exp (q^16/100) ∧
          ‖deriv (test a c (-L)) z‖ ≤ Real.exp (q^16/100)) ∧
        (|z.im| ≤ 1/q^22 → |z.re-c| ≤ a + 1/q^4 →
          ‖w a c L z - smooth a c L z‖ ≤ 1000/q^8) ∧
        (|z.re-c| > a → w a c L z = 0) := by
  filter_upwards [eventually_ge_atTop (100:ℝ)] with q hq
  intro a c L ha _ hL hL' z
  have hq₀ : 0 < q := by linarith
  have hq₁ : 1 ≤ q := by linarith
  have hLf : 0 ≤ L := (pow_nonneg hq₀.le 16).trans hL
  have hLa : |L| ≤ 3*q^16 := by rwa [abs_of_nonneg hLf]
  have hp (k : ℕ) : 1 ≤ q^k := one_le_pow₀ hq₁
  refine ⟨?_, ?_, fun hz => horizontal_zero ha hz⟩
  · intro hz
    have hz' : |z.im| ≤ 1 := hz.trans (by norm_num)
    exact ⟨(test_derivative_norm ha z hz').trans (exp_buf hq hLa hz),
      (test_derivative_norm ha z hz').trans (exp_buf hq (by rwa [abs_neg]) hz)⟩
  · intro hz hw
    have hVert : |L*z.im| ≤ 1/2 := by
      rw [abs_mul]
      calc
        _ ≤ (3*q^16)*(1/q^22) := mul_le_mul hLa hz (abs_nonneg _) (by positivity)
        _ = 3/q^6 := by field_simp
        _ ≤ _ := by
          rw [div_le_iff₀ (pow_pos hq₀ 6)]
          have : (100:ℝ)^6 ≤ q^6 := by gcongr
          norm_num at this
          linarith
    have hY₁ : 1/q^22 ≤ 1 := (div_le_iff₀ (pow_pos hq₀ 22)).2 (by simpa using hp 22)
    refine (weight_error ha hz hY₁ hVert hw (by positivity)).trans ?_
    have hpow : q^8 ≤ q^22 := by
      simpa using pow_le_pow_right₀ hq₁ (show 8 ≤ 22 by norm_num)
    have hinv : 1/q^22 ≤ 1/q^8 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hq₀ 8) hpow
    calc
      _ ≤ 24*(1/q^8)+3*(1/q^4)^2 := by gcongr
      _ = 27/q^8 := by ring
      _ ≤ _ := by gcongr; norm_num

end Mesh24
