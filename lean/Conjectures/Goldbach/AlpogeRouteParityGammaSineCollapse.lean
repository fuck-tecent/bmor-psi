import Mathlib

/-! Combine the two parity Gamma factors using duplication and reflection, then apply the zeta functional equation. -/

open Complex

namespace GoldbachGammaSine

private theorem sine_ne_zero {a : ℂ} (h₀ : 0 < a.re) (h₁ : a.re < Real.pi) :
    sin a ≠ 0 := by
  rw [Complex.sin_ne_zero_iff]
  intro k hk
  have he := congrArg re hk
  simp [mul_re] at he
  have hp : (0 : ℝ) < (k : ℝ) := by
    by_contra hh
    have hq := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hh) Real.pi_pos.le
    linarith
  have hp' : 0 < k := by exact_mod_cast hp
  have hh : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  linarith [mul_le_mul_of_nonneg_right hh Real.pi_pos.le]

private noncomputable def S : ℂ := (Real.sqrt Real.pi : ℂ)

private theorem S_sq : S * S = (Real.pi : ℂ) := by
  unfold S
  exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le

private theorem S_ne : S ≠ 0 := by
  unfold S
  exact ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'

private noncomputable def scale (b a : ℂ) : ℂ :=
  b^(1/2-a) * (2 : ℂ)^a * S

private noncomputable def factor (b : ℂ) (e : ℕ) (a : ℂ) : ℂ :=
  b^(1/2-a) * Gamma ((1-a+(e : ℂ))/2) / Gamma ((a+(e : ℂ))/2)

private theorem gamma_split {a : ℂ} :
    Gamma a = Gamma (a/2) * Gamma ((a+1)/2) / ((2 : ℂ)^(1-a) * S) := by
  have hd := Gamma_mul_Gamma_add_half (a/2)
  rw [show a/2+1/2=(a+1)/2 by ring,show (2 : ℂ)*(a/2)=a by ring] at hd
  apply (eq_div_iff (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)) S_ne)).mpr
  unfold S
  rw [← mul_assoc]
  exact hd.symm

private theorem scale_recombine (b a u : ℂ) :
    b^(1/2-a) * (Real.pi : ℂ) * (2*u) / ((2 : ℂ)^(1-a)*S) = scale b a * u := by
  have h2 : (2 : ℂ)^(1-a) * (2 : ℂ)^a = 2 := by
    rw [← cpow_add _ _ two_ne_zero,show 1-a+a=1 by ring,cpow_one]
  apply (div_eq_iff (mul_ne_zero (cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)) S_ne)).mpr
  rw [← S_sq, scale]
  calc
    _ = b^(1/2-a) * S * S * 2 * u := by ring
    _ = b^(1/2-a) * S * S * ((2 : ℂ)^(1-a) * (2 : ℂ)^a) * u := by rw [h2]
    _ = _ := by ring

private theorem half_re (a : ℂ) : ((Real.pi : ℂ)*a/2).re = Real.pi*a.re/2 := by
  simp only [div_ofNat_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero]

private theorem sin_double_half (a : ℂ) :
    sin (Real.pi*a) = 2 * sin (Real.pi*a/2) * cos (Real.pi*a/2) := by
  calc
    _ = sin (2*((Real.pi : ℂ)*a/2)) := congrArg sin (by ring)
    _ = _ := sin_two_mul _

private theorem pullGamma {x y c r v w : ℂ} (hc : c ≠ 0) :
    (x*y/c)*(c*r/v)*w = x*(y*r)*w/v := by
  calc
    _ = x*(y*r)*w*v⁻¹*(c*c⁻¹) := by simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [mul_inv_cancel₀ hc,mul_one,div_eq_mul_inv]

private theorem pullTrig {x p u c v : ℂ} (hc : c ≠ 0) :
    x*(p/c)*(2*u*c)/v = x*p*(2*u)/v := by
  calc
    _ = x*p*(2*u)*v⁻¹*(c*c⁻¹) := by simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [mul_inv_cancel₀ hc,mul_one,div_eq_mul_inv]

private theorem factor_even (b : ℂ) {a : ℂ} (h₀ : 0 < a.re) (h₁ : a.re < 1) :
    factor b 0 a * Gamma a * sin (Real.pi * a) = scale b a * sin (Real.pi * a/2) := by
  have hΓ : Gamma (a/2) ≠ 0 := Gamma_ne_zero_of_re_pos (by rw [div_ofNat_re]; positivity)
  have hp₀ := mul_pos Real.pi_pos h₀
  have hp₁ := mul_lt_mul_of_pos_left h₁ Real.pi_pos
  have hcos : cos (Real.pi * a/2) ≠ 0 := by
    have hh : sin ((Real.pi : ℂ)/2+(Real.pi : ℂ)*a/2) ≠ 0 := by
      apply sine_ne_zero
      · rw [add_re, half_re, div_ofNat_re, ofReal_re]
        linarith only [Real.pi_pos, hp₀]
      · rw [add_re, half_re, div_ofNat_re, ofReal_re]
        linarith only [hp₁]
    simpa [sin_add] using hh
  have href :
      Gamma ((1-a)/2) * Gamma ((a+1)/2) = (Real.pi : ℂ) / cos (Real.pi*a/2) := by
    rw [show (1-a)/2=1-(a+1)/2 by ring,mul_comm,Gamma_mul_Gamma_one_sub,
      show (Real.pi : ℂ)*((a+1)/2)=(Real.pi : ℂ)/2+(Real.pi : ℂ)*a/2 by ring,sin_add]
    simp
  unfold factor
  simp only [Nat.cast_zero,add_zero]
  rw [gamma_split (a := a),sin_double_half]
  calc
    _ = b^(1/2-a) * (Gamma ((1-a)/2)*Gamma ((a+1)/2)) *
        (2 * sin (Real.pi*a/2) * cos (Real.pi*a/2)) / ((2 : ℂ)^(1-a)*S) := pullGamma hΓ
    _ = b^(1/2-a) * (Real.pi : ℂ) * (2*sin (Real.pi*a/2)) / ((2 : ℂ)^(1-a)*S) := by
      rw [href]
      exact pullTrig hcos
    _ = _ := scale_recombine b a _

private theorem factor_odd (b : ℂ) {a : ℂ} (h₀ : 0 < a.re) (h₁ : a.re < 1) :
    factor b 1 a * Gamma a * sin (Real.pi * a) = scale b a * cos (Real.pi * a/2) := by
  have hΓ : Gamma ((a+1)/2) ≠ 0 :=
    Gamma_ne_zero_of_re_pos (by rw [div_ofNat_re,add_re,one_re]; positivity)
  have hp₁ := mul_lt_mul_of_pos_left h₁ Real.pi_pos
  have hsin : sin (Real.pi * a/2) ≠ 0 := by
    apply sine_ne_zero
    · rw [half_re]; positivity
    · rw [half_re]; linarith only [Real.pi_pos,hp₁]
  have href :
      Gamma ((1-a+1)/2) * Gamma (a/2) = (Real.pi : ℂ) / sin (Real.pi*a/2) := by
    rw [show (1-a+1)/2=1-a/2 by ring,mul_comm,Gamma_mul_Gamma_one_sub,
      show (Real.pi : ℂ)*(a/2)=Real.pi*a/2 by ring]
  unfold factor
  simp only [Nat.cast_one]
  rw [gamma_split (a := a),sin_double_half]
  calc
    _ = b^(1/2-a) * (Gamma ((1-a+1)/2)*Gamma (a/2)) *
        (2 * sin (Real.pi*a/2) * cos (Real.pi*a/2)) / ((2 : ℂ)^(1-a)*S) := by
      rw [mul_comm (Gamma (a/2)) (Gamma ((a+1)/2))]
      exact pullGamma hΓ
    _ = b^(1/2-a) * (Real.pi : ℂ) * (2*cos (Real.pi*a/2)) / ((2 : ℂ)^(1-a)*S) := by
      rw [href,mul_right_comm (2 : ℂ) (sin (Real.pi*a/2)) (cos (Real.pi*a/2))]
      exact pullTrig hsin
    _ = _ := scale_recombine b a _

private theorem trig_combine (s t : ℂ) :
    cos (Real.pi*s/2-Real.pi*t/2) * cos (Real.pi*(s+t-1)/2) =
    (sin (Real.pi*s) + sin (Real.pi*t))/2 := by
  let x : ℂ := Real.pi*s/2
  let y : ℂ := Real.pi*t/2
  have h : (Real.pi : ℂ)*(s+t-1)/2 = -(Real.pi/2-(x+y)) := by dsimp [x,y]; ring
  rw [h,cos_neg,cos_pi_div_two_sub]
  change cos (x-y)*sin (x+y) = _
  rw [show (Real.pi : ℂ)*s=2*x by dsimp [x]; ring,
    show (Real.pi : ℂ)*t=2*y by dsimp [y]; ring,cos_sub,sin_add,sin_two_mul,sin_two_mul]
  calc
    _ = (sin x^2+cos x^2)*sin y*cos y + (sin y^2+cos y^2)*sin x*cos x := by ring
    _ = _ := by rw [sin_sq_add_cos_sq,sin_sq_add_cos_sq]; ring

private theorem scales (q : ℕ) (hq : 0 < q) (s t : ℂ) :
    scale ((q : ℂ)/Real.pi) s * scale ((q : ℂ)/Real.pi) t *
        (2*(Real.pi : ℂ)) ^ (-(s+t-1)) =
      2 * (q : ℂ) ^ (-(s+t-1)) * (Real.pi : ℂ) := by
  let z := s+t-1
  let b := (q : ℂ)/Real.pi
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
  have hb : b ≠ 0 := div_ne_zero hq' hp
  have hbs : b^(1/2-s)*b^(1/2-t)=b^(-z) := by rw [← cpow_add _ _ hb]; congr 1; dsimp [z]; ring
  have h2 : (2 : ℂ)^s * (2 : ℂ)^t * (2 : ℂ)^(-z) = 2 := by
    rw [← cpow_add _ _ two_ne_zero,← cpow_add _ _ two_ne_zero,
      show s+t+ -z=1 by dsimp [z]; ring,cpow_one]
  have hbq : b^(-z) = (q : ℂ)^(-z)/(Real.pi : ℂ)^(-z) := by
    simpa [b] using div_cpow_ofReal_nonneg (a := (q : ℝ)) (b := Real.pi)
      (Nat.cast_nonneg q) Real.pi_pos.le (-z)
  have h2p : (2*(Real.pi : ℂ))^(-z) = (2 : ℂ)^(-z)*(Real.pi : ℂ)^(-z) := by
    simpa using mul_cpow_ofReal_nonneg (a := 2) (b := Real.pi) (by norm_num) Real.pi_pos.le (-z)
  change scale b s * scale b t * (2*(Real.pi : ℂ))^(-z) = _
  rw [h2p,scale,scale]
  calc
    _ = (b^(1/2-s)*b^(1/2-t)) * ((2 : ℂ)^s*(2 : ℂ)^t*(2 : ℂ)^(-z)) *
        (S*S) * (Real.pi : ℂ)^(-z) := by ring
    _ = _ := by
      rw [hbs,h2,S_sq,hbq]
      have hh : (Real.pi : ℂ)^(-z) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hp)
      field_simp [hh]
      rfl

end GoldbachGammaSine


theorem Conjectures.Goldbach.AlpogeRouteParityGammaSineCollapse : (∀ (q : ℕ) (s t : ℂ), 0 < q →
  0 < s.re → s.re < 1 → 0 < t.re → t.re < 1 →
  let z : ℂ := s+t-1
  0 < z.re →
  let X : ℕ → ℂ → ℂ := fun e a =>
    ((q : ℂ)/(Real.pi : ℂ)) ^ (1/2-a) *
      Complex.Gamma ((1-a+(e : ℂ))/2) / Complex.Gamma ((a+(e : ℂ))/2)
  (X 0 s * X 0 t + X 1 s * X 1 t) / 2 *
     (Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s+t)) *
     riemannZeta (1-z) * riemannZeta (1+z) =
   (q : ℂ) ^ (-z) * (Real.pi : ℂ) *
     (riemannZeta z * riemannZeta (1+z) / z) *
     ((Complex.sin ((Real.pi : ℂ)*s))⁻¹ + (Complex.sin ((Real.pi : ℂ)*t))⁻¹)) := by
  intro q s t hq hs hs' ht ht'
  dsimp only
  intro hz
  let z : ℂ := s+t-1
  let b : ℂ := (q : ℂ)/Real.pi
  let U : ℂ := sin (Real.pi*s)
  let V : ℂ := sin (Real.pi*t)
  let C : ℂ := cos (Real.pi*z/2)
  let Z : ℂ := riemannZeta z * riemannZeta (1+z) / z
  let A : ℂ := (2*(Real.pi : ℂ))^(-z)
  let F := GoldbachGammaSine.factor b
  change ((F 0 s * F 0 t + F 1 s * F 1 t)/2) *
      (Gamma s*Gamma t/Gamma (s+t)) * riemannZeta (1-z) * riemannZeta (1+z) =
    (q : ℂ)^(-z) * (Real.pi : ℂ) * Z * (U⁻¹+V⁻¹)
  have hZ : 0 < z.re := hz
  have hZo : z.re < 1 := by change s.re+t.re-1 < 1; linarith
  have hz0 : z ≠ 0 := by intro h; simp [h] at hZ
  have hz1 : z ≠ 1 := by intro h; simp [h] at hZo
  have hn (n : ℕ) : z ≠ -(n : ℂ) := by
    intro h
    have hnr := congrArg re h
    simp only [neg_re, natCast_re] at hnr
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hΓz : Gamma z ≠ 0 := Gamma_ne_zero_of_re_pos hZ
  have hΓ : Gamma (s+t)=z*Gamma z := by
    rw [show s+t=z+1 by dsimp [z]; ring,Gamma_add_one _ hz0]
  have hζ : riemannZeta (1-z) = 2*A*Gamma z*C*riemannZeta z := riemannZeta_one_sub hn hz1
  have hsin {x : ℂ} (h₀ : 0 < x.re) (h₁ : x.re < 1) : sin (Real.pi*x) ≠ 0 := by
    apply GoldbachGammaSine.sine_ne_zero
    · simpa [mul_re] using mul_pos Real.pi_pos h₀
    · simpa [mul_re] using mul_lt_mul_of_pos_left h₁ Real.pi_pos
  have hU : U ≠ 0 := hsin hs hs'
  have hV : V ≠ 0 := hsin ht ht'
  let G := GoldbachGammaSine.scale b
  let T := cos (Real.pi*s/2-Real.pi*t/2)
  have hpair :
      (F 0 s*Gamma s*U)*(F 0 t*Gamma t*V)+(F 1 s*Gamma s*U)*(F 1 t*Gamma t*V)
        = G s*G t*T := by
    change (GoldbachGammaSine.factor b 0 s * Gamma s * sin (Real.pi*s)) *
        (GoldbachGammaSine.factor b 0 t * Gamma t * sin (Real.pi*t)) +
      (GoldbachGammaSine.factor b 1 s * Gamma s * sin (Real.pi*s)) *
        (GoldbachGammaSine.factor b 1 t * Gamma t * sin (Real.pi*t)) = _
    rw [GoldbachGammaSine.factor_even b hs hs',GoldbachGammaSine.factor_even b ht ht',
      GoldbachGammaSine.factor_odd b hs hs',GoldbachGammaSine.factor_odd b ht ht']
    change _ = G s*G t*cos (Real.pi*s/2-Real.pi*t/2)
    rw [cos_sub]
    dsimp only [G]
    ring
  have hscale : G s*G t*A = 2*(q : ℂ)^(-z)*(Real.pi : ℂ) :=
    GoldbachGammaSine.scales q hq s t
  have htrig : T*C=(U+V)/2 := GoldbachGammaSine.trig_combine s t
  calc
    _ = ((F 0 s*Gamma s*U)*(F 0 t*Gamma t*V)+(F 1 s*Gamma s*U)*(F 1 t*Gamma t*V))
          * A * C * Z / (U*V) := by
      rw [hΓ,hζ]
      dsimp only [Z]
      field_simp [hU,hV,hz0,hΓz]
    _ = (G s*G t*A)*(T*C)*Z/(U*V) := by rw [hpair]; ring
    _ = _ := by
      rw [hscale,htrig]
      field_simp [hU,hV]
      ring

