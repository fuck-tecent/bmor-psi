import Mathlib

/-
L-goldbach-alpoge-route-ratios-sqrt-concentrated-zero-height-interval-stability.

The phase difference is bounded by u |gamma - gamma0|
(Real.norm_exp_I_mul_ofReal_sub_one_le), the factor x^p exp(-84 x) by its maximum
(p/(84 e))^p on the positive half-line, and the first absolute moment of the anchor
difference is 1/eta^2 - 4/25 (Real.integral_rpow_mul_exp_neg_mul_Ioi).
Only Mathlib is used.
-/

namespace Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroHeightIntervalStabilityAux

open MeasureTheory Set

theorem moment1 {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-a * u)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), u * Real.exp (-a * u) = 1 / a ^ 2 := by
  have key := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := a) (by norm_num) ha
  have hc : ∀ u ∈ Ioi (0 : ℝ),
      u ^ ((2 : ℝ) - 1) * Real.exp (-(a * u)) = u * Real.exp (-a * u) := by
    intro u _
    have e : (2 : ℝ) - 1 = 1 := by norm_num
    rw [e, Real.rpow_one, neg_mul]
  have hval : ∫ u in Ioi (0 : ℝ), u * Real.exp (-a * u) = 1 / a ^ 2 := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hc, key, Real.Gamma_two, mul_one,
      Real.rpow_two, one_div, one_div, inv_pow]
  refine ⟨?_, hval⟩
  by_contra hni
  have h0 := integral_undef hni
  rw [hval] at h0
  have hpos : (0 : ℝ) < 1 / a ^ 2 := by positivity
  linarith

theorem peak {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    x ^ p * Real.exp (-(84 * x)) ≤ (p / (84 * Real.exp 1)) ^ p := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h1 : 84 * x / p ≤ Real.exp (84 * x / p) / Real.exp 1 := by
    rw [← Real.exp_sub]
    have h := Real.add_one_le_exp (84 * x / p - 1)
    linarith
  have h0 : x ≤ p / (84 * Real.exp 1) * Real.exp (84 * x / p) := by
    calc x = p / 84 * (84 * x / p) := by field_simp
      _ ≤ p / 84 * (Real.exp (84 * x / p) / Real.exp 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = p / (84 * Real.exp 1) * Real.exp (84 * x / p) := by field_simp
  have h2 : x ^ p ≤ (p / (84 * Real.exp 1) * Real.exp (84 * x / p)) ^ p :=
    Real.rpow_le_rpow hx.le h0 hp.le
  have h3 : (p / (84 * Real.exp 1) * Real.exp (84 * x / p)) ^ p =
      (p / (84 * Real.exp 1)) ^ p * Real.exp (84 * x) := by
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
      div_mul_cancel₀ _ hp.ne']
  rw [h3] at h2
  have h4 : Real.exp (84 * x) * Real.exp (-(84 * x)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc x ^ p * Real.exp (-(84 * x))
      ≤ (p / (84 * Real.exp 1)) ^ p * Real.exp (84 * x) * Real.exp (-(84 * x)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (p / (84 * Real.exp 1)) ^ p := by rw [mul_assoc, h4, mul_one]

theorem norm_f_le (N : ℕ) (hN : 2 ≤ N) (η θ p : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 16)
    (hp : 0 < p) (u : ℝ) (hu : 0 < u) :
    ‖(((Real.exp (-η*u)-Real.exp (-(5/2)*u))*(Real.exp u/(N : ℝ))^p : ℝ) : ℂ)*
      Complex.exp (-((84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*((Real.exp u/(N : ℝ) : ℝ) : ℂ))‖ ≤
      (p / (84 * Real.exp 1)) ^ p * (Real.exp (-η * u) - Real.exp (-(5 / 2) * u)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by omega
    exact_mod_cast this
  have hx : 0 < Real.exp u / (N : ℝ) := div_pos (Real.exp_pos u) hNpos
  have hD : 0 ≤ Real.exp (-η * u) - Real.exp (-(5 / 2) * u) := by
    have h1 : η * u ≤ 5 / 2 * u := mul_le_mul_of_nonneg_right (by linarith) hu.le
    have h2 : Real.exp (-(5 / 2) * u) ≤ Real.exp (-η * u) :=
      Real.exp_le_exp.mpr (by linarith)
    linarith
  generalize Real.exp u / (N : ℝ) = x at hx ⊢
  generalize Real.exp (-η * u) - Real.exp (-(5 / 2) * u) = D at hD ⊢
  have hcx : -((84 : ℂ) - 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I) * (x : ℂ) =
      ((-(84 * x) : ℝ) : ℂ) + ((2 * Real.pi * θ * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hD (Real.rpow_nonneg hx.le p)),
    Complex.norm_exp, hcx, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul,
    Complex.I_re, mul_zero, add_zero]
  calc D * x ^ p * Real.exp (-(84 * x)) = D * (x ^ p * Real.exp (-(84 * x))) := by ring
    _ ≤ D * (p / (84 * Real.exp 1)) ^ p := mul_le_mul_of_nonneg_left (peak hx hp) hD
    _ = (p / (84 * Real.exp 1)) ^ p * D := by ring

theorem meas_f (N : ℕ) (η θ p : ℝ) :
    Measurable (fun u : ℝ => (((Real.exp (-η*u)-Real.exp (-(5/2)*u))*(Real.exp u/(N : ℝ))^p : ℝ) : ℂ)*
      Complex.exp (-((84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*((Real.exp u/(N : ℝ) : ℝ) : ℂ))) := by
  fun_prop

theorem abstract_bound (F : ℝ → ℂ) (B η : ℝ) (hB : 0 ≤ B) (hη : 0 < η)
    (hFm : AEStronglyMeasurable F (volume.restrict (Ioi 0)))
    (hF : ∀ u : ℝ, 0 < u → ‖F u‖ ≤ B * (Real.exp (-η * u) - Real.exp (-(5 / 2) * u)))
    (γ γ₀ : ℝ) :
    ‖(∫ u in Ioi (0 : ℝ), F u * Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I)) -
        ∫ u in Ioi (0 : ℝ), F u * Complex.exp (((γ₀ * u : ℝ) : ℂ) * Complex.I)‖ ≤
      B * (1 / η ^ 2 - 4 / 25) * |γ - γ₀| := by
  have hint : ∀ c : ℝ, IntegrableOn
      (fun u : ℝ => F u * Complex.exp (((c * u : ℝ) : ℂ) * Complex.I)) (Ioi 0) := by
    intro c
    have hcont : Continuous (fun u : ℝ => Complex.exp (((c * u : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)
    refine Integrable.mono' ((integrableOn_exp_mul_Ioi (a := -η) (by linarith) 0).const_mul B)
      (hFm.mul hcont.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    refine (hF u hu).trans (mul_le_mul_of_nonneg_left ?_ hB)
    have := (Real.exp_pos (-(5 / 2) * u)).le
    linarith
  rw [← integral_sub (hint γ) (hint γ₀)]
  obtain ⟨i1, v1⟩ := moment1 hη
  obtain ⟨i2, v2⟩ := moment1 (a := 5 / 2) (by norm_num)
  have hgint : IntegrableOn (fun u : ℝ => B * |γ - γ₀| *
      (u * Real.exp (-η * u) - u * Real.exp (-(5 / 2) * u))) (Ioi 0) :=
    (i1.sub i2).const_mul (B * |γ - γ₀|)
  have hgval : ∫ u in Ioi (0 : ℝ), B * |γ - γ₀| *
      (u * Real.exp (-η * u) - u * Real.exp (-(5 / 2) * u)) =
      B * (1 / η ^ 2 - 4 / 25) * |γ - γ₀| := by
    rw [integral_const_mul, integral_sub i1 i2, v1, v2]
    norm_num
    ring
  refine (norm_integral_le_of_norm_le hgint ?_).trans (le_of_eq hgval)
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun u hu => ?_)
  have hu' : 0 < u := hu
  have hph : Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((γ₀ * u : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((γ₀ * u : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((γ * u - γ₀ * u : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hphn : ‖Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((γ₀ * u : ℝ) : ℂ) * Complex.I)‖ ≤ |γ - γ₀| * u := by
    rw [hph, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_pos hu']
  have hD : 0 ≤ B * (Real.exp (-η * u) - Real.exp (-(5 / 2) * u)) :=
    (norm_nonneg _).trans (hF u hu')
  rw [← mul_sub, norm_mul]
  calc ‖F u‖ * ‖Complex.exp (((γ * u : ℝ) : ℂ) * Complex.I) -
        Complex.exp (((γ₀ * u : ℝ) : ℂ) * Complex.I)‖
      ≤ B * (Real.exp (-η * u) - Real.exp (-(5 / 2) * u)) * (|γ - γ₀| * u) :=
        mul_le_mul (hF u hu') hphn (norm_nonneg _) hD
    _ = B * |γ - γ₀| * (u * Real.exp (-η * u) - u * Real.exp (-(5 / 2) * u)) := by ring

theorem main (N n : ℕ) (η θ p : ℝ) (hN : 2 ≤ N) (hη : 0 < η) (hη' : η ≤ 1 / 16) (hp : 0 < p)
    (height center : Fin n → ℝ) (mult : Fin n → ℕ) :
    ‖∑ i, (mult i : ℂ) *
        ((∫ u : ℝ in Ioi (0 : ℝ), ((((Real.exp (-η*u)-Real.exp (-(5/2)*u))*(Real.exp u/(N : ℝ))^p : ℝ) : ℂ)*
      Complex.exp (-((84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*((Real.exp u/(N : ℝ) : ℝ) : ℂ))) *
            Complex.exp (((height i * u : ℝ) : ℂ) * Complex.I)) -
          ∫ u : ℝ in Ioi (0 : ℝ), ((((Real.exp (-η*u)-Real.exp (-(5/2)*u))*(Real.exp u/(N : ℝ))^p : ℝ) : ℂ)*
      Complex.exp (-((84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*((Real.exp u/(N : ℝ) : ℝ) : ℂ))) *
            Complex.exp (((center i * u : ℝ) : ℂ) * Complex.I))‖ ≤
      (p / (84 * Real.exp 1)) ^ p * (1 / η ^ 2 - (4 / 25 : ℝ)) *
        ∑ i, (mult i : ℝ) * |height i - center i| := by
  have hB : 0 ≤ (p / (84 * Real.exp 1)) ^ p := Real.rpow_nonneg (by positivity) p
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_natCast]
  have h := abstract_bound (fun u : ℝ => (((Real.exp (-η*u)-Real.exp (-(5/2)*u))*(Real.exp u/(N : ℝ))^p : ℝ) : ℂ)*
      Complex.exp (-((84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*((Real.exp u/(N : ℝ) : ℝ) : ℂ))) ((p / (84 * Real.exp 1)) ^ p) η hB hη
    (meas_f N η θ p).aestronglyMeasurable
    (fun u hu => norm_f_le N hN η θ p hη hη' hp u hu) (height i) (center i)
  calc (mult i : ℝ) * _ ≤ (mult i : ℝ) *
        ((p / (84 * Real.exp 1)) ^ p * (1 / η ^ 2 - 4 / 25) * |height i - center i|) :=
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = (p / (84 * Real.exp 1)) ^ p * (1 / η ^ 2 - (4 / 25 : ℝ)) *
        ((mult i : ℝ) * |height i - center i|) := by ring

end Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroHeightIntervalStabilityAux

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroHeightIntervalStability : (by
  classical
  exact
    ∀ (N j n : ℕ) (η θ : ℝ), 2 ≤ N → 0 < η → η ≤ 1/16 →
      ∀ (height center : Fin n → ℝ) (mult : Fin n → ℕ),
        let p : ℝ := 1+η+(j : ℝ)
        let f := fun u : ℝ =>
          let x := Real.exp u/(N : ℝ)
          let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
          (((Real.exp (-η*u)-Real.exp (-(5/2)*u))*x^p : ℝ) : ℂ)*
            Complex.exp (-rate*(x : ℂ))
        let J := fun γ : ℝ =>
          ∫ u : ℝ in Set.Ioi (0 : ℝ), f u*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
        ‖∑ i, (mult i : ℂ)*(J (height i)-J (center i))‖ ≤
          (p/(84*Real.exp 1))^p*(1/η^2-(4/25 : ℝ))*
            ∑ i, (mult i : ℝ)*|height i-center i|) := by
  intro N j n η θ hN hη hη' height center mult p f J
  have hp : (0 : ℝ) < 1 + η + (j : ℝ) := by
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  exact Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedZeroHeightIntervalStabilityAux.main
    N n η θ (1 + η + (j : ℝ)) hN hη hη' hp height center mult
