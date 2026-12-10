import Conjectures.Goldbach.R32S0LeFour.Batch11
import Mathlib

/- Adapted for version 4.36 and regrouped from elliotglazer/ternary-goldbach
   commit 3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b, Apache License 2.0.
   Elliot Glazer and contributors, building on Charlie Reams,
   Copyright 2026 Charlie Reams, and the proof by Harald Helfgott. -/

-- TernaryGoldbach.Statement
noncomputable section
namespace TernaryGoldbach

def IsSumOfThreePrimes (n : ℕ) : Prop :=
  ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

def IsSumOfTwoPrimes (n : ℕ) : Prop :=
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

def Statement : Prop :=
  ∀ n : ℕ, Odd n → 5 < n → IsSumOfThreePrimes n

def BinaryGoldbachUpTo (N : ℕ) : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → n ≤ N → IsSumOfTwoPrimes n

def TernaryGoldbachUpTo (N : ℕ) : Prop :=
  ∀ n : ℕ, Odd n → 5 < n → n ≤ N → IsSumOfThreePrimes n

def TernaryGoldbachFrom (C : ℕ) : Prop :=
  ∀ n : ℕ, Odd n → C ≤ n → IsSumOfThreePrimes n

theorem statement_of_upTo_of_from {C : ℕ} (h₁ : TernaryGoldbachUpTo C)
    (h₂ : TernaryGoldbachFrom C) : Statement := by
  intro n hn h5
  rcases le_or_gt C n with h | h
  · exact h₂ n hn h
  · exact h₁ n hn h5 h.le

def PlattGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    (Odd q → q ≤ 300000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ 1e8 / q → ρ.re = 1 / 2) ∧
    (Even q → q ≤ 400000 → ∀ ρ : ℂ, χ.LFunction ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      |ρ.im| ≤ max (1e8 / q : ℝ) (200 + 7.5e7 / q) → ρ.re = 1 / 2)

def BinaryGoldbachInput : Prop := BinaryGoldbachUpTo (4 * 10 ^ 18)

end TernaryGoldbach
end

-- TernaryGoldbach.Explicit.MellinRotate
noncomputable section
open Complex hiding integral_rpow_mul_exp_neg_mul_rpow
open MeasureTheory Set Filter Topology
open scoped Real

namespace TernaryGoldbach.Explicit

noncomputable def Jr (s : ℂ) (δ θ r : ℝ) : ℂ :=
  (r : ℂ) ^ (s + 1) * cexp (θ * I * (s + 2)) *
    cexp (-(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I))

noncomputable def Dr (s : ℂ) (δ θ r : ℝ) : ℂ :=
  Jr s δ θ r * (I * ((s + 2) - (r : ℂ) ^ 2 * cexp (2 * θ * I) + 2 * π * I * δ * r * cexp (θ * I)))

noncomputable def Pr (s : ℂ) (δ θ r : ℝ) : ℂ :=
  (r : ℂ) ^ (s + 2) * cexp (θ * I * (s + 2)) *
    cexp (-(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I))

theorem re_exponent (δ θ r : ℝ) :
    (-(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I)).re =
      -r ^ 2 * Real.cos (2 * θ) / 2 - 2 * π * δ * r * Real.sin θ := by
  have h1 : cexp (2 * θ * I) = ((Real.cos (2 * θ) : ℝ) : ℂ) + ((Real.sin (2 * θ) : ℝ) : ℂ) * I := by
    rw [show (2 : ℂ) * θ * I = ((2 * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : cexp (θ * I) = ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have e : -(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 + 2 * π * I * δ * r * cexp (θ * I) =
      ((-r ^ 2 * Real.cos (2 * θ) / 2 - 2 * π * δ * r * Real.sin θ : ℝ) : ℂ) +
        ((-r ^ 2 * Real.sin (2 * θ) / 2 + 2 * π * δ * r * Real.cos θ : ℝ) : ℂ) * I := by
    rw [h1, h2]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [e, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

theorem norm_Jr (s : ℂ) (δ θ : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖Jr s δ θ r‖ = r ^ (s.re + 1) *
      Real.exp (-θ * s.im - r ^ 2 * Real.cos (2 * θ) / 2 - 2 * π * δ * r * Real.sin θ) := by
  rw [Jr, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.norm_exp,
    Complex.norm_exp, re_exponent]
  have : (↑θ * I * (s + 2)).re = -θ * s.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this, Complex.add_re, Complex.one_re, mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem norm_Pr (s : ℂ) (δ θ : ℝ) {r : ℝ} (hr : 0 < r) :
    ‖Pr s δ θ r‖ = r ^ (s.re + 2) *
      Real.exp (-θ * s.im - r ^ 2 * Real.cos (2 * θ) / 2 - 2 * π * δ * r * Real.sin θ) := by
  rw [Pr, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hr, Complex.norm_exp,
    Complex.norm_exp, re_exponent]
  have : (↑θ * I * (s + 2)).re = -θ * s.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [this, Complex.add_re, Complex.re_ofNat, mul_assoc, ← Real.exp_add]
  congr 2; ring

theorem hasDerivAt_Jr_theta (s : ℂ) (δ r θ : ℝ) :
    HasDerivAt (fun θ : ℝ => Jr s δ θ r) (Dr s δ θ r) θ := by
  have hθ : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 θ := (hasDerivAt_id θ).ofReal_comp
  have h1 : HasDerivAt (fun θ : ℝ => cexp (θ * I * (s + 2)))
      (cexp (θ * I * (s + 2)) * (I * (s + 2))) θ := by
    have := ((hθ.mul_const I).mul_const (s + 2)).cexp
    convert this using 1; ring
  have h2 : HasDerivAt (fun θ : ℝ => cexp (2 * θ * I)) (cexp (2 * θ * I) * (2 * I)) θ := by
    have := ((hθ.const_mul 2).mul_const I).cexp
    convert this using 1; ring
  have h3 : HasDerivAt (fun θ : ℝ => cexp (θ * I)) (cexp (θ * I) * I) θ := by
    have := (hθ.mul_const I).cexp
    convert this using 1; ring
  have hE : HasDerivAt (fun θ : ℝ => -(r : ℂ) ^ 2 * cexp (2 * θ * I) / 2 +
      2 * π * I * δ * r * cexp (θ * I))
      (-(r : ℂ) ^ 2 * (cexp (2 * θ * I) * (2 * I)) / 2 + 2 * π * I * δ * r * (cexp (θ * I) * I)) θ :=
    ((h2.const_mul (-(r : ℂ) ^ 2)).div_const 2).add (h3.const_mul (2 * π * I * δ * r))
  refine ((h1.const_mul ((r : ℂ) ^ (s + 1))).mul hE.cexp).congr_deriv ?_
  simp only [Dr, Jr]; ring

theorem hasDerivAt_Pr_r (s : ℂ) (δ θ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => Pr s δ θ r) (-I * Dr s δ θ r) r := by
  have hr' : (r : ℂ) ∈ slitPlane := Complex.ofReal_mem_slitPlane.2 hr
  have hc : HasDerivAt (fun y : ℝ => (y : ℂ) ^ (s + 2)) ((s + 2) * (r : ℂ) ^ (s + 2 - 1)) r :=
    ((hasDerivAt_id (r : ℂ)).cpow_const hr').comp_ofReal.congr_deriv (by simp)
  have hy : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 r := (hasDerivAt_id r).ofReal_comp
  have hE : HasDerivAt (fun y : ℝ => -(y : ℂ) ^ 2 * cexp (2 * θ * I) / 2 +
      2 * π * I * δ * y * cexp (θ * I))
      (-(2 * (r : ℂ)) * cexp (2 * θ * I) / 2 + 2 * π * I * δ * cexp (θ * I)) r := by
    have h1 := ((hy.pow 2).neg.mul_const (cexp (2 * θ * I))).div_const 2
    have h2 := (hy.const_mul (2 * π * I * δ)).mul_const (cexp (θ * I))
    exact (h1.add h2).congr_deriv (by simp <;> ring)
  refine ((hc.mul_const (cexp (θ * I * (s + 2)))).mul hE.cexp).congr_deriv ?_
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have e1 : (r : ℂ) ^ (s + 2 - 1) = (r : ℂ) ^ (s + 1) := by ring_nf
  have e2 : (r : ℂ) ^ (s + 2) = (r : ℂ) ^ (s + 1) * r := by
    rw [show s + 2 = (s + 1) + 1 by ring, Complex.cpow_add _ _ hr0, Complex.cpow_one]
  rw [e1, e2]
  have hII : -I * I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  simp only [Dr]
  rw [show -I * (Jr s δ θ r * (I * ((s + 2) - (r : ℂ) ^ 2 * cexp (2 * θ * I) +
      2 * π * I * δ * r * cexp (θ * I)))) = Jr s δ θ r * ((s + 2) - (r : ℂ) ^ 2 * cexp (2 * θ * I) +
      2 * π * I * δ * r * cexp (θ * I)) * (-I * I) by ring, hII, mul_one]
  simp only [Jr]
  ring

theorem exp_quad_le {a b r : ℝ} (ha : 0 < a) :
    Real.exp (-a * r ^ 2 + b * r) ≤ Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have : 0 ≤ (a / 2) * (r - b / a) ^ 2 := by positivity
  have e : (a / 2) * (r - b / a) ^ 2 = a / 2 * r ^ 2 - b * r + b ^ 2 / (2 * a) := by
    field_simp; ring
  nlinarith

theorem integrableOn_rpow_mul_exp_quad {p a b : ℝ} (hp : -1 < p) (ha : 0 < a) :
    IntegrableOn (fun r : ℝ => r ^ p * Real.exp (-a * r ^ 2 + b * r)) (Ioi 0) := by
  have hi := (integrableOn_rpow_mul_exp_neg_mul_sq (half_pos ha) hp).const_mul
    (Real.exp (b ^ 2 / (2 * a)))
  refine hi.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable (fun r hr => ?_) measurableSet_Ioi
    exact ((Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt hr))).mul
      (by fun_prop)).continuousWithinAt
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by have := Real.rpow_nonneg (le_of_lt hr) p; positivity)]
    have h := exp_quad_le (b := b) (r := r) ha
    have hp0 : 0 ≤ r ^ p := Real.rpow_nonneg (le_of_lt hr) p
    calc r ^ p * Real.exp (-a * r ^ 2 + b * r)
        ≤ r ^ p * (Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2)) :=
          mul_le_mul_of_nonneg_left h hp0
      _ = Real.exp (b ^ 2 / (2 * a)) * (r ^ p * Real.exp (-(a / 2) * r ^ 2)) := by ring

theorem tendsto_rpow_mul_exp_quad {p a b : ℝ} (ha : 0 < a) :
    Tendsto (fun r : ℝ => r ^ p * Real.exp (-a * r ^ 2 + b * r)) atTop (𝓝 0) := by
  have h1 := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (half_pos ha) p).trans_tendsto
    (by
      have : Tendsto (fun x : ℝ => -(1 / 2) * x) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (by norm_num)
      exact Real.tendsto_exp_atBot.comp this)
  have h2 := h1.const_mul (Real.exp (b ^ 2 / (2 * a)))
  rw [mul_zero] at h2
  refine squeeze_zero' ?_ ?_ h2
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have := Real.rpow_nonneg (le_of_lt hr) p; positivity
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have h := exp_quad_le (b := b) (r := r) ha
    have hp0 : 0 ≤ r ^ p := Real.rpow_nonneg (le_of_lt hr) p
    calc r ^ p * Real.exp (-a * r ^ 2 + b * r)
        ≤ r ^ p * (Real.exp (b ^ 2 / (2 * a)) * Real.exp (-(a / 2) * r ^ 2)) :=
          mul_le_mul_of_nonneg_left h hp0
      _ = Real.exp (b ^ 2 / (2 * a)) * (r ^ p * Real.exp (-(a / 2) * r ^ 2)) := by ring

theorem norm_Jr_le (s : ℂ) (δ : ℝ) {θ θ₁ r : ℝ} (hr : 0 < r) (hθ : |θ| ≤ θ₁) (hθ₁ : θ₁ ≤ π / 2) :
    ‖Jr s δ θ r‖ ≤ Real.exp (θ₁ * |s.im|) *
      (r ^ (s.re + 1) * Real.exp (-(Real.cos (2 * θ₁) / 2) * r ^ 2 + (2 * π * |δ|) * r)) := by
  rw [norm_Jr s δ θ hr]
  have hc : Real.cos (2 * θ₁) ≤ Real.cos (2 * θ) := by
    rw [← Real.cos_abs (2 * θ), abs_mul, abs_two]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
      (by linarith)
  have h1 : -θ * s.im ≤ θ₁ * |s.im| := by
    have := neg_abs_le (θ * s.im); rw [abs_mul] at this
    nlinarith [abs_nonneg s.im, abs_nonneg θ, neg_le_abs (θ * s.im)]
  have h2 : -(2 * π * δ * r * Real.sin θ) ≤ 2 * π * |δ| * r := by
    have hs := Real.abs_sin_le_one θ
    have : |2 * π * δ * r * Real.sin θ| ≤ 2 * π * |δ| * r := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π), abs_of_pos hr]
      exact mul_le_of_le_one_right (by positivity) hs
    linarith [neg_abs_le (2 * π * δ * r * Real.sin θ)]
  have h3 : -(r ^ 2 * Real.cos (2 * θ) / 2) ≤ -(Real.cos (2 * θ₁) / 2) * r ^ 2 := by
    nlinarith [sq_nonneg r]
  rw [mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (Real.rpow_nonneg hr.le _)

theorem continuousOn_Jr (s : ℂ) (δ θ : ℝ) : ContinuousOn (Jr s δ θ) (Ioi 0) := by
  intro r hr
  refine ContinuousAt.continuousWithinAt ?_
  unfold Jr
  have h1 : ContinuousAt (fun r : ℝ => (r : ℂ) ^ (s + 1)) r :=
    Complex.continuousAt_ofReal_cpow_const r (s + 1) (Or.inr (ne_of_gt hr))
  exact (h1.mul continuousAt_const).mul (by fun_prop)

theorem continuousOn_Dr (s : ℂ) (δ θ : ℝ) : ContinuousOn (Dr s δ θ) (Ioi 0) := by
  refine (continuousOn_Jr s δ θ).mul ?_
  exact Continuous.continuousOn (by fun_prop)

theorem integrableOn_Jr (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re) :
    IntegrableOn (Jr s δ θ) (Ioi 0) := by
  have hc : 0 < Real.cos (2 * |θ|) / 2 := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * |θ|) ⟨by linarith [abs_nonneg θ, Real.pi_pos],
      by linarith⟩
    positivity
  refine ((integrableOn_rpow_mul_exp_quad (p := s.re + 1) (b := 2 * π * |δ|) (by linarith)
    hc).const_mul (Real.exp (|θ| * |s.im|))).mono' ((continuousOn_Jr s δ θ).aestronglyMeasurable
    measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
  exact norm_Jr_le s δ hr le_rfl (by linarith [Real.pi_pos])

theorem norm_Dr_le (s : ℂ) (δ θ r : ℝ) (hr : 0 < r) :
    ‖Dr s δ θ r‖ ≤ ‖Jr s δ θ r‖ * (‖s + 2‖ + r ^ 2 + 2 * π * |δ| * r) := by
  rw [Dr, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_mul, Complex.norm_I, one_mul]
  refine (norm_add_le _ _).trans ?_
  refine add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))) (le_of_eq ?_)
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      show (2 : ℂ) * θ * I = ((2 * θ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
      mul_one]
  · rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_I, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, abs_of_pos Real.pi_pos]
    norm_num

theorem integrableOn_Dr_bound (s : ℂ) (δ : ℝ) {θ₁ : ℝ} (hθ₁ : θ₁ < π / 4) (hθ₀ : 0 ≤ θ₁)
    (hs : -2 < s.re) :
    IntegrableOn (fun r => Real.exp (θ₁ * |s.im|) *
      (r ^ (s.re + 1) * Real.exp (-(Real.cos (2 * θ₁) / 2) * r ^ 2 + (2 * π * |δ|) * r)) *
        (‖s + 2‖ + r ^ 2 + 2 * π * |δ| * r)) (Ioi 0) := by
  have hc : 0 < Real.cos (2 * θ₁) / 2 := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * θ₁) ⟨by linarith [Real.pi_pos], by linarith⟩
    positivity
  have i0 := integrableOn_rpow_mul_exp_quad (p := s.re + 1) (b := 2 * π * |δ|) (by linarith) hc
  have i2 := integrableOn_rpow_mul_exp_quad (p := s.re + 3) (b := 2 * π * |δ|) (by linarith) hc
  have i1 := integrableOn_rpow_mul_exp_quad (p := s.re + 2) (b := 2 * π * |δ|) (by linarith) hc
  have i := ((i0.const_mul ‖s + 2‖).add (i2.add (i1.const_mul (2 * π * |δ|)))).const_mul
    (Real.exp (θ₁ * |s.im|))
  refine IntegrableOn.congr_fun (μ := volume) (s := Ioi (0:ℝ)) i (fun r hr => ?_) measurableSet_Ioi
  have hr : (0:ℝ) < r := hr
  have e2 : r ^ (s.re + 3) = r ^ (s.re + 1) * r ^ 2 := by
    rw [show s.re + 3 = (s.re + 1) + 2 by ring, Real.rpow_add hr, Real.rpow_two]
  have e1 : r ^ (s.re + 2) = r ^ (s.re + 1) * r := by
    rw [show s.re + 2 = (s.re + 1) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
  simp only [Pi.add_apply]
  rw [e2, e1]; ring

theorem integral_Dr_eq_zero (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re) :
    ∫ r in Ioi (0:ℝ), Dr s δ θ r = 0 := by
  have hc : 0 < Real.cos (2 * |θ|) / 2 := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * |θ|) ⟨by linarith [abs_nonneg θ, Real.pi_pos],
      by linarith⟩
    positivity
  have hint : IntegrableOn (Dr s δ θ) (Ioi 0) := by
    refine (integrableOn_Dr_bound s δ (θ₁ := |θ|) hθ (abs_nonneg θ) hs).mono'
      ((continuousOn_Dr s δ θ).aestronglyMeasurable measurableSet_Ioi) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
    have hr' : (0:ℝ) < r := hr
    refine (norm_Dr_le s δ θ r hr').trans ?_
    exact mul_le_mul_of_nonneg_right (norm_Jr_le s δ hr' le_rfl (by linarith [Real.pi_pos]))
      (by positivity)
  have hs2 : (0:ℝ) < (s + 2).re := by simp; linarith
  have hcont : ContinuousWithinAt (Pr s δ θ) (Ici 0) 0 := by
    refine ContinuousAt.continuousWithinAt ?_
    unfold Pr
    exact ((Complex.continuousAt_ofReal_cpow_const 0 (s + 2) (Or.inl hs2)).mul
      continuousAt_const).mul (by fun_prop)
  have hlim : Tendsto (Pr s δ θ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (tendsto_rpow_mul_exp_quad (p := s.re + 2) (b := 2 * π * |δ|) hc).const_mul
      (Real.exp (|θ| * |s.im|))
    rw [mul_zero] at h
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ h
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [norm_Pr s δ θ hr]
    have hJ := norm_Jr_le s δ hr (le_refl |θ|) (by linarith [Real.pi_pos])
    rw [norm_Jr s δ θ hr] at hJ
    have e1 : r ^ (s.re + 2) = r ^ (s.re + 1) * r := by
      rw [show s.re + 2 = (s.re + 1) + 1 by ring, Real.rpow_add hr, Real.rpow_one]
    rw [e1]
    calc r ^ (s.re + 1) * r * Real.exp (-θ * s.im - r ^ 2 * Real.cos (2 * θ) / 2 -
          2 * π * δ * r * Real.sin θ)
        = r * (r ^ (s.re + 1) * Real.exp (-θ * s.im - r ^ 2 * Real.cos (2 * θ) / 2 -
          2 * π * δ * r * Real.sin θ)) := by ring
      _ ≤ r * (Real.exp (|θ| * |s.im|) * (r ^ (s.re + 1) *
          Real.exp (-(Real.cos (2 * |θ|) / 2) * r ^ 2 + 2 * π * |δ| * r))) :=
          mul_le_mul_of_nonneg_left hJ hr.le
      _ = Real.exp (|θ| * |s.im|) * (r ^ (s.re + 1) * r *
          Real.exp (-(Real.cos (2 * |θ|) / 2) * r ^ 2 + 2 * π * |δ| * r)) := by ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hcont (fun r hr => hasDerivAt_Pr_r s δ θ hr)
    (hint.const_mul (-I)) hlim
  have hP0 : Pr s δ θ 0 = 0 := by
    unfold Pr
    rw [Complex.ofReal_zero, Complex.zero_cpow (by intro h; rw [h] at hs2; simp at hs2)]
    simp
  rw [hP0, sub_zero, integral_const_mul] at h
  have hI : (-I : ℂ) ≠ 0 := by simp
  exact (mul_eq_zero.1 h).resolve_left hI

noncomputable def Gr (s : ℂ) (δ θ : ℝ) : ℂ := ∫ r in Ioi (0:ℝ), Jr s δ θ r

theorem hasDerivAt_Gr (s : ℂ) (δ : ℝ) {θ₀ : ℝ} (hθ : |θ₀| < π / 4) (hs : -2 < s.re) :
    HasDerivAt (fun θ => Gr s δ θ) 0 θ₀ := by
  set ε := (π / 4 - |θ₀|) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set θ₁ := |θ₀| + ε with hθ₁def
  have hθ₁ : θ₁ < π / 4 := by rw [hθ₁def, hε]; linarith
  have hθ₁0 : 0 ≤ θ₁ := by rw [hθ₁def]; positivity
  have hball : ∀ θ ∈ Metric.ball θ₀ ε, |θ| ≤ θ₁ := fun θ hθ => by
    rw [Metric.mem_ball, Real.dist_eq] at hθ
    have := abs_sub_abs_le_abs_sub θ θ₀
    rw [hθ₁def]; linarith
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun θ r => Jr s δ θ r) (F' := fun θ r => Dr s δ θ r) (x₀ := θ₀)
    (bound := fun r => Real.exp (θ₁ * |s.im|) * (r ^ (s.re + 1) *
      Real.exp (-(Real.cos (2 * θ₁) / 2) * r ^ 2 + (2 * π * |δ|) * r)) *
        (‖s + 2‖ + r ^ 2 + 2 * π * |δ| * r))
    (Metric.ball_mem_nhds θ₀ hε0)
    (Filter.Eventually.of_forall fun θ =>
      (continuousOn_Jr s δ θ).aestronglyMeasurable measurableSet_Ioi)
    (integrableOn_Jr s δ hθ hs)
    ((continuousOn_Dr s δ θ₀).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr θ hθ => by
      have hr' : (0:ℝ) < r := hr
      refine (norm_Dr_le s δ θ r hr').trans ?_
      exact mul_le_mul_of_nonneg_right
        (norm_Jr_le s δ hr' (hball θ hθ) (by linarith [Real.pi_pos])) (by positivity)))
    (integrableOn_Dr_bound s δ hθ₁ hθ₁0 hs)
    (Filter.Eventually.of_forall fun r θ _ => hasDerivAt_Jr_theta s δ r θ)
  have h2 := h.2
  rw [integral_Dr_eq_zero s δ hθ hs] at h2
  exact h2

theorem Gr_eq (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re) :
    Gr s δ θ = Gr s δ 0 := by
  have hmem : ∀ {t : ℝ}, |t| < π / 4 → t ∈ Ioo (-(π / 4)) (π / 4) := fun {t} h =>
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have h := (convex_Ioo (-(π / 4)) (π / 4)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun θ => Gr s δ θ) (f' := fun _ => (0 : ℂ)) (C := 0)
    (fun (t : ℝ) (ht : t ∈ Ioo (-(π / 4)) (π / 4)) => (hasDerivAt_Gr s δ (abs_lt.2 ⟨ht.1, ht.2⟩) hs).hasDerivWithinAt)
    (fun _ _ => by simp) (hmem (by rw [abs_zero]; positivity)) (hmem hθ)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  exact h

theorem norm_Gr_le (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ : |θ| < π / 4) (hs : -2 < s.re)
    (hsg : 0 ≤ θ * s.im) :
    ‖Gr s δ 0‖ ≤ Real.exp (-(|θ| * |s.im|)) * ∫ r in Ioi (0:ℝ),
      r ^ (s.re + 1) * Real.exp (-(Real.cos (2 * θ) / 2) * r ^ 2 + (2 * π * |δ| * |Real.sin θ|) * r) := by
  rw [← Gr_eq s δ hθ hs, Gr]
  have hc : 0 < Real.cos (2 * θ) / 2 := by
    have := Real.cos_pos_of_mem_Ioo (x := 2 * θ) ⟨by linarith [neg_abs_le θ, Real.pi_pos],
      by linarith [le_abs_self θ]⟩
    positivity
  have hi := integrableOn_rpow_mul_exp_quad (p := s.re + 1) (b := 2 * π * |δ| * |Real.sin θ|)
    (by linarith) hc
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_))
  have hr' : (0:ℝ) < r := hr
  rw [norm_Jr s δ θ hr', mul_left_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.rpow_nonneg hr'.le _)
  have h1 : -θ * s.im = -(|θ| * |s.im|) := by
    rw [← abs_mul, abs_of_nonneg hsg]; ring
  have h2 : -(2 * π * δ * r * Real.sin θ) ≤ 2 * π * |δ| * |Real.sin θ| * r := by
    have : |2 * π * δ * r * Real.sin θ| = 2 * π * |δ| * |Real.sin θ| * r := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π), abs_of_pos hr']
      ring
    linarith [neg_abs_le (2 * π * δ * r * Real.sin θ)]
  rw [h1]; nlinarith

theorem integral_gauss_odd {c : ℝ} : ∫ u : ℝ, u * Real.exp (-(c / 2) * u ^ 2) = 0 := by
  have h := integral_neg_eq_self (fun u : ℝ => u * Real.exp (-(c / 2) * u ^ 2)) volume
  simp only [neg_mul, neg_sq, integral_neg] at h ⊢
  linarith

theorem integral_gauss_sq {c : ℝ} (hc : 0 < c) :
    ∫ u : ℝ, u ^ 2 * Real.exp (-(c / 2) * u ^ 2) = √π / (c * √(c / 2)) := by
  have hc2 : 0 < c / 2 := half_pos hc
  have h := integral_comp_abs (f := fun y : ℝ => y ^ 2 * Real.exp (-(c / 2) * y ^ 2))
  simp only [sq_abs] at h
  rw [h]
  have hG := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) (b := c / 2) (by norm_num)
    (by norm_num) hc2
  have e1 : ∫ x in Ioi (0:ℝ), x ^ (2:ℝ) * Real.exp (-(c / 2) * x ^ (2:ℝ)) =
      ∫ x in Ioi (0:ℝ), x ^ 2 * Real.exp (-(c / 2) * x ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [Real.rpow_two]
  rw [← e1, hG]
  have hΓ : Real.Gamma ((2 + 1) / 2) = √π / 2 := by
    rw [show ((2:ℝ) + 1) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]; ring
  have hr : (c / 2) ^ (-((2:ℝ) + 1) / 2) = 1 / (c / 2 * √(c / 2)) := by
    rw [show -((2:ℝ) + 1) / 2 = -(1 + 1 / 2) by norm_num, Real.rpow_neg hc2.le,
      Real.rpow_add hc2, Real.rpow_one, ← Real.sqrt_eq_rpow]
    ring
  rw [hΓ, hr]
  have : 0 < √(c / 2) := Real.sqrt_pos.2 hc2
  field_simp

theorem integral_rpow_exp_quad_le {p c b : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) (hc : 0 < c) :
    ∫ r in Ioi (0:ℝ), r ^ p * Real.exp (-(c / 2) * r ^ 2 + b * r) ≤
      Real.exp (b ^ 2 / (2 * c)) * ((1 + (b / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2))) := by
  have hc2 : 0 < c / 2 := half_pos hc
  set r₀ := b / c with hr₀

  set g : ℝ → ℝ := fun u => (1 + (u + r₀) ^ 2) * Real.exp (-(c / 2) * u ^ 2) with hg
  have i0 : Integrable fun u : ℝ => Real.exp (-(c / 2) * u ^ 2) := integrable_exp_neg_mul_sq hc2
  have i1 : Integrable fun u : ℝ => u * Real.exp (-(c / 2) * u ^ 2) := integrable_mul_exp_neg_mul_sq hc2
  have i2 : Integrable fun u : ℝ => u ^ 2 * Real.exp (-(c / 2) * u ^ 2) := by
    have := integrable_rpow_mul_exp_neg_mul_sq hc2 (s := 2) (by norm_num)
    simpa only [Real.rpow_two] using this
  have hgexp : g = fun u => (1 + r₀ ^ 2) * Real.exp (-(c / 2) * u ^ 2) +
      (2 * r₀) * (u * Real.exp (-(c / 2) * u ^ 2)) + u ^ 2 * Real.exp (-(c / 2) * u ^ 2) := by
    ext u; simp only [hg]; ring
  have ig : Integrable g := by
    rw [hgexp]; exact ((i0.const_mul _).add (i1.const_mul _)).add i2
  have iA : Integrable fun u : ℝ => (1 + r₀ ^ 2) * Real.exp (-(c / 2) * u ^ 2) := i0.const_mul _
  have iB : Integrable fun u : ℝ => (2 * r₀) * (u * Real.exp (-(c / 2) * u ^ 2)) := i1.const_mul _
  have iAB : Integrable fun u : ℝ => (1 + r₀ ^ 2) * Real.exp (-(c / 2) * u ^ 2) +
      (2 * r₀) * (u * Real.exp (-(c / 2) * u ^ 2)) := iA.add iB
  have hgint : ∫ u, g u = (1 + r₀ ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)) := by
    have e : ∫ u, g u = ∫ u, ((1 + r₀ ^ 2) * Real.exp (-(c / 2) * u ^ 2) +
        (2 * r₀) * (u * Real.exp (-(c / 2) * u ^ 2)) + u ^ 2 * Real.exp (-(c / 2) * u ^ 2)) := by
      rw [hgexp]
    rw [e, integral_add iAB i2, integral_add iA iB, integral_const_mul, integral_const_mul,
      integral_gaussian, integral_gauss_odd, integral_gauss_sq hc]
    ring

  have htr : ∫ r, g (r - r₀) = ∫ u, g u := integral_sub_right_eq_self g r₀
  have ig' : Integrable fun r => g (r - r₀) := ig.comp_sub_right r₀
  have hpt : ∀ r ∈ Ioi (0:ℝ), r ^ p * Real.exp (-(c / 2) * r ^ 2 + b * r) ≤
      Real.exp (b ^ 2 / (2 * c)) * g (r - r₀) := fun r hr => by
    have hr' : (0:ℝ) < r := hr
    have hrp : r ^ p ≤ 1 + r ^ 2 := by
      rcases le_total r 1 with h | h
      · have := Real.rpow_le_one hr'.le h hp0; nlinarith [sq_nonneg r]
      · have := Real.rpow_le_rpow_of_exponent_le h hp2
        rw [Real.rpow_two] at this; linarith
    have he : -(c / 2) * r ^ 2 + b * r = b ^ 2 / (2 * c) + -(c / 2) * (r - r₀) ^ 2 := by
      rw [hr₀]; field_simp; ring
    simp only [hg, sub_add_cancel]
    rw [he, Real.exp_add]
    have h0 : 0 ≤ Real.exp (b ^ 2 / (2 * c)) * Real.exp (-(c / 2) * (r - r₀) ^ 2) := by positivity
    calc r ^ p * (Real.exp (b ^ 2 / (2 * c)) * Real.exp (-(c / 2) * (r - r₀) ^ 2))
        ≤ (1 + r ^ 2) * (Real.exp (b ^ 2 / (2 * c)) * Real.exp (-(c / 2) * (r - r₀) ^ 2)) :=
          mul_le_mul_of_nonneg_right hrp h0
      _ = _ := by ring
  have hgnn : ∀ r, 0 ≤ Real.exp (b ^ 2 / (2 * c)) * g (r - r₀) := fun r => by
    simp only [hg]; positivity
  calc ∫ r in Ioi (0:ℝ), r ^ p * Real.exp (-(c / 2) * r ^ 2 + b * r)
      ≤ ∫ r in Ioi (0:ℝ), Real.exp (b ^ 2 / (2 * c)) * g (r - r₀) :=
        setIntegral_mono_on (integrableOn_rpow_mul_exp_quad (by linarith) hc2)
          (ig'.const_mul _).integrableOn
          measurableSet_Ioi hpt
    _ ≤ ∫ r, Real.exp (b ^ 2 / (2 * c)) * g (r - r₀) :=
        setIntegral_le_integral (ig'.const_mul _) (Filter.Eventually.of_forall hgnn)
    _ = _ := by rw [integral_const_mul, htr, hgint]

theorem norm_Gr_le_closed (s : ℂ) (δ : ℝ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < π / 4)
    (hs0 : -1 ≤ s.re) (hs1 : s.re ≤ 1) :
    ‖Gr s δ 0‖ ≤ Real.exp (-(θ * |s.im|)) *
      (Real.exp ((2 * π * |δ| * Real.sin θ) ^ 2 / (2 * Real.cos (2 * θ))) *
        ((1 + (2 * π * |δ| * Real.sin θ / Real.cos (2 * θ)) ^ 2) * √(π / (Real.cos (2 * θ) / 2)) +
          √π / (Real.cos (2 * θ) * √(Real.cos (2 * θ) / 2)))) := by
  have hsin : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos (2 * θ) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  set θ' := if 0 ≤ s.im then θ else -θ with hθ'
  have habs : |θ'| = θ := by rw [hθ']; split_ifs <;> simp [abs_of_nonneg hθ0]
  have hcos : Real.cos (2 * θ') = Real.cos (2 * θ) := by
    rw [hθ']; split_ifs
    · rfl
    · rw [mul_neg, Real.cos_neg]
  have hsin' : |Real.sin θ'| = Real.sin θ := by
    rw [hθ']; split_ifs
    · exact abs_of_nonneg hsin
    · rw [Real.sin_neg, abs_neg, abs_of_nonneg hsin]
  have hsg : 0 ≤ θ' * s.im := by
    rw [hθ']; split_ifs with h
    · exact mul_nonneg hθ0 h
    · push Not at h; nlinarith
  have h1 := norm_Gr_le s δ (θ := θ') (by rw [habs]; exact hθ) (by linarith) hsg
  rw [habs, hcos, hsin'] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have h2 := integral_rpow_exp_quad_le (p := s.re + 1) (c := Real.cos (2 * θ))
    (b := 2 * π * |δ| * Real.sin θ) (by linarith) (by linarith) hc
  convert h2 using 3 <;> ring

theorem sin_028_le : Real.sin 0.28 ≤ 0.27635855 := by
  have h := Real.sin_bound (x := 0.28) (by norm_num [abs_of_pos])
  rw [abs_of_pos (by norm_num : (0:ℝ) < 0.28)] at h
  have := (abs_le.1 h).2
  norm_num at this ⊢; linarith

theorem cos_two_mul_eq (x : ℝ) : Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
  rw [Real.cos_two_mul, Real.cos_sq']; ring

theorem sqrt_consts {c : ℝ} (hc1 : 0.84725 ≤ c) :
    √(π / (c / 2)) ≤ 2.7233 ∧ √π / (c * √(c / 2)) ≤ 3.2143 := by
  have hc0 : 0 < c := by linarith
  have hpi := Real.pi_lt_d6
  constructor
  · rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]; nlinarith
  · have h1 : √π ≤ 1.77246 := by rw [Real.sqrt_le_left (by norm_num)]; nlinarith
    have h2 : 0.65086 ≤ √(c / 2) := Real.le_sqrt_of_sq_le (by nlinarith)
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hc1 h2 (by norm_num) hc0.le]

theorem norm_G_le_regimeB (s : ℂ) (δ : ℝ) (hs0 : -1 ≤ s.re) (hs1 : s.re ≤ 1) (hτ : 50 ≤ |s.im|)
    (hδ : 3 / 2 * (π * δ) ^ 2 ≤ |s.im|) :
    ‖Gr s δ 0‖ ≤ 0.892 * |s.im| * Real.exp (-0.1598 * |s.im|) := by
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  have hθ : (0.28 : ℝ) < π / 4 := by linarith
  have h := norm_Gr_le_closed s δ (θ := 0.28) (by norm_num) hθ hs0 hs1
  have hS := sin_028_le
  have hS0 : 0 ≤ Real.sin 0.28 := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) (by linarith)
  have hc := cos_two_mul_eq 0.28
  set S := Real.sin 0.28
  set c := Real.cos (2 * 0.28)
  set τ := |s.im|
  have hS2 : S ^ 2 ≤ 0.0763741 := by nlinarith
  have hc1 : 0.847251 ≤ c := by rw [hc]; linarith
  have hc0 : 0 < c := by linarith
  have hδ2 : π ^ 2 * δ ^ 2 ≤ 2 / 3 * τ := by nlinarith

  have hb : (2 * π * |δ| * S) ^ 2 / (2 * c) ≤ 0.120192 * τ := by
    rw [div_le_iff₀ (by positivity)]
    have : (2 * π * |δ| * S) ^ 2 = 4 * (π ^ 2 * δ ^ 2) * S ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    rw [this]
    have hτ0 : 0 ≤ τ := by positivity
    nlinarith [mul_le_mul hδ2 hS2 (sq_nonneg _) (by positivity), mul_le_mul_of_nonneg_left hc1 hτ0]

  have hbc : (2 * π * |δ| * S / c) ^ 2 ≤ 0.28373 * τ := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have : (2 * π * |δ| * S) ^ 2 = 4 * (π ^ 2 * δ ^ 2) * S ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    rw [this]
    have hc2 : 0.717834 ≤ c ^ 2 := by nlinarith
    have hτ0 : 0 ≤ τ := by positivity
    nlinarith [mul_le_mul hδ2 hS2 (sq_nonneg _) (by positivity), mul_le_mul_of_nonneg_left hc2 hτ0]
  obtain ⟨hsq1, hsq2⟩ := sqrt_consts (c := c) (by linarith)
  have hpre : (1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)) ≤ 0.892 * τ := by
    have := mul_le_mul (add_le_add_left hbc 1) hsq1 (Real.sqrt_nonneg _) (by positivity)
    nlinarith
  have hpre0 : 0 ≤ (1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)) := by
    positivity
  refine h.trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  calc Real.exp (-(0.28 * τ) + (2 * π * |δ| * S) ^ 2 / (2 * c)) *
        ((1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)))
      ≤ Real.exp (-0.1598 * τ) * (0.892 * τ) :=
        mul_le_mul (Real.exp_le_exp.2 (by linarith)) hpre hpre0 (Real.exp_pos _).le
    _ = _ := by ring

set_option maxHeartbeats 1000000 in

theorem norm_G_le_regimeA (s : ℂ) (δ : ℝ) (hs0 : -1 ≤ s.re) (hs1 : s.re ≤ 1)
    (hy : 10 * π * |δ| ≤ |s.im|) (hm : |s.im| < 3 / 2 * (π * δ) ^ 2) :
    ‖Gr s δ 0‖ ≤ 0.588 * (|s.im| / (π * |δ|)) ^ 2 *
      Real.exp (-0.1065 * (|s.im| / (π * |δ|)) ^ 2) := by
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  set τ := |s.im| with hτdef
  have hτ0 : 0 ≤ τ := abs_nonneg _
  have hδ0 : δ ≠ 0 := by
    rintro rfl; simp at hm; linarith
  set D := π ^ 2 * δ ^ 2 with hD
  have hD0 : 0 < D := by positivity
  have hy2 : (τ / (π * |δ|)) ^ 2 = τ ^ 2 / D := by rw [div_pow, mul_pow, sq_abs δ]
  rw [hy2]
  have hm' : τ < 1.5 * D := by rw [hD]; nlinarith [hm]
  have hyD : 100 * D ≤ τ ^ 2 := by
    have := mul_le_mul hy hy (by positivity) hτ0
    have e : 10 * π * |δ| * (10 * π * |δ|) = 100 * D := by rw [hD, ← sq_abs δ]; ring
    nlinarith
  set θ := 0.1866 * τ / D with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 0.2799 := by rw [hθ, div_le_iff₀ hD0]; nlinarith
  have hθπ : θ < π / 4 := by linarith
  have h := norm_Gr_le_closed s δ hθ0 hθπ hs0 hs1
  have hSb := Real.sin_bound (x := θ) (by rw [abs_of_nonneg hθ0]; linarith)
  rw [abs_of_nonneg hθ0] at hSb
  have hSup := (abs_le.1 hSb).2
  have hS0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
  have hSθ : Real.sin θ ≤ θ := Real.sin_le hθ0
  have hc := cos_two_mul_eq θ
  set S := Real.sin θ with hSdef
  set c := Real.cos (2 * θ) with hcdef
  set u := θ ^ 2 with hu
  have hu1 : u ≤ 0.0783441 := by
    rw [hu]; have := pow_le_pow_left₀ hθ0 hθ1 2; norm_num at this; linarith
  have hu0 : 0 ≤ u := sq_nonneg _
  set B := 1 - 0.165883 * u with hB
  have hB0 : 0 ≤ B := by rw [hB]; linarith
  have hA : S ≤ θ * B := by
    have h5 : θ ^ 5 / 100 ≤ θ * (0.00078367 * u) := by
      have : θ ^ 5 = θ * u ^ 2 := by rw [hu]; ring
      rw [this]
      nlinarith [mul_nonneg hθ0 (mul_nonneg hu0 (by linarith : (0:ℝ) ≤ 0.078367 - u))]
    have e3 : θ ^ 3 = θ * u := by rw [hu]; ring
    rw [hB]; nlinarith
  have hkey : S ^ 2 * (1 + 2.30042 * u) ≤ 1.15021 * u := by
    have h1 : S ^ 2 ≤ u * B ^ 2 := by
      calc S ^ 2 ≤ (θ * B) ^ 2 := pow_le_pow_left₀ hS0 hA 2
        _ = u * B ^ 2 := by rw [hu]; ring
    have h2 : B ^ 2 * (1 + 2.30042 * u) ≤ 1.15021 := by
      have hq : 0 ≤ 1.968654 - 0.730739 * (u + 0.0783441) := by linarith
      rw [hB]
      nlinarith [mul_nonneg (sub_nonneg.2 hu1) hq, mul_nonneg (mul_nonneg hu0 hu0) (sub_nonneg.2 hu1)]
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : (0:ℝ) ≤ 1 + 2.30042 * u)
    have h4 := mul_le_mul_of_nonneg_left h2 hu0
    calc S ^ 2 * (1 + 2.30042 * u) ≤ u * B ^ 2 * (1 + 2.30042 * u) := h3
      _ = u * (B ^ 2 * (1 + 2.30042 * u)) := by ring
      _ ≤ u * 1.15021 := h4
      _ = 1.15021 * u := by ring
  have hS2 : S ^ 2 ≤ 0.0763529 := by
    by_contra hlt
    push Not at hlt
    nlinarith [mul_le_mul_of_nonneg_left hlt.le hu0]
  have hc1 : 0.84729 ≤ c := by rw [hc]; linarith
  have hc0 : 0 < c := by linarith
  have hY : 100 ≤ τ ^ 2 / D := by rw [le_div_iff₀ hD0]; linarith
  have hY0 : 0 ≤ τ ^ 2 / D := by positivity
  have hDu : D * u = 0.1866 ^ 2 * (τ ^ 2 / D) := by
    rw [hu, hθ]; field_simp
  have e4 : (2 * π * |δ| * S) ^ 2 = 4 * D * S ^ 2 := by
    rw [hD, mul_pow, mul_pow, mul_pow, sq_abs]; ring

  have hb : (2 * π * |δ| * S) ^ 2 / (2 * c) ≤ 0.0801 * (τ ^ 2 / D) := by
    rw [e4, div_le_iff₀ (by positivity)]
    have hSc : S ^ 2 ≤ 1.15021 * u * c := by rw [hc]; nlinarith
    calc 4 * D * S ^ 2 ≤ 4 * D * (1.15021 * u * c) := by gcongr
      _ = 4.60084 * (D * u) * c := by ring
      _ = 4.60084 * (0.1866 ^ 2 * (τ ^ 2 / D)) * c := by rw [hDu]
      _ ≤ 0.0801 * (τ ^ 2 / D) * (2 * c) := by nlinarith [mul_nonneg hY0 hc0.le]
  have hθτ : θ * τ = 0.1866 * (τ ^ 2 / D) := by rw [hθ]; ring

  have hbc : (2 * π * |δ| * S / c) ^ 2 ≤ 0.19402 * (τ ^ 2 / D) := by
    rw [div_pow, div_le_iff₀ (by positivity), e4]
    have hSu : S ^ 2 ≤ u := by rw [hu]; exact pow_le_pow_left₀ hS0 hSθ 2
    have hc2 : 0.7179 ≤ c ^ 2 := by nlinarith
    calc 4 * D * S ^ 2 ≤ 4 * (D * u) := by nlinarith [mul_le_mul_of_nonneg_left hSu hD0.le]
      _ = 4 * (0.1866 ^ 2 * (τ ^ 2 / D)) := by rw [hDu]
      _ ≤ 0.19402 * (τ ^ 2 / D) * c ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hc2 hY0]
  obtain ⟨hsq1, hsq2⟩ := sqrt_consts (c := c) (by linarith)
  have hpre : (1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)) ≤
      0.588 * (τ ^ 2 / D) := by
    have := mul_le_mul (add_le_add_left hbc 1) hsq1 (Real.sqrt_nonneg _) (by positivity)
    nlinarith
  have hpre0 : 0 ≤ (1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)) := by
    positivity
  refine h.trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  calc Real.exp (-(θ * τ) + (2 * π * |δ| * S) ^ 2 / (2 * c)) *
        ((1 + (2 * π * |δ| * S / c) ^ 2) * √(π / (c / 2)) + √π / (c * √(c / 2)))
      ≤ Real.exp (-0.1065 * (τ ^ 2 / D)) * (0.588 * (τ ^ 2 / D)) :=
        mul_le_mul (Real.exp_le_exp.2 (by linarith)) hpre hpre0 (Real.exp_pos _).le
    _ = _ := by ring

theorem Gr_zero_eq (s : ℂ) (δ : ℝ) :
    Gr s δ 0 = ∫ t in Ioi (0:ℝ), (t : ℂ) ^ (s - 1) *
      (((t ^ 2 * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) * cexp (2 * π * I * δ * t)) := by
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (show (0:ℝ) < t from ht))
  simp only [Jr, Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one]
  have e1 : (t : ℂ) ^ (s + 1) = (t : ℂ) ^ (s - 1) * (t : ℂ) ^ 2 := by
    rw [show s + 1 = (s - 1) + 2 by ring, Complex.cpow_add _ _ ht']
    norm_cast
  rw [e1]
  push_cast
  rw [Complex.exp_add]
  ring_nf

end TernaryGoldbach.Explicit
end

-- TernaryGoldbach.Explicit.GMellin
noncomputable section
open Complex MeasureTheory Set Filter Asymptotics
open scoped Real Topology

namespace TernaryGoldbach.Explicit

noncomputable def fδ (δ t : ℝ) : ℂ :=
  ((t ^ 2 * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) * cexp (2 * π * I * δ * t)

theorem mellin_fδ (δ : ℝ) (s : ℂ) : mellin (fδ δ) s = Gr s δ 0 := by
  rw [Gr_zero_eq, mellin]
  rfl

theorem norm_fδ (δ t : ℝ) : ‖fδ δ t‖ = t ^ 2 * Real.exp (-t ^ 2 / 2) := by
  rw [fδ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have : ‖cexp (2 * π * I * δ * t)‖ = 1 := by
    rw [Complex.norm_exp]; simp
  rw [this, mul_one]

theorem continuous_fδ (δ : ℝ) : Continuous (fδ δ) := by
  unfold fδ; fun_prop

theorem fδ_isBigO_top (δ : ℝ) : fδ δ =O[atTop] fun t => Real.exp (-1 * t) := by
  refine Asymptotics.IsBigO.of_bound (Real.exp 4) ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [norm_fδ, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

  have h1 : t ^ 2 ≤ 2 * Real.exp t := by
    have := Real.quadratic_le_exp_of_nonneg ht
    nlinarith [Real.exp_pos t]
  have h2 : Real.exp t * Real.exp (-t ^ 2 / 2) ≤ Real.exp 2 * Real.exp (-1 * t) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (t - 2)])
  have h3 : 2 * Real.exp 2 ≤ Real.exp 4 := by
    have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [this]
    have := Real.add_one_le_exp (2:ℝ)
    nlinarith [Real.exp_pos 2]
  calc t ^ 2 * Real.exp (-t ^ 2 / 2) ≤ 2 * Real.exp t * Real.exp (-t ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 * (Real.exp t * Real.exp (-t ^ 2 / 2)) := by ring
    _ ≤ 2 * (Real.exp 2 * Real.exp (-1 * t)) := by gcongr
    _ = 2 * Real.exp 2 * Real.exp (-1 * t) := by ring
    _ ≤ Real.exp 4 * Real.exp (-1 * t) := by gcongr

theorem fδ_isBigO_bot (δ : ℝ) : fδ δ =O[𝓝[>] 0] fun t : ℝ => t ^ (-(-2 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [norm_fδ, neg_neg, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _), one_mul,
    Real.rpow_two]
  have : Real.exp (-t ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg t])
  nlinarith [sq_nonneg t]

theorem differentiableAt_G (δ : ℝ) {s : ℂ} (hs : -2 < s.re) :
    DifferentiableAt ℂ (fun s => Gr s δ 0) s := by
  have h := mellin_differentiableAt_of_isBigO_rpow_exp (f := fδ δ) (a := 1) (b := -2) one_pos
    ((continuous_fδ δ).locallyIntegrable.locallyIntegrableOn _) (fδ_isBigO_top δ) (fδ_isBigO_bot δ) hs
  have e : mellin (fδ δ) = fun s => Gr s δ 0 := funext (mellin_fδ δ)
  rwa [e] at h

noncomputable def Kδ (δ : ℝ) : ℝ :=
  ∫ r in Ioi (0:ℝ), (r ^ (1 / 2 : ℝ) + r ^ (5 / 2 : ℝ)) *
    Real.exp (-(Real.cos (2 * 0.28) / 2) * r ^ 2 + (2 * π * |δ| * |Real.sin 0.28|) * r)

theorem cos_056_pos : 0 < Real.cos (2 * 0.28) / 2 := by
  have := Real.cos_pos_of_mem_Ioo (x := 2 * 0.28) ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_gt_three]⟩
  positivity

theorem norm_G_le_strip (δ : ℝ) {s : ℂ} (h1 : -1 / 2 ≤ s.re) (h2 : s.re ≤ 3 / 2) :
    ‖Gr s δ 0‖ ≤ Kδ δ * Real.exp (-(0.28 * |s.im|)) := by
  set θ : ℝ := if 0 ≤ s.im then 0.28 else -0.28 with hθ
  have habs : |θ| = 0.28 := by rw [hθ]; split_ifs <;> norm_num
  have hθ4 : |θ| < π / 4 := by rw [habs]; linarith [Real.pi_gt_three]
  have hsg : 0 ≤ θ * s.im := by
    rw [hθ]; split_ifs with h
    · exact mul_nonneg (by norm_num) h
    · push Not at h; nlinarith
  have hcos : Real.cos (2 * θ) = Real.cos (2 * 0.28) := by
    rw [hθ]; split_ifs
    · rfl
    · rw [show (2:ℝ) * -0.28 = -(2 * 0.28) by ring, Real.cos_neg]
  have hsin : |Real.sin θ| = |Real.sin 0.28| := by
    rw [hθ]; split_ifs
    · rfl
    · rw [Real.sin_neg, abs_neg]
  have h := norm_Gr_le s δ hθ4 (by linarith) hsg
  rw [habs, hcos, hsin] at h
  refine h.trans ?_
  rw [mul_comm (Kδ δ)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hc := cos_056_pos
  have hi1 := integrableOn_rpow_mul_exp_quad (p := 1 / 2) (b := 2 * π * |δ| * |Real.sin 0.28|)
    (by norm_num) hc
  have hi2 := integrableOn_rpow_mul_exp_quad (p := 5 / 2) (b := 2 * π * |δ| * |Real.sin 0.28|)
    (by norm_num) hc
  have hi : IntegrableOn (fun r : ℝ => (r ^ (1 / 2 : ℝ) + r ^ (5 / 2 : ℝ)) *
      Real.exp (-(Real.cos (2 * 0.28) / 2) * r ^ 2 + (2 * π * |δ| * |Real.sin 0.28|) * r)) (Ioi 0) := by
    have := hi1.add hi2
    refine this.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]; ring
  refine setIntegral_mono_on (integrableOn_rpow_mul_exp_quad (by linarith) hc) hi measurableSet_Ioi
    fun r hr => ?_
  have hr' : (0:ℝ) < r := hr
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rcases le_total r 1 with hr1 | hr1
  · have := Real.rpow_le_rpow_of_exponent_ge hr' hr1 (show (1 / 2 : ℝ) ≤ s.re + 1 by linarith)
    have := Real.rpow_nonneg hr'.le (5 / 2 : ℝ)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le hr1 (show s.re + 1 ≤ 5 / 2 by linarith)
    have := Real.rpow_nonneg hr'.le (1 / 2 : ℝ)
    linarith

end TernaryGoldbach.Explicit
end

-- TernaryGoldbach.CircleMethod
noncomputable section
open Complex MeasureTheory intervalIntegral Finset

namespace TernaryGoldbach

noncomputable def e (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * t)

theorem e_add (s t : ℝ) : e (s + t) = e s * e t := by
  simp only [e, ofReal_add, mul_add, Complex.exp_add]

theorem e_zero : e 0 = 1 := by simp [e]

theorem continuous_e : Continuous e := by
  unfold e; fun_prop

theorem norm_e (t : ℝ) : ‖e t‖ = 1 := by
  unfold e
  simp [Complex.norm_exp]

theorem integral_e_int (k : ℤ) :
    ∫ α in (0:ℝ)..1, e (k * α) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [e_zero]
  · have hc : (2 * Real.pi * I * k : ℂ) ≠ 0 := by
      have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, I_ne_zero, this]
    have : (fun α : ℝ => e (k * α)) = fun α : ℝ => Complex.exp ((2 * Real.pi * I * k) * α) := by
      funext α; simp only [e]; push_cast; ring_nf
    rw [this, integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * I * k * ((1:ℝ):ℂ)) = 1 := by
      rw [← Complex.exp_int_mul_two_pi_mul_I k]; push_cast; ring_nf
    simp only [ofReal_one, mul_one] at h1
    simp [h1]

noncomputable def expSum (X : ℕ) (a : ℕ → ℂ) (α : ℝ) : ℂ :=
  ∑ n ∈ range (X + 1), a n * e (n * α)

theorem continuous_expSum (X : ℕ) (a : ℕ → ℂ) : Continuous (expSum X a) := by
  unfold expSum
  exact continuous_finsetSum _ fun n _ =>
    continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))

theorem integral_const_mul_e_int (z : ℂ) (k : ℤ) :
    ∫ α in (0:ℝ)..1, z * e (k * α) = if k = 0 then z else 0 := by
  rw [intervalIntegral.integral_const_mul, integral_e_int]
  split_ifs <;> simp

theorem intervalIntegrable_const_mul_e (z : ℂ) (k : ℤ) :
    IntervalIntegrable (fun α : ℝ => z * e (k * α)) volume 0 1 :=
  (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

theorem integral_sum_e {ι : Type*} (s : Finset ι) (z : ι → ℂ) (k : ι → ℤ) :
    ∫ α in (0:ℝ)..1, ∑ i ∈ s, z i * e (k i * α) = ∑ i ∈ s, if k i = 0 then z i else 0 := by
  rw [intervalIntegral.integral_finsetSum fun i _ => intervalIntegrable_const_mul_e (z i) (k i)]
  exact sum_congr rfl fun i _ => integral_const_mul_e_int _ _

theorem circle_identity (X N : ℕ) (a b c : ℕ → ℂ) :
    ∫ α in (0:ℝ)..1, expSum X a α * expSum X b α * expSum X c α * e (-(N * α)) =
      ∑ n₁ ∈ range (X + 1), ∑ n₂ ∈ range (X + 1), ∑ n₃ ∈ range (X + 1),
        if n₁ + n₂ + n₃ = N then a n₁ * b n₂ * c n₃ else 0 := by
  have key : ∀ α : ℝ, expSum X a α * expSum X b α * expSum X c α * e (-(N * α)) =
      ∑ n₁ ∈ range (X + 1), ∑ n₂ ∈ range (X + 1), ∑ n₃ ∈ range (X + 1),
        a n₁ * b n₂ * c n₃ * e (((n₁ + n₂ + n₃ : ℕ) - N : ℤ) * α) := by
    intro α
    rw [expSum, expSum, expSum, sum_mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun n₁ _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun n₂ _ => ?_
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun n₃ _ => ?_
    have : (((n₁ + n₂ + n₃ : ℕ) - N : ℤ) : ℝ) * α = n₁ * α + n₂ * α + n₃ * α + -(N * α) := by
      push_cast; ring
    rw [this, e_add, e_add, e_add]
    ring
  set R := range (X + 1)
  have flat : ∀ α : ℝ, expSum X a α * expSum X b α * expSum X c α * e (-(N * α)) =
      ∑ t ∈ R ×ˢ (R ×ˢ R), a t.1 * b t.2.1 * c t.2.2 *
        e (((t.1 + t.2.1 + t.2.2 : ℕ) - N : ℤ) * α) := by
    intro α
    rw [key, sum_product]
    refine sum_congr rfl fun n₁ _ => ?_
    rw [sum_product]
  simp_rw [flat]
  rw [integral_sum_e, sum_product]
  refine sum_congr rfl fun n₁ _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun n₂ _ => sum_congr rfl fun n₃ _ => ?_
  simp only [sub_eq_zero, Nat.cast_inj]

theorem conj_e (t : ℝ) : (starRingEnd ℂ) (e t) = e (-t) := by
  simp only [e, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I, map_ofNat, ofReal_neg]
  ring_nf

theorem integral_norm_sq_expSum (X : ℕ) (a : ℕ → ℂ) :
    ∫ α in (0:ℝ)..1, ‖expSum X a α‖ ^ 2 = ∑ n ∈ range (X + 1), ‖a n‖ ^ 2 := by
  set R := range (X + 1)
  have key : ∀ α : ℝ, ((‖expSum X a α‖ ^ 2 : ℝ) : ℂ) =
      ∑ t ∈ R ×ˢ R, a t.1 * (starRingEnd ℂ) (a t.2) * e (((t.1 : ℤ) - t.2 : ℤ) * α) := by
    intro α
    rw [ofReal_pow, ← Complex.mul_conj', expSum, map_sum, sum_mul_sum, sum_product]
    refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
    rw [map_mul, conj_e]
    have : (((m : ℤ) - n : ℤ) : ℝ) * α = m * α + -(n * α) := by push_cast; ring
    rw [this, e_add]
    ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [key]
  rw [integral_sum_e, sum_product]
  push_cast
  refine sum_congr rfl fun m _ => ?_
  rw [sum_eq_single m]
  · simp [Complex.mul_conj']
  · intro n _ hnm
    have : ((m : ℤ) - n) ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast (Ne.symm hnm)
    simp [this]
  · intro h; exact absurd ‹m ∈ R› h

theorem le_sqrt_mul_sqrt_of_forall {P A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → P ≤ (t * A + C / t) / 2) : P ≤ √A * √C := by
  by_contra hP
  push Not at hP
  have hP0 : 0 < P := lt_of_le_of_lt (by positivity) hP
  rcases hA.eq_or_lt with hA0 | hA0
  · subst hA0
    have := h ((C + 1) / P) (by positivity)
    rw [mul_zero, zero_add, div_div_eq_mul_div] at this
    have h2 : C * P / (C + 1) < 2 * P := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  rcases hC.eq_or_lt with hC0 | hC0
  · subst hC0
    have := h (P / (A + 1)) (by positivity)
    rw [zero_div, add_zero, div_mul_eq_mul_div] at this
    have h2 : P * A / (A + 1) < 2 * P := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hsA := Real.sqrt_pos.2 hA0
  have hsC := Real.sqrt_pos.2 hC0
  have := h (√C / √A) (by positivity)
  have e1 : √C / √A * A = √A * √C := by
    field_simp; nlinarith [Real.mul_self_sqrt hA]
  have e2 : C / (√C / √A) = √A * √C := by
    field_simp; nlinarith [Real.mul_self_sqrt hC]
  rw [e1, e2] at this
  linarith

theorem setIntegral_norm_sq_expSum (X : ℕ) (a : ℕ → ℂ) :
    ∫ α in Set.Ioc (0:ℝ) 1, ‖expSum X a α‖ ^ 2 = ∑ n ∈ range (X + 1), ‖a n‖ ^ 2 := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_norm_sq_expSum]

theorem setIntegral_norm_mul_norm_expSum_le (X : ℕ) (b c : ℕ → ℂ) :
    ∫ α in Set.Ioc (0:ℝ) 1, ‖expSum X b α‖ * ‖expSum X c α‖ ≤
      √(∑ n ∈ range (X + 1), ‖b n‖ ^ 2) * √(∑ n ∈ range (X + 1), ‖c n‖ ^ 2) := by
  have hb := (continuous_expSum X b).norm
  have hc := (continuous_expSum X c).norm
  apply le_sqrt_mul_sqrt_of_forall (sum_nonneg fun _ _ => by positivity)
    (sum_nonneg fun _ _ => by positivity)
  intro t ht
  rw [← setIntegral_norm_sq_expSum X b, ← setIntegral_norm_sq_expSum X c]
  calc ∫ α in Set.Ioc (0:ℝ) 1, ‖expSum X b α‖ * ‖expSum X c α‖
      ≤ ∫ α in Set.Ioc (0:ℝ) 1, (t * ‖expSum X b α‖ ^ 2 + ‖expSum X c α‖ ^ 2 / t) / 2 := by
        refine setIntegral_mono (hb.mul hc).integrableOn_Ioc
          (by fun_prop : Continuous fun α =>
            (t * ‖expSum X b α‖ ^ 2 + ‖expSum X c α‖ ^ 2 / t) / 2).integrableOn_Ioc ?_
        intro α
        set x := ‖expSum X b α‖
        set y := ‖expSum X c α‖
        have : 0 ≤ (t * x - y) ^ 2 / t := by positivity
        have e : (t * x - y) ^ 2 / t = t * x ^ 2 + y ^ 2 / t - 2 * (x * y) := by
          field_simp; ring
        linarith
    _ = (t * ∫ α in Set.Ioc (0:ℝ) 1, ‖expSum X b α‖ ^ 2) / 2 +
          ((∫ α in Set.Ioc (0:ℝ) 1, ‖expSum X c α‖ ^ 2) / t) / 2 := by
        rw [MeasureTheory.integral_div, MeasureTheory.integral_add, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_div, add_div]
        · exact (by fun_prop : Continuous fun α => t * ‖expSum X b α‖ ^ 2).integrableOn_Ioc
        · exact (by fun_prop : Continuous fun α => ‖expSum X c α‖ ^ 2 / t).integrableOn_Ioc
    _ = _ := by ring

noncomputable def circleIntegrand (X N : ℕ) (a b c : ℕ → ℂ) (α : ℝ) : ℂ :=
  expSum X a α * expSum X b α * expSum X c α * e (-(N * α))

theorem continuous_circleIntegrand (X N : ℕ) (a b c : ℕ → ℂ) :
    Continuous (circleIntegrand X N a b c) := by
  unfold circleIntegrand
  exact (((continuous_expSum X a).mul (continuous_expSum X b)).mul (continuous_expSum X c)).mul
    (continuous_e.comp (continuous_const.mul continuous_id).neg)

theorem norm_integral_minor_le (X N : ℕ) (a b c : ℕ → ℂ) {M : Set ℝ} (hM : MeasurableSet M)
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ α ∈ Set.Ioc (0:ℝ) 1 \ M, ‖expSum X a α‖ ≤ B) :
    ‖∫ α in Set.Ioc (0:ℝ) 1 \ M, circleIntegrand X N a b c α‖ ≤
      B * (√(∑ n ∈ range (X + 1), ‖b n‖ ^ 2) * √(∑ n ∈ range (X + 1), ‖c n‖ ^ 2)) := by
  have hbc : Continuous fun α => B * (‖expSum X b α‖ * ‖expSum X c α‖) := by
    have := continuous_expSum X b; have := continuous_expSum X c; fun_prop
  calc ‖∫ α in Set.Ioc (0:ℝ) 1 \ M, circleIntegrand X N a b c α‖
      ≤ ∫ α in Set.Ioc (0:ℝ) 1 \ M, ‖circleIntegrand X N a b c α‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ α in Set.Ioc (0:ℝ) 1 \ M, B * (‖expSum X b α‖ * ‖expSum X c α‖) := by
        refine setIntegral_mono_on
          ((continuous_circleIntegrand X N a b c).norm.integrableOn_Ioc.mono_set Set.sdiff_subset)
          (hbc.integrableOn_Ioc.mono_set Set.sdiff_subset) (measurableSet_Ioc.diff hM) ?_
        intro α hα
        simp only [circleIntegrand, norm_mul, norm_e, mul_one]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hB α hα) (by positivity)
    _ ≤ ∫ α in Set.Ioc (0:ℝ) 1, B * (‖expSum X b α‖ * ‖expSum X c α‖) :=
        setIntegral_mono_set hbc.integrableOn_Ioc
          (Filter.Eventually.of_forall fun _ => by positivity)
          (Filter.Eventually.of_forall fun _ hx => hx.1)
    _ = B * ∫ α in Set.Ioc (0:ℝ) 1, ‖expSum X b α‖ * ‖expSum X c α‖ :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_norm_mul_norm_expSum_le X b c) hB0

theorem isSumOfThreePrimes_of_sum_ne_zero (X N : ℕ) (a b c : ℕ → ℂ)
    (ha : ∀ n, a n ≠ 0 → n.Prime) (hb : ∀ n, b n ≠ 0 → n.Prime) (hc : ∀ n, c n ≠ 0 → n.Prime)
    (h : (∑ n₁ ∈ range (X + 1), ∑ n₂ ∈ range (X + 1), ∑ n₃ ∈ range (X + 1),
        if n₁ + n₂ + n₃ = N then a n₁ * b n₂ * c n₃ else 0) ≠ 0) :
    IsSumOfThreePrimes N := by
  obtain ⟨n₁, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨n₂, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨n₃, -, h⟩ := exists_ne_zero_of_sum_ne_zero h
  split_ifs at h with hN
  · refine ⟨n₁, n₂, n₃, ha _ ?_, hb _ ?_, hc _ ?_, hN⟩ <;> intro h0 <;> simp [h0] at h
  · exact absurd rfl h

theorem isSumOfThreePrimes_of_circle (X N : ℕ) (a b c : ℕ → ℂ)
    (ha : ∀ n, a n ≠ 0 → n.Prime) (hb : ∀ n, b n ≠ 0 → n.Prime) (hc : ∀ n, c n ≠ 0 → n.Prime)
    {M : Set ℝ} (hM : MeasurableSet M) {L B : ℝ} (hB0 : 0 ≤ B)
    (hmajor : L ≤ (∫ α in Set.Ioc (0:ℝ) 1 ∩ M, circleIntegrand X N a b c α).re)
    (hminor : ∀ α ∈ Set.Ioc (0:ℝ) 1 \ M, ‖expSum X a α‖ ≤ B)
    (hineq : B * (√(∑ n ∈ range (X + 1), ‖b n‖ ^ 2) * √(∑ n ∈ range (X + 1), ‖c n‖ ^ 2)) < L) :
    IsSumOfThreePrimes N := by
  apply isSumOfThreePrimes_of_sum_ne_zero X N a b c ha hb hc
  rw [← circle_identity]
  have hsplit := integral_inter_add_sdiff hM
    ((continuous_circleIntegrand X N a b c).integrableOn_Ioc (a := 0) (b := 1) (μ := volume))
  have htot : ∫ α in (0:ℝ)..1, expSum X a α * expSum X b α * expSum X c α * e (-(N * α)) =
      ∫ α in Set.Ioc (0:ℝ) 1, circleIntegrand X N a b c α :=
    intervalIntegral.integral_of_le zero_le_one
  rw [htot, ← hsplit]
  intro h0
  have hmin := norm_integral_minor_le X N a b c hM hB0 hminor
  have hre := congrArg Complex.re h0
  rw [add_re, zero_re] at hre
  have := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hmin)
  linarith

noncomputable def expTsum (a : ℕ → ℂ) (α : ℝ) : ℂ := ∑' n, a n * e (n * α)

theorem norm_mul_e (z : ℂ) (t : ℝ) : ‖z * e t‖ = ‖z‖ := by
  rw [norm_mul, norm_e, mul_one]

theorem abs_e (t : ℝ) : ‖e t‖ = 1 := norm_e t

theorem continuous_expTsum {a : ℕ → ℂ} (ha : Summable fun n => ‖a n‖) :
    Continuous (expTsum a) :=
  continuous_tsum (fun _ => continuous_const.mul (continuous_e.comp
    (continuous_const.mul continuous_id))) ha (fun _ _ => (norm_mul_e _ _).le)

theorem setIntegral_const_mul_e_int (z : ℂ) (k : ℤ) :
    ∫ α in Set.Ioc (0:ℝ) 1, z * e (k * α) = if k = 0 then z else 0 := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_const_mul_e_int]

theorem circle_identity_tsum (N : ℕ) {a b c : ℕ → ℂ} (ha : Summable fun n => ‖a n‖)
    (hb : Summable fun n => ‖b n‖) (hc : Summable fun n => ‖c n‖) :
    IntegrableOn (fun α => expTsum a α * expTsum b α * expTsum c α * e (-(N * α)))
        (Set.Ioc 0 1) ∧
      ∫ α in Set.Ioc (0:ℝ) 1, expTsum a α * expTsum b α * expTsum c α * e (-(N * α)) =
        ∑ n₁ ∈ range (N + 1), ∑ n₂ ∈ range (N + 1), ∑ n₃ ∈ range (N + 1),
          if n₁ + n₂ + n₃ = N then a n₁ * b n₂ * c n₃ else 0 := by
  have hcont : Continuous fun α => expTsum a α * expTsum b α * expTsum c α * e (-(N * α)) :=
    (((continuous_expTsum ha).mul (continuous_expTsum hb)).mul (continuous_expTsum hc)).mul
      (continuous_e.comp (continuous_const.mul continuous_id).neg)
  refine ⟨hcont.integrableOn_Ioc, ?_⟩

  have hab : Summable fun z : ℕ × ℕ => ‖a z.1‖ * ‖b z.2‖ :=
    summable_mul_of_summable_norm (f := fun n => ‖a n‖) (g := fun n => ‖b n‖)
      (by simpa using ha) (by simpa using hb)
  have habc : Summable fun t : (ℕ × ℕ) × ℕ => ‖a t.1.1‖ * ‖b t.1.2‖ * ‖c t.2‖ :=
    summable_mul_of_summable_norm (f := fun z : ℕ × ℕ => ‖a z.1‖ * ‖b z.2‖)
      (g := fun n => ‖c n‖) (by simpa using hab) (by simpa using hc)
  set F : (ℕ × ℕ) × ℕ → ℝ → ℂ := fun t α =>
    a t.1.1 * b t.1.2 * c t.2 * e (((t.1.1 + t.1.2 + t.2 : ℕ) - N : ℤ) * α)
  have hF : ∀ α : ℝ, expTsum a α * expTsum b α * expTsum c α * e (-(N * α)) = ∑' t, F t α := by
    intro α
    have h1 : Summable fun n => ‖a n * e (n * α)‖ := by simpa [norm_mul, abs_e] using ha
    have h2 : Summable fun n => ‖b n * e (n * α)‖ := by simpa [norm_mul, abs_e] using hb
    have h3 : Summable fun n => ‖c n * e (n * α)‖ := by simpa [norm_mul, abs_e] using hc
    have h12 : Summable fun z : ℕ × ℕ => ‖a z.1 * e (z.1 * α) * (b z.2 * e (z.2 * α))‖ := by
      simpa [norm_mul, abs_e] using hab
    rw [expTsum, expTsum, expTsum, tsum_mul_tsum_of_summable_norm h1 h2,
      tsum_mul_tsum_of_summable_norm h12 h3, ← tsum_mul_right]
    refine tsum_congr fun t => ?_
    simp only [F]
    have : (((t.1.1 + t.1.2 + t.2 : ℕ) - N : ℤ) : ℝ) * α =
        t.1.1 * α + t.1.2 * α + t.2 * α + -(N * α) := by push_cast; ring
    rw [this, e_add, e_add, e_add]
    ring
  simp_rw [hF]
  have hFint : ∀ t, Integrable (F t) (volume.restrict (Set.Ioc (0:ℝ) 1)) := fun t =>
    (continuous_const.mul (continuous_e.comp (continuous_const.mul continuous_id))).integrableOn_Ioc
  have hFnorm : ∀ t, ∫ α in Set.Ioc (0:ℝ) 1, ‖F t α‖ = ‖a t.1.1‖ * ‖b t.1.2‖ * ‖c t.2‖ := by
    intro t
    simp [F, norm_mul, abs_e]
  rw [← integral_tsum_of_summable_integral_norm hFint (by simpa only [hFnorm] using habc)]
  simp only [F, setIntegral_const_mul_e_int, sub_eq_zero, Nat.cast_inj]
  rw [tsum_eq_sum (s := (range (N + 1) ×ˢ range (N + 1)) ×ˢ range (N + 1))]
  · rw [sum_product, sum_product]
  · intro t ht
    rw [ite_eq_right]
    intro h
    apply ht
    simp only [mem_product, mem_range]
    omega

end TernaryGoldbach
end

-- TernaryGoldbach.MinorArcs.Montgomery
noncomputable section
open Finset Complex
open ArithmeticFunction (moebius)
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach

theorem e_eq_one_iff (t : ℝ) : e t = 1 ↔ ∃ n : ℤ, t = n := by
  rw [e, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, I_ne_zero]
    have : ((t : ℂ) - n) * (2 * Real.pi * I) = 0 := by rw [sub_mul, ← hn]; ring
    have := (mul_eq_zero.1 this).resolve_right hpi
    exact_mod_cast sub_eq_zero.1 this
  · rintro ⟨n, rfl⟩; exact ⟨n, by push_cast; ring⟩

theorem e_nat_mul' (b : ℕ) (t : ℝ) : e (b * t) = e t ^ b := by
  rw [e, e, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem sum_e_range (m n : ℕ) (hm : 1 ≤ m) :
    ∑ b ∈ range m, e (b * n / m) = if m ∣ n then (m : ℂ) else 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hterm : ∀ b : ℕ, e (b * n / m) = e (n / m) ^ b := fun b => by
    rw [← e_nat_mul']; congr 1; ring
  simp_rw [hterm]
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have : e ((m : ℝ) * k / m) = 1 := (e_eq_one_iff _).2 ⟨k, by push_cast; field_simp⟩
    push_cast
    simp [this]
  · have hne : e (n / m) ≠ 1 := by
      intro h
      obtain ⟨k, hk⟩ := (e_eq_one_iff _).1 h
      apply hdvd
      have : (n : ℝ) = m * k := by field_simp at hk; linarith
      have hk0 : (0 : ℤ) ≤ k := by
        by_contra hneg; push Not at hneg
        have : (k : ℝ) < 0 := by exact_mod_cast hneg
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith [show (0 : ℝ) < m by positivity]
      have hz : (n : ℤ) = m * k := by exact_mod_cast this
      refine ⟨k.toNat, ?_⟩
      have : ((n : ℕ) : ℤ) = ((m * k.toNat : ℕ) : ℤ) := by
        push_cast; rw [Int.toNat_of_nonneg hk0]; exact hz
      exact_mod_cast this
    rw [geom_sum_eq hne]
    have : e (n / m) ^ m = 1 := by
      rw [← e_nat_mul', (e_eq_one_iff _).2 ⟨n, by push_cast; field_simp⟩]
    rw [this]; simp

theorem sum_moebius_divisors (g : ℕ) (hg : 1 ≤ g) :
    ∑ d ∈ g.divisors, (μ d : ℂ) = if g = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℂ => f g)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  simp [ArithmeticFunction.intCoe_apply]

theorem ramanujan_coprime (q n : ℕ) (hq : 1 ≤ q) (hn : Nat.Coprime n q) :
    ∑ a ∈ (range q).filter q.Coprime, e (a * n / q) = μ q := by
  rw [sum_filter]

  have h1 : ∀ a ∈ range q, (if q.Coprime a then e (a * n / q) else 0) =
      ∑ d ∈ q.divisors, if d ∣ a then (μ d : ℂ) * e (a * n / q) else 0 := by
    intro a _
    have hg : 1 ≤ Nat.gcd q a := Nat.gcd_pos_of_pos_left _ (by omega)
    have := sum_moebius_divisors (Nat.gcd q a) hg
    rw [← sum_filter]
    have hfilt : q.divisors.filter (· ∣ a) = (Nat.gcd q a).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    rw [hfilt, ← sum_mul, this]
    simp only [Nat.Coprime]
    split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]

  have h2 : ∀ d ∈ q.divisors, (∑ a ∈ range q, if d ∣ a then (μ d : ℂ) * e (a * n / q) else 0) =
      if d = q then (μ q : ℂ) else 0 := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨m, hm⟩, _⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
    have hm1 : 1 ≤ m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
    rw [← sum_filter, ← mul_sum]
    have himg : (range q).filter (d ∣ ·) = (range m).map ⟨(d * ·), mul_right_injective₀ hd0.ne'⟩ := by
      ext a
      simp only [mem_filter, mem_range, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨ha, ⟨b, rfl⟩⟩
        exact ⟨b, by rw [hm] at ha; exact (Nat.mul_lt_mul_left hd0).1 ha, rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨by rw [hm]; exact (Nat.mul_lt_mul_left hd0).2 hb, dvd_mul_right _ _⟩
    rw [himg, sum_map]
    have h3 : ∀ b ∈ range m, e (((d * b : ℕ) : ℝ) * n / q) = e (b * n / m) := by
      intro b _
      congr 1; rw [hm]; push_cast
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      field_simp
    simp only [Function.Embedding.coeFn_mk]
    rw [sum_congr rfl h3, sum_e_range m n hm1]
    by_cases hmn : m ∣ n
    · have hm1' : m = 1 := by
        have : m ∣ Nat.gcd n q := Nat.dvd_gcd hmn ⟨d, by rw [hm]; ring⟩
        rw [hn] at this; exact Nat.dvd_one.1 this
      have hdq : d = q := by rw [hm, hm1', mul_one]
      rw [if_pos hmn, if_pos hdq, hm1', hdq]; simp
    · rw [if_neg hmn, mul_zero, if_neg]
      rintro rfl
      apply hmn
      have : m = 1 := by
        have : d * m = d * 1 := by rw [← hm, mul_one]
        exact Nat.eq_of_mul_eq_mul_left hd0 this
      rw [this]; exact one_dvd _
  rw [sum_congr rfl h2, sum_ite_eq']
  simp [Nat.mem_divisors, show q ≠ 0 by omega]

theorem montgomery_ineq {r : ℕ} (hr : Squarefree r) (s : Finset ℕ) (a : ℕ → ℂ)
    (hs : ∀ n ∈ s, Nat.Coprime n r) (α : ℝ) :
    ‖∑ n ∈ s, a n * e (α * n)‖ ^ 2 ≤
      (Nat.totient r : ℝ) * ∑ b ∈ (range r).filter r.Coprime,
        ‖∑ n ∈ s, a n * e ((α + b / r) * n)‖ ^ 2 := by
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (by rintro rfl; exact not_squarefree_zero hr)
  set T := (range r).filter r.Coprime
  have hsum : ∑ b ∈ T, ∑ n ∈ s, a n * e ((α + b / r) * n) =
      (μ r : ℂ) * ∑ n ∈ s, a n * e (α * n) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun n hn => ?_
    have : ∀ b ∈ T, a n * e ((α + b / r) * n) = a n * e (α * n) * e (b * n / r) := by
      intro b _; rw [mul_assoc, ← e_add]; congr 2; ring
    rw [sum_congr rfl this, ← mul_sum, ramanujan_coprime r n hr1 (hs n hn)]
    ring
  have hμ : ‖(μ r : ℂ)‖ = 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree hr
  have h1 : ‖∑ n ∈ s, a n * e (α * n)‖ ≤ ∑ b ∈ T, ‖∑ n ∈ s, a n * e ((α + b / r) * n)‖ := by
    have := norm_sum_le T (fun b => ∑ n ∈ s, a n * e ((α + b / r) * n))
    rw [hsum, norm_mul, hμ, one_mul] at this; exact this
  have h2 := sq_sum_le_card_mul_sum_sq (s := T) (f := fun b => ‖∑ n ∈ s, a n * e ((α + b / r) * n)‖)
  have hcard : (#T : ℝ) = Nat.totient r := by rw [Nat.totient_eq_card_coprime]
  rw [hcard] at h2
  calc ‖∑ n ∈ s, a n * e (α * n)‖ ^ 2 ≤ (∑ b ∈ T, ‖∑ n ∈ s, a n * e ((α + b / r) * n)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

end TernaryGoldbach
end

-- TernaryGoldbach.Prelim.GaussInduced
noncomputable section
open Finset
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach

theorem sum_range_mul_split {M : Type*} [AddCommMonoid M] (g : ℕ → M) (N t : ℕ) :
    ∑ c ∈ range (N * t), g c = ∑ c₀ ∈ range N, ∑ j ∈ range t, g (c₀ + N * j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show N * (t + 1) = N * t + N by ring, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun c _ => ?_
    rw [add_comm]

theorem sum_periodic_e {N t : ℕ} (hN : 1 ≤ N) (ht : 1 ≤ t) (f : ℕ → ℂ)
    (hper : ∀ b, f (b + N) = f b) :
    ∑ c ∈ range (N * t), f c * e (c / (N * t)) =
      if t = 1 then ∑ c ∈ range N, f c * e (c / N) else 0 := by
  have hperk : ∀ b j, f (b + N * j) = f b := by
    intro b j
    induction j with
    | zero => simp
    | succ j ih => rw [show b + N * (j + 1) = (b + N * j) + N by ring, hper, ih]
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (by omega : t ≠ 0)
  rw [sum_range_mul_split]
  have h1 : ∀ c₀ ∈ range N, ∑ j ∈ range t, f (c₀ + N * j) * e (((c₀ + N * j : ℕ) : ℝ) / (N * t)) =
      f c₀ * e (c₀ / (N * t)) * ∑ j ∈ range t, e (j * 1 / t) := by
    intro c₀ _
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hperk, mul_assoc, ← e_add]
    congr 2
    push_cast
    field_simp
  rw [sum_congr rfl h1]
  have h2 := sum_e_range t 1 ht
  simp only [Nat.cast_one] at h2
  rw [← sum_mul, h2]
  by_cases ht1 : t = 1
  · subst ht1; simp
  · rw [ite_eq_right (by rwa [Nat.dvd_one]), ite_eq_right ht1, mul_zero]

theorem gauss_induced {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) (f : ℕ → ℂ)
    (hper : ∀ b, f (b + N) = f b) (hmul : ∀ a b, f (a * b) = f a * f b)
    (hzero : ∀ b, ¬ Nat.Coprime b N → f b = 0) :
    ∑ b ∈ (range (N * r)).filter (fun b => Nat.Coprime b (N * r)), f b * e (b / (N * r)) =
      μ r * f r * ∑ c ∈ range N, f c * e (c / N) := by
  rw [sum_filter]

  have h1 : ∀ b ∈ range (N * r), (if Nat.Coprime b (N * r) then f b * e (b / (N * r)) else 0) =
      ∑ d ∈ r.divisors, if d ∣ b then (μ d : ℂ) * (f b * e (b / (N * r))) else 0 := by
    intro b _
    have hg : 1 ≤ Nat.gcd r b := Nat.gcd_pos_of_pos_left _ (by omega)
    have hm := sum_moebius_divisors (Nat.gcd r b) hg
    rw [← sum_filter]
    have hfilt : r.divisors.filter (· ∣ b) = (Nat.gcd r b).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h1, h2⟩, by omega⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h1, by omega⟩, h2⟩
    rw [hfilt, ← sum_mul, hm]
    by_cases hbN : Nat.Coprime b N
    · by_cases hbr : Nat.gcd r b = 1
      · rw [ite_eq_left hbr, ite_eq_left (Nat.Coprime.mul_right hbN (Nat.coprime_comm.1 hbr)), one_mul]
      · rw [ite_eq_right hbr, zero_mul, ite_eq_right]
        intro h
        exact hbr (Nat.coprime_comm.1 (Nat.Coprime.coprime_mul_left_right h))
    · rw [hzero b hbN, zero_mul]; split_ifs <;> simp
  rw [sum_congr rfl h1, sum_comm]

  have h2 : ∀ d ∈ r.divisors, (∑ b ∈ range (N * r),
      if d ∣ b then (μ d : ℂ) * (f b * e (b / (N * r))) else 0) =
      if d = r then (μ r : ℂ) * f r * ∑ c ∈ range N, f c * e (c / N) else 0 := by
    intro d hd
    rw [Nat.mem_divisors] at hd
    obtain ⟨⟨t, ht⟩, _⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
    have ht1 : 1 ≤ t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
    rw [← sum_filter, ← mul_sum]
    have himg : (range (N * r)).filter (d ∣ ·) =
        (range (N * t)).map ⟨(d * ·), mul_right_injective₀ hd0.ne'⟩ := by
      ext b
      simp only [mem_filter, mem_range, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hb, ⟨c, rfl⟩⟩
        refine ⟨c, ?_, rfl⟩
        rw [ht, show N * (d * t) = d * (N * t) by ring] at hb
        exact (Nat.mul_lt_mul_left hd0).1 hb
      · rintro ⟨c, hc, rfl⟩
        refine ⟨?_, dvd_mul_right _ _⟩
        rw [ht, show N * (d * t) = d * (N * t) by ring]
        exact (Nat.mul_lt_mul_left hd0).2 hc
    rw [himg, sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have h3 : ∀ c ∈ range (N * t), f (d * c) * e (((d * c : ℕ) : ℝ) / (N * r)) =
        f d * (f c * e (c / (N * t))) := by
      intro c _
      rw [hmul, mul_assoc]
      congr 3
      rw [ht]; push_cast
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      field_simp
    rw [sum_congr rfl h3, ← mul_sum]
    have h4 := sum_periodic_e hN ht1 f hper
    rw [h4]
    by_cases htt : t = 1
    · have hdr : d = r := by rw [ht, htt, mul_one]
      subst hdr
      rw [ite_eq_left htt, ite_eq_left rfl]; ring
    · rw [ite_eq_right htt, mul_zero, mul_zero, ite_eq_right]
      intro hdr
      apply htt
      have : d * t = d * 1 := by rw [← ht, hdr, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hd0 this
  rw [sum_congr rfl h2, sum_ite_eq']
  simp [Nat.mem_divisors, show r ≠ 0 by omega]

theorem sum_zmod_eq_sum_range {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M] (F : ZMod N → M) :
    ∑ x : ZMod N, F x = ∑ c ∈ range N, F (c : ZMod N) := by
  refine Finset.sum_nbij' (fun x : ZMod N => x.val) (fun c : ℕ => (c : ZMod N)) ?_ ?_ ?_ ?_ ?_
  · intro x _; exact Finset.mem_range.2 (ZMod.val_lt x)
  · intro c _; exact Finset.mem_univ _
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro c hc; exact ZMod.val_cast_of_lt (Finset.mem_range.1 hc)
  · intro x _; rw [ZMod.natCast_zmod_val]

theorem stdAddChar_natCast_eq_e {N : ℕ} [NeZero N] (c : ℕ) :
    (ZMod.stdAddChar (c : ZMod N) : ℂ) = e (c / N) := by
  have h := ZMod.stdAddChar_coe (N := N) (c : ℤ)
  simp only [Int.cast_natCast] at h
  rw [h, e]
  congr 1
  push_cast
  ring

theorem gaussSum_eq_sum_range {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    gaussSum χ ZMod.stdAddChar = ∑ c ∈ range N, χ (c : ZMod N) * e (c / N) := by
  rw [gaussSum, sum_zmod_eq_sum_range]
  refine sum_congr rfl fun c _ => ?_
  rw [stdAddChar_natCast_eq_e]

theorem norm_sq_gaussSum_of_isPrimitive {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ.IsPrimitive) : ‖gaussSum χ ZMod.stdAddChar‖ ^ 2 = N := by
  classical
  set ψ : AddChar (ZMod N) ℂ := ZMod.stdAddChar
  set τ := gaussSum χ ψ
  have hψ : ψ.IsPrimitive := ZMod.isPrimitive_stdAddChar N
  have hconj : ∀ x : ZMod N, (starRingEnd ℂ) (ψ x) = ψ (-x) := by
    intro x
    rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (by simp [ψ, ZMod.stdAddChar_apply, Circle.norm_coe])]
  set K : ℝ := ∑ a : ZMod N, ‖χ a‖ ^ 2
  have hK : 0 < K := by
    have : ‖χ 1‖ ^ 2 ≤ K :=
      Finset.single_le_sum (f := fun a => ‖χ a‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ _)
    rw [map_one, norm_one] at this
    linarith

  have hA1 : ∑ a : ZMod N, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 = K * ‖τ‖ ^ 2 := by
    simp_rw [gaussSum_mulShift_of_isPrimitive ψ hχ, norm_mul, mul_pow, ← Finset.sum_mul]
    congr 1
    refine sum_congr rfl fun a _ => ?_
    rw [← MulChar.star_apply', norm_star]

  have hA2 : ∑ a : ZMod N, ‖gaussSum χ (ψ.mulShift a)‖ ^ 2 = N * K := by
    apply Complex.ofReal_injective
    push_cast
    simp_rw [← Complex.mul_conj', gaussSum, map_sum, map_mul, AddChar.mulShift_apply, hconj,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ b : ZMod N, ∑ a : ZMod N, ∑ b' : ZMod N,
        χ b * ψ (a * b) * ((starRingEnd ℂ) (χ b') * ψ (-(a * b'))) =
        (N : ℂ) * (χ b * (starRingEnd ℂ) (χ b)) := by
      intro b
      rw [Finset.sum_comm]
      have h2 : ∀ b' : ZMod N, ∑ a : ZMod N,
          χ b * ψ (a * b) * ((starRingEnd ℂ) (χ b') * ψ (-(a * b'))) =
          χ b * (starRingEnd ℂ) (χ b') * ∑ a : ZMod N, ψ (a * (b - b')) := by
        intro b'
        rw [Finset.mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [show a * (b - b') = a * b + -(a * b') by ring, AddChar.map_add_eq_mul]
        ring
      simp_rw [h2, AddChar.sum_mulShift _ hψ, sub_eq_zero, ZMod.card]
      simp [Finset.sum_ite_eq]
      ring
    rw [Finset.sum_congr rfl fun b _ => this b, ← Finset.mul_sum]
    congr 1
    simp only [K]
    push_cast
    exact Finset.sum_congr rfl fun (b : ZMod N) _ => Complex.mul_conj' _
  have := hA1.symm.trans hA2
  have hK' : K ≠ 0 := hK.ne'
  field_simp at this
  linarith

end TernaryGoldbach
end

-- TernaryGoldbach.Explicit.LGrowth
noncomputable section
open Complex MeasureTheory Set Filter
open Finset (range Icc)

namespace TernaryGoldbach.Explicit

variable {q : ℕ} [NeZero q]

theorem sum_range_shift_eq_zero {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (m : ℕ) :
    ∑ k ∈ range q, χ ((m + k : ℕ) : ZMod q) = 0 := by
  induction m with
  | zero =>
    simp only [zero_add]
    rw [← TernaryGoldbach.sum_zmod_eq_sum_range]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  | succ m ih =>
    have h1 := Finset.sum_range_succ (fun k => χ ((m + k : ℕ) : ZMod q)) q
    have h2 := Finset.sum_range_succ' (fun k => χ ((m + k : ℕ) : ZMod q)) q
    have hper : ((m + q : ℕ) : ZMod q) = ((m + 0 : ℕ) : ZMod q) := by
      push_cast; simp
    rw [ih, zero_add, hper] at h1
    have e : ∀ k, ((m + (k + 1) : ℕ) : ZMod q) = ((m + 1 + k : ℕ) : ZMod q) := fun k => by
      congr 1; ring
    simp only [e] at h2
    rw [h1] at h2
    linear_combination -h2

theorem sum_range_mul_eq_zero {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (a : ℕ) :
    ∑ k ∈ range (q * a), χ (k : ZMod q) = 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show q * (a + 1) = q * a + q by ring, Finset.sum_range_add, ih, zero_add]
    exact sum_range_shift_eq_zero hχ (q * a)

theorem norm_sum_range_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ range n, χ (k : ZMod q)‖ ≤ q := by
  conv_lhs => rw [← Nat.div_add_mod n q]
  rw [Finset.sum_range_add, sum_range_mul_eq_zero hχ, zero_add]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ range (n % q), ‖χ ((q * (n / q) + i : ℕ) : ZMod q)‖
      ≤ ∑ i ∈ range (n % q), (1 : ℝ) := Finset.sum_le_sum fun i _ => DirichletCharacter.norm_le_one _ _
    _ = (n % q : ℕ) := by simp
    _ ≤ q := by exact_mod_cast (Nat.mod_lt n (Nat.pos_of_ne_zero (NeZero.ne q))).le

noncomputable def psum (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ := ∑ k ∈ Icc 1 n, χ (k : ZMod q)

theorem norm_psum_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (n : ℕ) : ‖psum χ n‖ ≤ q + 1 := by
  have h : ∑ k ∈ range (n + 1), χ (k : ZMod q) = χ (0 : ℕ) + psum χ n := by
    rw [Finset.sum_range_succ', add_comm, psum]
    congr 1
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k : ℕ => χ (k : ZMod q)), zero_add,
      Finset.Ico_add_one_right_eq_Icc]
  have h2 : psum χ n = ∑ k ∈ range (n + 1), χ (k : ZMod q) - χ (0 : ℕ) := by rw [h]; ring
  rw [h2]
  refine (norm_sub_le _ _).trans (add_le_add (norm_sum_range_le hχ _) ?_)
  exact DirichletCharacter.norm_le_one _ _

omit [NeZero q] in
theorem measurable_psum_floor (χ : DirichletCharacter ℂ q) :
    Measurable fun t : ℝ => psum χ ⌊t⌋₊ :=
  (measurable_from_nat (f := psum χ)).comp Nat.measurable_floor

noncomputable def Iint (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∫ t in Ioi (1:ℝ), psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))

theorem norm_cpow_neg {t : ℝ} (ht : 0 < t) (s : ℂ) :
    ‖(t : ℂ) ^ (-(s + 1))‖ = t ^ (-(s.re + 1)) := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]; simp

omit [NeZero q] in
theorem aesm_integrand (χ : DirichletCharacter ℂ q) (s : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Ioi 1)) := by
  refine (measurable_psum_floor χ).aestronglyMeasurable.mul ?_
  refine ContinuousOn.aestronglyMeasurable (fun t ht => ?_) measurableSet_Ioi
  exact (Complex.continuousAt_ofReal_cpow_const t _
    (Or.inr (by have : (1:ℝ) < t := ht; positivity))).continuousWithinAt

theorem integrableOn_integrand {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  refine ((integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul
    ((q : ℝ) + 1)).mono' (aesm_integrand χ s) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht => ?_)
  have ht' : (0:ℝ) < t := lt_trans one_pos ht
  rw [norm_mul, norm_cpow_neg ht']
  exact mul_le_mul_of_nonneg_right (norm_psum_le hχ _) (Real.rpow_nonneg ht'.le _)

theorem hasDerivAt_Iint {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s₀ : ℂ} (hs : 0 < s₀.re) :
    HasDerivAt (Iint χ) (∫ t in Ioi (1:ℝ), psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s₀ + 1)) *
      (-(Real.log t : ℂ))) s₀ := by
  set σ₀ := s₀.re
  have hball : ∀ s ∈ Metric.ball s₀ (σ₀ / 2), σ₀ / 2 < s.re := fun s hs' => by
    rw [Metric.mem_ball, dist_eq_norm] at hs'
    have := Complex.abs_re_le_norm (s - s₀)
    rw [Complex.sub_re] at this
    linarith [neg_abs_le (s.re - s₀.re)]
  have hbd : IntegrableOn (fun t : ℝ => ((q : ℝ) + 1) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul _
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 1))
    (F := fun s t => psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)))
    (F' := fun s t => psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)) * (-(Real.log t : ℂ))) (x₀ := s₀)
    (bound := fun t => ((q : ℝ) + 1) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1))
    (Metric.ball_mem_nhds s₀ (half_pos hs))
    (Filter.Eventually.of_forall fun s => aesm_integrand χ s)
    (integrableOn_integrand hχ hs)
    ((aesm_integrand χ s₀).mul
      (Complex.measurable_ofReal.comp Real.measurable_log).neg.aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s hs' => by
      have ht' : (1:ℝ) < t := ht
      have ht0 : (0:ℝ) < t := by linarith
      have hσ := hball s hs'
      rw [norm_mul, norm_mul, norm_cpow_neg ht0, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg ht'.le)]
      have hlog : Real.log t ≤ t ^ (σ₀ / 4) / (σ₀ / 4) := Real.log_le_rpow_div ht0.le (by positivity)
      have hpow : t ^ (-(s.re + 1)) ≤ t ^ (-(σ₀ / 2) - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht'.le (by linarith)
      have e : t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) = (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by
        rw [mul_div_assoc', ← Real.rpow_add ht0, show -(σ₀ / 2) - 1 + σ₀ / 4 = -(σ₀ / 4) - 1 by ring]
        field_simp
      calc ‖psum χ ⌊t⌋₊‖ * t ^ (-(s.re + 1)) * Real.log t
          ≤ ((q : ℝ) + 1) * t ^ (-(σ₀ / 2) - 1) * (t ^ (σ₀ / 4) / (σ₀ / 4)) :=
            mul_le_mul (mul_le_mul (norm_psum_le hχ _) hpow (Real.rpow_nonneg ht0.le _)
              (by positivity)) hlog (Real.log_nonneg ht'.le) (by positivity)
          _ = ((q : ℝ) + 1) * (4 / σ₀) * t ^ (-(σ₀ / 4) - 1) := by rw [mul_assoc, e]; ring))
    hbd
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht s _ => by
      have ht0 : (0:ℝ) < t := lt_trans one_pos ht
      have ht0' : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have h1 : HasDerivAt (fun s : ℂ => -(s + 1)) (-1) s := ((hasDerivAt_id s).add_const 1).neg
      refine ((h1.const_cpow (Or.inl ht0')).const_mul (psum χ ⌊t⌋₊)).congr_deriv ?_
      rw [← Complex.ofReal_log ht0.le]; ring))
  exact h.2

theorem differentiableOn_mul_Iint {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (fun s => s * Iint χ s) {s : ℂ | 0 < s.re} := fun s hs =>
  (differentiableAt_id.mul (hasDerivAt_Iint hχ hs).differentiableAt).differentiableWithinAt

theorem LFunction_eq_mul_Iint {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    χ.LFunction s = s * Iint χ s := by
  set U := {s : ℂ | 0 < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have hf : AnalyticOnNhd ℂ χ.LFunction U := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hg : AnalyticOnNhd ℂ (fun s => s * Iint χ s) U :=
    (differentiableOn_mul_Iint hχ).analyticOnNhd hUo
  have h2 : (2 : ℂ) ∈ U := by show (0:ℝ) < (2:ℂ).re; norm_num
  have hev : χ.LFunction =ᶠ[nhds (2 : ℂ)] fun s => s * Iint χ s := by
    have hopen : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by show (1:ℝ) < (2:ℂ).re; norm_num)
    filter_upwards [hopen] with s hs1
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
    have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, χ (k : ZMod q)) =O[atTop] fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound ((q : ℝ) + 1) (Filter.Eventually.of_forall fun n => ?_)
      simp only [Real.rpow_zero, norm_one, mul_one]
      exact norm_psum_le hχ n
    exact LSeries_eq_mul_integral _ le_rfl (by linarith) (χ.LSeriesSummable_of_one_lt_re hs1) hO
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hUc h2 hev hs

theorem norm_LFunction_le {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ ((q : ℝ) + 1) * ‖s‖ / s.re := by
  rw [LFunction_eq_mul_Iint hχ hs, norm_mul, Iint]
  have hb : ‖∫ t in Ioi (1:ℝ), psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))‖ ≤ ((q : ℝ) + 1) / s.re := by
    have hi := (integrableOn_Ioi_rpow_of_lt (a := -(s.re + 1)) (by linarith) one_pos).const_mul
      ((q : ℝ) + 1)
    refine (norm_integral_le_of_norm_le hi ((ae_restrict_iff' measurableSet_Ioi).2
      (Filter.Eventually.of_forall fun t ht => ?_))).trans (le_of_eq ?_)
    · have ht' : (0:ℝ) < t := lt_trans one_pos ht
      rw [norm_mul, norm_cpow_neg ht']
      exact mul_le_mul_of_nonneg_right (norm_psum_le hχ _) (Real.rpow_nonneg ht'.le _)
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow]
      have : s.re ≠ 0 := hs.ne'
      field_simp
      ring_nf
      field_simp
  calc ‖s‖ * ‖∫ t in Ioi (1:ℝ), psum χ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ * (((q : ℝ) + 1) / s.re) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by ring

end TernaryGoldbach.Explicit
end

namespace FourPrime.Raw
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch11x13 : RangeOK 245203206150 246243393542 :=
  checked dataBatch11x13 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch11x14 : RangeOK 246243393542 247283580934 :=
  checked dataBatch11x14 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch11x15 : RangeOK 247283580934 248323768326 :=
  checked dataBatch11x15 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch11x16 : RangeOK 248323768326 249363955718 :=
  checked dataBatch11x16 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch11x17 : RangeOK 249363955718 250404143110 :=
  checked dataBatch11x17 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch11x18 : RangeOK 250404143110 251346812934 :=
  checked dataBatch11x18 (by decide +kernel) (by decide) (by decide +kernel)
end FourPrime.Raw
