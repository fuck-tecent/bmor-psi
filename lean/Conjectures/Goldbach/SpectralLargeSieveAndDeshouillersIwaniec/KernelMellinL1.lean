import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.KernelMellinG

/-!
# Lemma A.4: L^1 bounds of Ktilde on vertical lines (K4)

* `norm_Ktilde_le`: |Ktilde(s, a+i tau)| <= pi/|sin(pi v)| Rc(a) (1+|tau|)^(2a+1) I(sigma, tau).
* `norm_Ktilde_large`: for |tau| >= 1, |Ktilde| <= CN N Rc(a) (1+|tau|)^(2a - 2 sigma), sigma <= N.
* `norm_Ktilde_small`: for |tau| <= 1, |Ktilde| <= pi/|sin(pi a)| Rc(a) 2 pi e^pi.
* `integrable_Ktilde`: tau -> Ktilde(s, a + i tau) is integrable for 1/2 <= Re s, -1 < a < 0.
* `Ktilde_L1_bound` (K4): uniform bound C/eta on the lines a = -eta and a = -1/2 - eta, for
  1/2 < sigma <= 3/2, all t, 0 < eta <= 1/4 (no decay in t: exponent A = 0).
-/

namespace DISoft

open Complex MeasureTheory Set Filter Topology

noncomputable section

lemma norm_two_pi_cpow_le (v : ℂ) (hv : -1 < v.re) :
    ‖(2 * (Real.pi : ℂ)) ^ (-2 * v - 2)‖ ≤ 1 := by
  rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
  apply Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [Real.pi_gt_three])
  simp
  linarith

/-- The pointwise bound of Ktilde by the Gamma bounds and the majorant of Cauchy's integral. -/
theorem norm_Ktilde_le (s : ℂ) {a : ℝ} (ha : -1 < a) (ha0 : a < 0) (τ : ℝ) :
    ‖Ktilde s ((a : ℂ) + τ * I)‖ ≤
      Real.pi / ‖Complex.sin (Real.pi * ((a : ℂ) + τ * I))‖ * (Rc a * (1 + |τ|) ^ (2 * a + 1)) *
        Iint s.re τ := by
  unfold Ktilde
  have h1 := norm_two_pi_cpow_le ((a : ℂ) + τ * I) (by simp; linarith)
  have h2 := norm_Gamma_mul_Gamma_two ha ha0 τ
  have h3 := norm_Cint_le_Iint s ((a : ℂ) + τ * I)
  have him : ((a : ℂ) + τ * I).im = τ := by simp
  rw [him] at h3
  rw [norm_mul] at h2
  simp only [norm_mul]
  have hR : 0 ≤ Real.pi / ‖Complex.sin (Real.pi * ((a : ℂ) + τ * I))‖ *
      (Rc a * (1 + |τ|) ^ (2 * a + 1)) := le_trans (by positivity) h2
  calc ‖(2 * (Real.pi : ℂ)) ^ (-2 * ((a : ℂ) + τ * I) - 2)‖ * ‖Complex.Gamma ((a : ℂ) + τ * I)‖ *
        ‖Complex.Gamma ((a : ℂ) + τ * I + 2)‖ *
          ‖Cint (s + ((a : ℂ) + τ * I) + 2) (s - ((a : ℂ) + τ * I))‖
      = ‖(2 * (Real.pi : ℂ)) ^ (-2 * ((a : ℂ) + τ * I) - 2)‖ *
          ((‖Complex.Gamma ((a : ℂ) + τ * I)‖ * ‖Complex.Gamma ((a : ℂ) + τ * I + 2)‖) *
          ‖Cint (s + ((a : ℂ) + τ * I) + 2) (s - ((a : ℂ) + τ * I))‖) := by ring
    _ ≤ 1 * (Real.pi / ‖Complex.sin (Real.pi * ((a : ℂ) + τ * I))‖ *
          (Rc a * (1 + |τ|) ^ (2 * a + 1)) * Iint s.re τ) := by
        apply mul_le_mul h1 (mul_le_mul h2 h3 (norm_nonneg _) hR) (by positivity) zero_le_one
    _ = _ := one_mul _

lemma Iint_abs (σ τ : ℝ) : Iint σ τ = Iint σ |τ| := by
  rcases le_or_gt 0 τ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, Iint_neg]

lemma exp_neg_le_poly {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    Real.exp (-(Real.pi / 2 * x)) * (1 + x) ^ k ≤ k.factorial * Real.exp 1 := by
  have h := Real.pow_div_factorial_le_exp (x := 1 + x) (by linarith) k
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [div_le_iff₀ hk] at h
  have h2 : Real.exp (1 + x) ≤ Real.exp 1 * Real.exp (Real.pi / 2 * x) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [Real.pi_gt_three]
  have h3 : Real.exp (-(Real.pi / 2 * x)) * Real.exp (Real.pi / 2 * x) = 1 := by
    rw [← Real.exp_add]; simp
  have hp : 0 < Real.exp (-(Real.pi / 2 * x)) := Real.exp_pos _
  calc Real.exp (-(Real.pi / 2 * x)) * (1 + x) ^ k
      ≤ Real.exp (-(Real.pi / 2 * x)) * (Real.exp 1 * Real.exp (Real.pi / 2 * x) * k.factorial) := by
        apply mul_le_mul_of_nonneg_left _ hp.le
        nlinarith
    _ = k.factorial * Real.exp 1 * (Real.exp (-(Real.pi / 2 * x)) * Real.exp (Real.pi / 2 * x)) := by
        ring
    _ = _ := by rw [h3, mul_one]

/-- The constant of the large-|tau| bound. -/
def CN (N : ℕ) : ℝ :=
  4 * Real.pi * (Real.pi * ((2 * N + 2).factorial * Real.exp 1) + HN N * 2 ^ (2 * N + 1))

lemma HN_nonneg (N : ℕ) : 0 ≤ HN N := by
  unfold HN hMaj
  refine setIntegral_nonneg measurableSet_Ioi (fun x _ => ?_)
  apply add_nonneg
  · apply indicator_nonneg (fun _ _ => by positivity)
  · apply indicator_nonneg (fun y (hy : 1 < y) => by
      have : 0 < y := by linarith
      positivity)

lemma Rc_pos {a : ℝ} (ha : -1 < a) (ha0 : a < 0) : 0 < Rc a := by
  unfold Rc
  have hb : 0 < bA a := by
    unfold bA
    split_ifs <;> linarith
  have := Real.Gamma_pos_of_pos hb
  positivity

/-- For |tau| >= 1 and 1/2 <= sigma <= N: |Ktilde| <= CN N Rc(a) (1+|tau|)^(2a - 2 sigma). -/
theorem norm_Ktilde_large {N : ℕ} (s : ℂ) (hσ1 : 1 / 2 ≤ s.re) (hσN : s.re ≤ N)
    {a : ℝ} (ha : -1 < a) (ha0 : a < 0) {τ : ℝ} (hτ : 1 ≤ |τ|) :
    ‖Ktilde s ((a : ℂ) + τ * I)‖ ≤ CN N * Rc a * (1 + |τ|) ^ (2 * a - 2 * s.re) := by
  set σ := s.re with hσ
  set x := |τ| with hx
  have hx0 : 0 < x := by linarith
  have hT : 0 < 1 + x := by linarith
  have hK := norm_Ktilde_le s ha ha0 τ
  have hsin : Real.exp (Real.pi * x) / 4 ≤ ‖Complex.sin (Real.pi * ((a : ℂ) + τ * I))‖ :=
    (exp_div_four_le_sinh (by nlinarith [Real.pi_gt_three])).trans (sinh_le_norm_sin a τ)
  have hsinpos : 0 < Real.exp (Real.pi * x) / 4 := by positivity
  have hS : Real.pi / ‖Complex.sin (Real.pi * ((a : ℂ) + τ * I))‖ ≤
      4 * Real.pi * Real.exp (-(Real.pi * x)) := by
    refine (div_le_div_of_nonneg_left Real.pi_pos.le hsinpos hsin).trans (le_of_eq ?_)
    rw [Real.exp_neg]
    field_simp
  have hI : Iint σ τ ≤ Real.pi * Real.exp (Real.pi / 2 * x) +
      Real.exp (Real.pi * x) * (x * (x ^ 2) ^ (-(σ + 1)) * HN N) := by
    rw [Iint_abs]
    exact Iint_le_decay hσ1 hσN hx0
  have hR := Rc_pos ha ha0
  have hH := HN_nonneg N
  -- the two pieces
  have hp1 : (1 + x) ^ (2 * a + 1) * Real.exp (-(Real.pi / 2 * x)) ≤
      (2 * N + 2).factorial * Real.exp 1 * (1 + x) ^ (2 * a - 2 * σ) := by
    have he := exp_neg_le_poly hx0.le (2 * N + 2)
    have hk : (1 + x) ^ (2 * a + 1) = (1 + x) ^ (2 * a - 2 * σ) * (1 + x) ^ (2 * σ + 1) := by
      rw [← Real.rpow_add hT]; ring_nf
    have hk2 : (1 + x) ^ (2 * σ + 1) ≤ (1 + x) ^ ((2 * N + 2 : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    rw [Real.rpow_natCast] at hk2
    rw [hk]
    have hpos : 0 ≤ (1 + x) ^ (2 * a - 2 * σ) := by positivity
    calc (1 + x) ^ (2 * a - 2 * σ) * (1 + x) ^ (2 * σ + 1) * Real.exp (-(Real.pi / 2 * x))
        ≤ (1 + x) ^ (2 * a - 2 * σ) * (1 + x) ^ (2 * N + 2) * Real.exp (-(Real.pi / 2 * x)) := by
          gcongr
      _ = (1 + x) ^ (2 * a - 2 * σ) * (Real.exp (-(Real.pi / 2 * x)) * (1 + x) ^ (2 * N + 2)) := by
          ring
      _ ≤ (1 + x) ^ (2 * a - 2 * σ) * ((2 * N + 2).factorial * Real.exp 1) :=
          mul_le_mul_of_nonneg_left he hpos
      _ = _ := by ring
  have hp2 : (1 + x) ^ (2 * a + 1) * (x * (x ^ 2) ^ (-(σ + 1))) ≤
      2 ^ (2 * N + 1) * (1 + x) ^ (2 * a - 2 * σ) := by
    have e1 : x * (x ^ 2) ^ (-(σ + 1)) = x ^ (-(2 * σ + 1)) := by
      rw [sq_rpow_eq x _ hx0.le, ← Real.rpow_one_add' hx0.le (by linarith)]
      ring_nf
    have e2 : x ^ (-(2 * σ + 1)) ≤ ((1 + x) / 2) ^ (-(2 * σ + 1)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    rw [Real.div_rpow hT.le (by norm_num)] at e2
    have e3 : (2 : ℝ) ^ (-(2 * σ + 1)) ≥ 2 ^ (-(2 * (N : ℝ) + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have e4 : (2 : ℝ) ^ (-(2 * (N : ℝ) + 1)) = (2 ^ (2 * N + 1))⁻¹ := by
      rw [Real.rpow_neg (by norm_num)]
      congr 1
      rw [← Real.rpow_natCast]
      push_cast
      ring_nf
    have hq : 0 < (2 : ℝ) ^ (-(2 * σ + 1)) := by positivity
    have e5 : ((1 + x) ^ (-(2 * σ + 1))) / 2 ^ (-(2 * σ + 1)) ≤
        2 ^ (2 * N + 1) * (1 + x) ^ (-(2 * σ + 1)) := by
      rw [div_le_iff₀ hq]
      have h22 : (1 : ℝ) ≤ 2 ^ (2 * N + 1) * 2 ^ (-(2 * σ + 1)) := by
        rw [e4] at e3
        have h2p : (0 : ℝ) < 2 ^ (2 * N + 1) := by positivity
        calc (1 : ℝ) = 2 ^ (2 * N + 1) * (2 ^ (2 * N + 1))⁻¹ := by field_simp
          _ ≤ 2 ^ (2 * N + 1) * 2 ^ (-(2 * σ + 1)) := by gcongr
      have : 0 ≤ (1 + x) ^ (-(2 * σ + 1)) := by positivity
      nlinarith
    have hsplit : (1 + x) ^ (2 * a + 1) * (1 + x) ^ (-(2 * σ + 1)) = (1 + x) ^ (2 * a - 2 * σ) := by
      rw [← Real.rpow_add hT]; ring_nf
    rw [e1]
    calc (1 + x) ^ (2 * a + 1) * x ^ (-(2 * σ + 1))
        ≤ (1 + x) ^ (2 * a + 1) * (2 ^ (2 * N + 1) * (1 + x) ^ (-(2 * σ + 1))) := by
          apply mul_le_mul_of_nonneg_left (e2.trans e5) (by positivity)
      _ = 2 ^ (2 * N + 1) * ((1 + x) ^ (2 * a + 1) * (1 + x) ^ (-(2 * σ + 1))) := by ring
      _ = _ := by rw [hsplit]
  have hexp : Real.exp (-(Real.pi * x)) * Real.exp (Real.pi / 2 * x) =
      Real.exp (-(Real.pi / 2 * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-(Real.pi * x)) * Real.exp (Real.pi * x) = 1 := by
    rw [← Real.exp_add]; simp
  have hA : 0 ≤ Rc a * (1 + x) ^ (2 * a + 1) := by positivity
  calc ‖Ktilde s ((a : ℂ) + τ * I)‖
      ≤ Real.pi / ‖Complex.sin (Real.pi * ((a : ℂ) + τ * I))‖ * (Rc a * (1 + x) ^ (2 * a + 1)) *
          Iint σ τ := hK
    _ ≤ 4 * Real.pi * Real.exp (-(Real.pi * x)) * (Rc a * (1 + x) ^ (2 * a + 1)) *
          (Real.pi * Real.exp (Real.pi / 2 * x) +
            Real.exp (Real.pi * x) * (x * (x ^ 2) ^ (-(σ + 1)) * HN N)) := by
        gcongr
        exact Iint_nonneg σ τ
    _ = 4 * Real.pi * Rc a * (Real.pi * ((1 + x) ^ (2 * a + 1) * (Real.exp (-(Real.pi * x)) *
          Real.exp (Real.pi / 2 * x))) + HN N * ((Real.exp (-(Real.pi * x)) * Real.exp (Real.pi * x)) *
          ((1 + x) ^ (2 * a + 1) * (x * (x ^ 2) ^ (-(σ + 1)))))) := by ring
    _ = 4 * Real.pi * Rc a * (Real.pi * ((1 + x) ^ (2 * a + 1) * Real.exp (-(Real.pi / 2 * x))) +
          HN N * ((1 + x) ^ (2 * a + 1) * (x * (x ^ 2) ^ (-(σ + 1))))) := by
        rw [hexp, hexp2, one_mul]
    _ ≤ 4 * Real.pi * Rc a * (Real.pi * ((2 * N + 2).factorial * Real.exp 1 *
          (1 + x) ^ (2 * a - 2 * σ)) + HN N * (2 ^ (2 * N + 1) * (1 + x) ^ (2 * a - 2 * σ))) := by
        gcongr
    _ = CN N * Rc a * (1 + x) ^ (2 * a - 2 * σ) := by unfold CN; ring

/-- For |tau| <= 1: |Ktilde| <= pi/|sin(pi a)| Rc(a) 2 pi e^pi. -/
theorem norm_Ktilde_small (s : ℂ) (hσ : 0 ≤ s.re) {a : ℝ} (ha : -1 < a) (ha0 : a < 0) {τ : ℝ}
    (hτ : |τ| ≤ 1) :
    ‖Ktilde s ((a : ℂ) + τ * I)‖ ≤
      Real.pi / |Real.sin (Real.pi * a)| * Rc a * (2 * (Real.pi * Real.exp Real.pi)) := by
  have hK := norm_Ktilde_le s ha ha0 τ
  have hsa : 0 < |Real.sin (Real.pi * a)| := abs_pos.mpr (Real.sin_neg_of_neg_of_neg_pi_lt
    (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])).ne
  have hS : Real.pi / ‖Complex.sin (Real.pi * ((a : ℂ) + τ * I))‖ ≤
      Real.pi / |Real.sin (Real.pi * a)| :=
    div_le_div_of_nonneg_left Real.pi_pos.le hsa (abs_sin_le_norm_sin a τ)
  have hT : (1 + |τ|) ^ (2 * a + 1) ≤ 2 := by
    calc (1 + |τ|) ^ (2 * a + 1) ≤ (1 + |τ|) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg τ]) (by linarith)
      _ ≤ 2 := by rw [Real.rpow_one]; linarith
  have hI : Iint s.re τ ≤ Real.pi * Real.exp Real.pi := by
    refine (Iint_le_crude hσ τ).trans ?_
    gcongr
    nlinarith [Real.pi_pos]
  have hR := Rc_pos ha ha0
  calc ‖Ktilde s ((a : ℂ) + τ * I)‖
      ≤ Real.pi / ‖Complex.sin (Real.pi * ((a : ℂ) + τ * I))‖ * (Rc a * (1 + |τ|) ^ (2 * a + 1)) *
          Iint s.re τ := hK
    _ ≤ Real.pi / |Real.sin (Real.pi * a)| * (Rc a * 2) * (Real.pi * Real.exp Real.pi) := by
        gcongr
        exact Iint_nonneg _ _
    _ = _ := by ring

/-! ## Measurability and integrability on vertical lines -/

lemma ne_neg_nat_of_re {v : ℂ} (h1 : -1 < v.re) (h0 : v.re < 0) (m : ℕ) : v ≠ -(m : ℂ) := by
  intro h
  have := congrArg Complex.re h
  simp at this
  have hm : (m : ℝ) < 1 := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have e1 : m < 1 := by exact_mod_cast hm
  have e2 : 0 < m := by exact_mod_cast hm0
  omega

lemma ne_neg_nat_of_re_pos {v : ℂ} (h1 : 0 < v.re) (m : ℕ) : v ≠ -(m : ℂ) := by
  intro h
  have := congrArg Complex.re h
  simp at this
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma measurable_Ktilde_line (s : ℂ) {a : ℝ} (ha : -1 < a) (ha0 : a < 0) :
    AEStronglyMeasurable (fun τ : ℝ => Ktilde s ((a : ℂ) + τ * I)) volume := by
  have hC : StronglyMeasurable
      (fun τ : ℝ => Cint (s + ((a : ℂ) + τ * I) + 2) (s - ((a : ℂ) + τ * I))) := by
    unfold Cint
    have hc : Continuous (fun q : ℝ × ℝ => (1 + I * (q.2 : ℂ)) ^ (-(s + ((a : ℂ) + q.1 * I) + 2)) *
        (1 - I * (q.2 : ℂ)) ^ (-(s - ((a : ℂ) + q.1 * I)))) := by
      apply Continuous.mul
      · exact Continuous.cpow (by fun_prop) (by fun_prop) (fun q => Or.inl (by simp))
      · exact Continuous.cpow (by fun_prop) (by fun_prop) (fun q => Or.inl (by simp))
    exact hc.stronglyMeasurable.integral_prod_right'
  have hG1 : Continuous (fun τ : ℝ => Complex.Gamma ((a : ℂ) + τ * I)) := by
    refine continuous_iff_continuousAt.2 (fun τ => ?_)
    have hd := Complex.differentiableAt_Gamma ((a : ℂ) + τ * I)
      (ne_neg_nat_of_re (by simp; linarith) (by simp; linarith))
    exact hd.continuousAt.comp (f := fun τ : ℝ => (a : ℂ) + τ * I) (by fun_prop)
  have hG2 : Continuous (fun τ : ℝ => Complex.Gamma ((a : ℂ) + τ * I + 2)) := by
    refine continuous_iff_continuousAt.2 (fun τ => ?_)
    have hd := Complex.differentiableAt_Gamma ((a : ℂ) + τ * I + 2)
      (ne_neg_nat_of_re_pos (by simp; linarith))
    exact hd.continuousAt.comp (f := fun τ : ℝ => (a : ℂ) + τ * I + 2) (by fun_prop)
  have hP : Continuous (fun τ : ℝ => (2 * (Real.pi : ℂ)) ^ (-2 * ((a : ℂ) + τ * I) - 2)) := by
    apply Continuous.const_cpow (by fun_prop)
    left
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact ((hP.mul hG1).mul hG2).aestronglyMeasurable.mul hC.aestronglyMeasurable

/-- The tail function x^(-r) on (1, infinity). -/
def tailF (r : ℝ) (x : ℝ) : ℝ := (Ioi (1 : ℝ)).indicator (fun x => x ^ (-r)) x

lemma integrable_tailF {r : ℝ} (hr : 1 < r) : Integrable (tailF r) := by
  unfold tailF
  exact (integrable_indicator_iff measurableSet_Ioi).2
    (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)

lemma integral_tailF {r : ℝ} (hr : 1 < r) : ∫ x, tailF r x = 1 / (r - 1) := by
  unfold tailF
  rw [integral_indicator measurableSet_Ioi, integral_Ioi_rpow_of_lt (by linarith) zero_lt_one,
    Real.one_rpow]
  have : -r + 1 ≠ 0 := by linarith
  field_simp
  ring

lemma tailF_nonneg (r x : ℝ) : 0 ≤ tailF r x := by
  unfold tailF
  apply indicator_nonneg (fun y (hy : 1 < y) => by
    have : 0 < y := by linarith
    positivity)

/-- The majorant: a constant on [-1,1] plus D (|tau|^(-r)) outside. -/
def majK (M D r : ℝ) (τ : ℝ) : ℝ :=
  (Icc (-1 : ℝ) 1).indicator (fun _ => M) τ + D * (tailF r τ + tailF r (-τ))

lemma integrable_majK (M D : ℝ) {r : ℝ} (hr : 1 < r) : Integrable (majK M D r) := by
  unfold majK
  have h1 : Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ => M)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have h2 := integrable_tailF hr
  exact h1.add ((h2.add h2.comp_neg).const_mul D)

lemma integral_majK (M D : ℝ) {r : ℝ} (hr : 1 < r) :
    ∫ τ, majK M D r τ = 2 * M + D * (2 / (r - 1)) := by
  unfold majK
  have h1 : Integrable ((Icc (-1 : ℝ) 1).indicator (fun _ => M)) :=
    (continuous_const.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have h2 := integrable_tailF hr
  have h3 : Integrable (fun τ => D * (tailF r τ + tailF r (-τ))) :=
    (h2.add h2.comp_neg).const_mul D
  have h4 : Integrable (fun τ => tailF r (-τ)) := h2.comp_neg
  rw [integral_add h1 h3, integral_const_mul, integral_add h2 h4, integral_neg_eq_self (tailF r), integral_tailF hr,
    integral_indicator_const _ measurableSet_Icc]
  simp only [smul_eq_mul]
  rw [Real.volume_real_Icc_of_le (by norm_num)]
  ring

/-- Pointwise majorant of Ktilde on the line Re v = a. -/
theorem norm_Ktilde_le_majK {N : ℕ} (s : ℂ) (hσ1 : 1 / 2 ≤ s.re) (hσN : s.re ≤ N)
    {a : ℝ} (ha : -1 < a) (ha0 : a < 0) {r : ℝ} (hr : r ≤ 2 * s.re - 2 * a) (τ : ℝ) :
    ‖Ktilde s ((a : ℂ) + τ * I)‖ ≤
      majK (Real.pi / |Real.sin (Real.pi * a)| * Rc a * (2 * (Real.pi * Real.exp Real.pi)))
        (CN N * Rc a) r τ := by
  unfold majK
  have hR := Rc_pos ha ha0
  have hCN : 0 ≤ CN N := by
    unfold CN
    have := HN_nonneg N
    positivity
  have ht1 := tailF_nonneg r τ
  have ht2 := tailF_nonneg r (-τ)
  rcases le_or_gt |τ| 1 with hτ | hτ
  · have hmem : τ ∈ Icc (-1 : ℝ) 1 := abs_le.mp hτ
    rw [indicator_of_mem hmem]
    have := norm_Ktilde_small s (by linarith) ha ha0 hτ
    have : 0 ≤ CN N * Rc a * (tailF r τ + tailF r (-τ)) := by positivity
    linarith
  · have hL := norm_Ktilde_large s hσ1 hσN ha ha0 hτ.le
    have hx0 : 0 < |τ| := by linarith
    have hpow : (1 + |τ|) ^ (2 * a - 2 * s.re) ≤ |τ| ^ (-r) := by
      calc (1 + |τ|) ^ (2 * a - 2 * s.re) ≤ |τ| ^ (2 * a - 2 * s.re) :=
            Real.rpow_le_rpow_of_nonpos hx0 (by linarith) (by linarith)
        _ ≤ |τ| ^ (-r) := Real.rpow_le_rpow_of_exponent_le hτ.le (by linarith)
    have htail : |τ| ^ (-r) ≤ tailF r τ + tailF r (-τ) := by
      unfold tailF
      rcases lt_or_gt_of_ne (show τ ≠ 0 by intro h; rw [h] at hτ; simp at hτ; linarith) with hn | hp
      · rw [abs_of_neg hn] at hτ ⊢
        rw [indicator_of_mem (show -τ ∈ Ioi (1 : ℝ) from hτ)]
        have : 0 ≤ (Ioi (1 : ℝ)).indicator (fun x => x ^ (-r)) τ := tailF_nonneg r τ
        linarith
      · rw [abs_of_pos hp] at hτ ⊢
        rw [indicator_of_mem (show τ ∈ Ioi (1 : ℝ) from hτ)]
        have : 0 ≤ (Ioi (1 : ℝ)).indicator (fun x => x ^ (-r)) (-τ) := tailF_nonneg r (-τ)
        linarith
    have hind : 0 ≤ (Icc (-1 : ℝ) 1).indicator
        (fun _ => Real.pi / |Real.sin (Real.pi * a)| * Rc a * (2 * (Real.pi * Real.exp Real.pi))) τ :=
      indicator_nonneg (fun _ _ => by positivity) _
    have hCR : 0 ≤ CN N * Rc a := by positivity
    calc ‖Ktilde s ((a : ℂ) + τ * I)‖ ≤ CN N * Rc a * (1 + |τ|) ^ (2 * a - 2 * s.re) := hL
      _ ≤ CN N * Rc a * (tailF r τ + tailF r (-τ)) :=
          mul_le_mul_of_nonneg_left (hpow.trans htail) hCR
      _ ≤ _ := by linarith

/-- tau -> Ktilde(s, a + i tau) is integrable for Re s > 1/2 and -1 < a < 0. -/
theorem integrable_Ktilde (s : ℂ) (hσ : 1 / 2 < s.re) {a : ℝ} (ha : -1 < a) (ha0 : a < 0) :
    Integrable (fun τ : ℝ => Ktilde s ((a : ℂ) + τ * I)) := by
  obtain ⟨N, hN⟩ := exists_nat_ge s.re
  have hr : 1 < 2 * s.re - 2 * a := by linarith
  refine (integrable_majK _ _ hr).mono' (measurable_Ktilde_line s ha ha0)
    (Eventually.of_forall (fun τ => norm_Ktilde_le_majK s hσ.le hN ha ha0 le_rfl τ))

lemma two_eta_le_abs_sin {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) {a : ℝ}
    (ha : a = -η ∨ a = -1 / 2 - η) : 2 * η ≤ |Real.sin (Real.pi * a)| := by
  have hpi := Real.pi_pos
  rcases ha with h | h
  · rw [h, show Real.pi * -η = -(Real.pi * η) by ring, Real.sin_neg, abs_neg]
    have hs := Real.mul_le_sin (x := Real.pi * η) (by positivity) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi * η) = 2 * η := by field_simp
    rw [e] at hs
    exact hs.trans (le_abs_self _)
  · rw [h, show Real.pi * (-1 / 2 - η) = -(Real.pi * η + Real.pi / 2) by ring, Real.sin_neg,
      abs_neg, Real.sin_add_pi_div_two, ← Real.sin_pi_div_two_sub]
    have hs := Real.mul_le_sin (x := Real.pi / 2 - Real.pi * η) (by nlinarith) (by nlinarith)
    have e : 2 / Real.pi * (Real.pi / 2 - Real.pi * η) = 1 - 2 * η := by field_simp
    rw [e] at hs
    refine le_trans ?_ (hs.trans (le_abs_self _))
    linarith

/-- (K4) Lemma A.4: uniform L^1 bound C/eta on the lines a = -eta and a = -1/2 - eta. -/
theorem Ktilde_L1_bound : ∃ C : ℝ, 0 < C ∧ ∀ σ t η : ℝ, 1 / 2 < σ → σ ≤ 3 / 2 → 0 < η →
    η ≤ 1 / 4 → ∀ a : ℝ, (a = -η ∨ a = -1 / 2 - η) →
      Integrable (fun τ : ℝ => Ktilde ((σ : ℂ) + t * I) ((a : ℂ) + τ * I)) ∧
      ∫ τ : ℝ, ‖Ktilde ((σ : ℂ) + t * I) ((a : ℂ) + τ * I)‖ ≤ C / η := by
  have hCN : 0 ≤ CN 2 := by
    unfold CN
    have := HN_nonneg 2
    positivity
  refine ⟨80 * Real.pi ^ 2 * Real.exp Real.pi + 80 * CN 2, by positivity, ?_⟩
  intro σ t η hσ1 hσ2 hη hη1 a ha
  set s : ℂ := (σ : ℂ) + t * I with hs
  have hsre : s.re = σ := by simp [hs]
  have ha1 : -1 < a := by rcases ha with h | h <;> rw [h] <;> linarith
  have ha0 : a < 0 := by rcases ha with h | h <;> rw [h] <;> linarith
  have hale : a ≤ -η := by rcases ha with h | h <;> rw [h] <;> linarith
  have hb : bA a = 2 * η := by
    unfold bA
    rcases ha with h | h <;> rw [h] <;> split_ifs with hh <;> first | (exfalso; linarith) | ring
  have hRc := Rc_le_of_bA hη hη1 hb
  have hR := Rc_pos ha1 ha0
  have hsin := two_eta_le_abs_sin hη hη1 ha
  refine ⟨integrable_Ktilde s (by rw [hsre]; exact hσ1) ha1 ha0, ?_⟩
  set r : ℝ := 1 + 2 * η with hr_def
  have hr : 1 < r := by linarith
  have hrle : r ≤ 2 * s.re - 2 * a := by rw [hsre]; linarith
  have hN : s.re ≤ ((2 : ℕ) : ℝ) := by rw [hsre]; push_cast; linarith
  set M := Real.pi / |Real.sin (Real.pi * a)| * Rc a * (2 * (Real.pi * Real.exp Real.pi)) with hM
  have hmono : ∫ τ : ℝ, ‖Ktilde s ((a : ℂ) + τ * I)‖ ≤ ∫ τ, majK M (CN 2 * Rc a) r τ :=
    integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
      (integrable_majK _ _ hr)
      (Eventually.of_forall (fun τ => norm_Ktilde_le_majK s (by rw [hsre]; linarith) hN ha1 ha0
        hrle τ))
  rw [integral_majK _ _ hr] at hmono
  have hsp : 0 < |Real.sin (Real.pi * a)| := by linarith
  have hM1 : M ≤ Real.pi / (2 * η) * 40 * (2 * (Real.pi * Real.exp Real.pi)) := by
    rw [hM]
    have hE : 0 < 2 * (Real.pi * Real.exp Real.pi) := by positivity
    gcongr
  have hr1 : 2 / (r - 1) = 1 / η := by rw [hr_def]; field_simp; ring
  rw [hr1] at hmono
  have hfin : 2 * M + CN 2 * Rc a * (1 / η) ≤
      (80 * Real.pi ^ 2 * Real.exp Real.pi + 80 * CN 2) / η := by
    have e1 : 2 * (Real.pi / (2 * η) * 40 * (2 * (Real.pi * Real.exp Real.pi))) =
        80 * Real.pi ^ 2 * Real.exp Real.pi / η := by field_simp; ring
    have e2 : CN 2 * Rc a * (1 / η) ≤ 40 * CN 2 / η := by
      rw [mul_one_div, div_le_div_iff_of_pos_right hη]
      nlinarith
    have e3 : (80 * Real.pi ^ 2 * Real.exp Real.pi + 80 * CN 2) / η =
        80 * Real.pi ^ 2 * Real.exp Real.pi / η + 40 * CN 2 / η + 40 * CN 2 / η := by ring
    have e4 : 0 ≤ 40 * CN 2 / η := by positivity
    linarith
  linarith

/-- (K3) A.3d made precise, left open: for xi > 0, -1 < a < 0 and Re s > 1/2 the difference
Kker - A is the inverse Mellin transform of Ktilde along the line Re v = a.  No residue term
appears because the line lies in the strip where e^(-w xi) - 1 has Mellin transform
Gamma(v) w^(-v).  The integrand is integrable by `integrable_Ktilde`. -/
def KernelMellinK3Statement : Prop :=
  ∀ (s : ℂ), 1 / 2 < s.re → ∀ (a : ℝ), -1 < a → a < 0 → ∀ (ξ : ℝ), 0 < ξ →
    Kker s ξ - A s =
      (1 / (2 * Real.pi) : ℂ) * ∫ τ : ℝ, Ktilde s ((a : ℂ) + τ * I) * (ξ : ℂ) ^ (-((a : ℂ) + τ * I))

end

end DISoft
