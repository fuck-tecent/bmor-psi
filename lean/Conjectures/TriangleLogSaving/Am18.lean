import Mathlib

/- Split each zero inside the circle off as a Blaschke factor.
   After scaling to the unit disk, every variable logarithm in
   the remaining factor is taken in the open right half-plane.
   Apply the circle mean-value theorem to the analytic logarithm
   L and to (L - i Im L(0))^2. The continuous phase is simply
   the imaginary part of this one logarithm on the whole circle.
-/


open MeasureTheory
open scoped ComplexConjugate

noncomputable section

namespace Boundary18

def w (x : ℝ) := Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ))

lemma wc (x : ℝ) : w x = circleMap 0 1 (2 * Real.pi * x) := by
  simp [w, circleMap, mul_comm Complex.I]

lemma wn (x : ℝ) : ‖w x‖ = 1 := by rw [wc, norm_circleMap_zero, abs_one]

lemma avg (L : ℂ → ℂ) (hd : DifferentiableOn ℂ L (Metric.closedBall 0 1)) :
    (∫ x in Set.Icc (0:ℝ) 1, L (w x)) = L 0 := by
  have h := DiffContOnCl.circleAverage (R:=1) (c:=0)
    (hd.diffContOnCl_ball (by rw [abs_one]))
  rw [Real.circleAverage_def] at h
  simp_rw [wc]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  simpa only [mul_zero, mul_one] using
    (intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
      (fun t => L (circleMap 0 1 t)) (by positivity : (2*Real.pi) ≠ 0)).trans
        (by simpa only [mul_zero, mul_one] using h)

lemma boundary (L : ℂ → ℂ) (hd : DifferentiableOn ℂ L (Metric.closedBall 0 1)) :
    Continuous (fun x => L (w x)) := by
  have hm (x : ℝ) : w x ∈ Metric.closedBall (0:ℂ) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, wn]
  exact hd.continuousOn.comp_continuous (show Continuous w by unfold w; fun_prop) hm

lemma avg_parts (L : ℂ → ℂ) (hd : DifferentiableOn ℂ L (Metric.closedBall 0 1)) :
    (∫ x in Set.Icc (0:ℝ) 1, (L (w x)).re) = (L 0).re ∧
    (∫ x in Set.Icc (0:ℝ) 1, (L (w x)).im) = (L 0).im := by
  have hi := (boundary L hd).continuousOn.integrableOn_Icc (a:=0) (b:=1) (μ:=volume)
  constructor
  · exact (integral_re hi).trans (congrArg Complex.re (avg L hd))
  · exact (integral_im hi).trans (congrArg Complex.im (avg L hd))

lemma avg_balance (L : ℂ → ℂ) (hd : DifferentiableOn ℂ L (Metric.closedBall 0 1)) :
    (∫ x in Set.Icc (0:ℝ) 1, (L (w x)).re^2) =
      (L 0).re^2 + ∫ x in Set.Icc (0:ℝ) 1,
        ((L (w x)).im - ∫ y in Set.Icc (0:ℝ) 1, (L (w y)).im)^2 := by
  let M := fun z => (L z - ((L 0).im : ℂ) * Complex.I)^2
  have hdM : DifferentiableOn ℂ M (Metric.closedBall 0 1) :=
    (hd.sub_const _).pow _
  have hm (z : ℂ) : (M z).re = (L z).re^2 - ((L z).im - (L 0).im)^2 := by
    simp [M, sq, Complex.mul_re]
  have he := (avg_parts M hdM).1
  simp_rw [hm] at he
  have hc := boundary L hd
  have h₁ : IntegrableOn (fun x => (L (w x)).re^2) (Set.Icc (0:ℝ) 1) := ((Complex.continuous_re.comp hc).pow 2).continuousOn.integrableOn_Icc
    (a:=0) (b:=1) (μ:=volume)
  have h₂ : IntegrableOn (fun x => ((L (w x)).im - (L 0).im)^2) (Set.Icc (0:ℝ) 1) := (((Complex.continuous_im.comp hc).sub (continuous_const (y:=(L 0).im))).pow
    2).continuousOn.integrableOn_Icc (a:=0) (b:=1) (μ:=volume)
  rw [integral_sub h₁ h₂, sub_self, zero_pow (by decide : 2 ≠ 0), sub_zero] at he
  rw [(avg_parts L hd).2]
  exact sub_eq_iff_eq_add.mp he

end Boundary18

end


open scoped ComplexConjugate

noncomputable section

namespace Boundary18

def q (r : ℝ) (a : ℂ) : ℂ := if ‖a‖ < r then conj a / (r:ℂ) else (r:ℂ) / a

def term (r : ℝ) (a z : ℂ) :=
  (if ‖a‖ < r then Complex.log (-(r:ℂ) / a) else 0) + Complex.log (1 - q r a * z)

def beta (r : ℝ) (a z : ℂ) : ℂ :=
  (r:ℂ) * (r*z - a) / ((r:ℂ)^2 - star a * (r*z))

lemma qnorm {r : ℝ} {a : ℂ} (hr : 0 < r) (ha : ‖a‖ ≠ r) : ‖q r a‖ < 1 := by
  unfold q
  split_ifs with h
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact (div_lt_one hr).mpr h
  · have h' := lt_of_le_of_ne (le_of_not_gt h) ha.symm
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
    exact (div_lt_one (hr.trans h')).mpr h'

lemma small_ne {z : ℂ} (hz : ‖z‖ < 1) : 1-z ≠ 0 := by
  apply sub_ne_zero.mpr
  rintro rfl
  simp at hz

lemma small_cut {z : ℂ} (hz : ‖z‖ < 1) : 1-z ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.sub_re, Complex.one_re]
  exact sub_pos.mpr ((Complex.re_le_norm z).trans_lt hz)

lemma small_mul {u z : ℂ} (hu : ‖u‖ < 1) (hz : ‖z‖ ≤ 1) : ‖u*z‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hu

lemma term_diff {r : ℝ} {a : ℂ} (hr : 0 < r) (ha : ‖a‖ ≠ r)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : DifferentiableAt ℂ (term r a) z := by
  have h : DifferentiableAt ℂ (fun u : ℂ => 1 - q r a * u) z := by fun_prop
  exact (differentiableAt_const _).add (h.clog (small_cut (small_mul (qnorm hr ha) hz)))

lemma term_zero {r : ℝ} (a : ℂ) (hr : 0 < r) :
    (term r a 0).re = if ‖a‖ < r then Real.log (r/‖a‖) else 0 := by
  unfold term
  split_ifs <;> simp [Complex.log_re, abs_of_pos hr]

lemma beta_norm {r : ℝ} {a z : ℂ} (hr : 0 < r) (ha : ‖a‖ < r) (hz : ‖z‖ = 1) :
    ‖beta r a z‖ = 1 := by
  have h : (r:ℂ)^2 - star a * (r*z) = (r*z) * conj (r*z-a) := by
    change (r:ℂ)^2 - conj a * (r*z) = _
    rw [map_sub, map_mul, Complex.conj_ofReal, mul_sub,
      show (r*z) * ((r:ℂ)*conj z) = (r:ℂ)^2 * (z*conj z) by ring,
      Complex.mul_conj', hz]
    push_cast
    ring
  have he : (r:ℂ)*z ≠ a := by
    intro hh
    rw [← hh, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, hz, mul_one] at ha
    exact lt_irrefl _ ha
  unfold beta
  rw [h, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_conj, hz, mul_one,
    div_self (mul_ne_zero (by exact norm_ne_zero_iff.mpr (by exact_mod_cast hr.ne'))
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he)))]

lemma factor {r : ℝ} {a z : ℂ} (hr : 0 < r) (ha0 : a ≠ 0)
    (ha : ‖a‖ ≠ r) (hz : ‖z‖ = 1) :
    1 - (r:ℂ)*z/a = (if ‖a‖ < r then beta r a z else 1) * Complex.exp (term r a z) := by
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs := small_ne (small_mul (qnorm hr ha) hz.le)
  rw [term, Complex.exp_add, Complex.exp_log hs]
  by_cases hi : ‖a‖ < r
  · rw [ite_eq_left hi, ite_eq_left hi, Complex.exp_log (div_ne_zero (neg_ne_zero.mpr hr') ha0)]
    have hd : (r:ℂ)^2 - conj a * (r*z) ≠ 0 := by
      rw [show (r:ℂ)^2 - conj a * (r*z) = (r:ℂ)^2 * (1 - q r a * z) by
        rw [q, ite_eq_left hi]
        field_simp]
      exact mul_ne_zero (pow_ne_zero _ hr') hs
    rw [q, ite_eq_left hi, beta]
    change _ = ((r:ℂ) * ((r:ℂ)*z-a) / ((r:ℂ)^2 - conj a * ((r:ℂ)*z))) * _
    rw [div_mul_eq_mul_div, eq_div_iff hd]
    field_simp
    ring
  · rw [ite_eq_right hi, ite_eq_right hi, Complex.exp_zero, one_mul, one_mul, q, ite_eq_right hi]
    ring

end Boundary18

end


open scoped ComplexConjugate

noncomputable section

namespace Boundary18

variable {m : ℕ}

def U (r : ℝ) (a : Fin m → ℂ) := Finset.univ.filter (fun j => ‖a j‖ < r)

def H (r : ℝ) (a : Fin m → ℂ) := ∑ j ∈ U r a, Real.log (r / ‖a j‖)

def F (r : ℝ) (a : Fin m → ℂ) (z : ℂ) :=
  (∏ j, (1 - (r:ℂ) * z / a j)) / (∑ k ∈ Finset.range (m+1), ((r:ℂ)*z)^k)

def B (r : ℝ) (a : Fin m → ℂ) (z : ℂ) := ∏ j ∈ U r a, beta r (a j) z

def L (r : ℝ) (a : Fin m → ℂ) (z : ℂ) :=
  (∑ j, term r (a j) z) + Complex.log (1 - (r:ℂ)*z) -
    Complex.log (1 - ((r:ℂ)*z)^(m+1))

variable {r : ℝ} {a : Fin m → ℂ}

lemma small_radius (hr : 0 < r) (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(r:ℂ)*z‖ < 1 :=
  small_mul (by simpa [abs_of_pos hr] using hr1) hz

lemma small_pow {z : ℂ} (hz : ‖z‖ < 1) (k : ℕ) : ‖z^(k+1)‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz (Nat.succ_ne_zero _)

lemma log_diff (hr : 0 < r) (hr1 : r < 1) (ha : ∀ j, a j ≠ 0 ∧ ‖a j‖ ≠ r) :
    DifferentiableOn ℂ (L r a) (Metric.closedBall 0 1) := by
  intro z hz
  have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz
  have hz1 := small_radius hr hr1 hz'
  have h₁ : DifferentiableAt ℂ (fun u : ℂ => 1 - (r:ℂ)*u) z := by fun_prop
  have h₂ : DifferentiableAt ℂ (fun u : ℂ => 1 - ((r:ℂ)*u)^(m+1)) z := by fun_prop
  have h₃ : DifferentiableAt ℂ (fun u => ∑ j, term r (a j) u) z :=
    DifferentiableAt.fun_sum fun j _ => term_diff hr (ha j).2 hz'
  exact ((h₃.add (h₁.clog (small_cut hz1))).sub
    (h₂.clog (small_cut (small_pow hz1 m)))).differentiableWithinAt

lemma log_zero (hr : 0 < r) (a : Fin m → ℂ) : (L r a 0).re = H r a := by
  simp [L, H, U, Finset.sum_filter, Complex.re_sum, term_zero _ hr]

lemma b_norm (hr : 0 < r) (a : Fin m → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖B r a z‖ = 1 := by
  unfold B
  rw [norm_prod]
  exact Finset.prod_eq_one fun _ hj => beta_norm hr (Finset.mem_filter.mp hj).2 hz

lemma split (hr : 0 < r) (hr1 : r < 1) (ha : ∀ j, a j ≠ 0 ∧ ‖a j‖ ≠ r)
    {z : ℂ} (hz : ‖z‖ = 1) : F r a z = B r a z * Complex.exp (L r a z) := by
  have hh := small_radius hr hr1 hz.le
  have h₁ := small_ne hh
  have h₂ := small_ne (small_pow hh m)
  have hp : (∏ j, (1 - (r:ℂ)*z / a j)) =
      B r a z * Complex.exp (∑ j, term r (a j) z) := by
    rw [B, U, Finset.prod_filter, Complex.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => factor hr (ha j).1 (ha j).2 hz
  have hg : (∑ k ∈ Finset.range (m+1), ((r:ℂ)*z)^k) =
      (1 - ((r:ℂ)*z)^(m+1)) / (1 - (r:ℂ)*z) :=
    (eq_div_iff h₁).mpr (geom_sum_mul_neg _ _)
  rw [F, hp, hg, L, Complex.exp_sub, Complex.exp_add, Complex.exp_log h₁, Complex.exp_log h₂]
  rw [div_div_eq_mul_div]
  ring

end Boundary18

end


open MeasureTheory

noncomputable section

namespace Boundary18

theorem conclusion {m : ℕ} {r : ℝ} {a : Fin m → ℂ}
    (hr : 0 < r) (hr1 : r < 1) (ha : ∀ j, a j ≠ 0 ∧ ‖a j‖ ≠ r) :
    let I := Set.Icc (0:ℝ) 1
    let u := fun x => Real.log ‖F r a (w x)‖
    (∫ x in I, u x) = H r a ∧
      ∃ ψ : ℝ → ℝ, ContinuousOn ψ I ∧
        (∀ x ∈ I, F r a (w x) = B r a (w x) * Complex.exp ((u x : ℂ) + Complex.I * ψ x)) ∧
        (∫ x in I, (u x)^2) = H r a ^ 2 + ∫ x in I, (ψ x - ∫ y in I, ψ y)^2 := by
  intro I u
  have hd := log_diff hr hr1 ha
  have hu (x : ℝ) : u x = (L r a (w x)).re := by
    unfold u
    rw [split hr hr1 ha (wn x), norm_mul, b_norm hr a (wn x), one_mul,
      Complex.norm_exp, Real.log_exp]
  constructor
  · simp_rw [hu]
    exact (avg_parts _ hd).1.trans (log_zero hr a)
  refine ⟨fun x => (L r a (w x)).im,
    (Complex.continuous_im.comp (boundary _ hd)).continuousOn, ?_, ?_⟩
  · intro x _
    rw [hu, mul_comm Complex.I, Complex.re_add_im, split hr hr1 ha (wn x)]
  · simp_rw [hu, ← log_zero hr a]
    exact avg_balance _ hd

end Boundary18

end

theorem Conjectures.TriangleLogSaving.Am18 : open MeasureTheory in
open scoped Classical in
let E := fun r : ℝ => Complex.exp (Complex.I * r)

∀ (m : ℕ) (r : ℝ) (a : Fin m → ℂ), 0 < r → r < 1 →
(∀ j, a j ≠ 0 ∧ ‖a j‖ ≠ r) →
let I := Set.Icc (0:ℝ) 1
let z := fun x : ℝ => (r:ℂ) * E (2*Real.pi*x)
let U := Finset.univ.filter (fun j => ‖a j‖ < r)
let H := ∑ j ∈ U, Real.log (r / ‖a j‖)
let F := fun x => (∏ j, (1-z x / a j)) / (∑ k ∈ Finset.range (m+1), z x ^ k)
let B := fun x => ∏ j ∈ U, (r:ℂ)*(z x-a j)/((r:ℂ)^2-star (a j)*z x)
let u := fun x => Real.log ‖F x‖
(∫ x in I, u x) = H ∧
∃ ψ : ℝ → ℝ, ContinuousOn ψ I ∧
  (∀ x ∈ I, F x = B x * Complex.exp ((u x : ℂ) + Complex.I * ψ x)) ∧
  (∫ x in I, (u x)^2) = H^2 + ∫ x in I, (ψ x - ∫ y in I, ψ y)^2 := by
  intro _ m r a hr hr1 ha
  exact Boundary18.conclusion hr hr1 ha
