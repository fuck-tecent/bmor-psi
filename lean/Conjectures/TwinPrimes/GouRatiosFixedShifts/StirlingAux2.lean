import Mathlib
import Conjectures.TwinPrimes.GouRatiosFixedShifts.Defs
import Conjectures.TwinPrimes.GouRatiosFixedShifts.Zeta.AnalyticToolsGammaStirling
import Conjectures.TwinPrimes.GouRatiosFixedShifts.StirlingAux1

/- Adapted from Conjectures.Goldbach.GouRatiosLegendreChebyshev.StirlingAux2 in Goldbach-Proofs, revision a072e191a. -/

/-!
The normalized product `rhoB` of two functional-equation factors on the line `Re s = 1/2 + η`:
derivatives in both variables and the resulting bounds.
-/

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

namespace StirlingAux

/-- `chi` on the line `Re s = 1/2 + η`. -/
def Lη (η y : ℝ) : ℂ := chi (((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * I)

/-- Logarithmic derivative of `chi` on the line `Re s = 1/2 + η`. -/
def lamη (η y : ℝ) : ℂ := lamC (((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * I)

/-- The real logarithm of `x / (2 pi)`. -/
def ellR (x : ℝ) : ℝ := Real.log (x / (2 * Real.pi))

/-- The normalized product of two functional-equation factors. -/
def rhoB (η x t : ℝ) : ℂ :=
  Lη η x * (starRingEnd ℂ) (Lη η (x - t)) *
    Complex.exp ((((2 * η : ℝ) : ℂ) + (t : ℂ) * I) * (ellR x : ℂ))

theorem Lη_hasDerivAt {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) (y : ℝ) :
    HasDerivAt (Lη η) (Lη η y * lamη η y * I) y :=
  chi_line_hasDerivAt (d := 1 / 2 + η) (by linarith) (by linarith) y

theorem lamη_asymp {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) {y : ℝ} (hy : 2 ≤ y) :
    ‖lamη η y - (-(ellR y : ℂ) + ((η / y : ℝ) : ℂ) * I)‖ ≤ 10 / y ^ 2 := by
  have hy0 : 0 < y := by linarith
  have h := lamC_line_asymp (d := 1 / 2 + η) (by linarith) (by linarith) hy
  have e : (1 - 2 * (1 / 2 + η)) / (2 * y) = -(η / y) := by
    field_simp
    ring
  rw [e] at h
  have e2 : (-((Real.log (y / (2 * Real.pi)) : ℝ) : ℂ) - ((-(η / y) : ℝ) : ℂ) * I) =
      (-(ellR y : ℂ) + ((η / y : ℝ) : ℂ) * I) := by
    unfold ellR
    push_cast
    ring
  rw [e2] at h
  exact h

theorem Lη_norm {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) {y : ℝ} (hy : 2 ≤ y) :
    ∃ ρ : ℝ, ‖Lη η y‖ = Real.exp (-η * ellR y + ρ) ∧ |ρ| ≤ 10 / y := by
  obtain ⟨ρ, h, hρ⟩ := norm_chi_line (d := 1 / 2 + η) (by linarith) (by linarith) hy
  refine ⟨ρ, ?_, hρ⟩
  have e : (1 / 2 - (1 / 2 + η)) = -η := by ring
  rw [e] at h
  exact h

theorem ellR_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : ellR x - ellR y ≤ (x - y) / y := by
  unfold ellR
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.log_div hx.ne' hpi.ne', Real.log_div hy.ne' hpi.ne']
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  have e : (x - y) / y = x / y - 1 := by
    field_simp
  rw [e]
  linarith

theorem ellR_hasDerivAt {x : ℝ} (hx : 0 < x) : HasDerivAt ellR (1 / x) x := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h := ((hasDerivAt_id' x).div_const (2 * Real.pi)).log (by positivity)
  have key : HasDerivAt (fun y : ℝ => Real.log (y / (2 * Real.pi))) (1 / x) x := by
    refine h.congr_deriv ?_
    field_simp
  exact key

theorem abs_exp_sub_one_le_mul_exp (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_or_gt 0 u with h | h
  · have h1 : 1 ≤ Real.exp u := Real.one_le_exp h
    have h2 := Real.add_one_le_exp (-u)
    have h3 : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add]
      simp
    have h4 : 0 < Real.exp u := Real.exp_pos u
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right h2 h4.le]
  · have h1 : Real.exp u ≤ 1 := by
      have := Real.exp_le_exp.mpr h.le
      simpa using this
    have h2 := Real.add_one_le_exp u
    have h3 : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith)
    rw [abs_of_nonpos (by linarith : Real.exp u - 1 ≤ 0), abs_of_neg h]
    nlinarith [mul_le_mul_of_nonneg_left h3 (neg_pos.mpr h).le]

/-- Bound for the logarithmic derivative of `rhoB` in the shift variable. -/
theorem conj_lam_add_ell_bound {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) {x t : ℝ} (hx : 4 ≤ x)
    (ht : |t| ≤ x / 2) :
    ‖(starRingEnd ℂ) (lamη η (x - t)) + (ellR x : ℂ)‖ ≤ (2 * |t| + 11) / x := by
  have hx0 : 0 < x := by linarith
  have hty := abs_le.mp ht
  have htabs := le_abs_self t
  have htabs' := neg_abs_le t
  have htn := abs_nonneg t
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x - t := ⟨_, rfl⟩
  rw [← hy]
  have hy2 : x / 2 ≤ y := by rw [hy]; linarith
  have hy0 : 0 < y := by linarith
  have hyy : 2 ≤ y := by linarith
  have hE := lamη_asymp hη hη' hyy
  obtain ⟨E, hEdef⟩ : ∃ E : ℂ, E = lamη η y - (-(ellR y : ℂ) + ((η / y : ℝ) : ℂ) * I) := ⟨_, rfl⟩
  rw [← hEdef] at hE
  have hlam : lamη η y = E + (-(ellR y : ℂ) + ((η / y : ℝ) : ℂ) * I) := by
    rw [hEdef]; ring
  have hsplit : (starRingEnd ℂ) (lamη η y) + (ellR x : ℂ) =
      (starRingEnd ℂ) E + ((ellR x - ellR y : ℝ) : ℂ) - ((η / y : ℝ) : ℂ) * I := by
    rw [hlam]
    simp only [map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [hsplit]
  have n1 : ‖(starRingEnd ℂ) E‖ ≤ 10 / x := by
    rw [Complex.norm_conj]
    refine hE.trans ?_
    rw [div_le_div_iff₀ (by positivity) hx0]
    nlinarith
  have n2 : ‖((ellR x - ellR y : ℝ) : ℂ)‖ ≤ 2 * |t| / x := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 := ellR_sub_le hx0 hy0
    have h2 := ellR_sub_le hy0 hx0
    have g1 : (x - y) / y ≤ 2 * |t| / x := by
      rw [div_le_div_iff₀ hy0 hx0]
      have a1 : x - y ≤ |t| := by rw [hy]; linarith
      nlinarith [mul_le_mul_of_nonneg_right a1 hx0.le, mul_le_mul_of_nonneg_left hy2 htn]
    have g2 : (y - x) / x ≤ 2 * |t| / x := by
      apply div_le_div_of_nonneg_right _ hx0.le
      rw [hy]; linarith
    constructor <;> linarith
  have n3 : ‖((η / y : ℝ) : ℂ) * I‖ ≤ 1 / x := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_le_div_iff₀ hy0 hx0]
    nlinarith
  have e : (2 * |t| + 11) / x = 10 / x + 2 * |t| / x + 1 / x := by
    field_simp
    ring
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  linarith

/-- Bound for the logarithmic derivative of `rhoB` in the main variable. -/
theorem lam_diff_bound {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) {x r : ℝ} (hx : 4 ≤ x)
    (hr : |r| ≤ x / 2) :
    ‖I * lamη η x - I * (starRingEnd ℂ) (lamη η (x - r)) +
        (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) / (x : ℂ)‖ ≤ (2 * r ^ 2 + |r| + 50) / x ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx0.ne'
  have hry := abs_le.mp hr
  have hrabs := le_abs_self r
  have hrabs' := neg_abs_le r
  have hrn := abs_nonneg r
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x - r := ⟨_, rfl⟩
  rw [← hy]
  have hy2 : x / 2 ≤ y := by rw [hy]; linarith
  have hy0 : 0 < y := by linarith
  have hyy : 2 ≤ y := by linarith
  have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
  have hE1 := lamη_asymp hη hη' (y := x) (by linarith)
  have hE2 := lamη_asymp hη hη' hyy
  obtain ⟨E1, hE1def⟩ : ∃ E : ℂ, E = lamη η x - (-(ellR x : ℂ) + ((η / x : ℝ) : ℂ) * I) :=
    ⟨_, rfl⟩
  obtain ⟨E2, hE2def⟩ : ∃ E : ℂ, E = lamη η y - (-(ellR y : ℂ) + ((η / y : ℝ) : ℂ) * I) :=
    ⟨_, rfl⟩
  rw [← hE1def] at hE1
  rw [← hE2def] at hE2
  have hlam1 : lamη η x = E1 + (-(ellR x : ℂ) + ((η / x : ℝ) : ℂ) * I) := by
    rw [hE1def]; ring
  have hlam2 : lamη η y = E2 + (-(ellR y : ℂ) + ((η / y : ℝ) : ℂ) * I) := by
    rw [hE2def]; ring
  have hrx : (r : ℂ) = (x : ℂ) - (y : ℂ) := by
    rw [hy]; push_cast; ring
  have hsplit : I * lamη η x - I * (starRingEnd ℂ) (lamη η y) +
        (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) / (x : ℂ) =
      I * E1 - I * (starRingEnd ℂ) E2 + I * ((ellR y - ellR x + (x - y) / x : ℝ) : ℂ) +
        ((η / x - η / y : ℝ) : ℂ) := by
    rw [hlam1, hlam2, hrx]
    simp only [map_add, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsplit]
  have n1 : ‖I * E1‖ ≤ 10 / x ^ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul]
    exact hE1
  have n2 : ‖I * (starRingEnd ℂ) E2‖ ≤ 40 / x ^ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_conj]
    refine hE2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have n3 : ‖I * ((ellR y - ellR x + (x - y) / x : ℝ) : ℂ)‖ ≤ 2 * r ^ 2 / x ^ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 := ellR_sub_le hx0 hy0
    have h2 := ellR_sub_le hy0 hx0
    have e1 : (y - x) / x = -((x - y) / x) := by
      field_simp
      ring
    have hr2 : 0 ≤ 2 * r ^ 2 / x ^ 2 := by positivity
    have g : (x - y) / y - (x - y) / x ≤ 2 * r ^ 2 / x ^ 2 := by
      have e2 : (x - y) / y - (x - y) / x = (x - y) ^ 2 / (x * y) := by
        field_simp
      have hxy : x - y = r := by rw [hy]; ring
      rw [e2, hxy, div_le_div_iff₀ (by positivity) (by positivity)]
      have hr2' : 0 ≤ r ^ 2 := sq_nonneg r
      nlinarith [mul_le_mul_of_nonneg_left hy2 (mul_nonneg hr2' hx0.le)]
    constructor <;> linarith
  have n4 : ‖((η / x - η / y : ℝ) : ℂ)‖ ≤ |r| / x ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    have e2 : η / x - η / y = η * (y - x) / (x * y) := by
      field_simp
    have hyx : y - x = -r := by rw [hy]; ring
    rw [hyx] at e2
    rw [e2, abs_div, abs_mul, abs_neg, abs_of_pos hη, abs_of_pos (by positivity : 0 < x * y),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have a1 : η * x ≤ y := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left a1 (mul_nonneg hrn hx0.le)]
  have e : (2 * r ^ 2 + |r| + 50) / x ^ 2 =
      10 / x ^ 2 + 40 / x ^ 2 + 2 * r ^ 2 / x ^ 2 + |r| / x ^ 2 := by
    field_simp
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  refine (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl).trans ?_
  linarith

theorem rhoB_norm (η x t : ℝ) :
    ‖rhoB η x t‖ = ‖Lη η x‖ * ‖Lη η (x - t)‖ * Real.exp (2 * η * ellR x) := by
  unfold rhoB
  rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_exp]
  congr 2
  simp

theorem rhoB_norm_le {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) {x t : ℝ} (hx : 4 ≤ x)
    (ht : |t| ≤ x / 2) : ‖rhoB η x t‖ ≤ Real.exp 9 := by
  have hx0 : 0 < x := by linarith
  have hty := abs_le.mp ht
  have hy2 : x / 2 ≤ x - t := by linarith
  have hy0 : 0 < x - t := by linarith
  obtain ⟨ρ1, h1, hρ1⟩ := Lη_norm hη hη' (y := x) (by linarith)
  obtain ⟨ρ2, h2, hρ2⟩ := Lη_norm hη hη' (y := x - t) (by linarith)
  rw [rhoB_norm, h1, h2, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have b1 : ρ1 ≤ 5 / 2 := by
    have a1 : 10 / x ≤ 5 / 2 := by
      rw [div_le_div_iff₀ hx0 (by norm_num)]
      linarith
    linarith [le_abs_self ρ1]
  have b2 : ρ2 ≤ 5 := by
    have a1 : 10 / (x - t) ≤ 5 := by
      rw [div_le_iff₀ hy0]
      linarith
    linarith [le_abs_self ρ2]
  have b3 : ellR x - ellR (x - t) ≤ 1 := by
    refine (ellR_sub_le hx0 hy0).trans ?_
    rw [div_le_one hy0]
    linarith
  have b4 : η * (ellR x - ellR (x - t)) ≤ η * 1 := mul_le_mul_of_nonneg_left b3 hη.le
  nlinarith

theorem rhoB_zero_sub_one {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) {x : ℝ} (hx : 4 ≤ x) :
    ‖rhoB η x 0 - 1‖ ≤ 20 * Real.exp 5 / x := by
  have hx0 : 0 < x := by linarith
  obtain ⟨ρ, h, hρ⟩ := Lη_norm hη hη' (y := x) (by linarith)
  have e : rhoB η x 0 = ((Real.exp (2 * ρ) : ℝ) : ℂ) := by
    unfold rhoB
    have e1 : (((2 * η : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I) * (ellR x : ℂ) =
        ((2 * η * ellR x : ℝ) : ℂ) := by
      push_cast
      ring
    rw [sub_zero, Complex.mul_conj, Complex.normSq_eq_norm_sq, h, e1, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, sq, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  rw [e]
  have e2 : ((Real.exp (2 * ρ) : ℝ) : ℂ) - 1 = ((Real.exp (2 * ρ) - 1 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e2, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_exp_sub_one_le_mul_exp (2 * ρ)).trans ?_
  have a1 : |2 * ρ| ≤ 20 / x := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have e3 : (20 : ℝ) / x = 2 * (10 / x) := by ring
    rw [e3]
    linarith
  have a2 : |2 * ρ| ≤ 5 := by
    refine a1.trans ?_
    rw [div_le_iff₀ hx0]
    linarith
  have a3 : Real.exp |2 * ρ| ≤ Real.exp 5 := Real.exp_le_exp.mpr a2
  have e4 : 20 * Real.exp 5 / x = 20 / x * Real.exp 5 := by ring
  rw [e4]
  exact mul_le_mul a1 a3 (Real.exp_pos _).le (by positivity)

theorem rhoB_hasDerivAt_t {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) (x t : ℝ) :
    HasDerivAt (fun t : ℝ => rhoB η x t)
      (rhoB η x t * (I * ((starRingEnd ℂ) (lamη η (x - t)) + (ellR x : ℂ)))) t := by
  have h1 : HasDerivAt (fun t : ℝ => Lη η (x - t)) (-(Lη η (x - t) * lamη η (x - t) * I)) t :=
    HasDerivAt.comp_const_sub x t (Lη_hasDerivAt hη hη' (x - t))
  have h2 : HasDerivAt (fun t : ℝ => (starRingEnd ℂ) (Lη η (x - t)))
      ((starRingEnd ℂ) (-(Lη η (x - t) * lamη η (x - t) * I))) t := h1.star
  have h3 : HasDerivAt (fun t : ℝ => (((2 * η : ℝ) : ℂ) + (t : ℂ) * I) * (ellR x : ℂ))
      (I * (ellR x : ℂ)) t := by
    have a1 := (((hasDerivAt_id' t).ofReal_comp).mul_const I).const_add (((2 * η : ℝ) : ℂ))
    have a2 := a1.mul_const (ellR x : ℂ)
    simpa using a2
  have h4 := h3.cexp
  have h5 := (h2.const_mul (Lη η x)).mul h4
  have key : HasDerivAt (fun t : ℝ => Lη η x * (starRingEnd ℂ) (Lη η (x - t)) *
      Complex.exp ((((2 * η : ℝ) : ℂ) + (t : ℂ) * I) * (ellR x : ℂ)))
      (Lη η x * (starRingEnd ℂ) (Lη η (x - t)) *
        Complex.exp ((((2 * η : ℝ) : ℂ) + (t : ℂ) * I) * (ellR x : ℂ)) *
        (I * ((starRingEnd ℂ) (lamη η (x - t)) + (ellR x : ℂ)))) t := by
    refine h5.congr_deriv ?_
    simp only [map_neg, map_mul, Complex.conj_I]
    ring
  exact key

theorem rhoB_hasDerivAt_x {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) (r : ℝ) {x : ℝ}
    (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => rhoB η x r)
      (rhoB η x r * (I * lamη η x - I * (starRingEnd ℂ) (lamη η (x - r)) +
        (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) / (x : ℂ))) x := by
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h0 := Lη_hasDerivAt hη hη' x
  have h1 : HasDerivAt (fun x : ℝ => Lη η (x - r)) (Lη η (x - r) * lamη η (x - r) * I) x :=
    HasDerivAt.comp_sub_const x r (Lη_hasDerivAt hη hη' (x - r))
  have h2 : HasDerivAt (fun x : ℝ => (starRingEnd ℂ) (Lη η (x - r)))
      ((starRingEnd ℂ) (Lη η (x - r) * lamη η (x - r) * I)) x := h1.star
  have h3 : HasDerivAt (fun x : ℝ => (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) * (ellR x : ℂ))
      ((((2 * η : ℝ) : ℂ) + (r : ℂ) * I) * ((1 / x : ℝ) : ℂ)) x :=
    ((ellR_hasDerivAt hx).ofReal_comp).const_mul _
  have h4 := h3.cexp
  have h5 := (h0.mul h2).mul h4
  have key : HasDerivAt (fun x : ℝ => Lη η x * (starRingEnd ℂ) (Lη η (x - r)) *
      Complex.exp ((((2 * η : ℝ) : ℂ) + (r : ℂ) * I) * (ellR x : ℂ)))
      (Lη η x * (starRingEnd ℂ) (Lη η (x - r)) *
        Complex.exp ((((2 * η : ℝ) : ℂ) + (r : ℂ) * I) * (ellR x : ℂ)) *
        (I * lamη η x - I * (starRingEnd ℂ) (lamη η (x - r)) +
        (((2 * η : ℝ) : ℂ) + (r : ℂ) * I) / (x : ℂ))) x := by
    refine h5.congr_deriv ?_
    simp only [Pi.mul_apply, map_mul, Complex.conj_I]
    push_cast
    field_simp
    ring
  exact key

theorem abs_le_of_mem_uIcc_zero {r t : ℝ} (ht : t ∈ Set.uIcc 0 r) : |t| ≤ |r| := by
  rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]
    exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]
    linarith

theorem rhoB_sub_rhoB_zero {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) {x r : ℝ} (hx : 4 ≤ x)
    (hr : |r| ≤ x / 2) :
    ‖rhoB η x r - rhoB η x 0‖ ≤ Real.exp 9 * ((2 * |r| + 11) / x) * |r| := by
  have hx0 : 0 < x := by linarith
  have hconv : Convex ℝ (Set.uIcc 0 r) := convex_uIcc 0 r
  have hbound : ∀ t ∈ Set.uIcc 0 r,
      ‖rhoB η x t * (I * ((starRingEnd ℂ) (lamη η (x - t)) + (ellR x : ℂ)))‖ ≤
        Real.exp 9 * ((2 * |r| + 11) / x) := by
    intro t ht
    have ht' := abs_le_of_mem_uIcc_zero ht
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
    have b1 := rhoB_norm_le hη hη' hx (ht'.trans hr)
    have b2 := conj_lam_add_ell_bound hη hη' hx (ht'.trans hr)
    have b3 : (2 * |t| + 11) / x ≤ (2 * |r| + 11) / x := by
      apply div_le_div_of_nonneg_right _ hx0.le
      linarith
    exact mul_le_mul b1 (b2.trans b3) (norm_nonneg _) (Real.exp_pos 9).le
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ => rhoB η x t)
    (f' := fun t : ℝ => rhoB η x t * (I * ((starRingEnd ℂ) (lamη η (x - t)) + (ellR x : ℂ))))
    (fun t _ => (rhoB_hasDerivAt_t hη hη' x t).hasDerivWithinAt)
    hbound Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [Real.norm_eq_abs] using h

theorem rhoB_sub_one {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 50) {x r : ℝ} (hx : 4 ≤ x)
    (hr : |r| ≤ x / 2) :
    ‖rhoB η x r - 1‖ ≤ (Real.exp 9 * ((2 * |r| + 11) * |r|) + 20 * Real.exp 5) / x := by
  have hx0 : 0 < x := by linarith
  have h1 := rhoB_sub_rhoB_zero hη hη' hx hr
  have h2 := rhoB_zero_sub_one hη hη' hx
  have e : rhoB η x r - 1 = (rhoB η x r - rhoB η x 0) + (rhoB η x 0 - 1) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have e2 : (Real.exp 9 * ((2 * |r| + 11) * |r|) + 20 * Real.exp 5) / x =
      Real.exp 9 * ((2 * |r| + 11) / x) * |r| + 20 * Real.exp 5 / x := by
    field_simp
  rw [e2]
  linarith

end StirlingAux

end

end GouLegendre
