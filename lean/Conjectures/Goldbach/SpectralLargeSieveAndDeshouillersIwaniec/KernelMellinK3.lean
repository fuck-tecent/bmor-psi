import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.KernelMellinL1
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.KernelMellinK3a

/-!
# (K3) Mellin inversion of D_s = K_s - A(s) on a line -1 < Re v < 0 (bilinear_norms.md, A.3d)

* `wK y u` = 2 pi / (y (1 - i u)): the phase of `kint` is -(wK y u) xi, and Re wK > 0.
* `integrable_Hint` (L3, Fubini): the triple integrand xi^(v-1) (kint xi - kint 0) is integrable on
  ((0, oo) x R) x (0, oo) for -1 < Re v < 0.
* `mellinConvergent_Dker`, `Dker_continuousAt` (L2).
* `mellin_Dker` (L3): the Mellin transform of D_s is `Ktilde s v` on the strip.
* `kernelMellinK3` (L4): Mellin inversion gives `KernelMellinK3Statement`.
-/

namespace DISoft

open Complex MeasureTheory Set Filter Topology

noncomputable section

/-- D_s(xi) = K_s(xi) - A(s). -/
def Dker (s : ℂ) (ξ : ℝ) : ℂ := Kker s ξ - A s

/-- w(y,u) = 2 pi / (y (1 - i u)). -/
def wK (y u : ℝ) : ℂ := 2 * (Real.pi : ℂ) / ((y : ℂ) * (1 - I * u))

lemma one_sub_I_mul_ne_zero (u : ℝ) : (1 : ℂ) - I * u ≠ 0 := by
  rw [one_sub_I_mul_eq u]; exact one_add_I_mul_ne_zero' (-u)

lemma phase_eq_wK (ξ y u : ℝ) (hy : y ≠ 0) :
    -2 * (Real.pi : ℂ) * I * ξ / ((y : ℂ) * (u + I)) = -(wK y u * ξ) := by
  have h1 := one_sub_I_mul_ne_zero u
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy
  have e : (u : ℂ) + I = I * (1 - I * u) := by linear_combination (u : ℂ) * I_sq
  rw [e, wK]
  field_simp

lemma wK_eq (y u : ℝ) (hy : y ≠ 0) :
    wK y u = ((2 * Real.pi / (y * (1 + u ^ 2)) : ℝ) : ℂ) * (1 + I * u) := by
  have h1 := one_sub_I_mul_ne_zero u
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy
  have h2 : (1 + (u : ℂ) ^ 2) ≠ 0 := by
    have := (one_add_sq_pos u).ne'
    exact_mod_cast this
  have e : (1 + I * (u : ℂ)) * (1 - I * u) = 1 + (u : ℂ) ^ 2 := by
    linear_combination (-(u : ℂ) ^ 2) * I_sq
  unfold wK
  symm
  rw [eq_div_iff (mul_ne_zero hy' h1)]
  push_cast
  calc 2 * (Real.pi : ℂ) / ((y : ℂ) * (1 + (u : ℂ) ^ 2)) * (1 + I * u) * ((y : ℂ) * (1 - I * u))
      = 2 * (Real.pi : ℂ) / ((y : ℂ) * (1 + (u : ℂ) ^ 2)) * ((y : ℂ) * ((1 + I * u) * (1 - I * u))) := by
        ring
    _ = 2 * (Real.pi : ℂ) := by rw [e]; field_simp

lemma wK_re_pos {y : ℝ} (hy : 0 < y) (u : ℝ) : 0 < (wK y u).re := by
  rw [wK_eq y u hy.ne', re_ofReal_mul]
  have := one_add_sq_pos u
  simp only [add_re, one_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero,
    sub_zero, add_zero, mul_one]
  positivity

lemma wK_ne_zero {y : ℝ} (hy : 0 < y) (u : ℝ) : wK y u ≠ 0 := by
  intro h
  have := wK_re_pos hy u
  rw [h] at this
  simp at this

lemma norm_wK_le {y : ℝ} (hy : 0 < y) (u : ℝ) : ‖wK y u‖ ≤ 2 * Real.pi / y := by
  unfold wK
  have hn : ‖(1 : ℂ) - I * u‖ = Real.sqrt (1 + u ^ 2) := by
    rw [one_sub_I_mul_eq u, norm_one_add_I_mul, neg_sq]
  have h2 : ‖(2 * (Real.pi : ℂ))‖ = 2 * Real.pi := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  rw [norm_div, h2, norm_mul, hn, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  have hs : 1 ≤ Real.sqrt (1 + u ^ 2) := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + u ^ 2 by nlinarith [sq_nonneg u])
    rwa [Real.sqrt_one] at this
  apply div_le_div_of_nonneg_left (by positivity) hy
  exact le_mul_of_one_le_right hy.le hs

lemma wK_cpow {y : ℝ} (hy : 0 < y) (u : ℝ) (v : ℂ) :
    (wK y u) ^ (-v) = (2 * (Real.pi : ℂ)) ^ (-v) * (y : ℂ) ^ v * (1 - I * u) ^ v := by
  have h1 := one_sub_I_mul_ne_zero u
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have e : wK y u = ((2 * Real.pi : ℝ) : ℂ) * (((y⁻¹ : ℝ) : ℂ) * (1 - I * u)⁻¹) := by
    unfold wK
    push_cast
    field_simp
  have harg : (1 - I * (u : ℂ)).arg ≠ Real.pi := by
    rw [one_sub_I_mul_eq, arg_one_add_I_mul]
    have := Real.arctan_lt_pi_div_two (-u)
    linarith [Real.pi_pos]
  have hyarg : (y : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg hy.le]; exact Real.pi_pos.ne
  rw [e, ofReal_mul_cpow' (by positivity), ofReal_mul_cpow' (inv_pos.mpr hy), inv_cpow _ _ harg,
    Complex.cpow_neg (1 - I * u) v, inv_inv, ofReal_inv, inv_cpow _ _ hyarg,
    Complex.cpow_neg (y : ℂ) v, inv_inv]
  push_cast
  ring

/-! ## The triple integrand and its integrability (Fubini) -/

/-- The triple integrand xi^(v-1) (kint s xi y u - kint s 0 y u) on ((y,u), xi). -/
def Hint (s v : ℂ) (q : (ℝ × ℝ) × ℝ) : ℂ :=
  (q.2 : ℂ) ^ (v - 1) * (kint s q.2 q.1.1 q.1.2 - kint s 0 q.1.1 q.1.2)

lemma Hint_eq (s v : ℂ) {y : ℝ} (hy : 0 < y) (u ξ : ℝ) :
    Hint s v ((y, u), ξ) =
      kint s 0 y u * ((ξ : ℂ) ^ (v - 1) * (Complex.exp (-(wK y u * ξ)) - 1)) := by
  unfold Hint
  simp only
  rw [kint_sub, phase_eq_wK ξ y u hy.ne']
  ring

lemma norm_Hint_le (s v : ℂ) {y : ℝ} (hy : 0 < y) (u : ℝ) {ξ : ℝ} (hξ : 0 < ξ) :
    ‖Hint s v ((y, u), ξ)‖ ≤ ‖kint s 0 y u‖ * (ξ ^ (v.re - 1) * min 2 (‖wK y u‖ * ξ)) := by
  rw [Hint_eq s v hy, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hξ, sub_re, one_re]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (norm_cexp_neg_mul_sub_one_le (wK_re_pos hy u) hξ.le)
    (Real.rpow_pos_of_pos hξ _).le

lemma minK_nonneg (a : ℝ) : 0 ≤ minK a := by
  unfold minK
  refine setIntegral_nonneg measurableSet_Ioi (fun x (hx : 0 < x) => ?_)
  exact mul_nonneg (Real.rpow_pos_of_pos hx _).le (le_min (by norm_num) hx.le)

lemma norm_kint_zero (s : ℂ) {y : ℝ} (hy : 0 < y) (u : ℝ) :
    ‖kint s 0 y u‖ = y * Real.exp (-2 * Real.pi * y) * (1 + u ^ 2) ^ (-s.re) := by
  rw [norm_kint s 0 y u hy]
  simp

/-- (L3, integrability) The triple integrand is integrable for -1 < Re v < 0. -/
theorem integrable_Hint {s : ℂ} (hs : 1 / 2 < s.re) {v : ℂ} (hv1 : -1 < v.re) (hv0 : v.re < 0) :
    Integrable (Hint s v) (μK.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have hmeas : Measurable (Hint s v) := by
    unfold Hint kint
    fun_prop
  rw [integrable_prod_iff hmeas.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_pos_fst] with p hp
    rcases p with ⟨y, u⟩
    change 0 < y at hp
    have hc : 0 < ‖wK y u‖ := norm_pos_iff.mpr (wK_ne_zero hp u)
    refine ((integrableOn_min_scaled hv1 hv0 hc).const_mul ‖kint s 0 y u‖).mono'
      (hmeas.comp measurable_prodMk_left).aestronglyMeasurable ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono (fun ξ (hξ : 0 < ξ) => norm_Hint_le s v hp u hξ)
  · set C : ℝ := minK v.re * (2 * Real.pi) ^ (-v.re) with hC
    have hC0 : 0 ≤ C := by
      have := minK_nonneg v.re
      positivity
    have hI : Integrable (fun p : ℝ × ℝ => (p.1 ^ (1 + v.re) * Real.exp (-(2 * Real.pi * p.1))) *
        (1 + p.2 ^ 2) ^ (-s.re)) μK :=
      Integrable.mul_prod (f := fun y : ℝ => y ^ (1 + v.re) * Real.exp (-(2 * Real.pi * y)))
        (g := fun u : ℝ => (1 + u ^ 2) ^ (-s.re))
        (integrableOn_rpow_exp (by linarith) (by positivity)) (integrable_one_add_sq_rpow hs)
    refine (hI.const_mul C).mono' hmeas.aestronglyMeasurable.norm.integral_prod_right' ?_
    filter_upwards [ae_pos_fst] with p hp
    rcases p with ⟨y, u⟩
    change 0 < y at hp
    have hc : 0 < ‖wK y u‖ := norm_pos_iff.mpr (wK_ne_zero hp u)
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have h1 : ∫ ξ in Ioi (0 : ℝ), ‖Hint s v ((y, u), ξ)‖ ≤
        ∫ ξ in Ioi (0 : ℝ), ‖kint s 0 y u‖ * (ξ ^ (v.re - 1) * min 2 (‖wK y u‖ * ξ)) :=
      integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _))
        ((integrableOn_min_scaled hv1 hv0 hc).const_mul _)
        ((ae_restrict_mem measurableSet_Ioi).mono (fun ξ (hξ : 0 < ξ) => norm_Hint_le s v hp u hξ))
    rw [integral_const_mul, integral_min_scaled hc, norm_kint_zero s hp u] at h1
    refine h1.trans ?_
    have hw : ‖wK y u‖ ^ (-v.re) ≤ (2 * Real.pi) ^ (-v.re) * y ^ v.re := by
      have h2 := Real.rpow_le_rpow (norm_nonneg _) (norm_wK_le hp u) (by linarith : 0 ≤ -v.re)
      rw [Real.div_rpow (by positivity) hp.le, Real.rpow_neg hp.le, div_inv_eq_mul] at h2
      exact h2
    have hy1 : y * y ^ v.re = y ^ (1 + v.re) := by
      rw [Real.rpow_add hp, Real.rpow_one]
    have hm := minK_nonneg v.re
    have hpos : 0 ≤ y * Real.exp (-2 * Real.pi * y) * (1 + u ^ 2) ^ (-s.re) := by
      have := one_add_sq_pos u
      positivity
    calc y * Real.exp (-2 * Real.pi * y) * (1 + u ^ 2) ^ (-s.re) * (‖wK y u‖ ^ (-v.re) * minK v.re)
        ≤ y * Real.exp (-2 * Real.pi * y) * (1 + u ^ 2) ^ (-s.re) *
            ((2 * Real.pi) ^ (-v.re) * y ^ v.re * minK v.re) := by
          apply mul_le_mul_of_nonneg_left _ hpos
          exact mul_le_mul_of_nonneg_right hw hm
      _ = C * ((y * y ^ v.re) * Real.exp (-(2 * Real.pi * y)) * (1 + u ^ 2) ^ (-s.re)) := by
          rw [hC]; ring_nf
      _ = C * ((y ^ (1 + v.re) * Real.exp (-(2 * Real.pi * y))) * (1 + u ^ 2) ^ (-s.re)) := by
          rw [hy1]

/-! ## The inner integrals -/

lemma integral_Hint_fst {s : ℂ} (hs : 1 / 2 < s.re) (v : ℂ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∫ p, Hint s v (p, ξ) ∂μK = (ξ : ℂ) ^ (v - 1) * Dker s ξ := by
  unfold Hint Dker
  simp only
  rw [integral_const_mul, integral_sub (integrable_kint hs hξ) (integrable_kint hs le_rfl),
    ← Kker_eq_prod hs hξ, ← Kker_eq_prod hs le_rfl, Kker_zero hs]

/-- The (y,u)-integrand after the xi-integration. -/
def Gf (s v : ℂ) (p : ℝ × ℝ) : ℂ := kint s 0 p.1 p.2 * (Complex.Gamma v * wK p.1 p.2 ^ (-v))

lemma integral_Hint_snd (s : ℂ) {v : ℂ} (hv1 : -1 < v.re) (hv0 : v.re < 0) {y : ℝ} (hy : 0 < y)
    (u : ℝ) : ∫ ξ in Ioi (0 : ℝ), Hint s v ((y, u), ξ) = Gf s v (y, u) := by
  simp_rw [Hint_eq s v hy u]
  rw [integral_const_mul, integral_cexp_sub_one hv1 hv0 (wK_re_pos hy u)]
  rfl

/-- The u-dependent factor in front of the y-integral. -/
def Kc (s v : ℂ) (u : ℝ) : ℂ :=
  ((1 + u ^ 2 : ℝ) : ℂ) ^ (-s) * Complex.Gamma v * (2 * (Real.pi : ℂ)) ^ (-v) * (1 - I * u) ^ v

lemma Gf_eq (s v : ℂ) {y : ℝ} (hy : 0 < y) (u : ℝ) :
    Gf s v (y, u) = Kc s v u * lapF (v + 2) (2 * (Real.pi : ℂ) * (1 + I * u)) y := by
  have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  simp only [Gf]
  rw [wK_cpow hy u v]
  simp only [kint, lapF, ofReal_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
  have e1 : (y : ℂ) ^ (v + 2 - 1) = (y : ℂ) * (y : ℂ) ^ v := by
    rw [show v + 2 - 1 = v + 1 by ring, Complex.cpow_add _ _ hy0, Complex.cpow_one]; ring
  have e2 : Complex.exp (-(2 * (Real.pi : ℂ) * (1 + I * u) * y)) =
      (Real.exp (-2 * Real.pi * y) : ℂ) * Complex.exp (-2 * Real.pi * I * y * u) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [e1, e2]
  unfold Kc
  ring

lemma Kc_mul (s v : ℂ) (u : ℝ) :
    Kc s v u * (Complex.Gamma (v + 2) * (2 * (Real.pi : ℂ) * (1 + I * u)) ^ (-(v + 2))) =
      (2 * (Real.pi : ℂ)) ^ (-2 * v - 2) * Complex.Gamma v * Complex.Gamma (v + 2) *
        ((1 + I * u) ^ (-(s + v + 2)) * (1 - I * u) ^ (-(s - v))) := by
  have hp : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have h1 : (1 : ℂ) + I * u ≠ 0 := one_add_I_mul_ne_zero' u
  have h2 := one_sub_I_mul_ne_zero u
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have e1 : (2 * (Real.pi : ℂ) * (1 + I * u)) ^ (-(v + 2)) =
      (2 * (Real.pi : ℂ)) ^ (-(v + 2)) * (1 + I * u) ^ (-(v + 2)) := by
    rw [hp]; exact ofReal_mul_cpow' (by positivity) _ _
  have e2 : ((1 + u ^ 2 : ℝ) : ℂ) ^ (-s) = (1 + I * u) ^ (-s) * (1 - I * u) ^ (-s) := by
    have : ((1 + u ^ 2 : ℝ) : ℂ) = (1 + I * u) * (1 - I * u) := by
      push_cast
      linear_combination ((u : ℂ) ^ 2) * I_sq
    rw [this]
    apply mul_cpow
    rw [one_sub_I_mul_eq, arg_one_add_I_mul, arg_one_add_I_mul, Real.arctan_neg, add_neg_cancel]
    exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have e3 : (2 * (Real.pi : ℂ)) ^ (-v) * (2 * (Real.pi : ℂ)) ^ (-(v + 2)) =
      (2 * (Real.pi : ℂ)) ^ (-2 * v - 2) := by
    rw [← Complex.cpow_add _ _ h2pi]; congr 1; ring
  have e4 : (1 + I * (u : ℂ)) ^ (-s) * (1 + I * u) ^ (-(v + 2)) = (1 + I * u) ^ (-(s + v + 2)) := by
    rw [← Complex.cpow_add _ _ h1]; congr 1; ring
  have e5 : (1 - I * (u : ℂ)) ^ (-s) * (1 - I * u) ^ v = (1 - I * u) ^ (-(s - v)) := by
    rw [← Complex.cpow_add _ _ h2]; congr 1; ring
  unfold Kc
  rw [e1, e2, ← e3, ← e4, ← e5]
  ring

lemma integral_Gf_y (s : ℂ) {v : ℂ} (hv1 : -1 < v.re) (u : ℝ) :
    ∫ y in Ioi (0 : ℝ), Gf s v (y, u) =
      (2 * (Real.pi : ℂ)) ^ (-2 * v - 2) * Complex.Gamma v * Complex.Gamma (v + 2) *
        ((1 + I * u) ^ (-(s + v + 2)) * (1 - I * u) ^ (-(s - v))) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (fun y (hy : y ∈ Ioi (0 : ℝ)) => Gf_eq s v hy u),
    integral_const_mul, integral_lapF (by simp; linarith) (by simp [Real.pi_pos]), Kc_mul]

/-! ## The Mellin transform of D_s -/

/-- (L2) Mellin convergence of D_s on the strip -1 < Re v < 0. -/
theorem mellinConvergent_Dker {s : ℂ} (hs : 1 / 2 < s.re) {v : ℂ} (hv1 : -1 < v.re)
    (hv0 : v.re < 0) : MellinConvergent (Dker s) v := by
  have h := (integrable_Hint hs hv1 hv0).integral_prod_right
  unfold MellinConvergent
  refine IntegrableOn.congr_fun h (fun ξ (hξ : 0 < ξ) => ?_) measurableSet_Ioi
  rw [integral_Hint_fst hs v hξ.le, smul_eq_mul]

/-- (L3) The Mellin transform of D_s is Ktilde on the strip -1 < Re v < 0. -/
theorem mellin_Dker {s : ℂ} (hs : 1 / 2 < s.re) {v : ℂ} (hv1 : -1 < v.re) (hv0 : v.re < 0) :
    mellin (Dker s) v = Ktilde s v := by
  have hH := integrable_Hint hs hv1 hv0
  have hG : ∀ᵐ p ∂μK, ∫ ξ in Ioi (0 : ℝ), Hint s v (p, ξ) = Gf s v p := by
    filter_upwards [ae_pos_fst] with p hp
    rcases p with ⟨y, u⟩
    exact integral_Hint_snd s hv1 hv0 hp u
  have hGi : Integrable (Gf s v) μK := hH.integral_prod_left.congr hG
  have h1 : mellin (Dker s) v = ∫ t in Ioi (0 : ℝ), ∫ p, Hint s v (p, t) ∂μK := by
    unfold mellin
    refine setIntegral_congr_fun measurableSet_Ioi (fun t (ht : 0 < t) => ?_)
    rw [smul_eq_mul, integral_Hint_fst hs v ht.le]
  calc mellin (Dker s) v = ∫ t in Ioi (0 : ℝ), ∫ p, Hint s v (p, t) ∂μK := h1
    _ = ∫ p, (∫ t in Ioi (0 : ℝ), Hint s v (p, t)) ∂μK :=
        (integral_integral_swap (f := fun p t => Hint s v (p, t)) hH).symm
    _ = ∫ p, Gf s v p ∂μK := integral_congr_ae hG
    _ = ∫ u : ℝ, ∫ y in Ioi (0 : ℝ), Gf s v (y, u) := integral_prod_symm _ hGi
    _ = ∫ u : ℝ, (2 * (Real.pi : ℂ)) ^ (-2 * v - 2) * Complex.Gamma v * Complex.Gamma (v + 2) *
          ((1 + I * u) ^ (-(s + v + 2)) * (1 - I * u) ^ (-(s - v))) := by
        congr 1
        funext u
        exact integral_Gf_y s hv1 u
    _ = Ktilde s v := by
        rw [integral_const_mul]
        rfl

/-- (L2) D_s is continuous at every xi > 0. -/
theorem Dker_continuousAt {s : ℂ} (hs : 1 / 2 < s.re) {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀) :
    ContinuousAt (Dker s) ξ₀ := by
  have hev : ∀ᶠ ξ in 𝓝 ξ₀, 0 < ξ := lt_mem_nhds hξ₀
  have hc : ∀ p : ℝ × ℝ, Continuous (fun ξ : ℝ => kint s ξ p.1 p.2) := by
    intro p
    unfold kint
    fun_prop
  have h := continuousAt_of_dominated (μ := μK) (F := fun ξ p => kint s ξ p.1 p.2) (x₀ := ξ₀)
    (bound := fun p => p.1 * Real.exp (-2 * Real.pi * p.1) * (1 + p.2 ^ 2) ^ (-s.re))
    (Eventually.of_forall (fun ξ => (measurable_kint s ξ).aestronglyMeasurable))
    (hev.mono (fun ξ hξ => ae_pos_fst.mono (fun p hp => norm_kint_le s hξ.le p.1 p.2 hp)))
    (integrable_majorant hs)
    (Eventually.of_forall (fun p => (hc p).continuousAt))
  have h2 : (fun ξ => ∫ p, kint s ξ p.1 p.2 ∂μK) =ᶠ[𝓝 ξ₀] (fun ξ => Kker s ξ) :=
    hev.mono (fun ξ hξ => (Kker_eq_prod hs hξ.le).symm)
  unfold Dker
  exact (h.congr h2).sub continuousAt_const

/-- (K3) Mellin inversion on the line Re v = a, -1 < a < 0. -/
theorem kernelMellinK3 : KernelMellinK3Statement := by
  intro s hs a ha1 ha0 ξ hξ
  have hre : ∀ τ : ℝ, ((a : ℂ) + τ * I).re = a := fun τ => by simp
  have hM : ∀ τ : ℝ, mellin (Dker s) ((a : ℂ) + τ * I) = Ktilde s ((a : ℂ) + τ * I) :=
    fun τ => mellin_Dker hs (by rw [hre]; exact ha1) (by rw [hre]; exact ha0)
  have hconv : MellinConvergent (Dker s) (a : ℂ) :=
    mellinConvergent_Dker hs (by simpa using ha1) (by simpa using ha0)
  have hvert : VerticalIntegrable (mellin (Dker s)) a := by
    unfold Complex.VerticalIntegrable
    simp_rw [hM]
    exact integrable_Ktilde s hs ha1 ha0
  have h := mellinInv_mellin_eq a (Dker s) hξ hconv hvert (Dker_continuousAt hs hξ)
  rw [mellinInv] at h
  change Dker s ξ = _
  rw [← h, Complex.real_smul]
  congr 1
  · push_cast
    ring
  · congr 1
    funext τ
    rw [smul_eq_mul, hM τ, mul_comm]

end

end DISoft
