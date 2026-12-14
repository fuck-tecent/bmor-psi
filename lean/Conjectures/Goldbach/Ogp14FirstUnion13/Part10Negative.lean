import Conjectures.Goldbach.Ogp14FirstUnion13.Part9Fields
import Conjectures.Erdos.Beal55SplitPrimeEstimate.ExplicitFormula
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.AnalyticToolsGammaStirling

-- Adapted from the local Ogp14SixEnergy team, Part3Explicit.
/-!
# The Weil–Poitou inequality for four shifted tents

Remove the pole of the Dedekind zeta function before moving the line of
integration. On lines just to the right of the critical line, the real
parts of the local zero terms of the logarithmic derivative are positive.
Multiplying them by the central transform therefore gives a nonpositive
contribution to the upper bound. Schwarz's lemma controls the difference
between the two transforms, uniformly as the line approaches the zeros.
The compactly supported tents have integrable transforms with quadratic
decay. Thus Fourier inversion applies directly even at their corners.

This allows dominated convergence for the positive excess above the
boundary estimate. The functional equation pairs the two ordinates
there, and Fourier inversion recovers the discriminant coefficient.
-/

/-! ## Normalization of the bilateral transform -/

noncomputable section
open MeasureTheory IdealCount SixShift Real OAI.NumberTheory.ExtendedRiemannHypothesis
namespace SixEnergy.WP

def phi (u τ : ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ, (SixShift.test u τ x : ℂ) * Complex.exp ((s - 1/2)*x)

def Inverts (u τ a : ℝ) : Prop :=
  ∀ x : ℝ, (∫ t : ℝ, phi u τ ⟨a,t⟩ * Complex.exp (-(⟨a,t⟩ : ℂ) * x)) =
    ((2 * π * exp (-x/2) * SixShift.test u τ x : ℝ) : ℂ)

def Vertical (g : ℂ → ℂ) (u τ a : ℝ) (t : ℝ) : ℝ :=
  (-logDeriv g ⟨a,t⟩ * phi u τ ⟨a,t⟩).re

end SixEnergy.WP

end

/-! ## The tent transform and its sign on the critical line -/

noncomputable section
open MeasureTheory Filter Set SixShift
open scoped Topology
namespace SixEnergy.WP

theorem test_cts (u τ : ℝ) : Continuous (SixShift.test u τ) := by
  unfold SixShift.test tent
  fun_prop

private theorem outside_tent {u x : ℝ} (hu : 0 < u) (hx : u⁻¹ ≤ |x|) :
    tent u x = 0 := by
  unfold tent
  exact max_eq_left (sub_nonpos.mpr (by
    simpa [hu.ne'] using mul_le_mul_of_nonneg_left hx hu.le))

private theorem far_shift {u x a : ℝ} (hu : 0 < u) (hx : u⁻¹ + |a| ≤ |x|) :
    tent u (x - a) = 0 :=
  outside_tent hu (by linarith [abs_sub_abs_le_abs_sub x a])

private theorem cpt_shift {u : ℝ} (hu : 0 < u) (a : ℝ) :
    HasCompactSupport (fun x => tent u (x - a)) := by
  apply HasCompactSupport.intro' (isCompact_Icc (a := -(u⁻¹+|a|)) (b := u⁻¹+|a|)) isClosed_Icc
  intro x hx
  exact far_shift hu (le_of_not_ge (fun h => hx (abs_le.mp h)))

private theorem cpt_tent {u : ℝ} (hu : 0 < u) : HasCompactSupport (tent u) := by
  simpa using cpt_shift hu 0

theorem test_cpt {u : ℝ} (hu : 0 < u) (τ : ℝ) : HasCompactSupport (SixShift.test u τ) := by
  have hp (a c : ℝ) : HasCompactSupport (fun x =>
      c * (tent u (x-a) + tent u (x+a))) := by
    have h : HasCompactSupport (fun x => tent u (x+a)) := by simpa using cpt_shift hu (-a)
    exact HasCompactSupport.mul_left (f := fun _ => c) ((cpt_shift hu a).add h)
  exact ((((cpt_tent hu).add (hp τ _)).add (hp (2*τ) _)).add (hp (3*τ) _)).add (hp (4*τ) _)

private def lap (z : ℂ) (f : ℝ → ℝ) : ℂ :=
  ∫ x : ℝ, (f x : ℂ) * Complex.exp (z*x)

private theorem lap_int {f : ℝ → ℝ} (hc : Continuous f) (hk : HasCompactSupport f) (z : ℂ) :
    Integrable (fun x : ℝ => (f x : ℂ) * Complex.exp (z*x)) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.mul_right (f' := fun x : ℝ => Complex.exp (z*x))
      (hk.comp_left Complex.ofReal_zero))

private theorem lap_diff {f : ℝ → ℝ} (hc : Continuous f) (hk : HasCompactSupport f) :
    Differentiable ℂ (fun z => lap z f) := by
  intro z
  let F := fun (w : ℂ) (x : ℝ) => (f x : ℂ) * Complex.exp (w*x)
  let G := fun (w : ℂ) (x : ℝ) => (f x : ℂ) * (Complex.exp (w*x) * x)
  let b := fun x : ℝ => |f x| * (Real.exp ((‖z‖+1)*|x|) * |x|)
  have hb : Integrable b := by
    apply Continuous.integrable_of_hasCompactSupport (by unfold b; fun_prop)
    exact HasCompactSupport.mul_right (f' := fun x : ℝ => Real.exp ((‖z‖+1)*|x|) * |x|)
      (hk.comp_left (abs_zero : |(0:ℝ)| = 0))
  have hm : ∀ᵐ x : ℝ, ∀ w ∈ Metric.ball z 1, ‖G w x‖ ≤ b x := by
    filter_upwards with x
    intro w hw
    simp only [G, b, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hw' : ‖w‖ ≤ ‖z‖+1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hw
      linarith [norm_sub_norm_le w z]
    have h : (w*x).re ≤ (‖z‖+1) * |x| := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr
    gcongr
  have hd : ∀ᵐ x : ℝ, ∀ w ∈ Metric.ball z 1, HasDerivAt (fun v => F v x) (G w x) w := by
    filter_upwards with x
    intro w _
    simpa [F,G] using ((((hasDerivAt_id' w).mul_const (x:ℂ)).cexp).const_mul (f x:ℂ))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun w => (lap_int hc hk w).aestronglyMeasurable)
    (lap_int hc hk z) (by unfold G; fun_prop) hm hb hd).2.differentiableAt

theorem phi_diff {u : ℝ} (hu : 0 < u) (τ : ℝ) : Differentiable ℂ (phi u τ) :=
  (lap_diff (test_cts u τ) (test_cpt hu τ)).comp (differentiable_id.sub_const (1/2))

private theorem linear_segment (u a b : ℝ) (z : ℂ)
    (h : ∀ x ∈ uIcc a b, 0 ≤ 1 + u*x) :
    (∫ x in a..b, z^2 * ((max 0 (1 + u*x) : ℝ) : ℂ) * Complex.exp (z*x)) =
      (z * (1+u*b) - u) * Complex.exp (z*b) - (z * (1+u*a) - u) * Complex.exp (z*a) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x : ℝ => (z * (1+u*x) - u) * Complex.exp (z*x)) ?_
    ((show Continuous (fun x : ℝ => z^2 * ((max 0 (1 + u*x) : ℝ) : ℂ) *
      Complex.exp (z*x)) by fun_prop).intervalIntegrable _ _)
  intro x hx
  rw [max_eq_right (h x hx)]
  push_cast
  have dx : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa using (hasDerivAt_id' x).ofReal_comp
  convert ((((dx.const_mul (u:ℂ)).const_add 1).const_mul z).sub_const (u:ℂ)).mul
    (dx.const_mul z).cexp using 1
  ring

private theorem tent_sq {u : ℝ} (hu : 0 < u) (z : ℂ) :
    z^2 * lap z (tent u) =
      (u : ℂ) * (Complex.exp (z*(u:ℂ)⁻¹) + Complex.exp (-(z*(u:ℂ)⁻¹)) - 2) := by
  let f := fun x : ℝ => z^2 * (tent u x : ℂ) * Complex.exp (z*x)
  have hint (a b : ℝ) : IntervalIntegrable f volume a b :=
    (show Continuous f by unfold f tent; fun_prop).intervalIntegrable a b
  have hz (x : ℝ) (hx : x ∉ Icc (-u⁻¹) u⁻¹) : f x = 0 := by
    simp [f, outside_tent hu (le_of_not_ge (fun h => hx (abs_le.mp h)))]
  have huv : 0 < u⁻¹ := inv_pos.mpr hu
  have hp : ∀ x ∈ uIcc 0 u⁻¹, 0 ≤ 1 + (-u)*x := by
    rw [uIcc_of_le huv.le]
    intro x hx
    have hl := mul_le_mul_of_nonneg_left hx.2 hu.le
    rw [mul_inv_cancel₀ hu.ne'] at hl
    linarith
  have hn : ∀ x ∈ uIcc (-u⁻¹) 0, 0 ≤ 1 + u*x := by
    rw [uIcc_of_le (neg_nonpos.mpr huv.le)]
    intro x hx
    have hl := mul_le_mul_of_nonneg_left hx.1 hu.le
    rw [mul_neg, mul_inv_cancel₀ hu.ne'] at hl
    linarith
  have heq : z^2 * lap z (tent u) = ∫ x, f x := by
    simp only [lap, f, ← integral_const_mul, mul_assoc]
  rw [heq, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -u⁻¹ ≤ u⁻¹),
    ← intervalIntegral.integral_add_adjacent_intervals (hint _ 0) (hint 0 _)]
  have ln := linear_segment u _ _ z hn
  have lp := linear_segment (-u) _ _ z hp
  rw [← show (∫ x in -u⁻¹..0, f x) = _ from
      (intervalIntegral.integral_congr (g := fun x : ℝ =>
       z^2 * ((max 0 (1+u*x) : ℝ) : ℂ) * Complex.exp (z*x)) (by
        intro x hx
        rw [uIcc_of_le (neg_nonpos.mpr huv.le)] at hx
        simp [f, tent, abs_of_nonpos hx.2, sub_eq_add_neg]))] at ln
  rw [← show (∫ x in 0..u⁻¹, f x) = _ from
      (intervalIntegral.integral_congr (g := fun x : ℝ =>
       z^2 * ((max 0 (1+(-u)*x) : ℝ) : ℂ) * Complex.exp (z*x)) (by
        intro x hx
        rw [uIcc_of_le huv.le] at hx
        simp [f, tent, abs_of_nonneg hx.1, sub_eq_add_neg]))] at lp
  rw [ln, lp]
  have hc : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  simp [hc]
  ring

private structure Eval (z : ℂ) (f : ℝ → ℝ) (r : ℂ) : Prop where
  int : Integrable (fun x : ℝ => (f x : ℂ) * Complex.exp (z*x))
  eq : lap z f = r

private theorem Eval.add {z : ℂ} {f g : ℝ → ℝ} {r s : ℂ} (h : Eval z f r) (k : Eval z g s) :
    Eval z (fun x => f x + g x) (r+s) := by
  constructor
  · simp only [Complex.ofReal_add, add_mul]
    exact h.int.add k.int
  · simp only [lap, Complex.ofReal_add, add_mul, integral_add h.int k.int]
    exact congrArg₂ (·+·) h.eq k.eq

private theorem Eval.scale {z : ℂ} {f : ℝ → ℝ} {r : ℂ} (h : Eval z f r) (c : ℝ) :
    Eval z (fun x => c * f x) (c * r) := by
  constructor
  · simp only [Complex.ofReal_mul, mul_assoc]
    exact h.int.const_mul _
  · simp only [lap, Complex.ofReal_mul, mul_assoc, integral_const_mul]
    exact congrArg ((c:ℂ)*·) h.eq

private def pair (z : ℂ) (a : ℝ) := Complex.exp (z*a) + Complex.exp (-(z*a))

private def modulation (z : ℂ) (τ : ℝ) : ℂ :=
  1 + (↑(Real.sqrt 3 / 2) * pair z τ) + (↑(7/12 : ℝ) * pair z (2*τ)) +
    (↑(Real.sqrt 3 / 6) * pair z (3*τ)) + (↑(1/12 : ℝ) * pair z (4*τ))

private theorem phi_formula {u : ℝ} (hu : 0 < u) (τ : ℝ) (s : ℂ) :
    phi u τ s = modulation (s-1/2) τ * lap (s-1/2) (tent u) := by
  let z := s-1/2
  let r := lap z (tent u)
  have h0 : Eval z (tent u) r :=
    ⟨lap_int (by unfold tent; fun_prop) (cpt_tent hu) z, rfl⟩
  have h (a : ℝ) : Eval z (fun x => tent u (x-a)) (Complex.exp (z*a) * r) := by
    constructor
    · exact lap_int (by unfold tent; fun_prop) (cpt_shift hu a) z
    · unfold lap
      rw [← integral_add_right_eq_self _ a]
      simp only [add_sub_cancel_right, Complex.ofReal_add, mul_add, Complex.exp_add]
      dsimp only [r, lap]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      ring
  have hp (a : ℝ) : Eval z (fun x => tent u (x-a) + tent u (x+a)) (pair z a * r) := by
    simpa [pair, add_mul] using (h a).add (h (-a))
  have ht := (((h0.add ((hp τ).scale (Real.sqrt 3/2))).add
    ((hp (2*τ)).scale (7/12))).add ((hp (3*τ)).scale (Real.sqrt 3/6))).add
    ((hp (4*τ)).scale (1/12))
  refine ht.eq.trans ?_
  change r + _ + _ + _ + _ = modulation z τ * r
  unfold modulation
  ring

set_option maxHeartbeats 450000 in
private theorem lap_bound {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, |z.re| ≤ 3 →
      ‖lap z (tent u)‖ ≤ C / (1+|z.im|)^2 := by
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0:ℂ) 4).exists_bound_of_continuousOn
    (lap_diff (by unfold tent; fun_prop) (cpt_tent hu)).continuous.continuousOn
  let A := Real.exp (3*u⁻¹)
  let C := |D| + u * (A+A+2)
  have hA : 0 < A := Real.exp_pos _
  have hC : 0 < C := by unfold C; positivity
  refine ⟨4*C, by positivity, fun z hz => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  rcases le_total |z.im| 1 with hsmall | hbig
  · have hb := hD z (by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith [Complex.norm_le_abs_re_add_abs_im z])
    have hle : ‖lap z (tent u)‖ ≤ C := by
      unfold C
      exact hb.trans ((le_abs_self D).trans (le_add_of_nonneg_right (by positivity)))
    have hh : (1+|z.im|)^2 ≤ 4 := by nlinarith [abs_nonneg z.im]
    exact (mul_le_mul hle hh (by positivity) hC.le).trans_eq (mul_comm C 4)
  have he : |(z * ((u:ℂ)⁻¹)).re| ≤ 3*u⁻¹ := by
    rw [← Complex.ofReal_inv, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_mul,
      abs_of_pos (inv_pos.mpr hu)]
    gcongr
  have ha : ‖Complex.exp (z * (u:ℂ)⁻¹)‖ ≤ A := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (abs_le.mp he).2
  have hb : ‖Complex.exp (-(z * (u:ℂ)⁻¹))‖ ≤ A := by
    rw [Complex.norm_exp, Complex.neg_re]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp he).1])
  have heq := congrArg norm (tent_sq hu z)
  rw [norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu] at heq
  have hle : ‖z‖^2 * ‖lap z (tent u)‖ ≤ C := by
    rw [heq]
    apply le_add_of_nonneg_of_le (abs_nonneg _)
    apply mul_le_mul_of_nonneg_left _ hu.le
    refine (norm_sub_le _ _).trans (add_le_add ?_ (by simp))
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  have hsq : (1+|z.im|)^2 ≤ 4 * ‖z‖^2 := by
    nlinarith [Complex.abs_im_le_norm z,
      sq_le_sq₀ (abs_nonneg _) (norm_nonneg _) |>.mpr (Complex.abs_im_le_norm z)]
  linarith only [hle, mul_le_mul_of_nonneg_left hsq (norm_nonneg (lap z (tent u)))]

private def envelope (M a : ℝ) := 2 * Real.exp (M * |a|)

private theorem pair_bound {z : ℂ} {M : ℝ} (h : |z.re| ≤ M) (a : ℝ) :
    ‖pair z a‖ ≤ envelope M a := by
  have hb : |(z*a).re| ≤ M * |a| := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, abs_mul]
    gcongr
  unfold pair envelope
  rw [two_mul]
  apply (norm_add_le _ _).trans
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re]
  exact add_le_add (Real.exp_le_exp.mpr (abs_le.mp hb).2)
    (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hb).1]))

private def amp (M τ : ℝ) : ℝ :=
  1 + Real.sqrt 3/2 * envelope M τ + 7/12 * envelope M (2*τ) +
    Real.sqrt 3/6 * envelope M (3*τ) + 1/12 * envelope M (4*τ)

private theorem amp_pos (M τ : ℝ) : 0 < amp M τ := by
  unfold amp envelope
  positivity

private theorem modulation_bound {z : ℂ} {M : ℝ} (h : |z.re| ≤ M) (τ : ℝ) :
    ‖modulation z τ‖ ≤ amp M τ := by
  have hstep {x : ℂ} {y : ℝ} (hx : ‖x‖ ≤ y) {c : ℝ} (hc : 0 ≤ c) (a : ℝ) :
      ‖x + (c : ℂ)*pair z a‖ ≤ y + c * envelope M a := by
    refine (norm_add_le _ _).trans (add_le_add hx ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (pair_bound h a) hc
  unfold modulation amp
  apply hstep _ (by positivity)
  apply hstep _ (by positivity)
  apply hstep _ (by positivity)
  apply hstep _ (by positivity)
  simp

theorem phi_strip {u : ℝ} (hu : 0 < u) (τ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 3 →
      ‖phi u τ s‖ ≤ C / (1+|s.im|)^2 := by
  obtain ⟨C,hC,hb⟩ := lap_bound hu
  refine ⟨amp 3 τ * C, mul_pos (amp_pos _ _) hC, fun s hs hs' => ?_⟩
  rw [phi_formula hu, norm_mul, mul_div_assoc]
  have h : |(s-1/2).re| ≤ 3 := by
    rw [abs_le]
    norm_num
    constructor <;> linarith
  refine mul_le_mul (modulation_bound h τ) ?_ (norm_nonneg _) (amp_pos _ _).le
  simpa using hb (s-1/2) h

private theorem pair_center (t a : ℝ) :
    pair ((t:ℂ) * Complex.I) a = 2 * ↑(Real.cos (a*t)) := by
  rw [pair, Complex.ofReal_cos, Complex.cos,
    show (t:ℂ)*Complex.I*a = ↑(a*t)*Complex.I by push_cast; ring,
    neg_mul]
  ring

private theorem modulation_center (t τ : ℝ) :
    modulation ((t:ℂ)*Complex.I) τ = (poly (τ*t) : ℂ) := by
  simp only [modulation, pair_center, poly, mul_assoc]
  push_cast
  ring

private theorem lap_center_ne {u : ℝ} (hu : 0 < u) {t : ℝ} (ht : t ≠ 0) :
    lap ((t:ℂ)*Complex.I) (tent u) = ↑(u * (2 - 2*Real.cos (u⁻¹*t)) / t^2 : ℝ) := by
  have heq := tent_sq hu ((t:ℂ)*Complex.I)
  have hp := pair_center t u⁻¹
  rw [pair, Complex.ofReal_inv] at hp
  rw [hp, mul_pow, Complex.I_sq] at heq
  have ht' := Complex.ofReal_ne_zero.mpr ht
  apply mul_left_cancel₀ (show (t:ℂ)^2 * (-1) ≠ 0 by exact mul_ne_zero (pow_ne_zero _ ht') (neg_ne_zero.mpr one_ne_zero))
  rw [heq]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
  field_simp
  ring

private theorem lap_center {u : ℝ} (hu : 0 < u) (t : ℝ) :
    ∃ v : ℝ, 0 ≤ v ∧ lap ((t:ℂ)*Complex.I) (tent u) = ↑v ∧
      lap (((-t:ℝ):ℂ)*Complex.I) (tent u) = ↑v := by
  by_cases ht : t = 0
  · refine ⟨∫ x, tent u x, integral_nonneg (fun _ => le_max_left _ _), ?_, ?_⟩ <;>
      simp [ht, lap, integral_complex_ofReal]
  refine ⟨u * (2 - 2*Real.cos (u⁻¹*t)) / t^2, ?_, lap_center_ne hu ht, ?_⟩
  · exact div_nonneg (mul_nonneg hu.le (by linarith [Real.cos_le_one (u⁻¹*t)])) (sq_nonneg _)
  · rw [lap_center_ne hu (neg_ne_zero.mpr ht), mul_neg, Real.cos_neg, neg_sq]

private theorem center_rewrite (u τ t : ℝ) (hu : 0 < u) :
    phi u τ ⟨1/2,t⟩ = ↑(poly (τ*t)) * lap ((t:ℂ)*Complex.I) (tent u) := by
  rw [phi_formula hu, show (⟨1/2,t⟩ : ℂ)-1/2 = t*Complex.I by
        apply Complex.ext <;> simp,
      modulation_center]

theorem phi_center {u : ℝ} (hu : 0 < u) (hpoly : ∀ z, 0 ≤ poly z) :
    ∃ C : ℝ, 0 < C ∧ ∀ τ t : ℝ, let z := phi u τ ⟨1/2,t⟩
      z.im = 0 ∧ 0 ≤ z.re ∧ phi u τ ⟨1/2,-t⟩ = z ∧ ‖z‖ ≤ C / (1+|t|)^2 := by
  obtain ⟨C,hC,hb⟩ := lap_bound hu
  refine ⟨amp 0 0 * C, mul_pos (amp_pos _ _) hC, fun τ t => ?_⟩
  obtain ⟨v,hv,hp,hn⟩ := lap_center hu t
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [center_rewrite u τ t hu, hp, ← Complex.ofReal_mul, Complex.ofReal_im]
  · rw [center_rewrite u τ t hu, hp, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (hpoly _) hv
  · rw [center_rewrite u τ t hu, center_rewrite u τ (-t) hu, hp, hn]
    simp [poly]
  · rw [center_rewrite u τ t hu, ← modulation_center, norm_mul, mul_div_assoc]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (amp_pos _ _).le
    · simpa [amp, envelope] using
        (modulation_bound (z := (t:ℂ)*Complex.I) (M := 0) (by simp) τ)
    · simpa using hb ((t:ℂ)*Complex.I) (by simp)

end SixEnergy.WP

end

/-! ## Fourier inversion, variation of the transform and local zero estimates -/

noncomputable section
open MeasureTheory Filter Topology Metric IdealCount Beal55Split Real FourierTransform
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
namespace SixEnergy.WP

def decay (t : ℝ) := (1 + |t|) ^ (-(3/2 : ℝ))

lemma decay_pos (t : ℝ) : 0 < decay t := by unfold decay; positivity

lemma decay_integrable : Integrable decay := by
  unfold decay
  simpa only [Real.norm_eq_abs] using
    (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3/2) (by norm_num))

lemma decay_limit : Tendsto decay atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : 0 < (3/2:ℝ))).comp
    (tendsto_atTop_mono (fun t : ℝ => show t ≤ 1+|t| by linarith [le_abs_self t]) tendsto_id)

lemma decay_log (t : ℝ) : log (8+|t|) ≤ 10 * (1+|t|)^2 * decay t := by
  have hp : 0 < 1 + |t| := by positivity
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp (1/2))
  rw [Real.log_rpow hp] at h
  have h1 := Real.one_le_rpow (by linarith [abs_nonneg t] : 1 ≤ 1+|t|) (by norm_num : (0:ℝ) ≤ 1/2)
  have h2 := Real.log_le_log (by positivity : 0 < 8+|t|) (by linarith [abs_nonneg t] : 8+|t| ≤ 8*(1+|t|))
  rw [Real.log_mul (by norm_num) hp.ne'] at h2
  rw [decay, mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hp, show ((2:ℕ):ℝ) + -(3/2:ℝ) = 1/2 by norm_num]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]

lemma decay_sq (t : ℝ) : 1 ≤ (1+|t|)^2 * decay t := by
  rw [decay, ← Real.rpow_natCast, ← Real.rpow_add (by positivity : 0 < 1+|t|)]
  exact Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)

lemma weight_decay (F : NF) (t : ℝ) :
    fieldWeight F.K t / (1+|t|)^2 ≤ (10 * deg F + height F) * decay t := by
  change (deg F * log (8+|t|) + height F) / _ ≤ _
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (decay_log t) (dnn F),
    mul_le_mul_of_nonneg_left (decay_sq t) (hnn F)]

lemma line_cts (a : ℝ) : Continuous (fun t : ℝ => (⟨a,t⟩ : ℂ)) := by
  simp_rw [Complex.mk_eq_add_mul_I]
  fun_prop

variable {u τ C : ℝ}

def Strip (u τ C : ℝ) : Prop :=
  ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 3 → ‖phi u τ s‖ ≤ C / (1+|s.im|)^2

lemma phi_int (hd : Differentiable ℂ (phi u τ)) (hc : 0 < C)
    (hs : Strip u τ C) {a : ℝ} (ha : 1/2 ≤ a) (ha' : a ≤ 2) :
    Integrable (fun t : ℝ => phi u τ ⟨a,t⟩) := by
  refine (decay_integrable.const_mul C).mono'
    (hd.continuous.comp (line_cts a)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  refine (hs ⟨a,t⟩ (by change -1 ≤ a; linarith) (by change a ≤ 3; linarith)).trans ?_
  change C / (1+|t|)^2 ≤ C * decay t
  rw [div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (decay_sq t) hc.le]

set_option maxHeartbeats 800000 in
lemma invert {a : ℝ} (hct : Continuous (SixShift.test u τ))
    (hcp : HasCompactSupport (SixShift.test u τ))
    (hi : Integrable (fun t : ℝ => phi u τ ⟨a,t⟩)) : Inverts u τ a := by
  let f : ℝ → ℂ := fun y => (SixShift.test u τ y : ℂ) * Complex.exp (((a:ℂ)-1/2)*y)
  have hf : Continuous f := by unfold f; fun_prop
  have hfi : Integrable f :=
    hf.integrable_of_hasCompactSupport
      ((hcp.comp_left Complex.ofReal_zero).mul_right (f' := fun y : ℝ =>
        Complex.exp (((a:ℂ)-1/2)*y)))
  have he (w : ℝ) : 𝓕 f w = phi u τ ⟨a,(-2*π)*w⟩ := by
    rw [Real.fourier_real_eq_integral_exp_smul, phi]
    apply integral_congr_ae
    filter_upwards with y
    unfold f
    rw [smul_eq_mul, mul_left_comm, ← Complex.exp_add,
      Complex.mk_eq_add_mul_I]
    push_cast
    ring_nf
  have hif : Integrable (𝓕 f) := by
    rw [funext he]
    exact (integrable_comp_mul_left_iff (fun t : ℝ => phi u τ ⟨a,t⟩) (by exact mul_ne_zero (by norm_num) Real.pi_ne_zero : -2*π ≠ 0)).mpr hi
  intro x
  have heq := congrFun (hf.fourierInv_fourier_eq hfi hif) x
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at heq
  let H : ℝ → ℂ := fun t => phi u τ ⟨a,t⟩ * Complex.exp (-(⟨a,t⟩ : ℂ) * x)
  have hh : (∫ w : ℝ, H ((-2*π)*w)) = f x * Complex.exp (-(a:ℂ)*x) := by
    rw [← heq, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with w
    unfold H
    rw [he, smul_eq_mul, mul_comm (Complex.exp _), mul_assoc (phi _ _ _), ← Complex.exp_add]
    simp_rw [Complex.mk_eq_add_mul_I]
    push_cast
    ring_nf
  rw [Measure.integral_comp_mul_left, Complex.real_smul, abs_inv,
    show |(-2:ℝ)*π| = 2 * π by rw [abs_of_neg (by have := Real.pi_pos; linarith)]; ring,
    Complex.ofReal_inv, inv_mul_eq_iff_eq_mul₀ (Complex.ofReal_ne_zero.mpr (by positivity))] at hh
  change (∫ t : ℝ, H t) = _
  rw [hh]
  unfold f
  rw [mul_assoc (SixShift.test u τ x : ℂ), ← Complex.exp_add]
  push_cast
  ring_nf

lemma phi_variation (hd : Differentiable ℂ (phi u τ)) (hc : 0 < C)
    (hs : Strip u τ C) {a : ℝ} (ha : 1/2 < a) (ha' : a ≤ 1) (t : ℝ) :
    ‖phi u τ ⟨a,t⟩ - phi u τ ⟨1/2,t⟩‖ ≤ 5 * C / (1+|t|)^2 * (a-1/2) := by
  let z : ℂ := ⟨1/2,t⟩
  have hdist : dist (⟨a,t⟩ : ℂ) z = a-1/2 := by
    rw [dist_eq_norm_sub, show (⟨a,t⟩ : ℂ) - z = ↑(a-1/2:ℝ) by
      apply Complex.ext <;> simp [z], Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr ha)]
  have hmaps : Set.MapsTo (phi u τ) (ball z 1) (closedBall (phi u τ z) (5*C/(1+|t|)^2)) := by
    intro w hw
    rw [mem_ball, dist_eq_norm_sub] at hw
    have hr := abs_lt.mp ((Complex.abs_re_le_norm (w-z)).trans_lt hw)
    have hi := (Complex.abs_im_le_norm (w-z)).trans_lt hw
    simp only [Complex.sub_re, Complex.sub_im, z] at hr hi
    have ht : 1+|t| ≤ 2*(1+|w.im|) := by
      linarith [abs_sub_abs_le_abs_sub t w.im, abs_sub_comm t w.im, abs_nonneg w.im]
    have hsq := pow_le_pow_left₀ (by positivity) ht 2
    rw [mem_closedBall, dist_eq_norm_sub]
    refine (norm_sub_le _ _).trans ((add_le_add (hs w (by linarith) (by linarith))
      (hs z (by norm_num [z]) (by norm_num [z]))).trans ?_)
    change C/(1+|w.im|)^2 + C/(1+|t|)^2 ≤ _
    have h : C/(1+|w.im|)^2 ≤ 4*C/(1+|t|)^2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hsq hc.le]
    exact (add_le_add h le_rfl).trans_eq (by ring)
  have hb : (⟨a,t⟩ : ℂ) ∈ ball z 1 := by rw [mem_ball, hdist]; linarith
  have hv := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd.differentiableOn hmaps hb
  rw [hdist, dist_eq_norm_sub, div_one] at hv
  exact hv

variable {F : NF} {g : ℂ → ℂ}

lemma right_ne (hg : IsContinuation F.K g) {s : ℂ} (ha : 1/2 < s.re) : g s ≠ 0 :=
  fun h => ha.ne' (continuation_zeros_on_half F.K hg (by linarith) h)

lemma log_bounds (hg : IsContinuation F.K g) {a : ℝ} (ha : 1/2 < a) (ha' : a ≤ 2)
    (t : ℝ) :
    -(logDeriv g ⟨a,t⟩).re ≤ 280000 * fieldWeight F.K t ∧
    ‖logDeriv g ⟨a,t⟩‖ * (a-1/2) ≤ 500000 * fieldWeight F.K t := by
  let s : ℂ := ⟨a,t⟩
  let r (ρ : ℂ) := (analyticOrderNatAt g ρ : ℂ) / (s - ρ)
  obtain ⟨Z,hZ,hsize,hb⟩ := disk_partial_fraction_continuation F.K hg t
  have hhalf (ρ : ℂ) (hρ : ρ ∈ Z) : ρ.re = 1/2 := by
    have hm := (Set.ext_iff.mp hZ ρ).mp (Finset.mem_coe.mpr hρ)
    refine continuation_zeros_on_half F.K hg ?_ hm.2
    have h := (Complex.abs_re_le_norm (ρ - ⟨2,t⟩)).trans
      (show ‖ρ - ⟨2,t⟩‖ ≤ 33/20 by rw [← dist_eq_norm_sub]; exact mem_closedBall.mp hm.1)
    simp only [Complex.sub_re] at h
    linarith [(abs_le.mp h).1]
  have hb' : ‖logDeriv g s - ∑ ρ ∈ Z, r ρ‖ ≤ 280000 * fieldWeight F.K t := by
    refine hb s ?_ (right_ne hg ha)
    rw [mem_closedBall, dist_eq_norm_sub, show s - ⟨2,t⟩ = ((a-2 : ℝ) : ℂ) by
      apply Complex.ext <;> simp [s], Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  constructor
  · have hsum : 0 ≤ (∑ ρ ∈ Z, r ρ).re := by
      rw [Complex.re_sum]
      refine Finset.sum_nonneg fun ρ hρ => ?_
      simp only [r, Complex.div_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
        zero_div, add_zero, Complex.sub_re, s, hhalf ρ hρ]
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ha.le))
        (Complex.normSq_nonneg _)
    have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans hb')).1
    rw [Complex.sub_re] at h
    change -(logDeriv g s).re ≤ _
    linarith
  · have hsum : ‖∑ ρ ∈ Z, r ρ‖ * (a-1/2) ≤ 50 * fieldWeight F.K t := by
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (sub_nonneg.mpr ha.le)).trans ?_
      rw [Finset.sum_mul]
      refine le_trans (Finset.sum_le_sum fun ρ hρ => ?_) hsize
      have hl : a-1/2 ≤ ‖s-ρ‖ := by
        simpa only [Complex.sub_re, s, hhalf ρ hρ] using Complex.re_le_norm (s-ρ)
      unfold r
      rw [norm_div, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq
        (div_mul_cancel₀ _ (lt_of_lt_of_le (sub_pos.mpr ha) hl).ne')
    have h := (norm_le_norm_sub_add (logDeriv g s) (∑ ρ ∈ Z, r ρ)).trans
      (add_le_add hb' le_rfl)
    change ‖logDeriv g s‖ * (a-1/2) ≤ _
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr ha.le), hsum,
      mul_le_mul_of_nonneg_right ha' (fieldWeight_nonneg F.K t), fieldWeight_nonneg F.K t]

end SixEnergy.WP

end

/-! ## Contour deformation on a strip without zeros -/

noncomputable section
open MeasureTheory Filter Topology
namespace SixEnergy.WP

theorem shift {a : ℝ} (ha : a ≤ 2) (f : ℂ → ℂ)
    (hd : ∀ s : ℂ, a ≤ s.re → s.re ≤ 2 → DifferentiableAt ℂ f s)
    (hi : Integrable (fun t : ℝ => f ⟨a,t⟩))
    (hj : Integrable (fun t : ℝ => f ⟨2,t⟩)) (b : ℝ → ℝ)
    (hb : Tendsto b atTop (𝓝 0))
    (hbound : ∀ s : ℂ, a ≤ s.re → s.re ≤ 2 → ‖f s‖ ≤ b |s.im|) :
    (∫ t : ℝ, f ⟨a,t⟩) = ∫ t : ℝ, f ⟨2,t⟩ := by
  let H (t : ℝ) := ∫ x : ℝ in a..2, f ⟨x,t⟩
  have hH (t : ℝ) : ‖H t‖ ≤ b |t| * |2-a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le ha] at hx
    exact hbound ⟨x,t⟩ hx.1.le hx.2
  have ht : Tendsto (fun t => b |t| * |2-a|) atTop (𝓝 0) := by
    have hl : Tendsto (fun t : ℝ => |t|) atTop atTop :=
      tendsto_atTop_mono (fun t => le_abs_self t) tendsto_id
    simpa only [Function.comp_def, zero_mul] using (hb.comp hl).mul_const |2-a|
  have htop : Tendsto H atTop (𝓝 0) := squeeze_zero_norm hH ht
  have hbot : Tendsto (fun t => H (-t)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by simpa only [abs_neg] using hH (-t)) ht
  have hr (t : ℝ) :
      H (-t) - H t + Complex.I • (∫ y : ℝ in -t..t, f ⟨2,y⟩) =
        Complex.I • (∫ y : ℝ in -t..t, f ⟨a,y⟩) := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      f ⟨a,-t⟩ ⟨2,t⟩ (by
        intro s hs
        have hx : s.re ∈ Set.uIcc a 2 := hs.1
        rw [Set.uIcc_of_le ha] at hx
        exact (hd s hx.1 hx.2).differentiableWithinAt)
    unfold H
    simpa only [Complex.mk_eq_add_mul_I] using sub_eq_zero.mp h
  have hl := ((hbot.sub htop).add
    ((intervalIntegral_tendsto_integral hj tendsto_neg_atTop_atBot tendsto_id).const_smul
      Complex.I)).congr' (Eventually.of_forall hr)
  have he := tendsto_nhds_unique
    ((intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id).const_smul
      Complex.I) hl
  rw [sub_zero, zero_add, smul_eq_mul, smul_eq_mul] at he
  exact mul_left_cancel₀ Complex.I_ne_zero he

end SixEnergy.WP

end

/-! ## Passage to the critical line from the right -/

noncomputable section
open MeasureTheory Filter Topology IdealCount Beal55Split Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
namespace SixEnergy.WP

variable {F : NF} {g : ℂ → ℂ} {u τ C a : ℝ}

def integrand (g : ℂ → ℂ) (u τ : ℝ) (s : ℂ) := -logDeriv g s * phi u τ s

lemma integrand_diff (hg : IsContinuation F.K g) (hd : Differentiable ℂ (phi u τ))
    {s : ℂ} (hn : g s ≠ 0) : DifferentiableAt ℂ (integrand g u τ) s :=
  (((hg.entire.deriv s).div (hg.entire s) hn).neg).mul (hd s)

lemma scaled_bound (hg : IsContinuation F.K g) (hc : 0 < C)
    (hs : Strip u τ C) (ha : 1/2 < a) {s : ℂ} (hl : a ≤ s.re) (hr : s.re ≤ 2) :
    ‖integrand g u τ s‖ ≤ (500000 * C * (10 * deg F + height F) / (a-1/2)) * decay s.im := by
  have h := (log_bounds hg (ha.trans_le hl) hr s.im).2
  change ‖logDeriv g s‖ * (s.re-1/2) ≤ _ at h
  rw [integrand, norm_mul, norm_neg]
  refine (mul_le_mul_of_nonneg_left (hs s (by linarith) (by linarith)) (norm_nonneg _)).trans ?_
  have h' := (mul_le_mul_of_nonneg_left (sub_le_sub_right hl (1/2)) (norm_nonneg (logDeriv g s))).trans h
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr ha)]
  calc
    _ = (‖logDeriv g s‖ * (a-1/2)) * (C / (1+|s.im|)^2) := by ring
    _ ≤ (500000 * fieldWeight F.K s.im) * (C / (1+|s.im|)^2) := by gcongr
    _ = 500000 * C * (fieldWeight F.K s.im / (1+|s.im|)^2) := by ring
    _ ≤ _ := by rw [mul_assoc (500000*C)]; gcongr; exact weight_decay F s.im

lemma vertical_int (hg : IsContinuation F.K g) (hd : Differentiable ℂ (phi u τ))
    (hc : 0 < C) (hs : Strip u τ C) (ha : 1/2 < a) (ha' : a ≤ 2) :
    Integrable (fun t : ℝ => integrand g u τ ⟨a,t⟩) := by
  have hct : Continuous (fun t : ℝ => integrand g u τ ⟨a,t⟩) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (integrand_diff hg hd (s := ⟨a,t⟩) (right_ne hg ha)).continuousAt.comp
      (line_cts a).continuousAt
  refine (decay_integrable.const_mul (500000*C*(10*deg F + height F)/(a-1/2))).mono'
    hct.aestronglyMeasurable (Eventually.of_forall fun t =>
      scaled_bound hg hc hs ha (s := ⟨a,t⟩) le_rfl ha')

lemma vertical_eq (hg : IsContinuation F.K g) (hd : Differentiable ℂ (phi u τ))
    (hc : 0 < C) (hs : Strip u τ C) (ha : 1/2 < a) (ha' : a ≤ 2) :
    (∫ t : ℝ, Vertical g u τ a t) = ∫ t : ℝ, Vertical g u τ 2 t := by
  have hi := vertical_int hg hd hc hs ha ha'
  have hj := vertical_int hg hd hc hs (a := 2) (by norm_num) le_rfl
  have he := shift ha' (integrand g u τ)
    (fun _ hl _ => integrand_diff hg hd (right_ne hg (ha.trans_le hl))) hi hj
    (fun t => 500000*C*(10*deg F + height F)/(a-1/2) * decay t)
    (by simpa only [mul_zero] using decay_limit.const_mul (500000*C*(10*deg F + height F)/(a-1/2)))
    (fun s hl hr => by simpa only [decay, abs_abs] using scaled_bound hg hc hs ha hl hr)
  exact (integral_re hi).trans ((congrArg Complex.re he).trans (integral_re hj).symm)

/-- One-sided domination, uniform as the line of integration tends to the zeros.
The singular real parts have the favourable sign on the central transform. -/
lemma vertical_upper (hg : IsContinuation F.K g) (hd : Differentiable ℂ (phi u τ))
    (hc : 0 < C) (hs : Strip u τ C) (ha : 1/2 < a) (ha' : a ≤ 1)
    (t : ℝ) (hi : (phi u τ ⟨1/2,t⟩).im = 0) (hp : 0 ≤ (phi u τ ⟨1/2,t⟩).re) :
    Vertical g u τ a t ≤ 2780000 * C * (10*deg F + height F) * decay t := by
  let L := -logDeriv g ⟨a,t⟩
  let w := phi u τ ⟨1/2,t⟩
  let v := phi u τ ⟨a,t⟩
  let d := (1+|t|)^2
  have hd0 : 0 < d := by unfold d; positivity
  have hw : w.re ≤ C / d := (Complex.re_le_norm w).trans
    (hs ⟨1/2,t⟩ (by norm_num) (by norm_num))
  obtain ⟨hr,hn⟩ := log_bounds hg ha (by linarith) t
  have hl : L.re ≤ 280000 * fieldWeight F.K t := by unfold L; rw [Complex.neg_re]; exact hr
  have hn' : ‖L‖ * (a-1/2) ≤ 500000 * fieldWeight F.K t := by
    unfold L
    rwa [norm_neg]
  have h1 : (L*w).re ≤ 280000 * fieldWeight F.K t * (C/d) := by
    rw [Complex.mul_re, show w.im = 0 from hi, mul_zero, sub_zero]
    exact mul_le_mul hl hw hp (mul_nonneg (by norm_num) (fieldWeight_nonneg _ _))
  have h2 : (L*(v-w)).re ≤ 500000 * fieldWeight F.K t * (5*C/d) := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (phi_variation hd hc hs ha ha' t) (norm_nonneg L)).trans ?_
    rw [mul_comm (5*C / (1+|t|)^2) (a-1/2), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hn' (by positivity)
  change (L*v).re ≤ _
  rw [show L*v = L*w + L*(v-w) by ring, Complex.add_re]
  refine (add_le_add h1 h2).trans ?_
  calc
    _ = 2780000 * C * (fieldWeight F.K t / d) := by ring
    _ ≤ _ := by
      rw [mul_assoc (2780000 * C) (10 * deg F + height F)]
      exact mul_le_mul_of_nonneg_left (weight_decay F t) (by positivity)

lemma ae_nonzero (hg : IsContinuation F.K g) :
    ∀ᵐ t : ℝ, g ⟨1/2,t⟩ ≠ 0 ∧ g ⟨1/2,-t⟩ ≠ 0 := by
  have h := mem_codiscrete'.mp
    (AnalyticOnNhd.preimage_zero_mem_codiscrete
      (show AnalyticOnNhd ℂ g Set.univ from fun z _ => hg.entire.analyticAt z) hg.one_ne_zero)
  have hc := h.1.isClosed_compl.isLindelof.countable_of_isDiscrete h.2
  have hne (f : ℝ → ℂ) (hf : Function.Injective f) : ∀ᵐ t : ℝ, g (f t) ≠ 0 := by
    rw [ae_iff]
    simpa only [Set.preimage_compl, compl_compl, Set.preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
      ne_eq, not_not] using (hc.preimage hf).measure_zero volume
  apply Eventually.and
  · exact hne (fun t => ⟨1/2,t⟩) (fun _ _ h => congrArg Complex.im h)
  · exact hne (fun t => ⟨1/2,-t⟩) (fun _ _ h => neg_injective (congrArg Complex.im h))


lemma vertical_lim (hg : IsContinuation F.K g) (hd : Differentiable ℂ (phi u τ))
    {t : ℝ} (ht : g ⟨1/2,t⟩ ≠ 0) :
    Tendsto (fun a => Vertical g u τ a t) (𝓝[>] (1/2)) (𝓝 (Vertical g u τ (1/2) t)) := by
  have hct : Continuous (fun a : ℝ => (⟨a,t⟩ : ℂ)) := by
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop
  exact tendsto_nhdsWithin_of_tendsto_nhds
    (Complex.continuous_re.continuousAt.tendsto.comp
      ((integrand_diff hg hd ht).continuousAt.tendsto.comp (hct.tendsto _)))

lemma integral_pair_le (hg : IsContinuation F.K g) (hd : Differentiable ℂ (phi u τ))
    (hc : 0 < C) (hs : Strip u τ C)
    (hcenter : ∀ t : ℝ, (phi u τ ⟨1/2,t⟩).im = 0 ∧ 0 ≤ (phi u τ ⟨1/2,t⟩).re)
    (b : ℝ → ℝ) (hi : Integrable b) (hb : ∀ t, 0 ≤ b t)
    (hlim : ∀ t : ℝ, g ⟨1/2,t⟩ ≠ 0 →
      Vertical g u τ (1/2) t + Vertical g u τ (1/2) (-t) ≤ b t) :
    2 * (∫ t : ℝ, Vertical g u τ 2 t) ≤ ∫ t : ℝ, b t := by
  let P (a t : ℝ) := Vertical g u τ a t + Vertical g u τ a (-t)
  let U (t : ℝ) := (2 * (2780000 * C * (10*deg F + height F))) * decay t
  let E (a t : ℝ) := max 0 (P a t - b t)
  have hu : Integrable U := decay_integrable.const_mul _
  have ha : ∀ᶠ a : ℝ in 𝓝[>] (1/2), 1/2 < a ∧ a ≤ 1 :=
    Eventually.and self_mem_nhdsWithin (eventually_nhdsWithin_of_eventually_nhds
      (ge_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))
  have hp : ∀ᶠ a : ℝ in 𝓝[>] (1/2), Integrable (P a) ∧
      (∫ t : ℝ, P a t) = 2 * (∫ t : ℝ, Vertical g u τ 2 t) := by
    filter_upwards [ha] with a h
    have h1 : a ≤ 2 := by linarith [h.2]
    have hv : Integrable (Vertical g u τ a) := (vertical_int hg hd hc hs h.1 h1).re
    refine ⟨hv.add hv.comp_neg, ?_⟩
    unfold P
    rw [integral_add hv hv.comp_neg, integral_neg_eq_self, vertical_eq hg hd hc hs h.1 h1, two_mul]
  have hbnd : ∀ᶠ a : ℝ in 𝓝[>] (1/2), ∀ᵐ t : ℝ, ‖E a t‖ ≤ U t := by
    filter_upwards [ha] with a h
    filter_upwards with t
    have hs' (v : ℝ) := vertical_upper hg hd hc hs h.1 h.2 v (hcenter v).1 (hcenter v).2
    have hn := hs' (-t)
    rw [show decay (-t) = decay t by simp [decay]] at hn
    unfold E
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    apply max_le
    · unfold U
      have := dnn F
      have := hnn F
      have := decay_pos t
      positivity
    · unfold P U
      linarith only [hs' t, hn, hb t]
  have hm : ∀ᶠ a : ℝ in 𝓝[>] (1/2), AEStronglyMeasurable (E a) := by
    filter_upwards [hp] with a h
    exact (aemeasurable_const.max (h.1.sub hi).aemeasurable).aestronglyMeasurable
  have hconv : Tendsto (fun a => ∫ t : ℝ, E a t) (𝓝[>] (1/2)) (𝓝 0) := by
    rw [← integral_zero ℝ ℝ]
    refine tendsto_integral_filter_of_dominated_convergence U hm hbnd hu ?_
    filter_upwards [ae_nonzero hg] with t ht
    have hv := ((vertical_lim hg hd ht.1).add (vertical_lim hg hd ht.2)).sub_const (b t)
    have hmax := (tendsto_const_nhds (x := (0:ℝ))).max hv
    rw [max_eq_left (sub_nonpos.mpr (hlim t ht.1))] at hmax
    exact hmax
  have hconv' := hconv.const_add (∫ t : ℝ, b t)
  rw [add_zero] at hconv'
  apply ge_of_tendsto hconv'
  filter_upwards [hp, hm, hbnd] with a hp' hm' hb'
  rw [← hp'.2, ← integral_add hi (hu.mono' hm' hb')]
  apply integral_mono hp'.1 (hi.add (hu.mono' hm' hb'))
  intro t
  change P a t ≤ b t + max 0 (P a t - b t)
  linarith [le_max_right (0:ℝ) (P a t - b t)]

end SixEnergy.WP

end

/-! ## The functional equation and uniform gamma estimates -/

noncomputable section
open IdealCount Beal55Split NumberField Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT
open OAI.NumberTheory.Transcendence.Arith.Thesis
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical Real Topology

namespace SixEnergy.WP

section Reflection

def completed (F : NF) := Thesis.Z (1 : Hecke F.K).standard 1

/-- Continue the discriminant factor from the Euler half-plane by uniqueness
for meromorphic functions in normal form. -/
lemma reflected (F : NF) :
    (fun z : ℂ => completed F (1-z)) =
    (fun z : ℂ => Complex.exp (height F * (z - 1/2)) * completed F z) := by
  let E := fun z : ℂ => Complex.exp (height F * (z - 1/2))
  have ha (z : ℂ) : AnalyticAt ℂ E z :=
    (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).cexp
  have he : Thesis.Z (Thesis.hat (1 : Hecke F.K).standard) 1 = E * completed F := by
    refine Thesis.meroNF_ext (x := 2) (Thesis.Z_nf _ _) ?_ ?_
    · intro z hz
      exact (meromorphicNFAt_mul_iff_right (ha z) (Complex.exp_ne_zero _)).mpr
        (Thesis.Z_nf _ _ hz)
    · apply eventually_nhdsWithin_of_eventually_nhds
      filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
        (show (1:ℝ) < (2:ℂ).re by norm_num)] with z hz
      have hd : (0:ℝ) < |(discr F.K : ℝ)| :=
        abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F.K))
      rw [Z_hat_standard_eq F.K hz, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne'),
        ← Complex.ofReal_log hd.le]
      rfl
  funext z
  change Thesis.Z (1 : Hecke F.K).standard 1 (1-z) = _
  rw [(1 : Hecke F.K).test_standard.Z_fe, inv_one, sub_sub_cancel, he]
  rfl

lemma completed_diff (F : NF) {s : ℂ} (hs : s.re = 1/2) :
    DifferentiableAt ℂ (completed F) s := by
  apply AnalyticAt.differentiableAt
  apply (1 : Hecke F.K).test_standard.Z_analytic
  intro _
  constructor <;> intro h <;> rw [h] at hs <;> norm_num at hs

lemma completed_sum (F : NF) {s : ℂ} (hs : s.re = 1/2)
    (hZ : completed F s ≠ 0) :
    logDeriv (completed F) s + logDeriv (completed F) (1-s) = -↑(height F) := by
  let E := fun z : ℂ => Complex.exp (height F * (z - 1/2))
  have hd : HasDerivAt E (E s * ↑(height F)) s := by
    simpa only [mul_one] using
      (((hasDerivAt_id' s).sub_const (1/2)).const_mul (height F : ℂ)).cexp
  have hd' : HasDerivAt (fun z : ℂ => 1-z) (-1) s := (hasDerivAt_id' s).const_sub _
  have he : E s ≠ 0 := Complex.exp_ne_zero _
  have hlog : logDeriv E s = ↑(height F) := by
    rw [logDeriv_apply, hd.deriv, mul_div_cancel_left₀ _ he]
  have hc := congrArg (fun f : ℂ → ℂ => logDeriv f s) (reflected F)
  change logDeriv (fun z => completed F (1-z)) s =
    logDeriv (fun z => E z * completed F z) s at hc
  rw [logDeriv_fun_mul s he hZ hd.differentiableAt (completed_diff F hs),
    logDeriv_fun_comp (f := completed F) (g := fun z => 1-z)
      (completed_diff F (by simp [hs]; norm_num)) hd'.differentiableAt,
    hd'.deriv, hlog] at hc
  linear_combination -hc

lemma g_completed (F : NF) {g : ℂ → ℂ} (hg : IsContinuation F.K g)
    {s : ℂ} (hs : 0 < s.re) (hs' : s ≠ 1) :
    g s = (s-1) * ((1 : Hecke F.K).invArch s * completed F s) := by
  let _ : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  rw [completed, ← (1 : Hecke F.K).L_eq_arch_mul_Z ((1 : Hecke F.K).invArch_ne hs),
    ← hg.meromorphicZeta_eq_L, meromorphicZeta, mul_div_cancel₀ _ (sub_ne_zero.mpr hs')]

lemma g_log (F : NF) {g : ℂ → ℂ} (hg : IsContinuation F.K g)
    {s : ℂ} (hs : s.re = 1/2) (hZ : completed F s ≠ 0) :
    logDeriv g s = 1 / (s-1) + (logDeriv (1 : Hecke F.K).invArch s +
      logDeriv (completed F) s) := by
  have h0 : 0 < s.re := by rw [hs]; norm_num
  have h1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have h : g =ᶠ[𝓝 s] fun z => (z-1) * ((1 : Hecke F.K).invArch z * completed F z) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt h0,
      eventually_ne_nhds h1] with z hz hz'
    exact g_completed F hg hz hz'
  have hu := (1 : Hecke F.K).invArch_ne h0
  have hv := ((1 : Hecke F.K).analyticAt_invArch s).differentiableAt
  have hd : HasDerivAt (fun z : ℂ => z-1) 1 s := (hasDerivAt_id' s).sub_const _
  rw [(logDeriv_congr_nhds h).eq_of_nhds,
    logDeriv_fun_mul (f := fun z => z-1) (g := fun z => (1 : Hecke F.K).invArch z * completed F z)
      s (sub_ne_zero.mpr h1) (mul_ne_zero hu hZ) hd.differentiableAt
      (hv.mul (completed_diff F hs)),
    logDeriv_fun_mul s hu hZ hv (completed_diff F hs),
    logDeriv_apply (fun z => z-1), hd.deriv]

end Reflection

section Archimedean

open AnalyticNumberTheory.AnalyticTools.Gamma

lemma log8_ge_one (t : ℝ) : 1 ≤ Real.log (8+|t|) := by
  exact (Real.le_log_iff_exp_le (by positivity)).mpr
    (by linarith [Real.exp_one_lt_d9, abs_nonneg t])

/-- The Stirling estimate handles the two tails. The middle segment is compact
and avoids the poles of the digamma function. -/
lemma digamma_bound (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖logDeriv Complex.Gamma ⟨a,t⟩‖ ≤
      C * Real.log (8 + |t|) := by
  have hc : Continuous (fun t : ℝ => digamma ⟨a,t⟩) := by
    refine continuous_iff_continuousAt.mpr fun t =>
      (differentiableAt_digamma (s := ⟨a,t⟩) ?_).continuousAt.comp
        (f := fun u : ℝ => (⟨a,u⟩ : ℂ)) ?_
    · intro m hm
      have he := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at he
      linarith [Nat.cast_nonneg (α := ℝ) m]
    · rw [show (fun u : ℝ => (⟨a,u⟩ : ℂ)) =
        fun u : ℝ => (a : ℂ) + ↑u * Complex.I by
          funext u; exact (Complex.re_add_im ⟨a,u⟩).symm]
      fun_prop
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  let M := max |a| |a|
  let R := Real.log (1 + M^2) / 2 + Real.pi +
    (1 / 2 + (1 + 8 * ((M ^ 2 + 1) ^ (3 / 2 : ℝ))) / 12)
  refine ⟨1 + (|B| + |R|), by positivity, fun t => ?_⟩
  have h := le_mul_of_one_le_right (show 0 ≤ |B| + |R| by positivity) (log8_ge_one t)
  change ‖digamma ⟨a,t⟩‖ ≤ _
  rcases le_total 2 |t| with ht | ht
  · have h₁ := norm_digamma_strip_le (show a ∈ Set.Icc a a from ⟨le_rfl,le_rfl⟩) ht
    rw [show (a : ℂ) + ↑t * Complex.I = ⟨a,t⟩ from Complex.re_add_im ⟨a,t⟩] at h₁
    have he : ‖digamma ⟨a,t⟩‖ ≤ Real.log |t| + R := by
      dsimp only [R, M]
      linarith only [h₁]
    linarith only [h, he, Real.log_le_log (by linarith : 0 < |t|) (by linarith : |t| ≤ 8+|t|),
      le_abs_self R, abs_nonneg B]
  · linarith only [h, hB t (abs_le.mp ht), log8_ge_one t, le_abs_self B, abs_nonneg R]

def gammaAux (k : ℂ) (s : ℂ) := k ^ (-s) * Complex.Gamma s

set_option maxHeartbeats 1200000 in
lemma gammaAux_formula (k : ℂ) (hk : k ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (gammaAux k) s ∧
    logDeriv (gammaAux k) s = -Complex.log k + logDeriv Complex.Gamma s := by
  have h₁ : DifferentiableAt ℂ (fun z : ℂ => k ^ (-z)) s :=
    ((hasDerivAt_id' s).neg.const_cpow (c := k) (Or.inl hk)).differentiableAt
  have h₂ := (Complex.hasDerivAt_Gamma_of_re_pos hs).differentiableAt
  refine ⟨h₁.fun_mul h₂, ?_⟩
  unfold gammaAux
  rw [logDeriv_fun_mul (f := fun z : ℂ => k ^ (-z)) (g := Complex.Gamma) s (Complex.cpow_ne_zero_iff.mpr (Or.inl hk))
    (Complex.Gamma_ne_zero_of_re_pos hs) h₁ h₂, Complex.logDeriv_const_cpow_neg hk]

lemma gammaAux_bound (a : ℝ) (ha : 0 < a) (k : ℂ) (hk : k ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖logDeriv (gammaAux k) ⟨a,t⟩‖ ≤
      C * Real.log (8 + |t|) := by
  obtain ⟨C,hC,h⟩ := digamma_bound a ha
  refine ⟨‖Complex.log k‖ + C, by positivity, fun t => ?_⟩
  rw [(gammaAux_formula k hk (s := ⟨a,t⟩) ha).2, add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_neg]
  exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) (log8_ge_one _)) (h t)

set_option maxHeartbeats 1200000 in
lemma place_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : NF) (w : InfinitePlace F.K) (t : ℝ),
      DifferentiableAt ℂ ((1 : Hecke F.K).gammaFactor w) ⟨1/2,t⟩ ∧
      ‖logDeriv ((1 : Hecke F.K).gammaFactor w) ⟨1/2,t⟩‖ ≤
        C * Real.log (8 + |t|) := by
  have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp' : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hp
  obtain ⟨C,hC,h⟩ := gammaAux_bound (1/4) (by norm_num) π hp
  obtain ⟨D,hD,h'⟩ := gammaAux_bound (1/2) (by norm_num) (2 * π) hp'
  refine ⟨C+D, by positivity, fun F w t => ?_⟩
  have ht := log8_ge_one t
  by_cases hw : w.IsReal
  · have he : (1 : Hecke F.K).gammaFactor w = fun z : ℂ => gammaAux π (z / 2) := by
      funext z
      simp [Hecke.gammaFactor, hw, Hecke.parityBit_one, Complex.Gammaℝ_def, gammaAux, neg_div]
    have hd : HasDerivAt (fun z : ℂ => z / 2) (1/2) ⟨1/2,t⟩ := (hasDerivAt_id' _).div_const _
    have he' : (⟨1/2,t⟩ : ℂ) / 2 = ⟨1/4,t/2⟩ := by apply Complex.ext <;> norm_num
    have h0 : 0 < ((⟨1/2,t⟩ : ℂ) / 2).re := by rw [he']; norm_num
    have h₁ := (gammaAux_formula π hp h0).1
    rw [he]
    refine ⟨h₁.fun_comp' (g := gammaAux π) (f := fun z : ℂ => z / 2) (⟨1/2,t⟩ : ℂ) hd.differentiableAt, ?_⟩
    rw [logDeriv_fun_comp (f := gammaAux π) (g := fun z : ℂ => z / 2) h₁ hd.differentiableAt, hd.deriv,
      he', norm_mul, norm_div, norm_one, Complex.norm_ofNat]
    have hlog := Real.log_le_log (show 0 < 8 + |t/2| by positivity)
      (show 8 + |t/2| ≤ 8 + |t| by rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
                                   linarith [abs_nonneg t])
    linarith only [h (t/2), mul_le_mul_of_nonneg_left hlog hC.le,
      mul_nonneg hC.le (by linarith : 0 ≤ Real.log (8+|t|)),
      mul_nonneg hD.le (by linarith : 0 ≤ Real.log (8+|t|))]
  · have he : (1 : Hecke F.K).gammaFactor w = fun z : ℂ =>
        ((π : ℂ) * 2) * gammaAux (2*π) z := by
      funext z
      simp [Hecke.gammaFactor, hw, Complex.Gammaℂ_def, gammaAux, mul_assoc]
    have h₁ := (gammaAux_formula (2*π) hp' (s := ⟨1/2,t⟩) (by norm_num)).1
    rw [he]
    refine ⟨h₁.const_mul _, ?_⟩
    rw [logDeriv_const_mul _ _ (mul_ne_zero hp two_ne_zero)]
    exact (h' t).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le)
      (by linarith))

lemma arch_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : NF) (t : ℝ),
      ‖logDeriv (1 : Hecke F.K).invArch ⟨1/2,t⟩‖ ≤ C * deg F * Real.log (8 + |t|) := by
  obtain ⟨C,hC,h⟩ := place_bound
  refine ⟨C,hC,fun F t => ?_⟩
  let s : ℂ := ⟨1/2,t⟩
  have hp : 0 < s.re := by norm_num [s]
  let f := fun w : InfinitePlace F.K => fun z => ((1 : Hecke F.K).gammaFactor w z)⁻¹
  have hf (w : InfinitePlace F.K) (_ : w ∈ Finset.univ) : f w s ≠ 0 :=
    inv_ne_zero ((1 : Hecke F.K).gammaFactor_ne w hp)
  have hd (w : InfinitePlace F.K) (_ : w ∈ Finset.univ) : DifferentiableAt ℂ (f w) s :=
    (1 : Hecke F.K).differentiable_gammaFactor_inv w s
  have hl := log8_ge_one t
  unfold Hecke.invArch
  rw [logDeriv_fun_prod hf hd]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ w : InfinitePlace F.K, (w.mult : ℝ) * (C * Real.log (8+|t|)) := by
      apply Finset.sum_le_sum
      intro w _
      have he : logDeriv (f w) s = -logDeriv ((1 : Hecke F.K).gammaFactor w) s := by
        simpa [f,s] using logDeriv_fun_zpow (h F w t).1 (-1)
      rw [he, norm_neg]
      have hw : 1 ≤ (w.mult : ℝ) := by exact_mod_cast (InfinitePlace.mult_pos (w := w))
      exact (h F w t).2.trans (le_mul_of_one_le_left
        (mul_nonneg hC.le (by linarith)) hw)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, deg]
      ring

end Archimedean

lemma centre_pole (t : ℝ) : -((1:ℂ) / (⟨1/2,t⟩ - 1)).re ≤ 2 := by
  let z : ℂ := ⟨1/2,t⟩ - 1
  have h : 1/2 ≤ ‖z‖ := by
    have he := Complex.abs_re_le_norm z
    norm_num [z] at he
    exact he
  apply (neg_le_abs _).trans
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_div, norm_one]
  exact (one_div_le_one_div_of_le (by norm_num) h).trans (by norm_num)

/-- Pair the two ordinates related by the Tate functional equation.
The discriminant term occurs once, and the remaining terms cost at most
a fixed multiple of the degree times the logarithmic weight. -/
theorem boundary : ∃ A : ℝ, 0 < A ∧ ∀ (F : NF) (g : ℂ → ℂ), IsContinuation F.K g →
    ∀ t : ℝ, g ⟨1/2,t⟩ ≠ 0 →
      -(logDeriv g ⟨1/2,t⟩).re - (logDeriv g ⟨1/2,-t⟩).re ≤
      height F + A * deg F * Real.log (8+|t|) := by
  obtain ⟨C,hC,h⟩ := arch_bound
  refine ⟨2*C+4,by positivity,fun F g hg t ht => ?_⟩
  have hs : (1:ℂ) - ⟨1/2,t⟩ = ⟨1/2,-t⟩ := by apply Complex.ext <;> norm_num
  have hZ : completed F ⟨1/2,t⟩ ≠ 0 := by
    intro he
    apply ht
    rw [g_completed F hg (by norm_num) (by intro h1; have := congrArg Complex.re h1; norm_num at this),
      he, mul_zero, mul_zero]
  have hZ' : completed F ⟨1/2,-t⟩ ≠ 0 := by
    have he := congrFun (reflected F) (⟨1/2,t⟩ : ℂ)
    rw [hs] at he
    rw [he]
    exact mul_ne_zero (Complex.exp_ne_zero _) hZ
  have hsum := completed_sum F rfl hZ
  rw [hs] at hsum
  have he := congrArg Complex.re hsum
  rw [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at he
  have hx (y : ℝ) : -(logDeriv (1 : Hecke F.K).invArch ⟨1/2,y⟩).re ≤
      C * deg F * Real.log (8 + |y|) :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (h F y))
  have hy := hx (-t)
  rw [abs_neg] at hy
  have hd : 1 ≤ deg F := by
    unfold deg
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := F.K)
  rw [g_log F hg rfl hZ, g_log F hg rfl hZ']
  simp only [Complex.add_re]
  linarith only [hx t, hy, he, centre_pole t, centre_pole (-t),
    one_le_mul_of_one_le_of_one_le hd (log8_ge_one t)]

end SixEnergy.WP

end

/-! ## The Euler product and the contribution of the pole -/

noncomputable section
open MeasureTheory IdealCount Beal55Split SixShift Real Filter Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped Classical
namespace SixEnergy.WP

def lineTwo (t : ℝ) : ℂ := ⟨2,t⟩

lemma continuous_lineTwo : Continuous lineTwo := by
  have h : lineTwo = fun t : ℝ => 2 + t * Complex.I := by
    funext t
    apply Complex.ext <;> simp [lineTwo]
  rw [h]
  fun_prop

lemma first_ideal (F : NF) (p : ℕ) :
    ones F p * log p ≤ idealVonMangoldt F.K p := by
  by_cases hp : p.Prime
  · have h := idealVonMangoldt_apply_prime_pow F.K hp (r := 1) le_rfl
    rw [pow_one] at h
    rw [ones, ite_eq_left hp, h]
    simp_rw [Nat.dvd_one]
    rw [← Finset.sum_filter]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply le_of_eq
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [(Finset.mem_filter.mp hv).2, Nat.cast_one, one_mul]
  · rw [ones, ite_eq_right hp, zero_mul]
    exact idealVonMangoldt_nonneg _ _

lemma term_exp_two (F : NF) (m : ℕ) (t : ℝ) :
    LSeries.term (fun n => (idealVonMangoldt F.K n : ℂ)) (lineTwo t) m =
      (idealVonMangoldt F.K m : ℂ) * Complex.exp (-(lineTwo t) * (log m : ℝ)) := by
  rw [LSeries.term_def₀ (by simp [idealVonMangoldt_zero])]
  by_cases hm : m = 0
  · simp [hm, idealVonMangoldt_zero]
  · have hm₀ : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    rw [Complex.cpow_def_of_ne_zero hm₀, Complex.ofReal_log (Nat.cast_nonneg m),
      Complex.ofReal_natCast, mul_comm (Complex.log (m : ℂ))]

lemma euler_sum {u τ : ℝ} (F : NF) (hi : Inverts u τ 2)
    (hp : Integrable (fun t : ℝ => phi u τ (lineTwo t))) :
    HasSum (fun m : ℕ => 2 * π * exp (-log m / 2) *
      SixShift.test u τ (log m) * idealVonMangoldt F.K m)
      (∫ t : ℝ, LSeries (fun n => (idealVonMangoldt F.K n : ℂ)) (lineTwo t) *
        phi u τ (lineTwo t)).re := by
  let a (n : ℕ) := (idealVonMangoldt F.K n : ℂ)
  let f (m : ℕ) (t : ℝ) := LSeries.term a (lineTwo t) m * phi u τ (lineTwo t)
  have hn (m : ℕ) (t : ℝ) : ‖LSeries.term a (lineTwo t) m‖ =
      ‖LSeries.term a 2 m‖ := by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp [lineTwo]
  have hf (m : ℕ) : Integrable (f m) := by
    refine hp.bdd_mul (c := ‖LSeries.term a 2 m‖) ?_ (Eventually.of_forall fun t => (hn m t).le)
    apply Continuous.aestronglyMeasurable
    simp only [a, term_exp_two]
    have := continuous_lineTwo
    fun_prop
  have hs : Summable (LSeries.term a 2) :=
    LSeriesSummable_idealVonMangoldt F.K (by simp)
  have hsm : Summable (fun m => ∫ t : ℝ, ‖f m t‖) := by
    simp only [f, norm_mul, hn, integral_const_mul]
    exact hs.norm.mul_right _
  have hsum := Complex.reCLM.hasSum (hasSum_integral_of_summable_integral_norm hf hsm)
  have hz (t : ℝ) : ∑' m, f m t = LSeries a (lineTwo t) * phi u τ (lineTwo t) :=
    tsum_mul_right
  have he (m : ℕ) : Complex.reCLM (∫ t : ℝ, f m t) =
      2 * π * exp (-log m / 2) * SixShift.test u τ (log m) * idealVonMangoldt F.K m := by
    have hfun (t : ℝ) : f m t = (phi u τ (lineTwo t) *
        Complex.exp (-(lineTwo t) * (log m : ℝ))) * a m := by
      dsimp only [f,a]
      rw [term_exp_two]
      ring
    simp_rw [hfun]
    rw [integral_mul_const]
    unfold lineTwo
    rw [hi (log m)]
    rw [show a m = (idealVonMangoldt F.K m : ℂ) from rfl, ← Complex.ofReal_mul]; rfl
  simp only [hz, he] at hsum
  exact hsum

lemma euler_primes {u τ : ℝ} (F : NF) (hi : Inverts u τ 2)
    (hp : Integrable (fun t : ℝ => phi u τ (lineTwo t))) (S : Finset ℕ) :
    2 * π * (∑ p ∈ S, ones F p * (log p / √p * SixShift.test u τ (log p))) ≤
      (∫ t : ℝ, LSeries (fun n => (idealVonMangoldt F.K n : ℂ)) (lineTwo t) *
        phi u τ (lineTwo t)).re := by
  have hs := euler_sum F hi hp
  rw [← hs.tsum_eq, Finset.mul_sum]
  refine le_trans ?_ (hs.summable.sum_le_tsum S fun m _ =>
    mul_nonneg (mul_nonneg (by positivity) (test_nonneg ..)) (idealVonMangoldt_nonneg _ _))
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases hz : p = 0
  · simp [hz, idealVonMangoldt_zero]
  have hpos : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hz
  have he : exp (-log p / 2) = (√p)⁻¹ := by
    rw [neg_div, Real.exp_neg, Real.exp_half, Real.exp_log hpos]
  rw [he]
  convert mul_le_mul_of_nonneg_left (first_ideal F p)
    (mul_nonneg (show 0 ≤ 2 * π * (√p)⁻¹ by positivity)
      (test_nonneg u τ (log p))) using 1
  ring

lemma pole_integral {u τ : ℝ} (hi : Inverts u τ 2)
    (hp : Integrable (fun t : ℝ => phi u τ (lineTwo t))) :
    Integrable (fun t : ℝ => 1 / (lineTwo t - 1) * phi u τ (lineTwo t)) ∧
    (∫ t : ℝ, 1 / (lineTwo t - 1) * phi u τ (lineTwo t)) =
      ∫ x in Set.Ioi (0 : ℝ), ((2 * π * exp ((1/2) * x) * SixShift.test u τ x : ℝ) : ℂ) := by
  let f (t x : ℝ) := phi u τ (lineTwo t) * Complex.exp ((1 - lineTwo t) * x)
  have hi₁ : Integrable (Function.uncurry f)
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    refine (hp.norm.mul_prod (integrableOn_exp_neg_Ioi 0)).mono' ?_ ?_
    · have h : Continuous (fun z : ℝ × ℝ =>
          Complex.exp ((1 - lineTwo z.1) * z.2)) := by
        have := continuous_lineTwo
        fun_prop
      exact hp.1.comp_fst.mul h.aestronglyMeasurable
    · refine Eventually.of_forall fun z => ?_
      simp only [Function.uncurry, f, norm_mul, Complex.norm_exp, Complex.mul_re,
        Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
        lineTwo, mul_zero, sub_zero]
      norm_num
  have he₁ (t : ℝ) : ∫ x in Set.Ioi (0 : ℝ), f t x =
      1 / (lineTwo t - 1) * phi u τ (lineTwo t) := by
    unfold f
    have h : (1 - lineTwo t).re < 0 := by simp [lineTwo]
    rw [integral_const_mul, integral_exp_mul_complex_Ioi h, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, ← neg_sub (lineTwo t) 1, neg_div_neg_eq, mul_comm]
  have he₂ (x : ℝ) : ∫ t : ℝ, f t x =
      ((2 * π * exp ((1/2) * x) * SixShift.test u τ x : ℝ) : ℂ) := by
    have he (t : ℝ) : f t x =
        (phi u τ (lineTwo t) * Complex.exp (-(lineTwo t) * x)) * (exp x : ℂ) := by
      unfold f
      rw [mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2
      ring
    simp_rw [he]
    rw [integral_mul_const]
    unfold lineTwo
    rw [hi x, ← Complex.ofReal_mul]
    congr 1
    rw [mul_right_comm _ (SixShift.test u τ x), mul_assoc (2 * π),
      ← Real.exp_add, show -x / 2 + x = 1/2 * x by ring]
  constructor
  · simp_rw [← he₁]
    exact hi₁.integral_prod_left
  · simp_rw [← he₁, ← he₂]
    exact integral_integral_swap hi₁

lemma pole_test_bound {u : ℝ} (hu : 0 < u) (τ x : ℝ) : SixShift.test u τ x ≤ 9 := by
  have ht (y : ℝ) : tent u y ≤ 1 :=
    max_le zero_le_one (sub_le_self _ (mul_nonneg hu.le (abs_nonneg y)))
  have hrt : √3 ≤ 2 := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  unfold SixShift.test
  calc
    _ ≤ 1 + √3/2 * (1+1) + 7/12 * (1+1) + √3/6 * (1+1) + 1/12 * (1+1) := by
      gcongr <;> apply ht
    _ ≤ 9 := by linarith

lemma pole_test_vanish {u τ x : ℝ} (hu : 0 < u) (hτ : 1 ≤ u * τ)
    (hx : 4 * τ + u⁻¹ < x) : SixShift.test u τ x = 0 := by
  have hτ₀ : 0 ≤ τ := by
    by_contra! h
    linarith [mul_neg_of_pos_of_neg hu h]
  have ht (y : ℝ) (hy : u⁻¹ ≤ y) : tent u y = 0 := by
    apply max_eq_left
    exact sub_nonpos.mpr ((inv_le_iff_one_le_mul₀' hu).mp (hy.trans (le_abs_self y)))
  unfold SixShift.test
  rw [ht x (by linarith), ht (x-τ) (by linarith), ht (x+τ) (by linarith),
    ht (x-2*τ) (by linarith), ht (x+2*τ) (by linarith), ht (x-3*τ) (by linarith),
    ht (x+3*τ) (by linarith), ht (x-4*τ) (by linarith), ht (x+4*τ) (by linarith)]
  ring

lemma pole_cost {u τ : ℝ} (hu : 0 < u) (hτ : 1 ≤ u * τ) :
    (∫ x in Set.Ioi (0 : ℝ), ((2 * π * exp ((1/2) * x) * SixShift.test u τ x : ℝ) : ℂ)).re ≤
      36 * π * exp (u⁻¹/2) * exp (2 * τ) := by
  let b := 4 * τ + u⁻¹
  let k (x : ℝ) := exp ((1/2) * x)
  let m := (Set.Iic b).indicator (fun x => 18 * π * k x)
  have hm : Integrable m := by
    refine IntegrableOn.integrable_indicator ?_ measurableSet_Iic
    exact (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1/2) b).const_mul _
  refine le_trans (Complex.re_le_norm _) ?_
  refine le_trans (norm_integral_le_of_norm_le hm.integrableOn ?_) ?_
  · refine Eventually.of_forall fun x => ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (by positivity) (test_nonneg ..))]
    by_cases hx : x ≤ b
    · rw [show m x = 18 * π * k x from Set.indicator_of_mem hx _]
      unfold k
      linarith only [mul_le_mul_of_nonneg_left (pole_test_bound hu τ x)
        (show 0 ≤ 2 * π * exp (1/2 * x) by positivity)]
    · rw [show m x = 0 from Set.indicator_of_notMem hx _,
        pole_test_vanish hu hτ (lt_of_not_ge hx), mul_zero]
  · refine le_trans (setIntegral_le_integral hm ?_) ?_
    · exact Eventually.of_forall (fun x =>
        Set.indicator_nonneg (fun y _ => by dsimp [k]; positivity) _)
    · unfold m k b
      rw [integral_indicator measurableSet_Iic, integral_const_mul,
        integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 1/2),
        show 1/2 * (4 * τ + u⁻¹) = u⁻¹ / 2 + 2 * τ by ring,
        Real.exp_add]
      exact le_of_eq (by ring)

theorem euler {u : ℝ} (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : NF) (g : ℂ → ℂ), IsContinuation F.K g →
      ∀ τ : ℝ, 1 ≤ u*τ → Inverts u τ 2 → Integrable (fun t : ℝ => phi u τ ⟨2,t⟩) →
        Integrable (fun t : ℝ => -logDeriv g ⟨2,t⟩ * phi u τ ⟨2,t⟩) →
        ∀ S : Finset ℕ, 2 * π * (∑ p ∈ S, ones F p * (log p / √p * SixShift.test u τ (log p))) ≤
          (∫ t : ℝ, Vertical g u τ 2 t) + C * exp (2*τ) := by
  refine ⟨36 * π * exp (u⁻¹/2), by positivity, ?_⟩
  intro F g hg τ hτ hi hp hl S
  refine (euler_primes F hi hp S).trans ?_
  obtain ⟨hint, he⟩ := pole_integral hi hp
  have hs (t : ℝ) := LSeries_idealVonMangoldt_eq F.K hg
    (show 1 < (lineTwo t).re by simp [lineTwo])
  simp_rw [hs, add_mul]
  change Integrable (fun t : ℝ => -logDeriv g (lineTwo t) * phi u τ (lineTwo t)) at hl
  rw [integral_add hl hint, Complex.add_re, he]
  refine add_le_add (le_of_eq ?_) (pole_cost hu hτ)
  exact (integral_re hl).symm

end SixEnergy.WP

end

/-! ## Assembly of the field-uniform estimate -/

noncomputable section
open IdealCount SixShift Filter Real Finset
open scoped Classical
namespace SixEnergy

open MeasureTheory OAI.NumberTheory.ExtendedRiemannHypothesis

namespace WP

lemma test_origin {u τ : ℝ} (hu : 0 < u) (hτ : 1 ≤ u*τ) :
    SixShift.test u τ 0 = 1 := by
  have ht : 0 ≤ τ := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ u*τ) hu
  have h (x : ℝ) (hx : τ ≤ x) : tent u x = 0 := by
    unfold tent
    rw [abs_of_nonneg (ht.trans hx)]
    exact max_eq_left (sub_nonpos.mpr (hτ.trans (mul_le_mul_of_nonneg_left hx hu.le)))
  have hn (x : ℝ) : tent u (-x) = tent u x := by simp [tent]
  have h0 : tent u 0 = 1 := by simp [tent]
  simp only [SixShift.test, zero_sub, zero_add, hn, h0, h τ le_rfl,
    h (2*τ) (by linarith), h (3*τ) (by linarith), h (4*τ) (by linarith)]
  ring

lemma mass_center {u τ : ℝ} (hu : 0 < u) (hτ : 1 ≤ u*τ)
    (hi : Integrable (fun t : ℝ => phi u τ ⟨1/2,t⟩)) :
    (∫ t : ℝ, (phi u τ ⟨1/2,t⟩).re) = 2 * π := by
  have h := invert (test_cts u τ) (test_cpt hu τ) hi 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, neg_zero,
    zero_div, Real.exp_zero, test_origin hu hτ] at h
  exact (integral_re hi).trans (congrArg Complex.re h)

lemma center_estimate {u : ℝ} (hu : 0 < u) (hpoly : ∀ z, 0 ≤ poly z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : NF) (g : ℂ → ℂ), IsContinuation F.K g →
      ∀ τ : ℝ, 1 ≤ u*τ →
        2 * (∫ t : ℝ, Vertical g u τ 2 t) ≤ 2 * π * height F + B * deg F := by
  obtain ⟨A,hA,ha⟩ := boundary
  obtain ⟨D,hD,hp⟩ := phi_center hu hpoly
  have hq : 0 ≤ ∫ t : ℝ, decay t := integral_nonneg fun t => (decay_pos t).le
  refine ⟨10*A*D*(∫ t : ℝ, decay t), by positivity, ?_⟩
  intro F g hg τ hτ
  have hd := phi_diff hu τ
  obtain ⟨C,hC,hs⟩ := phi_strip hu τ
  have hi := phi_int hd hC hs (a := 1/2) le_rfl (by norm_num)
  have hn := dnn F
  have hm := hnn F
  let b (t : ℝ) := height F * (phi u τ ⟨1/2,t⟩).re + 10*A*D*deg F * decay t
  have hi₁ : Integrable (fun t : ℝ => height F * (phi u τ ⟨1/2,t⟩).re) := hi.re.const_mul _
  have hi₂ := decay_integrable.const_mul (10*A*D*deg F)
  have hb (t : ℝ) : 0 ≤ b t := add_nonneg (mul_nonneg hm (hp τ t).2.1)
    (mul_nonneg (by positivity) (decay_pos t).le)
  refine (integral_pair_le hg hd hC hs (fun t => ⟨(hp τ t).1,(hp τ t).2.1⟩)
    b (hi₁.add hi₂) hb ?_).trans_eq ?_
  · intro t ht
    obtain ⟨him,hpos,heven,hbound⟩ := hp τ t
    have hlog : 0 ≤ log (8+|t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    have h1 := mul_le_mul_of_nonneg_right (ha F g hg t ht) hpos
    have h2 : log (8+|t|) * (phi u τ ⟨1/2,t⟩).re ≤ 10 * D * decay t := by
      refine (mul_le_mul (decay_log t) ((Complex.re_le_norm _).trans hbound) hpos
        (hlog.trans (decay_log t))).trans_eq ?_
      field_simp
    unfold Vertical b
    rw [heven]
    simp only [Complex.mul_re, him, mul_zero, sub_zero, Complex.neg_re]
    linarith only [h1, mul_le_mul_of_nonneg_left h2 (mul_nonneg hA.le hn)]
  · unfold b
    rw [integral_add hi₁ hi₂, integral_const_mul, integral_const_mul,
      mass_center hu hτ hi]
    ring

end WP

/-- Upper half of the Weil--Poitou formula, retaining only the first powers
of the degree-one primes in S. The bound is uniform in the field and shifts.
The Fourier transform is a nonnegative squared sinc times poly. -/
theorem four_tents (u : ℝ) (hu : 0 < u) (hpoly : ∀ z, 0 ≤ poly z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : NF) (τ : ℝ), 1 ≤ u*τ → ∀ S : Finset ℕ,
      2 * (∑ p ∈ S, ones F p * (log p / √p * SixShift.test u τ (log p))) ≤
        height F + C * (deg F + exp (2*τ)) := by
  obtain ⟨B,hB,hb⟩ := WP.center_estimate hu hpoly
  obtain ⟨D,hD,he⟩ := WP.euler hu
  refine ⟨(B + 2*D) / (2*π), by positivity, ?_⟩
  intro F τ hτ S
  obtain ⟨g,hg,_⟩ := existsContinuation F.K
  obtain ⟨C,hC,hs⟩ := WP.phi_strip hu τ
  have hd := WP.phi_diff hu τ
  have hi := WP.phi_int hd hC hs (a := 2) (by norm_num) le_rfl
  have hj := WP.vertical_int hg hd hC hs (a := 2) (by norm_num) le_rfl
  have h₁ := he F g hg τ hτ (WP.invert (WP.test_cts u τ) (WP.test_cpt hu τ) hi) hi hj S
  have h₂ := hb F g hg τ hτ
  apply (mul_le_mul_iff_right₀ (show 0 < 2*π by positivity)).mp
  rw [mul_add, ← mul_assoc (2*π) ((B + 2*D) / (2*π)), mul_div_cancel₀ _ (by positivity)]
  linarith only [h₁,h₂,mul_nonneg hD.le (dnn F),mul_nonneg hB (exp_pos (2*τ)).le]

end SixEnergy
end

-- Adapted from the local six-energy team, Part3Explicit.
section

open Artin FiniteLevel IdealCount SixShift Filter Real Finset
open scoped Classical
noncomputable section
namespace SixEnergy

lemma mult_pos {l : ℕ} (hl : l.Prime) : 0 < mult l := by
  have h : 1 < (l:ℝ) := by exact_mod_cast hl.one_lt
  unfold mult
  exact mul_pos (sub_pos.mpr h) (by positivity)

/-- On the unit window the fourth shifted tent absorbs the weight,
and the pole in the explicit estimate costs only the square root scale. -/
lemma fourth_tent {x : ℝ} {p : ℕ} (hp : p.Prime) (ha : x-1 < log p) (hb : log p ≤ x) :
    exp (x/2) * w p ≤
      (12*exp (1/2)) * (2 * (log p / √p * SixShift.test (1/2) (x/4) (log p))) := by
  have ht : 1/24 ≤ SixShift.test (1/2) (x/4) (log p) := by
    have h : 1/2 ≤ tent (1/2) (log p - 4*(x/4)) := by
      unfold tent
      rw [show 4*(x/4) = x by ring,abs_of_nonpos (sub_nonpos.mpr hb)]
      exact le_max_of_le_right (by linarith)
    have h0 (y : ℝ) : 0 ≤ tent (1/2) y := le_max_left _ _
    unfold SixShift.test
    linarith only [h,h0 (log p),h0 (log p+4*(x/4)),
      h0 (log p-2*(x/4)),h0 (log p+2*(x/4)),
      mul_nonneg (show 0 ≤ √3/2 by positivity)
        (add_nonneg (h0 (log p-x/4)) (h0 (log p+x/4))),
      mul_nonneg (show 0 ≤ √3/6 by positivity)
        (add_nonneg (h0 (log p-3*(x/4))) (h0 (log p+3*(x/4))))]
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hn := log_nonneg (by exact_mod_cast hp.one_le : 1 ≤ (p:ℝ))
  have hscale : exp (x/2) ≤ exp (1/2) * √p := by
    have h := Real.exp_le_exp.mpr (show x/2 ≤ 1/2 + log p/2 by linarith)
    rwa [Real.exp_add,Real.exp_half (log p),Real.exp_log hp0] at h
  have hdiv : 0 ≤ log p / √p := by positivity
  calc
    _ ≤ exp (1/2) * √p * w p :=
      mul_le_mul_of_nonneg_right hscale (by unfold w; positivity)
    _ = (12*exp (1/2)) * (2 * (log p / √p * (1/24))) := by
      unfold w
      field_simp
      ring_nf
      rw [Real.sq_sqrt hp0.le, mul_comm (p:ℝ) (log p)]
    _ ≤ _ := by gcongr

lemma fibre_cost {C X : ℝ} (hC : 0 < C) (hX : 0 < X) {l : ℕ} (hl : l.Prime)
    (hc : C ≤ log l) :
    ((l:ℝ)+1)*(log l+C) + C*X / mult l ≤
      (4+C) * ((l:ℝ)*log l + X/(l:ℝ)^2) := by
  have hl2 : 2 ≤ (l:ℝ) := by exact_mod_cast hl.two_le
  have hl1 : 1 ≤ (l:ℝ) := by linarith
  have hl0 := hC.trans_le hc
  have hm : (l:ℝ)^2 ≤ mult l :=
    (pow_le_pow_right₀ hl1 (by decide : 2 ≤ 6)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  have h1 : ((l:ℝ)+1)*(log l+C) ≤ (2*l)*(2*log l) := by
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have h2 := div_le_div_of_nonneg_left (mul_nonneg hC.le hX.le)
    (show (0:ℝ) < (l:ℝ)^2 by positivity) hm
  conv_rhs at h2 => rw [mul_div_assoc]
  have h3 : 0 ≤ C * ((l:ℝ)*log l) := by positivity
  have h4 : 0 ≤ X/(l:ℝ)^2 := by positivity
  linarith only [h1,h2,h3,h4]

variable {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
    (P : Fin 6 → (Curve W).Point) (hj : ∃ M : ℕ, ∀ l : Nat.Primes, M ≤ l.val → SixFields.torsionOrbit W l) (hi : Free P)
include hj hi

theorem test_sum (u : ℝ) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∃ L : ℕ, ∀ (l : ℕ), l.Prime → L ≤ l →
      ∀ τ : ℝ, 1 ≤ u*τ → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ L ≤ p ∧ p ≠ l ∧ ¬ Cutoff.ok P l p) →
      2 * (∑ p ∈ S, log p / √p * SixShift.test u τ (log p)) ≤
        ((l:ℝ)+1)*(log l+C) + C * exp (2*τ) / mult l := by
  obtain ⟨B,L,hF⟩ := fields P hj hi
  obtain ⟨C,hC,h⟩ := four_tents u hu poly_nonneg
  refine ⟨|B|+C,by positivity,L,fun l hl hL τ ht S hS => ?_⟩
  obtain ⟨F,hdeg,hdisc,hones⟩ := hF l hl hL
  apply le_of_mul_le_mul_left _ (mult_pos hl)
  rw [mul_left_comm, mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (fun p hp => ?_))
    (by norm_num : (0:ℝ) ≤ 2)) ((h F τ ht S).trans ?_)
  · obtain ⟨hpr,hle,hne,hf⟩ := hS p hp
    exact mul_le_mul_of_nonneg_right (hones p hpr hle hne hf)
      (mul_nonneg (div_nonneg (log_nonneg (by exact_mod_cast hpr.one_le)) (by positivity))
        (test_nonneg ..))
  rw [mul_add (mult l),mul_div_cancel₀ _ (mult_pos hl).ne']
  rw [hdeg] at hdisc ⊢
  linarith only [hdisc, mul_le_mul_of_nonneg_left (le_abs_self B)
    (mul_nonneg (show 0 ≤ (l:ℝ)+1 by positivity) (mult_pos hl).le),
    mul_nonneg (abs_nonneg B) (exp_pos (2*τ)).le]

theorem small_fibre :
    ∃ C : ℝ, 0 < C ∧ ∃ L : ℕ, ∀ᶠ x : ℝ in atTop, ∀ (l : ℕ), l.Prime →
      L ≤ l → log l ≤ x/4 → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ x-1 < log p ∧ log p ≤ x ∧ ¬ Cutoff.ok P l p) →
      (∑ p ∈ S, w p) ≤ C * ((l:ℝ)*log l / exp (x/2) + 1/(l:ℝ)^2) := by
  obtain ⟨C,hC,L,h⟩ := test_sum P hj hi (1/2) (by norm_num)
  refine ⟨12*exp (1/2)*(4+C),by positivity,max L ⌈exp C⌉₊,?_⟩
  filter_upwards [eventually_ge_atTop (8:ℝ)] with x hx
  intro l hl hL hlog S hS
  obtain ⟨hL,hceil⟩ := max_le_iff.mp hL
  have hc := (le_log_iff_exp_le (by exact_mod_cast hl.pos : 0 < (l:ℝ))).mpr
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr hceil))
  have ht := h l hl hL (x/4) (by linarith) S (by
    intro p hp
    obtain ⟨hpr,ha,_,hfail⟩ := hS p hp
    have hlt : l < p := by
      have he := (Real.log_lt_log_iff (by exact_mod_cast hl.pos : 0 < (l:ℝ))
        (by exact_mod_cast hpr.pos : 0 < (p:ℝ))).mp (by linarith)
      exact_mod_cast he
    exact ⟨hpr,hL.trans hlt.le,hlt.ne',hfail⟩)
  rw [show 2*(x/4) = x/2 by ring] at ht
  apply le_of_mul_le_mul_left _ (exp_pos (x/2))
  have hstep := sum_le_sum (s := S) (fun p hp =>
    fourth_tent (hS p hp).1 (hS p hp).2.1 (hS p hp).2.2.1)
  rw [← mul_sum, ← mul_sum, ← mul_sum] at hstep
  refine hstep.trans ((mul_le_mul_of_nonneg_left
    (ht.trans (fibre_cost hC (exp_pos _) hl hc)) (by positivity)).trans_eq ?_)
  have hpos := exp_pos (x/2)
  field_simp

end SixEnergy
end
end

-- Adapted from the local six-energy team, Part6Small.
section

open Artin FiniteLevel Real Filter Finset
open scoped Classical
noncomputable section
namespace SixEnergy

/-- Partition the logarithmic window into unit intervals. All thresholds
are independent of the choice of witnesses. -/
theorem unit_windows {R : ℕ → ℕ → Prop} {ε : ℝ} (he : 0 < ε)
    (h : ∀ᶠ x : ℝ in atTop, ∀ (S : Finset ℕ) (f : ℕ → ℕ),
      (∀ p ∈ S, x-1 < log p ∧ log p ≤ x ∧ R p (f p)) → (∑ p ∈ S, w p) ≤ ε/2) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ x : ℝ in atTop, ∀ (S : Finset ℕ) (f : ℕ → ℕ),
      (∀ p ∈ S, x-H < log p ∧ log p ≤ x ∧ R p (f p)) → (∑ p ∈ S, w p) ≤ ε * H := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop (1:ℝ)] with H hH
  filter_upwards [eventually_ge_atTop (N+H)] with x hx
  intro S f hS
  let j := fun p : ℕ => ⌊x-log p⌋₊
  have hj : ∀ p ∈ S, j p ∈ range ⌈H⌉₊ := by
    intro p hp
    obtain ⟨ha,hb,_⟩ := hS p hp
    apply mem_range.mpr
    have heq : (j p : ℝ) ≤ x - log p := Nat.floor_le (sub_nonneg.mpr hb)
    exact_mod_cast (show (j p : ℝ) < ↑⌈H⌉₊ by linarith [Nat.le_ceil H])
  rw [← sum_fiberwise_of_maps_to hj]
  calc
    _ ≤ ∑ _i ∈ range ⌈H⌉₊, ε/2 := by
      refine sum_le_sum fun i hi => ?_
      have hiH := Nat.lt_ceil.mp (mem_range.mp hi)
      apply hN (x-i) (by linarith) _ f
      intro p hp
      obtain ⟨hp',rfl⟩ := mem_filter.mp hp
      obtain ⟨_,hb,hr⟩ := hS p hp'
      have hle : (j p : ℝ) ≤ x - log p := Nat.floor_le (sub_nonneg.mpr hb)
      have hlt : x - log p < (j p : ℝ) + 1 := Nat.lt_floor_add_one _
      exact ⟨by linarith, by linarith, hr⟩
    _ ≤ ε * H := by
      rw [sum_const,card_range,nsmul_eq_mul]
      have hce : (⌈H⌉₊ : ℝ) ≤ 2*H := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ H)]
      exact (mul_le_mul_of_nonneg_right hce (half_pos he).le).trans_eq (by ring)

lemma sum_witness_cost (x A : ℝ) (S : Finset ℕ)
    (h : ∀ l ∈ S, l.Prime ∧ (l:ℝ) ≤ exp (x/4 - A)) :
    (∑ l ∈ S, (l:ℝ)*log l / exp (x/2)) ≤ log 4 * exp (-(2*A)) := by
  let Z := exp (x/4-A)
  have hh : S ⊆ (Ioc 0 ⌊Z⌋₊).filter Nat.Prime :=
    fun l hl => mem_filter.mpr ⟨mem_Ioc.mpr ⟨(h _ hl).1.pos,Nat.le_floor (h _ hl).2⟩,(h _ hl).1⟩
  have hθ : (∑ l ∈ S, log l) ≤ log 4 * Z := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x (show 0 ≤ Z from (exp_pos _).le))
    exact sum_le_sum_of_subset_of_nonneg hh (fun l hl _ => log_nonneg
      (by exact_mod_cast (mem_filter.mp hl).2.one_le))
  rw [← sum_div]
  calc
    _ ≤ (∑ l ∈ S, Z*log l) / exp (x/2) := by
      refine div_le_div_of_nonneg_right (sum_le_sum fun l hl => ?_) (exp_pos _).le
      exact mul_le_mul_of_nonneg_right (h _ hl).2 (log_nonneg (by exact_mod_cast (h _ hl).1.one_le))
    _ ≤ Z * (log 4 * Z) / exp (x/2) := by
      rw [← mul_sum]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hθ (exp_pos _).le) (exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, mul_div_assoc]
      unfold Z
      rw [← exp_add, ← exp_sub]
      ring_nf

lemma witness_cutoff {p l : ℕ} {x A : ℝ} (hp : p.Prime) (hu : log p ≤ x)
    (hs : (l:ℝ) / (p:ℝ)^((1:ℝ)/4) < exp (-A)) : (l:ℝ) ≤ exp (x/4 - A) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hl := (div_lt_iff₀ (Real.rpow_pos_of_pos hp0 _)).mp hs
  rw [Real.rpow_def_of_pos hp0, ← exp_add] at hl
  exact hl.le.trans (exp_le_exp.mpr (by linarith))

set_option maxHeartbeats 600000 in
theorem small {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
    (P : Fin 6 → (Curve W).Point) (hj : ∃ M : ℕ, ∀ l : Nat.Primes, M ≤ l.val → SixFields.torsionOrbit W l) (hi : Free P) {ε : ℝ} (he : 0 < ε) :
    ∃ m₀ : ℕ, ∃ A₀ : ℝ, ∀ m ≥ m₀, ∀ A ≥ A₀, ∀ᶠ H : ℝ in atTop, ∀ᶠ x : ℝ in atTop,
      ∀ (S : Finset ℕ) (f : ℕ → ℕ),
      (∀ p ∈ S, p.Prime ∧ x-H < log p ∧ log p ≤ x ∧ (f p).Prime ∧ m < f p ∧
        ¬ Cutoff.ok P (f p) p ∧ scale f p < exp (-A)) → (∑ p ∈ S, w p) ≤ ε * H := by
  obtain ⟨C,hC,L,hf⟩ := small_fibre P hj hi
  let δ := ε / (4*C)
  have hδ : 0 < δ := by unfold δ; positivity
  have hs : Summable (fun n : ℕ => 1 / (n:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  obtain ⟨T,hT⟩ := summable_iff_vanishing_norm.mp hs δ hδ
  refine ⟨max L (T.sup id),max 0 (log (log 4 / δ)),fun m hm A hA => ?_⟩
  obtain ⟨hL,hmT⟩ := max_le_iff.mp hm
  obtain ⟨hA0,hA'⟩ := max_le_iff.mp hA
  have hAδ : log 4 * exp (-(2*A)) ≤ δ := by
    rw [exp_neg, ← div_eq_mul_inv,div_le_iff₀ (exp_pos _),mul_comm,← div_le_iff₀ hδ]
    exact (log_le_iff_le_exp (by positivity)).mp (by linarith)
  let R := fun p l : ℕ => p.Prime ∧ l.Prime ∧ m < l ∧ ¬ Cutoff.ok P l p ∧
    (l:ℝ) / (p:ℝ)^((1:ℝ)/4) < exp (-A)
  have h : ∀ᶠ x : ℝ in atTop, ∀ (S : Finset ℕ) (f : ℕ → ℕ),
      (∀ p ∈ S, x-1 < log p ∧ log p ≤ x ∧ R p (f p)) → (∑ p ∈ S, w p) ≤ ε/2 := by
    filter_upwards [hf] with x hx
    intro S f hS
    have hI (l) (hl : l ∈ S.image f) : l.Prime ∧ m < l ∧ (l:ℝ) ≤ exp (x/4-A) := by
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hl
      obtain ⟨_,hu,hpr,hl',hm',_,hc⟩ := hS p hp
      exact ⟨hl',hm',witness_cutoff hpr hu hc⟩
    have hd : Disjoint (S.image f) T := by
      refine disjoint_left.mpr fun l hl ht => ?_
      exact (hI l hl).2.1.not_ge ((Finset.le_sup (f := id) ht).trans hmT)
    have htail := (le_abs_self _).trans (show |∑ l ∈ S.image f, 1/(l:ℝ)^2| ≤ δ by
      rw [← Real.norm_eq_abs]; exact (hT _ hd).le)
    have hcost := (sum_witness_cost x A (S.image f) (fun l hl =>
      ⟨(hI l hl).1,(hI l hl).2.2⟩)).trans hAδ
    rw [← sum_fiberwise_of_maps_to (fun p hp => mem_image_of_mem f hp : ∀ p ∈ S, f p ∈ S.image f)]
    calc
      _ ≤ ∑ l ∈ S.image f, C * ((l:ℝ)*log l / exp (x/2) + 1/(l:ℝ)^2) := by
        refine sum_le_sum fun l hl => ?_
        obtain ⟨hl',hml,hlx⟩ := hI l hl
        have hlog := (log_le_iff_le_exp (show 0 < (l:ℝ) by exact_mod_cast hl'.pos)).mpr hlx
        apply hx l hl' (hL.trans hml.le) (by linarith)
        intro p hp
        obtain ⟨hp',rfl⟩ := mem_filter.mp hp
        obtain ⟨ha,hb,hpr,_,_,hbad,_⟩ := hS p hp'
        exact ⟨hpr,ha,hb,hbad⟩
      _ ≤ ε/2 := by
        rw [← mul_sum, sum_add_distrib]
        apply (mul_le_mul_of_nonneg_left (add_le_add hcost htail) hC.le).trans_eq
        unfold δ
        field_simp
        ring
  filter_upwards [unit_windows he h] with H hH
  filter_upwards [hH] with x hx
  intro S f hS
  apply hx S f
  intro p hp
  obtain ⟨hpr,ha,hb,hr⟩ := hS p hp
  exact ⟨ha,hb,hpr,hr⟩

end SixEnergy
end
end

-- Adapted from the local six-energy team, Part8Negative.
section

open FiniteLevel Artin Real Filter Finset SixShift
open scoped Classical
noncomputable section
namespace SixEnergy

-- Window bound from the same team, Part7Weights.
open AnalyticNumberTheory.PrimeDistribution in
theorem band_cap : ∀ᶠ H : ℝ in atTop, ∀ᶠ x : ℝ in atTop,
    (∑ p ∈ SixShift.band (x-H) x, w p) ≤ 2*H := by
  filter_upwards [eventually_ge_atTop (2*mertensOneBound),
    eventually_ge_atTop (0:ℝ)] with H hH h0
  filter_upwards [eventually_ge_atTop H] with x hx
  exact (band_mass (sub_nonneg.mpr hx) (sub_le_self _ h0)).trans (by linarith only [hH])

lemma w_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ w p :=
  div_nonneg (log_nonneg (by exact_mod_cast hp.one_le)) (by positivity)

lemma pole {l : ℕ} (hl : l.Prime) :
    exp (2 * (4 * log l)) / mult l ≤ 2 * ((l:ℝ)+1) := by
  have h : 2 ≤ (l:ℝ) := by exact_mod_cast hl.two_le
  have h' : (0:ℝ) < l := by linarith
  rw [show 2 * (4 * log l) = (8:ℕ) * log l by push_cast; ring, ← log_pow, exp_log (by positivity),
    div_le_iff₀ (mult_pos hl), mult]
  have hsq : (l:ℝ)^2 ≤ 2*((l:ℝ)+1)*(l-1) := by nlinarith
  convert mul_le_mul_of_nonneg_right hsq (pow_nonneg h'.le 6) using 1 <;> ring

variable {W : WeierstrassCurve ℤ} [(Rational W).IsElliptic]
  (P : Fin 6 → (Curve W).Point) (hj : ∃ M : ℕ, ∀ l : Nat.Primes, M ≤ l.val → SixFields.torsionOrbit W l) (hi : Free P)
include hj hi

theorem central {A ε : ℝ} (ha : 0 ≤ A) (he : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ᶠ x : ℝ in atTop, ∀ (S : Finset ℕ) (f : ℕ → ℕ),
    Selected P x H A S f →
    (∑ p ∈ S, w p * scale f p ^ (-2 : ℝ)) ≤ (sharp+ε)*H := by
  obtain ⟨u,hu,_,hneg⟩ := negative_moment ha he
  obtain ⟨C,hC,L,h⟩ := test_sum P hj hi u hu
  filter_upwards [hneg (3*C) (max (exp (1/u)) L)] with H hH
  filter_upwards [hH, eventually_ge_atTop (H+L+4*A+1)] with x hx hx'
  intro S f hs
  have hm (p) (hp : p ∈ S) : w p * scale f p ^ (-2:ℝ) = SixShift.mass p (f p) := by
    obtain ⟨hp',_,_,hl,_⟩ := hs.1 p hp
    rw [mass_eq hp'.pos hl.pos, Real.rpow_neg (by unfold scale; positivity), Real.rpow_two]
    rfl
  rw [sum_congr rfl hm]
  apply hx S f hs.1
  intro l hl hle
  obtain ⟨hlog,hL⟩ := max_le_iff.mp hle
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl.pos
  have ht : 1 ≤ u * (4*log l) := by
    have h1 := (le_log_iff_exp_le hl0).mpr hlog
    rw [mul_comm, ← div_le_iff₀ hu]
    linarith [div_pos zero_lt_one hu]
  apply (h l hl (by exact_mod_cast hL) _ ht _ ?_).trans
  · have hb := mul_le_mul_of_nonneg_left (pole hl) hC.le
    rw [← mul_div_assoc] at hb
    linarith only [hb]
  intro p hp
  obtain ⟨hS,heq⟩ := mem_filter.mp hp
  obtain ⟨hp',ha',_,_,he⟩ := hs.1 p hS
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp'.pos
  refine ⟨hp',by exact_mod_cast (show (L:ℝ) ≤ p by linarith [log_le_sub_one_of_pos hp0]),
    ?_,heq ▸ hs.2 p hS⟩
  intro eq
  rw [heq,eq] at he
  rw [eq] at ha'
  linarith [(abs_le.mp he).1, Nat.cast_nonneg (α := ℝ) L]

omit hj hi [(Rational W).IsElliptic] in
lemma clip_negative {A x H : ℝ} (S : Finset ℕ) (f : ℕ → ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ x-H < log p ∧ log p ≤ x ∧ (f p).Prime ∧
      ¬ Cutoff.ok P (f p) p ∧ exp (-A) ≤ scale f p) :
    let T := S.filter fun p => scale f p ≤ exp A
    Selected P x H A T f ∧
      (∑ p ∈ S, w p * (min (scale f p) (exp A)) ^ (-2:ℝ)) ≤
        (∑ p ∈ T, w p * scale f p ^ (-2:ℝ)) +
        (∑ p ∈ band (x-H) x, w p) * (exp A)^(-2:ℝ) := by
  intro T
  have sub : S ⊆ band (x-H) x := by
    intro p hp
    obtain ⟨hp',hl,hr,_⟩ := hs p hp
    exact mem_band.mpr ⟨hp',hl,hr⟩
  constructor
  · refine ⟨?_,fun p hp => (hs p (mem_filter.mp hp).1).2.2.2.2.1⟩
    intro p hp
    obtain ⟨hp,hb⟩ := mem_filter.mp hp
    obtain ⟨hp',hl,hr,hf,_,ha⟩ := hs p hp
    refine ⟨hp',hl,hr,hf,?_⟩
    have h1 := log_le_log (exp_pos _) ha
    have h2 := log_le_log ((exp_pos _).trans_le ha) hb
    have eq : log (scale f p) = log (f p) - (1:ℝ)/4 * log p := by
      have hpp : (0:ℝ) < p := by exact_mod_cast hp'.pos
      have hff : (0:ℝ) < f p := by exact_mod_cast hf.pos
      rw [scale,log_div hff.ne' (by positivity),log_rpow hpp]
    rw [eq,log_exp] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (sum_le_sum_of_subset_of_nonneg sub (fun p hp _ => w_nonneg (mem_band.mp hp).1))
    (Real.rpow_nonneg (exp_pos _).le (-2:ℝ))))
  unfold T
  rw [sum_filter, sum_mul, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  split
  next h =>
    rw [min_eq_left h]
    exact le_add_of_nonneg_right (mul_nonneg (w_nonneg (hs p hp).1) (by positivity))
  next h => rw [min_eq_right (le_of_not_ge h), zero_add]

theorem negative {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ A : ℝ in atTop, ∀ᶠ H : ℝ in atTop, ∀ᶠ x : ℝ in atTop,
    ∀ (S : Finset ℕ) (f : ℕ → ℕ),
    (∀ p ∈ S, p.Prime ∧ x-H < log p ∧ log p ≤ x ∧ (f p).Prime ∧
      ¬ Cutoff.ok P (f p) p ∧ exp (-A) ≤ scale f p) →
    (∑ p ∈ S, w p * (min (scale f p) (exp A)) ^ (-2:ℝ)) ≤ (sharp+ε)*H := by
  have ht : Tendsto (fun a : ℝ => (exp a)^(-2:ℝ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2)).comp tendsto_exp_atTop
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < ε/4 by positivity)),
    eventually_ge_atTop 0] with A hA ha
  filter_upwards [central P hj hi ha (half_pos he),band_cap,eventually_ge_atTop 0] with H hc hb hH
  filter_upwards [hc,hb] with x hx hband
  intro S f hs
  obtain ⟨hT,hclip⟩ := clip_negative P S f hs
  apply hclip.trans
  refine (add_le_add (hx _ _ hT) (mul_le_mul_of_nonneg_right hband (by positivity))).trans ?_
  change exp A ^ (-2:ℝ) < ε/4 at hA
  linarith only [mul_le_mul_of_nonneg_left hA.le hH]

end SixEnergy
end
end
