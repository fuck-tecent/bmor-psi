import Conjectures.Tfc.Tf084.Common

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal

noncomputable section

namespace TF084

private lemma rpow_le_add_rpow {a p q r : ℝ} (ha : 0 ≤ a)
    (hpq : p ≤ q) (hqr : q ≤ r) (hq : 0 < q) :
    a ^ q ≤ a ^ p + a ^ r := by
  rcases ha.eq_or_lt with rfl | hpos
  · rw [Real.zero_rpow hq.ne']
    exact add_nonneg (Real.rpow_nonneg le_rfl p) (Real.rpow_nonneg le_rfl r)
  · by_cases h1 : a ≤ 1
    · exact (Real.rpow_le_rpow_of_exponent_ge hpos h1 hpq).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg hpos.le r))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h1) hqr).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg hpos.le p))

private lemma exp_sub_linear_le_sq_nonpos {u : ℝ} (hu : u ≤ 0) :
    Real.exp u - (1 + u) ≤ u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x => x ^ 2 / 2 - (Real.exp x - (1 + x))
  have hderiv : ∀ x, HasDerivAt g (x - (Real.exp x - 1)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      have := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      convert this using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => Real.exp x - (1 + x)) (Real.exp x - 1) x :=
      (Real.hasDerivAt_exp x).sub ((hasDerivAt_id' x).const_add (1 : ℝ))
    exact h1.sub h2
  have hanti : Antitone g := antitone_of_deriv_nonpos
    (fun x => (hderiv x).differentiableAt)
    (fun x => by
      rw [(hderiv x).deriv]
      linarith [Real.add_one_le_exp x])
  have h0 : g 0 ≤ g u := hanti hu
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero, add_zero, sub_self] at h0
  linarith

private lemma exp_sub_linear_le_sq_exp_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u - (1 + u) ≤ u ^ 2 / 2 * Real.exp u := by
  let g : ℝ → ℝ := fun x => x ^ 2 / 2 * Real.exp x - (Real.exp x - (1 + x))
  have hderiv : ∀ x, HasDerivAt g
      ((x + x ^ 2 / 2) * Real.exp x - (Real.exp x - 1)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      have := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      convert this using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2 * Real.exp x)
        ((x + x ^ 2 / 2) * Real.exp x) x := by
      have := h1.mul (Real.hasDerivAt_exp x)
      convert this using 1
      ring
    have h3 : HasDerivAt (fun x : ℝ => Real.exp x - (1 + x)) (Real.exp x - 1) x :=
      (Real.hasDerivAt_exp x).sub ((hasDerivAt_id' x).const_add (1 : ℝ))
    exact h2.sub h3
  have hmono : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      rw [(hderiv x).deriv]
      have hneg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
      have hmul : (1 - x) * Real.exp x ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hneg (Real.exp_pos x).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
      have hsq : 0 ≤ x ^ 2 / 2 * Real.exp x := by positivity
      linarith)
  have h0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_div, zero_mul, Real.exp_zero, add_zero,
    sub_self] at h0
  linarith

private lemma exp_sub_quad_ge_cube_nonpos {u : ℝ} (hu : u ≤ 0) :
    u ^ 3 / 6 ≤ Real.exp u - (1 + u + u ^ 2 / 2) := by
  let g : ℝ → ℝ := fun x => Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)
  have hderiv : ∀ x, HasDerivAt g (Real.exp x - (1 + x + x ^ 2 / 2)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id' x).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      have := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      convert this using 1
      ring
    have h3 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (x ^ 2 / 2) x := by
      have := (hasDerivAt_pow 3 x).div_const (6 : ℝ)
      convert this using 1
      ring
    exact (Real.hasDerivAt_exp x).sub ((h1.add h2).add h3)
  have hanti : AntitoneOn g (Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Iic] at hx
      rw [(hderiv x).deriv]
      have := exp_sub_linear_le_sq_nonpos (le_of_lt hx)
      linarith)
  have h0 : g 0 ≤ g u := hanti hu (Set.mem_Iic.mpr le_rfl) hu
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
    zero_div, Real.exp_zero, add_zero, sub_self] at h0
  linarith

private lemma exp_sub_quad_nonneg_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ Real.exp u - (1 + u + u ^ 2 / 2) := by
  let g : ℝ → ℝ := fun x => Real.exp x - (1 + x + x ^ 2 / 2)
  have hderiv : ∀ x, HasDerivAt g (Real.exp x - (1 + x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id' x).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
      have := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
      convert this using 1
      ring
    exact (Real.hasDerivAt_exp x).sub (h1.add h2)
  have hmono : Monotone g := monotone_of_deriv_nonneg
    (fun x => (hderiv x).differentiableAt)
    (fun x => by
      rw [(hderiv x).deriv]
      linarith [Real.add_one_le_exp x])
  have h0 : g 0 ≤ g u := hmono hu
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_div, Real.exp_zero, add_zero, sub_self] at h0
  exact h0

private lemma exp_sub_quad_le_cube_exp_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u - (1 + u + u ^ 2 / 2) ≤ u ^ 3 / 6 * Real.exp u := by
  let g : ℝ → ℝ := fun x => x ^ 3 / 6 * Real.exp x - (Real.exp x - (1 + x + x ^ 2 / 2))
  have hderiv : ∀ x, HasDerivAt g
      ((x ^ 2 / 2 + x ^ 3 / 6) * Real.exp x - (Real.exp x - (1 + x))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (x ^ 2 / 2) x := by
      have := (hasDerivAt_pow 3 x).div_const (6 : ℝ)
      convert this using 1
      ring
    have h2 : HasDerivAt (fun x : ℝ => x ^ 3 / 6 * Real.exp x)
        ((x ^ 2 / 2 + x ^ 3 / 6) * Real.exp x) x := by
      have := h1.mul (Real.hasDerivAt_exp x)
      convert this using 1
      ring
    have h3 : HasDerivAt (fun x : ℝ => Real.exp x - (1 + x + x ^ 2 / 2))
        (Real.exp x - (1 + x)) x := by
      have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id' x).const_add (1 : ℝ)
      have hb : HasDerivAt (fun x : ℝ => x ^ 2 / 2) x x := by
        have := (hasDerivAt_pow 2 x).div_const (2 : ℝ)
        convert this using 1
        ring
      exact (Real.hasDerivAt_exp x).sub (ha.add hb)
    exact h2.sub h3
  have hmono : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      rw [interior_Ici] at hx
      rw [(hderiv x).deriv]
      have h2 := exp_sub_linear_le_sq_exp_nonneg (le_of_lt hx)
      have h3 : 0 ≤ x ^ 3 / 6 * Real.exp x := by
        have hx' : 0 ≤ x := le_of_lt hx
        positivity
      linarith)
  have h0 : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
    zero_div, zero_mul, Real.exp_zero, add_zero, sub_self] at h0
  linarith

private lemma abs_exp_sub_quad_le (u : ℝ) :
    |Real.exp u - (1 + u + u ^ 2 / 2)| ≤ |u| ^ 3 / 6 * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg (exp_sub_quad_nonneg_of_nonneg hu), abs_of_nonneg hu]
    exact exp_sub_quad_le_cube_exp_nonneg hu
  · have hup : Real.exp u - (1 + u + u ^ 2 / 2) ≤ 0 := by
      linarith [exp_sub_linear_le_sq_nonpos hu]
    have hlo : u ^ 3 / 6 ≤ Real.exp u - (1 + u + u ^ 2 / 2) :=
      exp_sub_quad_ge_cube_nonpos hu
    rw [abs_of_nonpos hup, abs_of_nonpos hu]
    have h1 : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith)
    have h2 : 0 ≤ (-u) ^ 3 / 6 := by
      have : 0 ≤ -u := by linarith
      positivity
    calc
      -(Real.exp u - (1 + u + u ^ 2 / 2)) ≤ -(u ^ 3 / 6) := by linarith
      _ = (-u) ^ 3 / 6 := by ring
      _ ≤ (-u) ^ 3 / 6 * Real.exp (-u) := le_mul_of_one_le_right h2 h1

private lemma cube_div_six_le_exp {x : ℝ} (hx : 0 ≤ x) :
    x ^ 3 / 6 ≤ Real.exp x := by
  let g : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)
  have hderiv : ∀ t, HasDerivAt g (Real.exp t - (1 + t + t ^ 2 / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 t := (hasDerivAt_id' t).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t := by
      have := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
      convert this using 1
      ring
    have h3 : HasDerivAt (fun t : ℝ => t ^ 3 / 6) (t ^ 2 / 2) t := by
      have := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
      convert this using 1
      ring
    exact (Real.hasDerivAt_exp t).sub ((h1.add h2).add h3)
  have hmono : MonotoneOn g (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
    (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [interior_Ici] at ht
      rw [(hderiv t).deriv]
      exact exp_sub_quad_nonneg_of_nonneg (le_of_lt ht))
  have h0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
    zero_div, Real.exp_zero, add_zero, sub_self] at h0
  have hnonneg : 0 ≤ 1 + x + x ^ 2 / 2 := by positivity
  linarith

private lemma abs_log_one_add_sub_le {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |Real.log (1 + y) - y| ≤ y ^ 2 := by
  have hy1 : -(1 / 2 : ℝ) ≤ y := (abs_le.mp hy).1
  have hy2 : y ≤ 1 / 2 := (abs_le.mp hy).2
  have hpos : 0 < 1 + y := by linarith
  have hup : Real.log (1 + y) - y ≤ 0 := by
    linarith [Real.log_le_sub_one_of_pos hpos]
  let g : ℝ → ℝ := fun x => Real.log (1 + x) - (x - x ^ 2)
  have hderiv : ∀ x, -(1 / 2 : ℝ) ≤ x →
      HasDerivAt g (x * (1 + 2 * x) / (1 + x)) x := by
    intro x hx
    have hxp : 0 < 1 + x := by linarith
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 x := (hasDerivAt_id' x).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + x)) x :=
      h1.log hxp.ne'
    have h3 : HasDerivAt (fun x : ℝ => x - x ^ 2) (1 - 2 * x) x := by
      have := (hasDerivAt_id' x).sub (hasDerivAt_pow 2 x)
      convert this using 1
      ring
    have h4 := h2.sub h3
    convert h4 using 1
    field_simp [hxp.ne']
    ring
  have hlo : 0 ≤ g y := by
    rcases le_total 0 y with hy0 | hy0
    · have hmono : MonotoneOn g (Icc 0 (1 / 2)) := monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun x hx => (hderiv x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (hderiv x (by linarith [hx.1])).differentiableAt.differentiableWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          rw [(hderiv x (by linarith [hx.1])).deriv]
          have hx1 : 0 < x := hx.1
          have hx2 : 0 < 1 + 2 * x := by linarith
          have hx3 : 0 < 1 + x := by linarith
          positivity)
      have h0 := hmono ⟨le_rfl, by norm_num⟩ ⟨hy0, hy2⟩ hy0
      simp only [g, add_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), sub_self] at h0
      exact h0
    · have hanti : AntitoneOn g (Icc (-(1 / 2)) 0) :=
        antitoneOn_of_deriv_nonpos (convex_Icc (-(1 / 2)) 0)
          (fun x hx => (hderiv x hx.1).continuousAt.continuousWithinAt)
          (fun x hx => by
            rw [interior_Icc] at hx
            exact (hderiv x (le_of_lt hx.1)).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [interior_Icc] at hx
            rw [(hderiv x (le_of_lt hx.1)).deriv]
            have hx1 : x ≤ 0 := le_of_lt hx.2
            have hx2 : 0 ≤ 1 + 2 * x := by linarith [hx.1]
            have hx3 : 0 < 1 + x := by linarith [hx.1]
            exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx1 hx2) hx3.le)
      have h0 := hanti ⟨hy1, hy0⟩ ⟨by norm_num, le_rfl⟩ hy0
      simp only [g, add_zero, Real.log_one, zero_pow (by norm_num : 2 ≠ 0), sub_self] at h0
      exact h0
  rw [abs_of_nonpos hup]
  dsimp only [g] at hlo
  linarith

private lemma amp_pointwise_bound {δ a s : ℝ} (hδ : 0 < δ) (hδhalf : δ ≤ 1 / 2)
    (ha : 0 ≤ a) (hs : |s| ≤ δ / 2) :
    |a ^ (2 + s) - (a ^ 2 + s * (a ^ 2 * Real.log a) + s ^ 2 / 2 * (a * Real.log a) ^ 2)| ≤
      |s| ^ 3 * (8 / δ ^ 3) * (a ^ (2 - δ) + a ^ (2 + δ)) := by
  have h2s : 0 < 2 + s := by
    have := (abs_le.mp hs).1
    linarith
  rcases ha.eq_or_lt with rfl | hpos
  · rw [Real.zero_rpow h2s.ne']
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, mul_zero, add_zero, sub_self, abs_zero]
    have hnn : 0 ≤ (0 : ℝ) ^ (2 - δ) + (0 : ℝ) ^ (2 + δ) := by
      exact add_nonneg (Real.rpow_nonneg le_rfl _) (Real.rpow_nonneg le_rfl _)
    positivity
  · have hrew : a ^ (2 + s) -
        (a ^ 2 + s * (a ^ 2 * Real.log a) + s ^ 2 / 2 * (a * Real.log a) ^ 2) =
        a ^ 2 * (Real.exp (s * Real.log a) - (1 + s * Real.log a + (s * Real.log a) ^ 2 / 2)) := by
      rw [Real.rpow_add hpos, Real.rpow_two, Real.rpow_def_of_pos hpos, mul_comm (Real.log a) s]
      ring
    rw [hrew, abs_mul, abs_of_nonneg (sq_nonneg a)]
    have hexp := abs_exp_sub_quad_le (s * Real.log a)
    have habs_mul : |s * Real.log a| = |s| * |Real.log a| := abs_mul s (Real.log a)
    have hcube : |Real.log a| ^ 3 / 6 ≤ (8 / δ ^ 3) * Real.exp (δ / 2 * |Real.log a|) := by
      have harg : 0 ≤ δ / 2 * |Real.log a| := by positivity
      have hc := cube_div_six_le_exp harg
      have hcoef : (δ / 2) ^ 3 = δ ^ 3 / 8 := by ring
      have hpos8 : 0 < δ ^ 3 / 8 := by positivity
      have hmul : (δ ^ 3 / 8) * (|Real.log a| ^ 3 / 6) ≤ Real.exp (δ / 2 * |Real.log a|) := by
        calc
          δ ^ 3 / 8 * (|Real.log a| ^ 3 / 6) = (δ / 2 * |Real.log a|) ^ 3 / 6 := by ring
          _ ≤ Real.exp (δ / 2 * |Real.log a|) := hc
      have := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 8 / δ ^ 3 by positivity)
      calc
        |Real.log a| ^ 3 / 6 = (8 / δ ^ 3) * (δ ^ 3 / 8 * (|Real.log a| ^ 3 / 6)) := by
          field_simp [hδ.ne']
        _ ≤ (8 / δ ^ 3) * Real.exp (δ / 2 * |Real.log a|) := this
    have hexp_mono : Real.exp (|s| * |Real.log a|) ≤ Real.exp (δ / 2 * |Real.log a|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
    have hpow_dom : a ^ 2 * Real.exp (δ * |Real.log a|) ≤ a ^ (2 - δ) + a ^ (2 + δ) := by
      rcases le_total 1 a with h1 | h1
      · have hl : 0 ≤ Real.log a := Real.log_nonneg h1
        rw [abs_of_nonneg hl]
        have heq : a ^ 2 * Real.exp (δ * Real.log a) = a ^ (2 + δ) := by
          rw [Real.rpow_add hpos, Real.rpow_two, Real.rpow_def_of_pos hpos, mul_comm (Real.log a) δ]
        rw [heq]
        exact le_add_of_nonneg_left (Real.rpow_nonneg hpos.le _)
      · have hl : Real.log a ≤ 0 := Real.log_nonpos hpos.le h1
        rw [abs_of_nonpos hl]
        have heq : a ^ 2 * Real.exp (δ * -Real.log a) = a ^ (2 - δ) := by
          rw [sub_eq_add_neg, Real.rpow_add hpos, Real.rpow_two, Real.rpow_def_of_pos hpos]
          congr 2
          ring
        rw [heq]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hpos.le _)
    have hexp_add : Real.exp (δ / 2 * |Real.log a|) * Real.exp (δ / 2 * |Real.log a|) =
        Real.exp (δ * |Real.log a|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      a ^ 2 * |Real.exp (s * Real.log a) - (1 + s * Real.log a + (s * Real.log a) ^ 2 / 2)|
        ≤ a ^ 2 * (|s * Real.log a| ^ 3 / 6 * Real.exp |s * Real.log a|) :=
          mul_le_mul_of_nonneg_left hexp (sq_nonneg a)
      _ = |s| ^ 3 * a ^ 2 * (|Real.log a| ^ 3 / 6 * Real.exp (|s| * |Real.log a|)) := by
          rw [habs_mul, mul_pow]
          ring
      _ ≤ |s| ^ 3 * a ^ 2 * ((8 / δ ^ 3 * Real.exp (δ / 2 * |Real.log a|)) *
            Real.exp (δ / 2 * |Real.log a|)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hcube hexp_mono (Real.exp_pos _).le (by positivity)
      _ = |s| ^ 3 * (8 / δ ^ 3) * (a ^ 2 * Real.exp (δ * |Real.log a|)) := by
          rw [mul_assoc (8 / δ ^ 3), hexp_add]
          ring
      _ ≤ |s| ^ 3 * (8 / δ ^ 3) * (a ^ (2 - δ) + a ^ (2 + δ)) :=
          mul_le_mul_of_nonneg_left hpow_dom (by positivity)

private lemma fourier_pointwise_bound {δ α r : ℝ} (hα : 0 < α) (hαδ : α ≤ δ) (hr : 0 < r) :
    |r ^ (-α) - (1 - α * Real.log r)| ≤
      α ^ 2 * (if r < 1 then r ^ (-δ) else 1) * (1 + (Real.log r) ^ 2) := by
  have heq : r ^ (-α) - (1 - α * Real.log r) =
      Real.exp (-α * Real.log r) - (1 + (-α * Real.log r)) := by
    rw [Real.rpow_def_of_pos hr]
    congr 1
    · congr 1
      ring
    · ring
  rw [heq]
  have hnonneg : 0 ≤ Real.exp (-α * Real.log r) - (1 + (-α * Real.log r)) := by
    linarith [Real.add_one_le_exp (-α * Real.log r)]
  rw [abs_of_nonneg hnonneg]
  by_cases h1 : r < 1
  · simp only [h1, ite_true]
    have hlog : Real.log r ≤ 0 := Real.log_nonpos hr.le h1.le
    have hu : 0 ≤ -α * Real.log r := mul_nonneg_of_nonpos_of_nonpos (by linarith) hlog
    have h2 := exp_sub_linear_le_sq_exp_nonneg hu
    have hexp_eq : Real.exp (-α * Real.log r) = r ^ (-α) := by
      rw [Real.rpow_def_of_pos hr]
      congr 1
      ring
    have hrpow : r ^ (-α) ≤ r ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_ge hr h1.le (by linarith)
    have hsq_le : (-α * Real.log r) ^ 2 / 2 ≤ α ^ 2 * (1 + (Real.log r) ^ 2) := by
      have hsq : (-α * Real.log r) ^ 2 = α ^ 2 * (Real.log r) ^ 2 := by ring
      rw [hsq]
      nlinarith only [sq_nonneg α, sq_nonneg (Real.log r)]
    calc
      Real.exp (-α * Real.log r) - (1 + -α * Real.log r)
        ≤ (-α * Real.log r) ^ 2 / 2 * Real.exp (-α * Real.log r) := h2
      _ = (-α * Real.log r) ^ 2 / 2 * r ^ (-α) := by rw [hexp_eq]
      _ ≤ (α ^ 2 * (1 + (Real.log r) ^ 2)) * r ^ (-δ) :=
          mul_le_mul hsq_le hrpow (Real.rpow_nonneg hr.le _) (by positivity)
      _ = α ^ 2 * r ^ (-δ) * (1 + (Real.log r) ^ 2) := by ring
  · simp only [h1, ite_false]
    have hlog : 0 ≤ Real.log r := Real.log_nonneg (not_lt.mp h1)
    have hu : -α * Real.log r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog
    have h2 := exp_sub_linear_le_sq_nonpos hu
    have hsq : (-α * Real.log r) ^ 2 = α ^ 2 * (Real.log r) ^ 2 := by ring
    rw [hsq] at h2
    nlinarith only [h2, sq_nonneg α, sq_nonneg (Real.log r)]

private lemma amp_integrable_shrink {f : X → ℝ} {δ : ℝ} (hf : A f) (hδ : 0 < δ)
    (hint : Integrable (fun x => |f x| ^ (2 - δ) + |f x| ^ (2 + δ)) volume) :
    let δ' := min δ (1 / 2)
    Integrable (fun x => |f x| ^ (2 - δ') + |f x| ^ (2 + δ')) volume ∧
      Integrable (fun x => |f x| ^ (2 - δ')) volume := by
  intro δ'
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'le : δ' ≤ δ := min_le_left _ _
  have hδ'half : δ' ≤ 1 / 2 := min_le_right _ _
  have hf2 : Integrable (fun x => (f x) ^ 2) volume :=
    (TF082.valid.mem ((A_iff_valid f).mp hf)).integrable_sq
  have hdom : Integrable (fun x => (|f x| ^ (2 - δ) + |f x| ^ (2 + δ)) + 2 * (f x) ^ 2) volume :=
    hint.add (hf2.const_mul 2)
  have hm1 : AEStronglyMeasurable (fun x => |f x| ^ (2 - δ')) volume :=
    (hf.1.norm.pow_const (2 - δ')).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (fun x => |f x| ^ (2 + δ')) volume :=
    (hf.1.norm.pow_const (2 + δ')).aestronglyMeasurable
  have hsum : Integrable (fun x => |f x| ^ (2 - δ') + |f x| ^ (2 + δ')) volume := by
    refine hdom.mono' (hm1.add hm2) ?_
    filter_upwards with x
    have hnn1 : 0 ≤ |f x| ^ (2 - δ') := Real.rpow_nonneg (abs_nonneg _) _
    have hnn2 : 0 ≤ |f x| ^ (2 + δ') := Real.rpow_nonneg (abs_nonneg _) _
    rw [Real.norm_of_nonneg (add_nonneg hnn1 hnn2)]
    have h1 : |f x| ^ (2 - δ') ≤ |f x| ^ (2 - δ) + |f x| ^ (2 : ℝ) :=
      rpow_le_add_rpow (abs_nonneg _) (by linarith) (by linarith) (by linarith)
    have h2 : |f x| ^ (2 + δ') ≤ |f x| ^ (2 : ℝ) + |f x| ^ (2 + δ) :=
      rpow_le_add_rpow (abs_nonneg _) (by linarith) (by linarith) (by linarith)
    have hsq : |f x| ^ (2 : ℝ) = (f x) ^ 2 := by rw [Real.rpow_two, sq_abs]
    rw [hsq] at h1 h2
    linarith
  have hminus : Integrable (fun x => |f x| ^ (2 - δ')) volume := by
    refine hsum.mono' hm1 ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  exact ⟨hsum, hminus⟩

private lemma amp_log_expansion {f : X → ℝ} {δ' : ℝ} (hf : A f)
    (hδ'0 : 0 < δ') (hδ'half : δ' ≤ 1 / 2)
    (hpm : Integrable (fun x => |f x| ^ (2 - δ') + |f x| ^ (2 + δ')) volume) :
    ∃ K s₀ : ℝ, 0 < K ∧ 0 < s₀ ∧ ∀ s : ℝ, |s| ≤ s₀ →
      0 < (∫ x : X, |f x| ^ (2 + s)) ∧
      |Real.log (∫ x : X, |f x| ^ (2 + s)) - s ^ 2 / 2 * M f| ≤ K * |s| ^ 3 := by
  have hv : TF082.valid f := (A_iff_valid f).mp hf
  have hf2 : Integrable (fun x => (f x) ^ 2) volume := (TF082.valid.mem hv).integrable_sq
  have hflog : Integrable (fun x => (f x) ^ 2 * Real.log (f x)) volume := by
    have h := (TF082.ent_integral hv zero_lt_one).1
    simpa [TF082.ent] using h
  have hfM : Integrable (fun x => (f x * Real.log (f x)) ^ 2) volume := hf.2.2.2.2.2.2
  have hM_nn : 0 ≤ M f := integral_nonneg (fun x => sq_nonneg _)
  let K₁ : ℝ := (8 / δ' ^ 3) * ∫ x : X, (|f x| ^ (2 - δ') + |f x| ^ (2 + δ'))
  have hK₁_nn : 0 ≤ K₁ := by
    refine mul_nonneg (by positivity) (integral_nonneg fun x => ?_)
    exact add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hraw : ∀ s : ℝ, |s| ≤ δ' / 2 →
      |(∫ x : X, |f x| ^ (2 + s)) - (1 + s ^ 2 / 2 * M f)| ≤ K₁ * |s| ^ 3 := by
    intro s hs
    have h2s_pos : 0 < 2 + s := by
      have := (abs_le.mp hs).1
      linarith
    have hfs_int : Integrable (fun x => |f x| ^ (2 + s)) volume := by
      refine hpm.mono' (hf.1.norm.pow_const (2 + s)).aestronglyMeasurable ?_
      filter_upwards with x
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact rpow_le_add_rpow (abs_nonneg _)
        (by linarith [(abs_le.mp hs).1]) (by linarith [(abs_le.mp hs).2]) h2s_pos
    let P : X → ℝ := fun x =>
      (f x) ^ 2 + s * ((f x) ^ 2 * Real.log (f x)) + s ^ 2 / 2 * (f x * Real.log (f x)) ^ 2
    have hf12 : Integrable (fun x => (f x) ^ 2 + s * ((f x) ^ 2 * Real.log (f x))) volume :=
      hf2.add (hflog.const_mul s)
    have hP_int : Integrable P volume := hf12.add (hfM.const_mul (s ^ 2 / 2))
    have hP_val : ∫ x : X, P x = 1 + s ^ 2 / 2 * M f := by
      dsimp only [P]
      rw [integral_add hf12 (hfM.const_mul (s ^ 2 / 2)),
        integral_add hf2 (hflog.const_mul s), integral_const_mul, integral_const_mul]
      change area f + s * Ent f + s ^ 2 / 2 * M f = 1 + s ^ 2 / 2 * M f
      rw [hf.2.2.2.2.1, hf.2.2.2.2.2.1]
      ring
    have hdiff : (∫ x : X, |f x| ^ (2 + s)) - (1 + s ^ 2 / 2 * M f) =
        ∫ x : X, (|f x| ^ (2 + s) - P x) := by
      rw [← hP_val, ← integral_sub hfs_int hP_int]
    rw [hdiff]
    have hsub_int : Integrable (fun x => |f x| ^ (2 + s) - P x) volume := hfs_int.sub hP_int
    have hbound_int : Integrable
        (fun x => |s| ^ 3 * (8 / δ' ^ 3) * (|f x| ^ (2 - δ') + |f x| ^ (2 + δ'))) volume :=
      hpm.const_mul (|s| ^ 3 * (8 / δ' ^ 3))
    calc
      |∫ x : X, (|f x| ^ (2 + s) - P x)|
        = ‖∫ x : X, (|f x| ^ (2 + s) - P x)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x : X, ‖|f x| ^ (2 + s) - P x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x : X, |s| ^ 3 * (8 / δ' ^ 3) * (|f x| ^ (2 - δ') + |f x| ^ (2 + δ')) := by
          apply integral_mono_ae hsub_int.norm hbound_int
          filter_upwards [hf.2.1] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg hx]
          exact amp_pointwise_bound hδ'0 hδ'half hx hs
      _ = K₁ * |s| ^ 3 := by
          rw [integral_const_mul]
          dsimp only [K₁]
          ring
  let B₁ : ℝ := M f / 2 + K₁ * (δ' / 2) + 1
  have hB₁ : 0 < B₁ := by positivity
  let s₀ : ℝ := min (δ' / 2) (min 1 (1 / (2 * B₁)))
  have hs₀ : 0 < s₀ := lt_min (by positivity) (lt_min one_pos (by positivity))
  let K : ℝ := B₁ ^ 2 + K₁ + 1
  have hK : 0 < K := by positivity
  refine ⟨K, s₀, hK, hs₀, fun s hs => ?_⟩
  have hs_half : |s| ≤ δ' / 2 := hs.trans (min_le_left _ _)
  have hs_one : |s| ≤ 1 := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs_B : |s| ≤ 1 / (2 * B₁) := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  let y : ℝ := (∫ x : X, |f x| ^ (2 + s)) - 1
  have hy_err : |y - s ^ 2 / 2 * M f| ≤ K₁ * |s| ^ 3 := by
    simpa only [y, sub_add_eq_sub_sub] using hraw s hs_half
  have hsq_abs : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
  have hy_abs : |y| ≤ B₁ * s ^ 2 := by
    have htri : |y| ≤ |y - s ^ 2 / 2 * M f| + |s ^ 2 / 2 * M f| := by
      calc
        |y| = |(y - s ^ 2 / 2 * M f) + s ^ 2 / 2 * M f| := by ring_nf
        _ ≤ |y - s ^ 2 / 2 * M f| + |s ^ 2 / 2 * M f| := abs_add_le _ _
    have hterm2 : |s ^ 2 / 2 * M f| = M f / 2 * s ^ 2 := by
      rw [abs_of_nonneg (by positivity)]
      ring
    have hcube_le : K₁ * |s| ^ 3 ≤ K₁ * (δ' / 2) * s ^ 2 := by
      rw [hsq_abs]
      have hmul := mul_le_mul_of_nonneg_left hs_half (mul_nonneg hK₁_nn (sq_nonneg |s|))
      have h1 : K₁ * |s| ^ 3 = K₁ * |s| ^ 2 * |s| := by ring
      have h2 : K₁ * (δ' / 2) * |s| ^ 2 = K₁ * |s| ^ 2 * (δ' / 2) := by ring
      linarith only [hmul, h1, h2]
    have hB1_eq : B₁ * s ^ 2 = (M f / 2 + K₁ * (δ' / 2) + 1) * s ^ 2 := rfl
    nlinarith only [htri, hy_err, hterm2, hcube_le, hB1_eq, sq_nonneg s]
  have hsq_le_abs : s ^ 2 ≤ |s| := by
    rw [hsq_abs, sq]
    exact mul_le_of_le_one_left (abs_nonneg s) hs_one
  have hy_half : |y| ≤ 1 / 2 := by
    calc
      |y| ≤ B₁ * s ^ 2 := hy_abs
      _ ≤ B₁ * |s| := mul_le_mul_of_nonneg_left hsq_le_abs hB₁.le
      _ ≤ B₁ * (1 / (2 * B₁)) := mul_le_mul_of_nonneg_left hs_B hB₁.le
      _ = 1 / 2 := by field_simp [hB₁.ne']
  have hpos : 0 < ∫ x : X, |f x| ^ (2 + s) := by
    have := (abs_le.mp hy_half).1
    dsimp only [y] at this
    linarith
  have hlog : |Real.log (∫ x : X, |f x| ^ (2 + s)) - y| ≤ y ^ 2 := by
    have heq : 1 + y = ∫ x : X, |f x| ^ (2 + s) := by dsimp only [y]; ring
    rw [← heq]
    exact abs_log_one_add_sub_le hy_half
  have hysq : y ^ 2 ≤ B₁ ^ 2 * |s| ^ 3 := by
    have h1 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
    rw [h1]
    have h2 : |y| ^ 2 ≤ (B₁ * s ^ 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg y) hy_abs 2
    have h3 : (B₁ * s ^ 2) ^ 2 = B₁ ^ 2 * |s| * |s| ^ 3 := by
      rw [hsq_abs]
      ring
    rw [h3] at h2
    have h4 : B₁ ^ 2 * |s| * |s| ^ 3 ≤ B₁ ^ 2 * 1 * |s| ^ 3 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_left hs_one (sq_nonneg B₁)
    linarith
  refine ⟨hpos, ?_⟩
  calc
    |Real.log (∫ x : X, |f x| ^ (2 + s)) - s ^ 2 / 2 * M f|
      = |(Real.log (∫ x : X, |f x| ^ (2 + s)) - y) + (y - s ^ 2 / 2 * M f)| := by ring_nf
    _ ≤ |Real.log (∫ x : X, |f x| ^ (2 + s)) - y| + |y - s ^ 2 / 2 * M f| := abs_add_le _ _
    _ ≤ y ^ 2 + K₁ * |s| ^ 3 := add_le_add hlog hy_err
    _ ≤ B₁ ^ 2 * |s| ^ 3 + K₁ * |s| ^ 3 := add_le_add hysq le_rfl
    _ ≤ K * |s| ^ 3 := by
        dsimp only [K]
        nlinarith only [pow_nonneg (abs_nonneg s) 3]

private lemma A_finiteNearForm {f : X → ℝ} (hf : A f) :
    TfcTf000.CriticalProfile.FiniteNearForm f := by
  have hnr : Integrable (TF082.nr 1 f) volume :=
    TF082.H_int hf.1.aestronglyMeasurable hf.2.2.1
  have hneg : Integrable (fun z : X => TF082.nr 1 f (-z)) volume := hnr.comp_neg
  refine hneg.congr ?_
  filter_upwards [volume.ae_ne (0 : X)] with z hz
  have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have htr : TfcTf000.AlphaZero.translationError f z = TF082.inc f (-z) := by
    unfold TF082.inc
    have h := translationError_neg_eq f (-z)
    simpa only [neg_neg] using h
  unfold TfcTf000.CriticalProfile.nearIntegrand TfcTf000.AlphaZero.criticalNearKernel
    TF082.nr TF082.kernel
  rw [htr]
  by_cases h1 : ‖z‖ < 1
  · have hm : z ∈ Metric.ball (0 : X) 1 := by simpa [Metric.mem_ball, dist_zero_right] using h1
    simp [hm, hzp, h1]
  · have hm : z ∉ Metric.ball (0 : X) 1 := by simpa [Metric.mem_ball, dist_zero_right] using h1
    simp [hm, hzp, h1]

private lemma A_raw {f : X → ℝ} {δ' : ℝ} (hf : A f) (hδ'0 : 0 < δ') (hδ'half : δ' ≤ 1 / 2)
    (hm : Integrable (fun x => |f x| ^ (2 - δ')) volume) :
    Tf051Proof.Raw (2 / (2 - δ')) f := by
  have hm_pos : 0 < 2 - δ' := by linarith
  have h2p : 2 / (2 / (2 - δ')) = 2 - δ' := by field_simp [hm_pos.ne']
  have hl2 : MemLp f 2 (TfcTf000.lebesgue 3) := TF082.valid.mem ((A_iff_valid f).mp hf)
  have hlm : MemLp f (ENNReal.ofReal (2 / (2 / (2 - δ')))) (TfcTf000.lebesgue 3) := by
    rw [h2p]
    apply (integrable_norm_rpow_iff hf.1.aestronglyMeasurable
      (ENNReal.ofReal_pos.mpr hm_pos).ne' ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal hm_pos.le]
    simpa only [Real.norm_eq_abs] using hm
  have hsq : 0 < TfcTf000.massL2 f := by
    have harea : TfcTf000.massL2 f = area f := by
      unfold TfcTf000.massL2 TfcTf000.lebesgue area
      congr 1
      funext x
      rw [sq_abs]
    rw [harea, hf.2.2.2.2.1]
    exact one_pos
  have hmp : 0 < TfcTf000.localLq (2 / (2 / (2 - δ'))) f :=
    Tf051Proof.power_pos (by rw [h2p]; exact hm_pos) hlm hsq
  exact ⟨hf.2.1, hlm, hl2, hmp, hsq, A_finiteNearForm hf⟩

private lemma rieszMult_raw {p α : ℝ} (hp : 1 < p) {f : X → ℝ} (hf : Tf051Proof.Raw p f)
    (hα : 0 < α) (hαmax : α < min (3 : ℝ) (3 * (p - 1))) :
    Integrable (fun ξ => ‖ξ‖ ^ (-α) * ‖Dot051Fourier.U 3 f ξ‖ ^ 2) volume ∧
      Tf051Proof.intK α f = ∫ ξ, ‖ξ‖ ^ (-α) * ‖Dot051Fourier.U 3 f ξ‖ ^ 2 := by
  have hα3 : α < (3 : ℝ) := hαmax.trans_le (min_le_left _ _)
  have hαp : α < 3 * (p - 1) := hαmax.trans_le (min_le_right _ _)
  have hp0 : 0 < p := by linarith
  have hPar : (TfcTf000.AlphaZero.zeroParameters 3 p (2 * p) α).IsAdmissible := by
    change 1 ≤ 3 ∧ 0 < α ∧ α < (3 : ℝ) ∧
      ((3 : ℝ) + α) / (3 : ℝ) < p ∧ 2 * (3 : ℝ) * p / ((3 : ℝ) + α) < 2 * p
    refine ⟨by decide, hα, hα3, ?_, ?_⟩
    · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]
      linarith
    · rw [div_lt_iff₀ (by linarith : (0 : ℝ) < 3 + α)]
      nlinarith [mul_pos hp0 hα]
  have hPair := TfcTf000.CriticalProfile.partial_density_riesz_pair_integrable
    hPar hf.nn hf.lm hf.l2
  have hInt := TfcTf000.AlphaZero.weighted_correlation_integrable hPair
  have hI : Tf051Proof.intK α f =
      ∫ z : Dot051Fourier.Space 3, TfcTf000.rieszKernel 3 α z *
        TfcTf000.AlphaZero.correlation (N := 3) f z := by
    rw [Tf051Proof.intK_pair hPar hf.nn hf.lm hf.l2]
    exact TfcTf000.AlphaZero.pairEnergy_eq_correlation hPair
  have hnon (z : Dot051Fourier.Space 3) :
      0 ≤ TfcTf000.rieszKernel 3 α z * TfcTf000.AlphaZero.correlation (N := 3) f z :=
    mul_nonneg (TfcTf000.rieszKernel_nonneg hα (by exact_mod_cast hα3) z)
      (TfcTf000.AlphaZero.correlation_nonneg hf.nn z)
  have hC : 0 ≤ Tf051Proof.intK α f := hI.symm ▸ integral_nonneg hnon
  have hM := Dot051Fourier.spatial_mix (by decide : 1 ≤ 3) hα (by exact_mod_cast hα3)
    f hf.l2 hf.nn
  have hE : (∫⁻ a : ℝ in Ioi 0,
      ENNReal.ofReal (Dot051Fourier.spectralWeight α a) *
        ENNReal.ofReal (∫ z : Dot051Fourier.Space 3, Dot051Fourier.gaussian 3 a z *
          TfcTf000.AlphaZero.correlation (N := 3) f z)) =
      ENNReal.ofReal (Tf051Proof.intK α f) := by
    rw [← hM, hI]
    exact (ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hnon)).symm
  exact Dot051Fourier.spectral_of_mix (by decide : 1 ≤ 3) hα f hf.l2 hC hE

private lemma fourier_representations {f : X → ℝ} {δ' : ℝ} (hf : A f)
    (hδ'0 : 0 < δ') (hδ'half : δ' ≤ 1 / 2)
    (hm : Integrable (fun x => |f x| ^ (2 - δ')) volume) :
    Integrable (fun ξ => ‖ft f ξ‖ ^ 2) volume ∧
      (∫ ξ : X, ‖ft f ξ‖ ^ 2) = 1 ∧
      Integrable (fun ξ => Real.log ‖ξ‖ * ‖ft f ξ‖ ^ 2) volume ∧
      J f = (∫ ξ : X, -Real.log ‖ξ‖ * ‖ft f ξ‖ ^ 2) ∧
      ∀ α : ℝ, 0 < α → α ≤ δ' →
        Integrable (fun ξ => ‖ξ‖ ^ (-α) * ‖ft f ξ‖ ^ 2) volume ∧
        interact α f = ∫ ξ : X, ‖ξ‖ ^ (-α) * ‖ft f ξ‖ ^ 2 := by
  let p : ℝ := 2 / (2 - δ')
  have hm_pos : 0 < 2 - δ' := by linarith
  have hp : 1 < p := by
    dsimp only [p]
    rw [one_lt_div hm_pos]
    linarith
  have hδ'_lt : δ' < min (3 : ℝ) (3 * (p - 1)) := by
    refine lt_min (by linarith) ?_
    have hp1 : p - 1 = δ' / (2 - δ') := by
      dsimp only [p]
      field_simp [hm_pos.ne']
      ring
    rw [hp1, mul_div_assoc', lt_div_iff₀ hm_pos]
    nlinarith
  have hraw : Tf051Proof.Raw p f := A_raw hf hδ'0 hδ'half hm
  have hU_int : Integrable (fun ξ => ‖Dot051Fourier.U 3 f ξ‖ ^ 2) volume :=
    Dot051Fourier.U_sq_integrable 3 f
  have hmass_eq : TfcTf000.massL2 f = 1 := by
    have harea : TfcTf000.massL2 f = area f := by
      unfold TfcTf000.massL2 TfcTf000.lebesgue area
      congr 1
      funext x
      rw [sq_abs]
    rw [harea, hf.2.2.2.2.1]
  have hU_mass : (∫ ξ : X, ‖Dot051Fourier.U 3 f ξ‖ ^ 2) = 1 := by
    rw [Dot051Fourier.U_mass hraw.l2, hmass_eq]
  have hmult : ∀ α : ℝ, 0 < α → α ≤ δ' →
      Integrable (fun ξ => ‖ξ‖ ^ (-α) * ‖Dot051Fourier.U 3 f ξ‖ ^ 2) volume ∧
      Tf051Proof.intK α f = ∫ ξ : X, ‖ξ‖ ^ (-α) * ‖Dot051Fourier.U 3 f ξ‖ ^ 2 :=
    fun α hα hαδ => rieszMult_raw hp hraw hα (hαδ.trans_lt hδ'_lt)
  let a : ℕ → ℝ := fun j => (1 / ((j : ℝ) + 1)) * δ'
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [a, zero_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const δ'
  have ha_pos (j : ℕ) : 0 < a j := by dsimp only [a]; positivity
  have ha_le (j : ℕ) : a j ≤ δ' := by
    dsimp only [a]
    refine mul_le_of_le_one_left hδ'0.le ?_
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hlim := hraw.int_limit (by decide : 1 ≤ 3) hp ha ha_pos
  have heq_seq : (fun j => ∫ ξ : X, Dot051Fourier.diffWeight ‖ξ‖ (a j) *
        ‖Dot051Fourier.U 3 f ξ‖ ^ 2) =
      (fun j => (Tf051Proof.intK (a j) f - TfcTf000.massL2 f) / a j) := by
    funext j
    obtain ⟨hi, hq⟩ := hmult (a j) (ha_pos j) (ha_le j)
    rw [Dot051Fourier.diffWeight_integral_eq (r := fun ξ : X => ‖ξ‖) hU_int hi,
      Dot051Fourier.U_mass hraw.l2, hq]
  have hr : ∀ᵐ ξ : X ∂volume, 0 < ‖ξ‖ :=
    (volume.ae_ne (0 : X)).mono fun _ h => norm_pos_iff.mpr h
  have hbridge := (Dot051Fourier.diffWeight_integral_iff
    (L := TfcTf000.AlphaZero.criticalForm f)
    measurable_norm.aemeasurable hr (.of_forall fun _ => sq_nonneg _)
    hU_int hδ'0 (hmult δ' hδ'0 le_rfl).1 ha (.of_forall ha_pos)).mp
    (by rwa [heq_seq])
  rw [ft_eq_U f]
  refine ⟨hU_int, hU_mass, hbridge.1, ?_, fun α hα hαδ => ?_⟩
  · rw [J_eq_criticalForm hf]
    exact hbridge.2
  · rw [interact_eq_intK α f]
    exact hmult α hα hαδ

private lemma fourier_weight_shrink {f : X → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hint : Integrable (fun ξ : X => (if ‖ξ‖ < 1 then ‖ξ‖ ^ (-δ) else 1) *
      (1 + (Real.log ‖ξ‖) ^ 2) * ‖ft f ξ‖ ^ 2) volume) :
    let δ' := min δ (1 / 2)
    Integrable (fun ξ : X => (if ‖ξ‖ < 1 then ‖ξ‖ ^ (-δ') else 1) *
      (1 + (Real.log ‖ξ‖) ^ 2) * ‖ft f ξ‖ ^ 2) volume := by
  intro δ'
  have hδ'0 : 0 < δ' := lt_min hδ (by norm_num)
  have hδ'le : δ' ≤ δ := min_le_left _ _
  have hmU : Measurable (ft f) := by
    rw [ft_eq_U f]
    exact Dot051Fourier.U_measurable 3 f
  have hm_w : Measurable (fun ξ : X => if ‖ξ‖ < 1 then ‖ξ‖ ^ (-δ') else 1) :=
    Measurable.ite (measurableSet_lt measurable_norm measurable_const)
      (measurable_norm.pow_const (-δ')) measurable_const
  have hm_log : Measurable (fun ξ : X => 1 + (Real.log ‖ξ‖) ^ 2) :=
    measurable_const.add ((Real.measurable_log.comp measurable_norm).pow_const 2)
  have hm_all : AEStronglyMeasurable
      (fun ξ : X => (if ‖ξ‖ < 1 then ‖ξ‖ ^ (-δ') else 1) *
        (1 + (Real.log ‖ξ‖) ^ 2) * ‖ft f ξ‖ ^ 2) volume :=
    ((hm_w.mul hm_log).mul (hmU.norm.pow_const 2)).aestronglyMeasurable
  refine hint.mono' hm_all ?_
  filter_upwards with ξ
  have hw_nn : 0 ≤ (if ‖ξ‖ < 1 then ‖ξ‖ ^ (-δ') else 1) := by
    split_ifs
    · exact Real.rpow_nonneg (norm_nonneg ξ) _
    · exact zero_le_one
  have hw_le : (if ‖ξ‖ < 1 then ‖ξ‖ ^ (-δ') else 1) ≤ (if ‖ξ‖ < 1 then ‖ξ‖ ^ (-δ) else 1) := by
    by_cases h1 : ‖ξ‖ < 1
    · simp only [h1, ite_true]
      rcases (norm_nonneg ξ).eq_or_lt with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
      · exact Real.rpow_le_rpow_of_exponent_ge hpos h1.le (by linarith)
    · simp only [h1, ite_false, le_rfl]
  have hpos_rest : 0 ≤ (1 + (Real.log ‖ξ‖) ^ 2) * ‖ft f ξ‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_right hw_le hpos_rest

private lemma interact_log_expansion {f : X → ℝ} {δ' : ℝ} (hf : A f)
    (hδ'0 : 0 < δ') (hδ'half : δ' ≤ 1 / 2)
    (hm : Integrable (fun x => |f x| ^ (2 - δ')) volume)
    (hWF : Integrable (fun ξ : X => (if ‖ξ‖ < 1 then ‖ξ‖ ^ (-δ') else 1) *
      (1 + (Real.log ‖ξ‖) ^ 2) * ‖ft f ξ‖ ^ 2) volume) :
    ∃ K α₀ : ℝ, 0 < K ∧ 0 < α₀ ∧ ∀ α : ℝ, 0 < α → α ≤ α₀ →
      0 < interact α f ∧ |Real.log (interact α f) - α * J f| ≤ K * α ^ 2 := by
  obtain ⟨hU_int, hU_mass, hlog_int, hJ_eq, hmult⟩ :=
    fourier_representations hf hδ'0 hδ'half hm
  let W : X → ℝ := fun ξ => (if ‖ξ‖ < 1 then ‖ξ‖ ^ (-δ') else 1) *
    (1 + (Real.log ‖ξ‖) ^ 2) * ‖ft f ξ‖ ^ 2
  let K₃ : ℝ := ∫ ξ : X, W ξ
  have hK₃_nn : 0 ≤ K₃ := by
    refine integral_nonneg fun ξ => ?_
    have hw : 0 ≤ (if ‖ξ‖ < 1 then ‖ξ‖ ^ (-δ') else 1) := by
      split_ifs
      · exact Real.rpow_nonneg (norm_nonneg ξ) _
      · exact zero_le_one
    positivity
  have hraw : ∀ α : ℝ, 0 < α → α ≤ δ' →
      |interact α f - (1 + α * J f)| ≤ K₃ * α ^ 2 := by
    intro α hα hαδ
    obtain ⟨hα_int, hα_eq⟩ := hmult α hα hαδ
    have hneglog_int : Integrable (fun ξ => -Real.log ‖ξ‖ * ‖ft f ξ‖ ^ 2) volume := by
      have hneg : Integrable (fun ξ => -(Real.log ‖ξ‖ * ‖ft f ξ‖ ^ 2)) volume := hlog_int.neg
      exact hneg.congr (.of_forall fun ξ => by ring)
    have hlin_int : Integrable
        (fun ξ => ‖ft f ξ‖ ^ 2 + α * (-Real.log ‖ξ‖ * ‖ft f ξ‖ ^ 2)) volume :=
      hU_int.add (hneglog_int.const_mul α)
    have hlin_val : (∫ ξ : X, (‖ft f ξ‖ ^ 2 + α * (-Real.log ‖ξ‖ * ‖ft f ξ‖ ^ 2))) =
        1 + α * J f := by
      rw [integral_add hU_int (hneglog_int.const_mul α), integral_const_mul, hU_mass, ← hJ_eq]
    have hdiff : interact α f - (1 + α * J f) =
        ∫ ξ : X, (‖ξ‖ ^ (-α) * ‖ft f ξ‖ ^ 2 -
          (‖ft f ξ‖ ^ 2 + α * (-Real.log ‖ξ‖ * ‖ft f ξ‖ ^ 2))) := by
      rw [hα_eq, ← hlin_val, ← integral_sub hα_int hlin_int]
    rw [hdiff]
    have hsub_int : Integrable
        (fun ξ => ‖ξ‖ ^ (-α) * ‖ft f ξ‖ ^ 2 -
          (‖ft f ξ‖ ^ 2 + α * (-Real.log ‖ξ‖ * ‖ft f ξ‖ ^ 2))) volume :=
      hα_int.sub hlin_int
    calc
      |∫ ξ : X, (‖ξ‖ ^ (-α) * ‖ft f ξ‖ ^ 2 -
            (‖ft f ξ‖ ^ 2 + α * (-Real.log ‖ξ‖ * ‖ft f ξ‖ ^ 2)))|
        = ‖∫ ξ : X, (‖ξ‖ ^ (-α) * ‖ft f ξ‖ ^ 2 -
            (‖ft f ξ‖ ^ 2 + α * (-Real.log ‖ξ‖ * ‖ft f ξ‖ ^ 2)))‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ξ : X, ‖‖ξ‖ ^ (-α) * ‖ft f ξ‖ ^ 2 -
            (‖ft f ξ‖ ^ 2 + α * (-Real.log ‖ξ‖ * ‖ft f ξ‖ ^ 2))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ : X, α ^ 2 * W ξ := by
          apply integral_mono_ae hsub_int.norm (hWF.const_mul (α ^ 2))
          filter_upwards [volume.ae_ne (0 : X)] with ξ hξ
          have hrew : ‖ξ‖ ^ (-α) * ‖ft f ξ‖ ^ 2 -
              (‖ft f ξ‖ ^ 2 + α * (-Real.log ‖ξ‖ * ‖ft f ξ‖ ^ 2)) =
              (‖ξ‖ ^ (-α) - (1 - α * Real.log ‖ξ‖)) * ‖ft f ξ‖ ^ 2 := by ring
          rw [Real.norm_eq_abs, hrew, abs_mul, abs_of_nonneg (sq_nonneg ‖ft f ξ‖)]
          have hpt := fourier_pointwise_bound hα hαδ (norm_pos_iff.mpr hξ)
          calc
            |‖ξ‖ ^ (-α) - (1 - α * Real.log ‖ξ‖)| * ‖ft f ξ‖ ^ 2
              ≤ (α ^ 2 * (if ‖ξ‖ < 1 then ‖ξ‖ ^ (-δ') else 1) * (1 + (Real.log ‖ξ‖) ^ 2)) *
                  ‖ft f ξ‖ ^ 2 := mul_le_mul_of_nonneg_right hpt (sq_nonneg _)
            _ = α ^ 2 * W ξ := by dsimp only [W]; ring
      _ = K₃ * α ^ 2 := by
          rw [integral_const_mul]
          dsimp only [K₃]
          ring
  let B₂ : ℝ := |J f| + K₃ * δ' + 1
  have hB₂ : 0 < B₂ := by positivity
  let α₀ : ℝ := min δ' (1 / (2 * B₂))
  have hα₀ : 0 < α₀ := lt_min hδ'0 (by positivity)
  let K : ℝ := B₂ ^ 2 + K₃ + 1
  have hK : 0 < K := by positivity
  refine ⟨K, α₀, hK, hα₀, fun α hα hαle => ?_⟩
  have hαδ : α ≤ δ' := hαle.trans (min_le_left _ _)
  have hαB : α ≤ 1 / (2 * B₂) := hαle.trans (min_le_right _ _)
  let z : ℝ := interact α f - 1
  have hz_err : |z - α * J f| ≤ K₃ * α ^ 2 := by
    simpa only [z, sub_add_eq_sub_sub] using hraw α hα hαδ
  have hz_abs : |z| ≤ B₂ * α := by
    have htri : |z| ≤ |z - α * J f| + |α * J f| := by
      calc
        |z| = |(z - α * J f) + α * J f| := by ring_nf
        _ ≤ |z - α * J f| + |α * J f| := abs_add_le _ _
    have h2 : |α * J f| = |J f| * α := by
      rw [abs_mul, abs_of_pos hα, mul_comm]
    have h3 : K₃ * α ^ 2 ≤ K₃ * δ' * α := by
      have := mul_le_mul_of_nonneg_left hαδ (mul_nonneg hK₃_nn hα.le)
      linarith only [this]
    have hB2_eq : B₂ * α = (|J f| + K₃ * δ' + 1) * α := rfl
    nlinarith only [htri, hz_err, h2, h3, hB2_eq, hα]
  have hz_half : |z| ≤ 1 / 2 := by
    calc
      |z| ≤ B₂ * α := hz_abs
      _ ≤ B₂ * (1 / (2 * B₂)) := mul_le_mul_of_nonneg_left hαB hB₂.le
      _ = 1 / 2 := by field_simp [hB₂.ne']
  have hpos : 0 < interact α f := by
    have := (abs_le.mp hz_half).1
    dsimp only [z] at this
    linarith
  have hlog : |Real.log (interact α f) - z| ≤ z ^ 2 := by
    have heq : 1 + z = interact α f := by dsimp only [z]; ring
    rw [← heq]
    exact abs_log_one_add_sub_le hz_half
  have hzsq : z ^ 2 ≤ B₂ ^ 2 * α ^ 2 := by
    rw [← sq_abs z]
    have := pow_le_pow_left₀ (abs_nonneg z) hz_abs 2
    linarith
  refine ⟨hpos, ?_⟩
  calc
    |Real.log (interact α f) - α * J f|
      = |(Real.log (interact α f) - z) + (z - α * J f)| := by ring_nf
    _ ≤ |Real.log (interact α f) - z| + |z - α * J f| := abs_add_le _ _
    _ ≤ z ^ 2 + K₃ * α ^ 2 := add_le_add hlog hz_err
    _ ≤ B₂ ^ 2 * α ^ 2 + K₃ * α ^ 2 := add_le_add hzsq le_rfl
    _ ≤ K * α ^ 2 := by
        dsimp only [K]
        nlinarith [sq_nonneg α]

theorem conjunct2 :
    ∀ (t : ℝ) (f : X → ℝ), 0 < t → A f →
      (∃ δ : ℝ, 0 < δ ∧ δ < 3 ∧
        MeasureTheory.Integrable (fun x => |f x|^(2-δ) + |f x|^(2+δ)) MeasureTheory.volume ∧
        MeasureTheory.Integrable (fun ξ => (if ‖ξ‖ < 1 then ‖ξ‖^(-δ) else 1) *
          (1 + (Real.log ‖ξ‖)^2) * ‖ft f ξ‖^2) MeasureTheory.volume) →
      ∃ C e₀ : ℝ, 0 < C ∧ 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e < e₀ →
        |Real.log (quotient e t f) / e^2 - F t f| ≤ C * e := by
  intro t f ht hf hreg
  rcases hreg with ⟨δ, hδ0, _hδ3, hint_amp, hint_ft⟩
  let δ' : ℝ := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ0 (by norm_num)
  have hδ'half : δ' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨hpm, hminus⟩ := amp_integrable_shrink hf hδ0 hint_amp
  have hWF := fourier_weight_shrink hδ0 hint_ft
  obtain ⟨K₂, s₀, hK₂, hs₀, hamp⟩ := amp_log_expansion hf hδ'0 hδ'half hpm
  obtain ⟨K₄, α₀, hK₄, hα₀, hint⟩ := interact_log_expansion hf hδ'0 hδ'half hminus hWF
  have hM_nn : 0 ≤ M f := integral_nonneg (fun x => sq_nonneg _)
  let e₀ : ℝ := min 1 (min α₀ (min s₀ (s₀ / t)))
  have he₀ : 0 < e₀ := lt_min one_pos (lt_min hα₀ (lt_min hs₀ (div_pos hs₀ ht)))
  let C : ℝ := K₄ + 2 * K₂ + 2 * K₂ * t ^ 3 + M f / 2 + t ^ 2 * M f / 2 + 1
  have hC : 0 < C := by positivity
  refine ⟨C, e₀, hC, he₀, fun e he he₀_lt => ?_⟩
  have he1 : e < 1 := he₀_lt.trans_le (min_le_left _ _)
  have heα : e < α₀ := he₀_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hes : e < s₀ :=
    he₀_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hest : e < s₀ / t :=
    he₀_lt.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have he2_pos : 0 < e ^ 2 := sq_pos_of_pos he
  have he2_le : e ^ 2 ≤ α₀ := by
    calc
      e ^ 2 = e * e := sq e
      _ ≤ 1 * α₀ := mul_le_mul he1.le heα.le he.le zero_le_one
      _ = α₀ := one_mul _
  obtain ⟨hI_pos, hI_err⟩ := hint (e ^ 2) he2_pos he2_le
  have hne_le : |-e| ≤ s₀ := by
    rw [abs_neg, abs_of_pos he]
    exact hes.le
  obtain ⟨hIa_pos, hIa_err⟩ := hamp (-e) hne_le
  have hte_le : |t * e| ≤ s₀ := by
    rw [abs_of_pos (mul_pos ht he)]
    have := (lt_div_iff₀ ht).mp hest
    linarith only [this]
  obtain ⟨hIb_pos, hIb_err⟩ := hamp (t * e) hte_le
  have hIa_eq : (∫ x : X, |f x| ^ (2 - e)) = ∫ x : X, |f x| ^ (2 + -e) := by
    simp only [sub_eq_add_neg]
  rw [← hIa_eq] at hIa_pos hIa_err
  have hlog_q : Real.log (quotient e t f) =
      Real.log (interact (e ^ 2) f) - ea e t * Real.log (∫ x : X, |f x| ^ (2 - e)) -
        eb e t * Real.log (∫ x : X, |f x| ^ (2 + t * e)) := by
    unfold quotient
    have hpa : 0 < (∫ x : X, |f x| ^ (2 - e)) ^ ea e t := Real.rpow_pos_of_pos hIa_pos _
    have hpb : 0 < (∫ x : X, |f x| ^ (2 + t * e)) ^ eb e t := Real.rpow_pos_of_pos hIb_pos _
    rw [Real.log_div hI_pos.ne' (mul_pos hpa hpb).ne',
      Real.log_mul hpa.ne' hpb.ne', Real.log_rpow hIa_pos, Real.log_rpow hIb_pos]
    ring
  let Rint : ℝ := Real.log (interact (e ^ 2) f) - e ^ 2 * J f
  let Ra : ℝ := Real.log (∫ x : X, |f x| ^ (2 - e)) - e ^ 2 / 2 * M f
  let Rb : ℝ := Real.log (∫ x : X, |f x| ^ (2 + t * e)) - (t * e) ^ 2 / 2 * M f
  let da : ℝ := (2 * e + t * e ^ 2) / (3 * (1 + t))
  let db : ℝ := (-2 * e + e ^ 2) / (3 * (1 + t))
  have h1t : 0 < 1 + t := by linarith only [ht]
  have hdecomp : Real.log (quotient e t f) / e ^ 2 - F t f =
      Rint / e ^ 2 - ea e t * (Ra / e ^ 2) - eb e t * (Rb / e ^ 2) -
        da * (M f / 2) - db * (t ^ 2 * M f / 2) := by
    rw [hlog_q]
    dsimp only [Rint, Ra, Rb, da, db, F, ea, eb]
    field_simp [he.ne', h1t.ne']
    ring
  rw [hdecomp]
  have hRint_b : |Rint / e ^ 2| ≤ K₄ * e := by
    rw [abs_div, abs_of_pos he2_pos, div_le_iff₀ he2_pos]
    calc
      |Rint| ≤ K₄ * (e ^ 2) ^ 2 := hI_err
      _ = (K₄ * e * e ^ 2) * e := by ring
      _ ≤ (K₄ * e * e ^ 2) * 1 := mul_le_mul_of_nonneg_left he1.le (by positivity)
      _ = K₄ * e * e ^ 2 := mul_one _
  have hea_b : |ea e t| ≤ 2 := by
    unfold ea
    have hnonneg : 0 ≤ t / (1 + t) + 2 * e / (3 * (1 + t)) + t * e ^ 2 / (3 * (1 + t)) := by
      positivity
    rw [abs_of_nonneg hnonneg]
    have h1 : t / (1 + t) ≤ 1 := (div_le_one h1t).mpr (by linarith only)
    have h2 : 2 * e / (3 * (1 + t)) ≤ 2 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      nlinarith only [he1, ht]
    have h3 : t * e ^ 2 / (3 * (1 + t)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
      have he2_le1 : e ^ 2 ≤ 1 := by nlinarith only [he, he1]
      nlinarith only [he2_le1, ht]
    linarith only [h1, h2, h3]
  have heb_b : |eb e t| ≤ 2 := by
    unfold eb
    have hrew : 1 / (1 + t) - 2 * e / (3 * (1 + t)) + e ^ 2 / (3 * (1 + t)) =
        (3 - 2 * e + e ^ 2) / (3 * (1 + t)) := by
      field_simp [h1t.ne']
    rw [hrew, abs_div, abs_of_pos (show 0 < 3 * (1 + t) by positivity)]
    have hnum_pos : 0 ≤ 3 - 2 * e + e ^ 2 := by nlinarith only [he1, sq_nonneg e]
    rw [abs_of_nonneg hnum_pos, div_le_iff₀ (by positivity)]
    nlinarith only [he, he1, ht]
  have hRa_b : |Ra / e ^ 2| ≤ K₂ * e := by
    rw [abs_div, abs_of_pos he2_pos, div_le_iff₀ he2_pos]
    have h1 : |Ra| ≤ K₂ * e ^ 3 := by
      simpa only [Ra, neg_sq, abs_neg, abs_of_pos he] using hIa_err
    have h2 : K₂ * e ^ 3 = K₂ * e * e ^ 2 := by ring
    linarith only [h1, h2]
  have hRb_b : |Rb / e ^ 2| ≤ K₂ * t ^ 3 * e := by
    rw [abs_div, abs_of_pos he2_pos, div_le_iff₀ he2_pos]
    have h1 : |Rb| ≤ K₂ * (t * e) ^ 3 := by
      simpa only [Rb, abs_of_pos (mul_pos ht he)] using hIb_err
    have h2 : K₂ * (t * e) ^ 3 = K₂ * t ^ 3 * e * e ^ 2 := by ring
    linarith only [h1, h2]
  have hda_b : |da| ≤ e := by
    dsimp only [da]
    rw [abs_div, abs_of_pos (show 0 < 3 * (1 + t) by positivity),
      abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
    have hte2 : t * e ^ 2 ≤ t * e := by
      have : e ^ 2 ≤ e := by nlinarith only [he, he1]
      exact mul_le_mul_of_nonneg_left this ht.le
    nlinarith only [hte2, he, ht]
  have hdb_b : |db| ≤ e := by
    dsimp only [db]
    rw [abs_div, abs_of_pos (show 0 < 3 * (1 + t) by positivity)]
    have hneg : -2 * e + e ^ 2 ≤ 0 := by nlinarith only [he, he1]
    rw [abs_of_nonpos hneg, div_le_iff₀ (by positivity)]
    nlinarith only [he, ht, sq_nonneg e]
  have ht1 : |ea e t * (Ra / e ^ 2)| ≤ 2 * K₂ * e := by
    rw [abs_mul]
    calc
      |ea e t| * |Ra / e ^ 2| ≤ 2 * (K₂ * e) :=
        mul_le_mul hea_b hRa_b (abs_nonneg _) (by norm_num)
      _ = 2 * K₂ * e := by ring
  have ht2 : |eb e t * (Rb / e ^ 2)| ≤ 2 * K₂ * t ^ 3 * e := by
    rw [abs_mul]
    calc
      |eb e t| * |Rb / e ^ 2| ≤ 2 * (K₂ * t ^ 3 * e) :=
        mul_le_mul heb_b hRb_b (abs_nonneg _) (by norm_num)
      _ = 2 * K₂ * t ^ 3 * e := by ring
  have ht3 : |da * (M f / 2)| ≤ M f / 2 * e := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ M f / 2 by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hda_b (show 0 ≤ M f / 2 by positivity)
    linarith only [hmul]
  have ht4 : |db * (t ^ 2 * M f / 2)| ≤ t ^ 2 * M f / 2 * e := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ t ^ 2 * M f / 2 by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hdb_b (show 0 ≤ t ^ 2 * M f / 2 by positivity)
    linarith only [hmul]
  have htri : |Rint / e ^ 2 - ea e t * (Ra / e ^ 2) - eb e t * (Rb / e ^ 2) -
      da * (M f / 2) - db * (t ^ 2 * M f / 2)| ≤
      |Rint / e ^ 2| + |ea e t * (Ra / e ^ 2)| + |eb e t * (Rb / e ^ 2)| +
        |da * (M f / 2)| + |db * (t ^ 2 * M f / 2)| := by
    have h1 := abs_sub (Rint / e ^ 2 - ea e t * (Ra / e ^ 2) - eb e t * (Rb / e ^ 2) -
      da * (M f / 2)) (db * (t ^ 2 * M f / 2))
    have h2 := abs_sub (Rint / e ^ 2 - ea e t * (Ra / e ^ 2) - eb e t * (Rb / e ^ 2))
      (da * (M f / 2))
    have h3 := abs_sub (Rint / e ^ 2 - ea e t * (Ra / e ^ 2)) (eb e t * (Rb / e ^ 2))
    have h4 := abs_sub (Rint / e ^ 2) (ea e t * (Ra / e ^ 2))
    linarith only [h1, h2, h3, h4]
  have hC_eq : C * e =
      K₄ * e + 2 * K₂ * e + 2 * K₂ * t ^ 3 * e + M f / 2 * e + t ^ 2 * M f / 2 * e + e := by
    dsimp only [C]
    ring
  linarith only [htri, hRint_b, ht1, ht2, ht3, ht4, hC_eq, he]

end TF084

end
