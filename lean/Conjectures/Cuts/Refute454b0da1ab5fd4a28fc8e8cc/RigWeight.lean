import Conjectures.Cuts.Refute454b0da1ab5fd4a28fc8e8cc.RigQuad

namespace TFI.Rig
open Finset
variable {q : ℕ} [Fact q.Prime] {a : ZMod q} {t r : ℝ} {g : ZMod q → ℝ}

private theorem sum_Y_delta (a b : ZMod q) :
    (∑ h, Y a h * δ b h) = Y a b := by
  simp [δ, mul_ite]

private theorem sum_Y_L (h8 : q % 8 = 3) (hasq : χ a = 1) (hs : supp g) :
    (∑ h, Y a h * L g h) = 2 * (q:ℝ) * g a := by
  calc
    _ = ∑ z, g z * ∑ h, Y a h * Y z h := by
      simp only [L, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun z _ => sum_congr rfl fun h _ => by ring
    _ = ∑ z, if a = z then 2 * (q:ℝ) * g z else 0 := by
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : χ z = 1
      · rw [Y_orth h8 hasq hz]
        split <;> ring
      · simp [hs z hz]
    _ = _ := by simp

private theorem sum_Y_spike (h8 : q % 8 = 3) (ha : a ≠ 0)
    (hasq : χ a = 1) (t : ℝ) :
    (∑ h, Y a h * spike a t h) = -8 * t := by
  have he (h : ZMod q) :
      Y a h * spike a t h = -2*t * (Y a h * δ 0 h) +
        2*t * (Y a h * δ a h) + 2*t * (Y a h * δ (-a) h) := by
    by_cases hh : h = 0
    · subst h
      simp [spike, δ, ha, Ne.symm ha, mul_comm]
    · simp only [spike, δ, ite_eq_right hh]
      ring
  have hy : Y a a = -1 := by
    rw [Y, ← two_mul, χ_mul, χ_two h8, hasq, sub_self, χ_zero]
    norm_num
  have hm : Y a (-a) = Y a a := by simp [Y, sub_neg_eq_add, add_comm]
  have h0 : Y a 0 = 2 := by simp [Y, hasq]; norm_num
  simp only [he, sum_add_distrib, ← mul_sum, sum_Y_delta, hm, hy, h0]
  ring

private theorem sum_Y_shift (h : Normal a t r g) :
    (∑ x, Y a x * (g (a+x) + g (a-x))) =
      2 * (-t + ∑ z, g z * χ (2*a-z)) := by
  let F (z : ZMod q) := g z + g z * χ (2*a-z)
  have hχ (z : ZMod q) : g z * χ z = g z := by
    by_cases hz : χ z = 1
    · rw [hz, mul_one]
    · rw [h.support z hz, zero_mul]
  have hp : (∑ x, Y a x * g (a+x)) = ∑ z, F z := by
    refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun x => ?_
    change Y a x * g (a+x) = g (a+x) + g (a+x) * χ (2*a-(a+x))
    rw [show 2*a-(a+x) = a-x by ring, Y, add_mul, mul_comm (χ (a+x)), hχ, mul_comm (χ (a-x))]
  have hm : (∑ x, Y a x * g (a-x)) = ∑ z, F z := by
    refine Fintype.sum_equiv (Equiv.subLeft a) _ _ fun x => ?_
    change Y a x * g (a-x) = g (a-x) + g (a-x) * χ (2*a-(a-x))
    rw [show 2*a-(a-x) = a+x by ring, Y, add_mul, mul_comm (χ (a-x)), hχ, mul_comm (χ (a+x)), add_comm]
  simp only [mul_add, sum_add_distrib, hp, hm, F, h.mass, two_mul]
  ring

private theorem sum_Y_symm (a : ZMod q) (g : ZMod q → ℝ) :
    (∑ x, Y a x * (g x + g (-x))) = 2 * ∑ z, g z * Y a z := by
  have hm : (∑ x, Y a x * g (-x)) = ∑ x, Y a x * g x := by
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun x => ?_
    change Y a x * g (-x) = Y a (-x) * g (-x)
    rw [Y, Y, sub_neg_eq_add, ← sub_eq_add_neg, add_comm (χ (a+x))]
  simp only [mul_add, sum_add_distrib, hm, two_mul]
  simp only [mul_comm]

private noncomputable def E (a : ZMod q) (t : ℝ) (g : ZMod q → ℝ) (x : ZMod q) : ℝ :=
  R a t g x - dwt a * (g (a+x) + g (a-x)) + t * (g x + g (-x)) + A g x

private theorem sum_Y_E (h : Normal a t r g) (h8 : q % 8 = 3) (ha : a ≠ 0) :
    (∑ x, Y a x * E a t g x) =
      2*(q:ℝ)*g a + 12*t - 4 * (∑ z, g z * χ (2*a-z)) +
        2*t * (∑ z, g z * Y a z) + ∑ x, Y a x * A g x := by
  have he (x : ZMod q) :
      Y a x * E a t g x =
        Y a x * L g x - Y a x * spike a t x -
          2 * (Y a x * (g (a+x) + g (a-x))) +
          t * (Y a x * (g x + g (-x))) + Y a x * A g x := by
    rw [E, R, dwt, ite_eq_right ha]
    ring
  have hasq := h.sq.resolve_left ha
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_Y_L h8 hasq h.support,
    sum_Y_spike h8 ha hasq, sum_Y_shift h, sum_Y_symm]
  ring

private theorem error_weight (h : Normal a t r g) (ha : a ≠ 0) :
    |∑ x, Y a x * E a t g x| ≤ 2 * (q:ℝ) * r + 8 * |g a| + 2 * nrm g ^ 2 := by
  have hasq := h.sq.resolve_left ha
  have hzero : g 0 = 0 := h.support 0 (by simp)
  have ha0 : A g 0 = nrm g ^ 2 := by rw [nrm_sq]; simp only [A, sub_zero, sq]
  have he : Y a 0 * E a t g 0 = -8 * g a + 2 * nrm g ^ 2 := by
    simp only [Y, E, R, h.zero, spike, ite_true, dwt, ite_eq_right ha, add_zero, neg_zero,
      sub_zero, hasq, hzero, ha0]
    ring
  have hz : |Y a 0 * E a t g 0| ≤ 8 * |g a| + 2 * nrm g ^ 2 := by
    rw [he]
    refine (abs_add_le _ _).trans ?_
    simp [abs_mul]
  have hb (x : ZMod q) : |Y a x * E a t g x| ≤ 2*r +
      (8 * |g a| + 2 * nrm g ^ 2) * δ 0 x := by
    by_cases hx : x = 0
    · subst x
      simp only [δ, ite_true, mul_one]
      linarith only [hz,h.pos]
    rw [δ, ite_eq_right hx, mul_zero, add_zero, abs_mul]
    have hk : |Y a x| ≤ 2 := (abs_add_le _ _).trans
      ((add_le_add (χ_abs _) (χ_abs _)).trans_eq (by norm_num))
    exact mul_le_mul hk (h.shift x hx) (abs_nonneg _) (by norm_num)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hb x).trans ?_)
  rw [sum_add_distrib, sum_const, ← mul_sum]
  simp only [δ, sum_ite_eq', mem_univ, ite_true, nsmul_eq_mul, card_univ, ZMod.card]
  exact le_of_eq (by ring)

/-- Weight the shift identities by the two translates centered at the
missing square. The contribution at zero is included explicitly. -/
theorem Normal.weight (h : Normal a t r g) (h8 : q % 8 = 3) (ha : a ≠ 0) :
    12 * |t| ≤ (2 * (q:ℝ) + 8) * |g a| + 3 * Real.sqrt q * nrm g +
      2 * |t| * |∑ z, g z * Y a z| + (2 * Real.sqrt q + 2) * nrm g ^ 2 + 2 * q * r := by
  have he := error_weight h ha
  rw [sum_Y_E h h8 ha] at he
  have hlin : |4 * ∑ z, g z * χ (2*a-z)| ≤ 3 * Real.sqrt q * nrm g := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
    exact weighted_linear h8 a h.support
  have hδ : |2 * (q:ℝ) * g a| ≤ 2 * (q:ℝ) * |g a| := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (q:ℝ))]
  have hsym : |2*t * ∑ z, g z * Y a z| ≤ 2 * |t| * |∑ z, g z * Y a z| := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 12), ← abs_mul]
  apply abs_le.mpr
  constructor <;> linarith only [abs_le.mp he, abs_le.mp hlin, abs_le.mp hδ,
    abs_le.mp hsym, abs_le.mp (weighted_quad h8 a g)]

end TFI.Rig
