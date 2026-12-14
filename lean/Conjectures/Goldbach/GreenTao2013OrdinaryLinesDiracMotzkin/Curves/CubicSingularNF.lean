import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicHelpers

namespace Conjectures.Goldbach.GreenTao2013

lemma cubic_hom2_has_root (d0 d1 d2 d3 : ℝ) :
    ∃ x y : ℝ, (x, y) ≠ (0, 0) ∧
      d0 * x ^ 3 + d1 * x ^ 2 * y + d2 * x * y ^ 2 + d3 * y ^ 3 = 0 := by
  by_cases hd0 : d0 = 0
  · refine ⟨1, 0, by simp, ?_⟩; simp [hd0]
  · let a := d1 / d0; let b := d2 / d0; let c := d3 / d0
    let g : ℝ → ℝ := fun t => t ^ 3 + a * t ^ 2 + b * t + c
    let M : ℝ := 1 + |a| + |b| + |c|
    have hM : 1 ≤ M := by
      dsimp only [M]; linarith [abs_nonneg a, abs_nonneg b, abs_nonneg c]
    have hM_pos : 0 < M := by linarith
    have hg_pos : 0 < g M := by
      have ha : -(|a| * M ^ 2) ≤ a * M ^ 2 := by
        have := neg_abs_le a; nlinarith [sq_nonneg M]
      have hb : -(|b| * M ^ 2) ≤ b * M := by
        have h1 : -|b| ≤ b := neg_abs_le b
        have h2 : M ≤ M ^ 2 := by nlinarith
        nlinarith [abs_nonneg b]
      have hc : -(|c| * M ^ 2) ≤ c := by
        have h1 : -|c| ≤ c := neg_abs_le c
        have h2 : 1 ≤ M ^ 2 := by nlinarith
        nlinarith [abs_nonneg c]
      have hsum : (|a| + |b| + |c|) * M ^ 2 < M ^ 3 := by
        have : |a| + |b| + |c| < M := by dsimp only [M]; linarith
        nlinarith [sq_pos_of_pos hM_pos]
      dsimp only [g]; linarith
    have hg_neg : g (-M) < 0 := by
      have ha : a * (-M) ^ 2 ≤ |a| * M ^ 2 := by
        have := le_abs_self a; nlinarith [sq_nonneg M]
      have hb : b * (-M) ≤ |b| * M ^ 2 := by
        have h1 : -b ≤ |b| := neg_le_abs b
        have h2 : M ≤ M ^ 2 := by nlinarith
        nlinarith [abs_nonneg b]
      have hc : c ≤ |c| * M ^ 2 := by
        have h1 : c ≤ |c| := le_abs_self c
        have h2 : 1 ≤ M ^ 2 := by nlinarith
        nlinarith [abs_nonneg c]
      have hsum : (|a| + |b| + |c|) * M ^ 2 < M ^ 3 := by
        have : |a| + |b| + |c| < M := by dsimp only [M]; linarith
        nlinarith [sq_pos_of_pos hM_pos]
      dsimp only [g]; nlinarith
    have hcont : ContinuousOn g (Set.Icc (-M) M) := (by fun_prop : Continuous g).continuousOn
    have hmem : (0 : ℝ) ∈ Set.Icc (g (-M)) (g M) := ⟨le_of_lt hg_neg, le_of_lt hg_pos⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont hmem
    refine ⟨t, 1, by simp, ?_⟩
    have hmul : d0 * g t = d0 * t ^ 3 + d1 * t ^ 2 * 1 + d2 * t * 1 ^ 2 + d3 * 1 ^ 3 := by
      dsimp only [g, a, b, c]; field_simp [hd0]
    rw [← hmul, ht, mul_zero]

lemma exists_real_cbrt (c : ℝ) : ∃ r : ℝ, r ^ 3 = c := by
  obtain ⟨x, y, hxy, h0⟩ := cubic_hom2_has_root 1 0 0 (-c)
  have hy : y ≠ 0 := by
    intro hy0
    rw [hy0] at h0; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      mul_zero, add_zero, one_mul] at h0
    have hx : x = 0 := by
      rcases mul_eq_zero.mp (show x * x ^ 2 = 0 by linarith) with h | h
      · exact h
      · exact sq_eq_zero_iff.mp h
    exact hxy (Prod.ext hx hy0)
  refine ⟨x / y, ?_⟩
  field_simp [hy]; linarith

lemma singular_quad_part_ne_zero (F1 : CubicForm) (hF1 : IsIrredCubic F1)
    (h5 : F1 5 = 0) (h8 : F1 8 = 0) (h9 : F1 9 = 0) :
    ¬ (F1 2 = 0 ∧ F1 4 = 0 ∧ F1 7 = 0) := by
  rintro ⟨h2, h4, h7⟩
  obtain ⟨x0, y0, hxy, hroot⟩ := cubic_hom2_has_root (F1 0) (F1 1) (F1 3) (F1 6)
  have hv : (y0, -x0, (0 : ℝ)) ≠ (0, 0, 0) := fun h =>
    hxy (Prod.ext (neg_eq_zero.mp (congrArg (fun v : Vec3 => v.2.1) h)) (congrArg (fun v : Vec3 => v.1) h))
  let l := mkRP2 (y0, -x0, 0) hv
  obtain ⟨k, hk, hkv⟩ := (mkRP2_eq_iff hv (repVec_ne_zero l)).mp (mkRP2_repVec l).symm
  by_cases hy0 : y0 ≠ 0
  · by_cases hx0 : x0 = 0
    · apply hF1.2 l (fun i => k⁻¹ * (![F1 0 / y0, F1 1 / y0, 0, F1 3 / y0, 0, 0] : QuadForm) i)
      refine cubicForm_ext_eval fun w => ?_
      rw [evalCubic_mulLinQuad, evalLin_linOfLine, hkv]
      have h6 : F1 6 = 0 := by
        rw [hx0] at hroot; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
          mul_zero, zero_mul, add_zero, zero_add] at hroot
        exact (mul_eq_zero.mp hroot).resolve_right (pow_ne_zero 3 hy0)
      simp only [evalCubic, evalQuad, dot3, smul3, h2, h4, h5, h6, h7, h8, h9, hx0, neg_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero]
      have hcan : k * y0 * w.1 * (k⁻¹ * (F1 0 / y0) * w.1 ^ 2 + k⁻¹ * (F1 1 / y0) * w.1 * w.2.1 +
          k⁻¹ * (F1 3 / y0) * w.2.1 ^ 2) =
          (k * k⁻¹) * (F1 0 * w.1 ^ 3 + F1 1 * w.1 ^ 2 * w.2.1 + F1 3 * w.1 * w.2.1 ^ 2) := by
        field_simp [hy0]
      rw [hcan, mul_inv_cancel₀ hk, one_mul]
    · let q0 := F1 0 / y0
      let q1 := (F1 1 * y0 + F1 0 * x0) / y0 ^ 2
      let q3 := -F1 6 / x0
      apply hF1.2 l (fun i => k⁻¹ * (![q0, q1, 0, q3, 0, 0] : QuadForm) i)
      refine cubicForm_ext_eval fun w => ?_
      rw [evalCubic_mulLinQuad, evalLin_linOfLine, hkv]
      simp only [evalCubic, evalQuad, dot3, smul3, h2, h4, h5, h7, h8, h9,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero]
      have hcan : (k * y0 * w.1 + k * -x0 * w.2.1) *
          (k⁻¹ * q0 * w.1 ^ 2 + k⁻¹ * q1 * w.1 * w.2.1 + k⁻¹ * q3 * w.2.1 ^ 2) =
          (k * k⁻¹) * (y0 * q0 * w.1 ^ 3 + (y0 * q1 - x0 * q0) * w.1 ^ 2 * w.2.1 +
            (y0 * q3 - x0 * q1) * w.1 * w.2.1 ^ 2 + (-x0 * q3) * w.2.1 ^ 3) := by ring
      rw [hcan, mul_inv_cancel₀ hk, one_mul]
      have c0 : y0 * q0 = F1 0 := by dsimp only [q0]; field_simp [hy0]
      have c1 : y0 * q1 - x0 * q0 = F1 1 := by dsimp only [q0, q1]; field_simp [hy0]; ring
      have c3 : -x0 * q3 = F1 6 := by dsimp only [q3]; field_simp [hx0]
      have c2 : y0 * q3 - x0 * q1 = F1 3 := by dsimp only [q1, q3]; field_simp [hx0, hy0]; linarith
      rw [c0, c1, c2, c3]
  · push Not at hy0
    have hx0 : x0 ≠ 0 := fun h => hxy (Prod.ext h hy0)
    have h0 : F1 0 = 0 := by
      rw [hy0] at hroot; simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
        mul_zero, add_zero] at hroot
      exact (mul_eq_zero.mp hroot).resolve_right (pow_ne_zero 3 hx0)
    apply hF1.2 l (fun i => k⁻¹ * (![-F1 1 / x0, -F1 3 / x0, 0, -F1 6 / x0, 0, 0] : QuadForm) i)
    refine cubicForm_ext_eval fun w => ?_
    rw [evalCubic_mulLinQuad, evalLin_linOfLine, hkv]
    simp only [evalCubic, evalQuad, dot3, smul3, h0, h2, h4, h5, h7, h8, h9, hy0,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add]
    have hcan : k * -x0 * w.2.1 * (k⁻¹ * (-F1 1 / x0) * w.1 ^ 2 +
        k⁻¹ * (-F1 3 / x0) * w.1 * w.2.1 + k⁻¹ * (-F1 6 / x0) * w.2.1 ^ 2) =
        (k * k⁻¹) * (F1 1 * w.1 ^ 2 * w.2.1 + F1 3 * w.1 * w.2.1 ^ 2 + F1 6 * w.2.1 ^ 3) := by
      field_simp [hx0]; ring
    rw [hcan, mul_inv_cancel₀ hk, one_mul]

def nodalCubic : CubicForm := ![1, 0, 0, 0, 1, 0, -1, 0, 0, 0]
def cuspidalCubic : CubicForm := ![-1, 0, 0, 0, 0, 0, 0, 1, 0, 0]
def acnodalCubic : CubicForm := ![0, 3, 1, 0, 0, 0, -1, 1, 0, 0]

lemma evalCubic_nodal (v : Vec3) :
    evalCubic nodalCubic v = v.1 * v.2.1 * v.2.2 + v.1 ^ 3 - v.2.1 ^ 3 := by
  simp only [evalCubic, nodalCubic, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma evalCubic_cuspidal (v : Vec3) :
    evalCubic cuspidalCubic v = v.2.1 ^ 2 * v.2.2 - v.1 ^ 3 := by
  simp only [evalCubic, cuspidalCubic, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma evalCubic_acnodal (v : Vec3) :
    evalCubic acnodalCubic v = (v.1 ^ 2 + v.2.1 ^ 2) * v.2.2 + 3 * v.1 ^ 2 * v.2.1 - v.2.1 ^ 3 := by
  simp only [evalCubic, acnodalCubic, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma nodal_reduce (F2 : CubicForm) (hF2 : IsIrredCubic F2)
    (h2 : F2 2 = 0) (h4 : F2 4 = 1) (h5 : F2 5 = 0) (h7 : F2 7 = 0) (h8 : F2 8 = 0) (h9 : F2 9 = 0) :
    ∃ (g : GL3) (c : ℝ), c ≠ 0 ∧ ∀ v : Vec3, evalCubic (pullbackCubic g.inv.mat F2) v = c * evalCubic nodalCubic v := by
  have hc0 : F2 0 ≠ 0 := by
    intro h0
    obtain ⟨k, hk, hkv⟩ := (mkRP2_eq_iff unit_y_ne_zero (repVec_ne_zero (mkRP2 (0, 1, 0) unit_y_ne_zero))).mp
      (mkRP2_repVec _).symm
    apply hF2.2 (mkRP2 (0, 1, 0) unit_y_ne_zero)
      (fun i => k⁻¹ * (![F2 1, F2 3, F2 4, F2 6, 0, 0] : QuadForm) i)
    refine cubicForm_ext_eval fun w => ?_
    rw [evalCubic_mulLinQuad, evalLin_linOfLine, hkv]
    simp only [evalCubic, evalQuad, dot3, smul3, h0, h2, h5, h7, h8, h9,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    have hcan : k * w.2.1 * (k⁻¹ * F2 1 * w.1 ^ 2 + k⁻¹ * F2 3 * w.1 * w.2.1 +
        k⁻¹ * F2 4 * w.1 * w.2.2 + k⁻¹ * F2 6 * w.2.1 ^ 2) =
        (k * k⁻¹) * (F2 1 * w.1 ^ 2 * w.2.1 + F2 3 * w.1 * w.2.1 ^ 2 +
          F2 4 * w.1 * w.2.1 * w.2.2 + F2 6 * w.2.1 ^ 3) := by ring
    rw [hcan, mul_inv_cancel₀ hk, one_mul]
  have hc6 : F2 6 ≠ 0 := by
    intro h6
    obtain ⟨k, hk, hkv⟩ := (mkRP2_eq_iff unit_x_ne_zero (repVec_ne_zero (mkRP2 (1, 0, 0) unit_x_ne_zero))).mp
      (mkRP2_repVec _).symm
    apply hF2.2 (mkRP2 (1, 0, 0) unit_x_ne_zero)
      (fun i => k⁻¹ * (![F2 0, F2 1, 0, F2 3, F2 4, 0] : QuadForm) i)
    refine cubicForm_ext_eval fun w => ?_
    rw [evalCubic_mulLinQuad, evalLin_linOfLine, hkv]
    simp only [evalCubic, evalQuad, dot3, smul3, h2, h5, h6, h7, h8, h9,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, mul_one]
    have hcan : k * w.1 * (k⁻¹ * F2 0 * w.1 ^ 2 + k⁻¹ * F2 1 * w.1 * w.2.1 +
        k⁻¹ * F2 3 * w.2.1 ^ 2 + k⁻¹ * F2 4 * w.2.1 * w.2.2) =
        (k * k⁻¹) * (F2 0 * w.1 ^ 3 + F2 1 * w.1 ^ 2 * w.2.1 +
          F2 3 * w.1 * w.2.1 ^ 2 + F2 4 * w.1 * w.2.1 * w.2.2) := by ring
    rw [hcan, mul_inv_cancel₀ hk, one_mul]
  obtain ⟨r0, hr0⟩ := exists_real_cbrt (F2 0)
  obtain ⟨r6, hr6⟩ := exists_real_cbrt (-F2 6)
  have hr0_ne : r0 ≠ 0 := fun h => hc0 (by rw [← hr0, h]; norm_num)
  have hr6_ne : r6 ≠ 0 := fun h => hc6 (neg_eq_zero.mp (by rw [← hr6, h]; norm_num))
  let m : Mat3 := Matrix.of ![
    ![r0⁻¹, 0, 0],
    ![0, r6⁻¹, 0],
    ![-F2 1 * r0⁻¹, -F2 3 * r6⁻¹, r0 * r6]]
  have hm_det : m.det ≠ 0 := by
    rw [Matrix.det_fin_three]; simp only [m, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, sub_zero, add_zero]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hr0_ne) (inv_ne_zero hr6_ne)) (mul_ne_zero hr0_ne hr6_ne)
  let ginv : GL3 := ⟨m, hm_det⟩
  refine ⟨ginv.inv, 1, one_ne_zero, fun v => ?_⟩
  have hinv_inv : ginv.inv.inv.mat = m := by
    dsimp only [GL3.inv, ginv]
    exact Matrix.nonsing_inv_nonsing_inv m (isUnit_iff_ne_zero.mpr hm_det)
  rw [evalCubic_pullback, hinv_inv, one_mul, evalCubic_nodal]
  have hx : (actVec m v).1 = r0⁻¹ * v.1 := by
    simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hy : (actVec m v).2.1 = r6⁻¹ * v.2.1 := by
    simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hz : (actVec m v).2.2 = -F2 1 * r0⁻¹ * v.1 + -F2 3 * r6⁻¹ * v.2.1 + r0 * r6 * v.2.2 := by
    simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [evalCubic, h2, h4, h5, h7, h8, h9, hx, hy, hz]
  have hf0 : F2 0 = r0 ^ 3 := hr0.symm
  have hf6 : F2 6 = -r6 ^ 3 := by linarith
  rw [hf0, hf6]; field_simp [hr0_ne, hr6_ne]; ring

lemma cuspidal_reduce (F2 : CubicForm) (hF2 : IsIrredCubic F2)
    (h2 : F2 2 = 0) (h4 : F2 4 = 0) (h5 : F2 5 = 0) (h7 : F2 7 = 1) (h8 : F2 8 = 0) (h9 : F2 9 = 0) :
    ∃ (g : GL3) (c : ℝ), c ≠ 0 ∧ ∀ v : Vec3, evalCubic (pullbackCubic g.inv.mat F2) v = c * evalCubic cuspidalCubic v := by
  have hc0 : F2 0 ≠ 0 := by
    intro h0
    obtain ⟨k, hk, hkv⟩ := (mkRP2_eq_iff unit_y_ne_zero (repVec_ne_zero (mkRP2 (0, 1, 0) unit_y_ne_zero))).mp
      (mkRP2_repVec _).symm
    apply hF2.2 (mkRP2 (0, 1, 0) unit_y_ne_zero)
      (fun i => k⁻¹ * (![F2 1, F2 3, 0, F2 6, F2 7, 0] : QuadForm) i)
    refine cubicForm_ext_eval fun w => ?_
    rw [evalCubic_mulLinQuad, evalLin_linOfLine, hkv]
    simp only [evalCubic, evalQuad, dot3, smul3, h0, h2, h4, h5, h8, h9,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    have hcan : k * w.2.1 * (k⁻¹ * F2 1 * w.1 ^ 2 + k⁻¹ * F2 3 * w.1 * w.2.1 +
        k⁻¹ * F2 6 * w.2.1 ^ 2 + k⁻¹ * F2 7 * w.2.1 * w.2.2) =
        (k * k⁻¹) * (F2 1 * w.1 ^ 2 * w.2.1 + F2 3 * w.1 * w.2.1 ^ 2 +
          F2 6 * w.2.1 ^ 3 + F2 7 * w.2.1 ^ 2 * w.2.2) := by ring
    rw [hcan, mul_inv_cancel₀ hk, one_mul]
  let t := -F2 1 / (3 * F2 0)
  let c2' := F2 3 + 2 * F2 1 * t + 3 * F2 0 * t ^ 2
  let c3' := F2 6 + F2 3 * t + F2 1 * t ^ 2 + F2 0 * t ^ 3
  let m : Mat3 := Matrix.of ![
    ![1, t, 0],
    ![0, 1, 0],
    ![-c2', -c3', -F2 0]]
  have hm_det : m.det ≠ 0 := by
    rw [Matrix.det_fin_three]; simp only [m, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, sub_zero, add_zero, one_mul]
    exact neg_ne_zero.mpr hc0
  let ginv : GL3 := ⟨m, hm_det⟩
  refine ⟨ginv.inv, -F2 0, neg_ne_zero.mpr hc0, fun v => ?_⟩
  have hinv_inv : ginv.inv.inv.mat = m := by
    dsimp only [GL3.inv, ginv]
    exact Matrix.nonsing_inv_nonsing_inv m (isUnit_iff_ne_zero.mpr hm_det)
  rw [evalCubic_pullback, hinv_inv, evalCubic_cuspidal]
  have hx : (actVec m v).1 = v.1 + t * v.2.1 := by
    simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hy : (actVec m v).2.1 = v.2.1 := by
    simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hz : (actVec m v).2.2 = -c2' * v.1 + -c3' * v.2.1 + -F2 0 * v.2.2 := by
    simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  simp only [evalCubic, h2, h4, h5, h7, h8, h9, hx, hy, hz]
  dsimp only [c2', c3', t]; field_simp [hc0]; ring

lemma acnodal_reduce (F2 : CubicForm) (hF2 : IsIrredCubic F2)
    (h2 : F2 2 = 1) (h4 : F2 4 = 0) (h5 : F2 5 = 0) (h7 : F2 7 = 1) (h8 : F2 8 = 0) (h9 : F2 9 = 0) :
    ∃ (g : GL3) (c : ℝ), c ≠ 0 ∧ ∀ v : Vec3, evalCubic (pullbackCubic g.inv.mat F2) v = c * evalCubic acnodalCubic v := by
  set c0 := F2 0; set c1 := F2 1; set c2 := F2 3; set c3 := F2 6
  set α := (c0 - c2) / 4
  set β := (c1 - c3) / 4
  set p := (3 * c0 + c2) / 4
  set q := (c1 + 3 * c3) / 4
  have hab : α ^ 2 + β ^ 2 ≠ 0 := by
    intro h0
    have hα : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    have hβ : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    have hv : (p, q, (1 : ℝ)) ≠ (0, 0, 0) := fun h => one_ne_zero (congrArg (fun v : Vec3 => v.2.2) h)
    let l := mkRP2 (p, q, 1) hv
    obtain ⟨k, hk, hkv⟩ := (mkRP2_eq_iff hv (repVec_ne_zero l)).mp (mkRP2_repVec l).symm
    apply hF2.2 l (fun i => k⁻¹ * (![1, 0, 0, 1, 0, 0] : QuadForm) i)
    refine cubicForm_ext_eval fun w => ?_
    rw [evalCubic_mulLinQuad, evalLin_linOfLine, hkv]
    simp only [evalCubic, evalQuad, dot3, smul3, h2, h4, h5, h7, h8, h9,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, one_mul]
    have hcan : (k * p * w.1 + k * q * w.2.1 + k * 1 * w.2.2) *
        (k⁻¹ * 1 * w.1 ^ 2 + k⁻¹ * 1 * w.2.1 ^ 2) =
        (k * k⁻¹) * ((w.1 ^ 2 + w.2.1 ^ 2) * (w.2.2 + p * w.1 + q * w.2.1)) := by ring
    rw [hcan, mul_inv_cancel₀ hk, one_mul]
    have hc02 : c0 = c2 := by dsimp only [α] at hα; linarith
    have hc13 : c1 = c3 := by dsimp only [β] at hβ; linarith
    change c0 * w.1 ^ 3 + c1 * w.1 ^ 2 * w.2.1 + w.1 ^ 2 * w.2.2 + c2 * w.1 * w.2.1 ^ 2 +
      c3 * w.2.1 ^ 3 + w.2.1 ^ 2 * w.2.2 = _
    dsimp only [p, q]; rw [hc02, hc13]; ring
  set R := Real.sqrt (α ^ 2 + β ^ 2)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (lt_of_le_of_ne (by nlinarith [sq_nonneg α, sq_nonneg β]) hab.symm)
  have hR_ne : R ≠ 0 := ne_of_gt hR_pos
  let zc : ℂ := ⟨β / R, -α / R⟩
  have hnorm : ‖zc‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]; dsimp only [zc]
    have hsq : R ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg α, sq_nonneg β])
    have h1 : (β / R) * (β / R) + (-α / R) * (-α / R) = 1 := by field_simp [hR_ne]; linarith
    rw [h1, Real.sqrt_one]
  let θ : ℝ := Complex.arg zc / 3
  have hcos3 : Real.cos (3 * θ) = β / R := by
    have h3 : 3 * θ = Complex.arg zc := by dsimp only [θ]; ring
    rw [h3]
    have := Complex.cos_arg (show zc ≠ 0 by intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm)
    rw [hnorm, div_one] at this; exact this
  have hsin3 : Real.sin (3 * θ) = -α / R := by
    have h3 : 3 * θ = Complex.arg zc := by dsimp only [θ]; ring
    rw [h3]
    have := Complex.sin_arg zc; rw [hnorm, div_one] at this; exact this
  set ct := Real.cos θ; set st := Real.sin θ
  let m : Mat3 := Matrix.of ![
    ![ct, -st, 0],
    ![st, ct, 0],
    ![-p * ct - q * st, p * st - q * ct, R]]
  have hm_det : m.det ≠ 0 := by
    rw [Matrix.det_fin_three]; simp only [m, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hR2 : (st ^ 2 + ct ^ 2) * R ≠ 0 := by rw [Real.sin_sq_add_cos_sq, one_mul]; exact hR_ne
    convert hR2 using 1; ring
  let ginv : GL3 := ⟨m, hm_det⟩
  refine ⟨ginv.inv, R, hR_ne, fun v => ?_⟩
  have hinv_inv : ginv.inv.inv.mat = m := by
    dsimp only [GL3.inv, ginv]
    exact Matrix.nonsing_inv_nonsing_inv m (isUnit_iff_ne_zero.mpr hm_det)
  rw [evalCubic_pullback, hinv_inv, evalCubic_acnodal]
  have hx : (actVec m v).1 = ct * v.1 - st * v.2.1 := by
    simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  have hy : (actVec m v).2.1 = st * v.1 + ct * v.2.1 := by
    simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hz : (actVec m v).2.2 = -p * (ct * v.1 - st * v.2.1) - q * (st * v.1 + ct * v.2.1) + R * v.2.2 := by
    simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  simp only [evalCubic, h2, h4, h5, h7, h8, h9, hx, hy, hz]
  have hdecomp : ∀ x y z : ℝ,
      c0 * x ^ 3 + c1 * x ^ 2 * y + 1 * x ^ 2 * z + c2 * x * y ^ 2 + 0 * x * y * z +
        0 * x * z ^ 2 + c3 * y ^ 3 + 1 * y ^ 2 * z + 0 * y * z ^ 2 + 0 * z ^ 3 =
      (x ^ 2 + y ^ 2) * (z + p * x + q * y) + α * (x ^ 3 - 3 * x * y ^ 2) + β * (3 * x ^ 2 * y - y ^ 3) := by
    intro x y z; dsimp only [α, β, p, q]; ring
  rw [hdecomp]
  have hsc : st ^ 2 + ct ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hc3 : ct ^ 3 - 3 * ct * st ^ 2 = β / R := by
    have := Real.cos_three_mul θ
    have h1 : 4 * ct ^ 3 - 3 * ct = ct ^ 3 - 3 * ct * st ^ 2 := by linear_combination 3 * ct * hsc
    linarith [hcos3]
  have hs3 : 3 * ct ^ 2 * st - st ^ 3 = -α / R := by
    have := Real.sin_three_mul θ
    have h1 : 3 * st - 4 * st ^ 3 = 3 * ct ^ 2 * st - st ^ 3 := by linear_combination -3 * st * hsc
    linarith [hsin3]
  have hsqR : α ^ 2 + β ^ 2 = R ^ 2 := (Real.sq_sqrt (by nlinarith [sq_nonneg α, sq_nonneg β])).symm
  have hrot1 : (ct * v.1 - st * v.2.1) ^ 2 + (st * v.1 + ct * v.2.1) ^ 2 = v.1 ^ 2 + v.2.1 ^ 2 := by
    linear_combination (v.1 ^ 2 + v.2.1 ^ 2) * hsc
  have hrot2 : (ct * v.1 - st * v.2.1) ^ 3 - 3 * (ct * v.1 - st * v.2.1) * (st * v.1 + ct * v.2.1) ^ 2 =
      (β / R) * (v.1 ^ 3 - 3 * v.1 * v.2.1 ^ 2) - (-α / R) * (3 * v.1 ^ 2 * v.2.1 - v.2.1 ^ 3) := by
    linear_combination (v.1 ^ 3 - 3 * v.1 * v.2.1 ^ 2) * hc3 - (3 * v.1 ^ 2 * v.2.1 - v.2.1 ^ 3) * hs3
  have hrot3 : 3 * (ct * v.1 - st * v.2.1) ^ 2 * (st * v.1 + ct * v.2.1) - (st * v.1 + ct * v.2.1) ^ 3 =
      (-α / R) * (v.1 ^ 3 - 3 * v.1 * v.2.1 ^ 2) + (β / R) * (3 * v.1 ^ 2 * v.2.1 - v.2.1 ^ 3) := by
    linear_combination (v.1 ^ 3 - 3 * v.1 * v.2.1 ^ 2) * hs3 + (3 * v.1 ^ 2 * v.2.1 - v.2.1 ^ 3) * hc3
  rw [hrot1, hrot2, hrot3]
  field_simp [hR_ne]
  linear_combination (3 * v.1 ^ 2 * v.2.1 - v.2.1 ^ 3) * hsqR

end Conjectures.Goldbach.GreenTao2013
