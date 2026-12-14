import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.CubicSingularNF

namespace Conjectures.Goldbach.GreenTao2013

lemma pullbackCubic_mul_inv (g1 g2 : GL3) (F : CubicForm) (v : Vec3) :
    evalCubic (pullbackCubic (g1.mul g2).inv.mat F) v =
      evalCubic (pullbackCubic g1.inv.mat (pullbackCubic g2.inv.mat F)) v := by
  rw [evalCubic_pullback, evalCubic_pullback, evalCubic_pullback, ← actVec_mul]
  congr 1
  have hinv : (g1.mul g2).inv.mat = g2.inv.mat * g1.inv.mat := by
    dsimp only [GL3.inv, GL3.mul]
    exact Matrix.mul_inv_rev g1.mat g2.mat
  rw [hinv]

lemma pullbackCubic_mul_inv_eq (g1 g2 : GL3) (F : CubicForm) :
    pullbackCubic (g1.mul g2).inv.mat F = pullbackCubic g1.inv.mat (pullbackCubic g2.inv.mat F) :=
  cubicForm_ext_eval (pullbackCubic_mul_inv g1 g2 F)

private lemma cubic_z_coeffs_of_form (G : CubicForm) (h : ℝ → ℝ → ℝ) (q2 q4 q7 : ℝ)
    (hform : ∀ x y z : ℝ, evalCubic G (x, y, z) = h x y + (q2 * x ^ 2 + q4 * x * y + q7 * y ^ 2) * z) :
    G 2 = q2 ∧ G 4 = q4 ∧ G 5 = 0 ∧ G 7 = q7 ∧ G 8 = 0 ∧ G 9 = 0 := by
  have h001 := hform 0 0 1; have h000 := hform 0 0 0
  have h101 := hform 1 0 1; have h10m := hform 1 0 (-1); have h100 := hform 1 0 0
  have h011 := hform 0 1 1; have h01m := hform 0 1 (-1); have h010 := hform 0 1 0
  have h111 := hform 1 1 1; have h110 := hform 1 1 0
  simp only [evalCubic] at h001 h000 h101 h10m h100 h011 h01m h010 h111 h110
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma singular_cubic_classify (F : CubicForm) (hF : IsIrredCubic F) (p0 : RP2)
    (hp0 : IsSingularCubic F p0) :
    (∃ (g : GL3) (c : ℝ), c ≠ 0 ∧ ∀ v : Vec3, evalCubic (pullbackCubic g.inv.mat F) v = c * evalCubic nodalCubic v) ∨
    (∃ (g : GL3) (c : ℝ), c ≠ 0 ∧ ∀ v : Vec3, evalCubic (pullbackCubic g.inv.mat F) v = c * evalCubic cuspidalCubic v) ∨
    (∃ (g : GL3) (c : ℝ), c ≠ 0 ∧ ∀ v : Vec3, evalCubic (pullbackCubic g.inv.mat F) v = c * evalCubic acnodalCubic v) := by
  obtain ⟨g0, hg0⟩ := exists_gl3_point_to_z p0
  generalize hF1_def : pullbackCubic g0.inv.mat F = F1
  have hF1_irred : IsIrredCubic F1 := hF1_def ▸ isIrredCubic_pullback_inv g0 F hF
  have hs1 : gradCubic F1 (0, 0, 1) = (0, 0, 0) := by
    have := (isSingularCubic_pullback_inv g0 F p0).mpr hp0
    rw [hF1_def, hg0, isSingularCubic_iff_mkRP2] at this; exact this
  have h5 : F1 5 = 0 := by have := congrArg (fun v : Vec3 => v.1) hs1; simp [gradCubic] at this; exact this
  have h8 : F1 8 = 0 := by have := congrArg (fun v : Vec3 => v.2.1) hs1; simp [gradCubic] at this; exact this
  have h9 : F1 9 = 0 := by have := congrArg (fun v : Vec3 => v.2.2) hs1; simp [gradCubic] at this; linarith
  have hq_ne := singular_quad_part_ne_zero F1 hF1_irred h5 h8 h9
  set a := F1 2; set b := F1 4; set c := F1 7
  by_cases hdisc : 0 < b ^ 2 - 4 * a * c
  · left
    have hreduce_xy : ∃ (g1 : GL3),
        (pullbackCubic g1.inv.mat F1) 2 = 0 ∧ (pullbackCubic g1.inv.mat F1) 4 = 1 ∧
        (pullbackCubic g1.inv.mat F1) 5 = 0 ∧ (pullbackCubic g1.inv.mat F1) 7 = 0 ∧
        (pullbackCubic g1.inv.mat F1) 8 = 0 ∧ (pullbackCubic g1.inv.mat F1) 9 = 0 := by
      by_cases ha : a ≠ 0
      · set s := Real.sqrt (b ^ 2 - 4 * a * c)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr hdisc
        have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        have hsq : s ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt (le_of_lt hdisc)
        let m : Mat3 := Matrix.of ![
          ![(b + s) / (2 * a), (-b + s) / (2 * a), 0],
          ![-1, 1, 0],
          ![0, 0, a / s ^ 2]]
        have hm_det : m.det ≠ 0 := by
          rw [Matrix.det_fin_three]; simp only [m, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, sub_zero, add_zero]
          have hval : (b + s) / (2 * a) * 1 * (a / s ^ 2) - (-b + s) / (2 * a) * -1 * (a / s ^ 2) = 1 / s := by
            field_simp [ha, hs_ne]; ring
          rw [hval]; exact div_ne_zero one_ne_zero hs_ne
        let ginv : GL3 := ⟨m, hm_det⟩
        refine ⟨ginv.inv, ?_⟩
        have hinv_inv : ginv.inv.inv.mat = m := by
          dsimp only [GL3.inv, ginv]; exact Matrix.nonsing_inv_nonsing_inv m (isUnit_iff_ne_zero.mpr hm_det)
        refine cubic_z_coeffs_of_form _ (fun x y => evalCubic F1 ((b + s) / (2 * a) * x + (-b + s) / (2 * a) * y, -x + y, 0)) 0 1 0 (fun x y z => ?_)
        rw [evalCubic_pullback, hinv_inv]
        have hact : actVec m (x, y, z) =
            ((b + s) / (2 * a) * x + (-b + s) / (2 * a) * y, -x + y, a / s ^ 2 * z) := by
          simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hact]
        simp only [evalCubic, h5, h8, h9, mul_zero, zero_mul, add_zero, zero_add, one_mul]
        have hq_id : a * ((b + s) / (2 * a) * x + (-b + s) / (2 * a) * y) ^ 2 +
            b * ((b + s) / (2 * a) * x + (-b + s) / (2 * a) * y) * (-x + y) +
            c * (-x + y) ^ 2 = (s ^ 2 / a) * x * y := by
          field_simp [ha]; linear_combination (x - y) ^ 2 * hsq
        have hlin_z : (a * ((b + s) / (2 * a) * x + (-b + s) / (2 * a) * y) ^ 2 +
             b * ((b + s) / (2 * a) * x + (-b + s) / (2 * a) * y) * (-x + y) +
             c * (-x + y) ^ 2) * (a / s ^ 2 * z) = x * y * z := by
          rw [hq_id]; field_simp [ha, hs_ne]
        change F1 0 * _ ^ 3 + F1 1 * _ ^ 2 * _ + a * _ ^ 2 * _ + F1 3 * _ * _ ^ 2 +
          b * _ * _ * _ + F1 6 * _ ^ 3 + c * _ ^ 2 * _ = _
        linear_combination hlin_z
      · push Not at ha
        have hb : b ≠ 0 := by intro hb0; rw [ha, hb0] at hdisc; norm_num at hdisc
        let m : Mat3 := Matrix.of ![
          ![1, -c / b, 0],
          ![0, 1, 0],
          ![0, 0, b⁻¹]]
        have hm_det : m.det ≠ 0 := by
          rw [Matrix.det_fin_three]; simp only [m, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, sub_zero, add_zero, one_mul]
          exact inv_ne_zero hb
        let ginv : GL3 := ⟨m, hm_det⟩
        refine ⟨ginv.inv, ?_⟩
        have hinv_inv : ginv.inv.inv.mat = m := by
          dsimp only [GL3.inv, ginv]; exact Matrix.nonsing_inv_nonsing_inv m (isUnit_iff_ne_zero.mpr hm_det)
        refine cubic_z_coeffs_of_form _ (fun x y => evalCubic F1 (x + (-c / b) * y, y, 0)) 0 1 0 (fun x y z => ?_)
        rw [evalCubic_pullback, hinv_inv]
        have hact : actVec m (x, y, z) = (x + (-c / b) * y, y, b⁻¹ * z) := by
          simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        rw [hact]
        simp only [evalCubic, h5, h8, h9, mul_zero, zero_mul, add_zero, zero_add, one_mul]
        change F1 0 * _ ^ 3 + F1 1 * _ ^ 2 * _ + a * _ ^ 2 * _ + F1 3 * _ * _ ^ 2 +
          b * _ * _ * _ + F1 6 * _ ^ 3 + c * _ ^ 2 * _ = _
        rw [ha]; field_simp [hb]; ring
    obtain ⟨g1, hg2, hg4, hg5, hg7, hg8, hg9⟩ := hreduce_xy
    generalize hF2_def : pullbackCubic g1.inv.mat F1 = F2
    rw [hF2_def] at hg2 hg4 hg5 hg7 hg8 hg9
    have hF2_irred : IsIrredCubic F2 := hF2_def ▸ isIrredCubic_pullback_inv g1 F1 hF1_irred
    obtain ⟨g2, c0, hc0, hg2_eq⟩ := nodal_reduce F2 hF2_irred hg2 hg4 hg5 hg7 hg8 hg9
    refine ⟨g2.mul (g1.mul g0), c0, hc0, fun v => ?_⟩
    rw [pullbackCubic_mul_inv_eq, pullbackCubic_mul_inv_eq, hF1_def, hF2_def]; exact hg2_eq v
  · push Not at hdisc
    rcases eq_or_lt_of_le hdisc with hdisc0 | hdisc_neg
    · right; left
      have hreduce_y2 : ∃ (g1 : GL3),
          (pullbackCubic g1.inv.mat F1) 2 = 0 ∧ (pullbackCubic g1.inv.mat F1) 4 = 0 ∧
          (pullbackCubic g1.inv.mat F1) 5 = 0 ∧ (pullbackCubic g1.inv.mat F1) 7 = 1 ∧
          (pullbackCubic g1.inv.mat F1) 8 = 0 ∧ (pullbackCubic g1.inv.mat F1) 9 = 0 := by
        by_cases hc : c ≠ 0
        · let m : Mat3 := Matrix.of ![
            ![1, 0, 0],
            ![-b / (2 * c), 1, 0],
            ![0, 0, c⁻¹]]
          have hm_det : m.det ≠ 0 := by
            rw [Matrix.det_fin_three]; simp only [m, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, sub_zero, add_zero, one_mul]
            exact inv_ne_zero hc
          let ginv : GL3 := ⟨m, hm_det⟩
          refine ⟨ginv.inv, ?_⟩
          have hinv_inv : ginv.inv.inv.mat = m := by
            dsimp only [GL3.inv, ginv]; exact Matrix.nonsing_inv_nonsing_inv m (isUnit_iff_ne_zero.mpr hm_det)
          refine cubic_z_coeffs_of_form _ (fun x y => evalCubic F1 (x, -b / (2 * c) * x + y, 0)) 0 0 1 (fun x y z => ?_)
          rw [evalCubic_pullback, hinv_inv]
          have hact : actVec m (x, y, z) = (x, -b / (2 * c) * x + y, c⁻¹ * z) := by
            simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [hact]
          simp only [evalCubic, h5, h8, h9, mul_zero, zero_mul, add_zero, zero_add, one_mul]
          change F1 0 * _ ^ 3 + F1 1 * _ ^ 2 * _ + a * _ ^ 2 * _ + F1 3 * _ * _ ^ 2 +
            b * _ * _ * _ + F1 6 * _ ^ 3 + c * _ ^ 2 * _ = _
          have ha_eq : a = b ^ 2 / (4 * c) := by field_simp [hc]; linarith
          rw [ha_eq]; field_simp [hc]; ring
        · push Not at hc
          have hb0 : b = 0 := by rw [hc, mul_zero, sub_zero] at hdisc0; exact sq_eq_zero_iff.mp hdisc0
          have ha : a ≠ 0 := fun ha0 => hq_ne ⟨ha0, hb0, hc⟩
          let m : Mat3 := Matrix.of ![
            ![0, 1, 0],
            ![1, 0, 0],
            ![0, 0, a⁻¹]]
          have hm_det : m.det ≠ 0 := by
            rw [Matrix.det_fin_three]; simp only [m, Matrix.of_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, sub_zero, add_zero, one_mul, zero_sub]
            exact neg_ne_zero.mpr (inv_ne_zero ha)
          let ginv : GL3 := ⟨m, hm_det⟩
          refine ⟨ginv.inv, ?_⟩
          have hinv_inv : ginv.inv.inv.mat = m := by
            dsimp only [GL3.inv, ginv]; exact Matrix.nonsing_inv_nonsing_inv m (isUnit_iff_ne_zero.mpr hm_det)
          refine cubic_z_coeffs_of_form _ (fun x y => evalCubic F1 (y, x, 0)) 0 0 1 (fun x y z => ?_)
          rw [evalCubic_pullback, hinv_inv]
          have hact : actVec m (x, y, z) = (y, x, a⁻¹ * z) := by
            simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [hact]
          simp only [evalCubic, h5, h8, h9, mul_zero, zero_mul, add_zero, zero_add, one_mul]
          change F1 0 * _ ^ 3 + F1 1 * _ ^ 2 * _ + a * _ ^ 2 * _ + F1 3 * _ * _ ^ 2 +
            b * _ * _ * _ + F1 6 * _ ^ 3 + c * _ ^ 2 * _ = _
          rw [hb0, hc]; field_simp [ha]; ring
      obtain ⟨g1, hg2, hg4, hg5, hg7, hg8, hg9⟩ := hreduce_y2
      generalize hF2_def : pullbackCubic g1.inv.mat F1 = F2
      rw [hF2_def] at hg2 hg4 hg5 hg7 hg8 hg9
      have hF2_irred : IsIrredCubic F2 := hF2_def ▸ isIrredCubic_pullback_inv g1 F1 hF1_irred
      obtain ⟨g2, c0, hc0, hg2_eq⟩ := cuspidal_reduce F2 hF2_irred hg2 hg4 hg5 hg7 hg8 hg9
      refine ⟨g2.mul (g1.mul g0), c0, hc0, fun v => ?_⟩
      rw [pullbackCubic_mul_inv_eq, pullbackCubic_mul_inv_eq, hF1_def, hF2_def]; exact hg2_eq v
    · right; right
      have ha_ne : a ≠ 0 := by intro ha0; rw [ha0, mul_zero, zero_mul, sub_zero] at hdisc_neg; nlinarith [sq_nonneg b]
      have h4ac : 0 < 4 * a * c - b ^ 2 := by linarith
      have hc'_pos : 0 < (4 * a * c - b ^ 2) / (4 * a ^ 2) := div_pos h4ac (by positivity)
      set r := Real.sqrt ((4 * a * c - b ^ 2) / (4 * a ^ 2))
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hc'_pos
      have hr_ne : r ≠ 0 := ne_of_gt hr_pos
      have hr_sq : r ^ 2 = (4 * a * c - b ^ 2) / (4 * a ^ 2) := Real.sq_sqrt (le_of_lt hc'_pos)
      let m : Mat3 := Matrix.of ![
        ![1, -b / (2 * a * r), 0],
        ![0, r⁻¹, 0],
        ![0, 0, a⁻¹]]
      have hm_det : m.det ≠ 0 := by
        rw [Matrix.det_fin_three]; simp only [m, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, sub_zero, add_zero, one_mul]
        exact mul_ne_zero (inv_ne_zero hr_ne) (inv_ne_zero ha_ne)
      let ginv : GL3 := ⟨m, hm_det⟩
      have hinv_inv : ginv.inv.inv.mat = m := by
        dsimp only [GL3.inv, ginv]; exact Matrix.nonsing_inv_nonsing_inv m (isUnit_iff_ne_zero.mpr hm_det)
      have hcoeffs := cubic_z_coeffs_of_form (pullbackCubic ginv.inv.inv.mat F1)
        (fun x y => evalCubic F1 (x + -b / (2 * a * r) * y, r⁻¹ * y, 0)) 1 0 1 (fun x y z => by
          rw [evalCubic_pullback, hinv_inv]
          have hact : actVec m (x, y, z) = (x + -b / (2 * a * r) * y, r⁻¹ * y, a⁻¹ * z) := by
            simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
          rw [hact]
          simp only [evalCubic, h5, h8, h9, mul_zero, zero_mul, add_zero, one_mul]
          change F1 0 * _ ^ 3 + F1 1 * _ ^ 2 * _ + a * _ ^ 2 * _ + F1 3 * _ * _ ^ 2 +
            b * _ * _ * _ + F1 6 * _ ^ 3 + c * _ ^ 2 * _ = _
          have hq_id : a * (x + -b / (2 * a * r) * y) ^ 2 + b * (x + -b / (2 * a * r) * y) * (r⁻¹ * y) +
              c * (r⁻¹ * y) ^ 2 = a * (x ^ 2 + y ^ 2) := by
            field_simp [ha_ne, hr_ne]
            have hsq2 : 4 * a ^ 2 * r ^ 2 = 4 * a * c - b ^ 2 := by rw [hr_sq]; field_simp [ha_ne]
            linear_combination -y ^ 2 * hsq2
          have hq_z : (a * (x + -b / (2 * a * r) * y) ^ 2 + b * (x + -b / (2 * a * r) * y) * (r⁻¹ * y) +
              c * (r⁻¹ * y) ^ 2) * (a⁻¹ * z) = (x ^ 2 + y ^ 2) * z := by
            rw [hq_id]; field_simp [ha_ne]
          linear_combination hq_z)
      obtain ⟨hg2, hg4, hg5, hg7, hg8, hg9⟩ := hcoeffs
      generalize hF2_def : pullbackCubic ginv.inv.inv.mat F1 = F2
      rw [hF2_def] at hg2 hg4 hg5 hg7 hg8 hg9
      have hF2_irred : IsIrredCubic F2 := hF2_def ▸ isIrredCubic_pullback_inv ginv.inv F1 hF1_irred
      obtain ⟨g2, c0, hc0, hg2_eq⟩ := acnodal_reduce F2 hF2_irred hg2 hg4 hg5 hg7 hg8 hg9
      refine ⟨g2.mul (ginv.inv.mul g0), c0, hc0, fun v => ?_⟩
      rw [pullbackCubic_mul_inv_eq, pullbackCubic_mul_inv_eq, hF1_def, hF2_def]; exact hg2_eq v

end Conjectures.Goldbach.GreenTao2013
