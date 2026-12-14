import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.ConicNormalForm

namespace Conjectures.Goldbach.GreenTao2013

lemma exists_gl3_line_point_to_z0_y (l p0 : RP2) (hinc : incident p0 l) :
    ∃ g : GL3, actLine g l = lineZ0 ∧ actRP2 g p0 = mkRP2 (0, 1, 0) unit_y_ne_zero := by
  obtain ⟨g0, hg0⟩ := exists_gl3_line_to_z0 l
  let q := actRP2 g0 p0
  have hqz : (repVec q).2.2 = 0 := by
    have h1 : incident q lineZ0 := by rw [← hg0, incident_actRP2]; exact hinc
    rw [← mkRP2_repVec q, lineZ0, incident_mkRP2] at h1; simpa [dot3] using h1
  set a := (repVec q).1
  set b := (repVec q).2.1
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h0
    have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact repVec_ne_zero q (Prod.ext ha0 (Prod.ext hb0 hqz))
  let m : Mat3 := Matrix.of ![
    ![b, -a, 0],
    ![a, b, 0],
    ![0, 0, 1]]
  have hm_det : m.det ≠ 0 := by
    rw [Matrix.det_fin_three]; simp only [m, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    convert hab using 1; ring
  let g1 : GL3 := ⟨m, hm_det⟩
  refine ⟨g1.mul g0, ?_, ?_⟩
  · rw [actLine_mul, hg0]
    refine actLine_lineZ0_of_z_zero g1 ?_ ?_ <;>
    · simp [g1, actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [actRP2_mul]
    change actRP2 g1 q = mkRP2 (0, 1, 0) unit_y_ne_zero
    rw [← mkRP2_repVec q, actRP2_mkRP2]
    refine (mkRP2_eq_iff _ _).mpr ⟨(a ^ 2 + b ^ 2)⁻¹, inv_ne_zero hab, ?_⟩
    have hv : actVec m (repVec q) = (0, a ^ 2 + b ^ 2, 0) := by
      simp only [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hqz]
      refine Prod.ext (by change b * a + -a * b + 0 * 0 = 0; ring)
        (Prod.ext (by change a * a + b * b + 0 * 0 = a ^ 2 + b ^ 2; ring) (by ring))
    change (0, 1, 0) = smul3 (a ^ 2 + b ^ 2)⁻¹ (actVec m (repVec q))
    rw [hv]; simp only [smul3, mul_zero, inv_mul_cancel₀ hab]

lemma exists_gl3_line_two_points (l p0 p1 : RP2) (hne : p0 ≠ p1)
    (hi0 : incident p0 l) (hi1 : incident p1 l) :
    ∃ g : GL3, actLine g l = lineZ0 ∧
      actRP2 g p0 = mkRP2 (1, 0, 0) unit_x_ne_zero ∧
      actRP2 g p1 = mkRP2 (0, 1, 0) unit_y_ne_zero := by
  obtain ⟨g0, hg0, hp1⟩ := exists_gl3_line_point_to_z0_y l p1 hi1
  let q := actRP2 g0 p0
  have hqz : (repVec q).2.2 = 0 := by
    have h1 : incident q lineZ0 := by rw [← hg0, incident_actRP2]; exact hi0
    rw [← mkRP2_repVec q, lineZ0, incident_mkRP2] at h1; simpa [dot3] using h1
  set a := (repVec q).1
  set b := (repVec q).2.1
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hb_ne : b ≠ 0 := fun hb0 => repVec_ne_zero q (Prod.ext ha0 (Prod.ext hb0 hqz))
    have hq_eq : q = mkRP2 (0, 1, 0) unit_y_ne_zero := by
      rw [← mkRP2_repVec q]
      refine (mkRP2_eq_iff _ _).mpr ⟨b⁻¹, inv_ne_zero hb_ne, ?_⟩
      refine Prod.ext (by change (0 : ℝ) = b⁻¹ * a; rw [ha0, mul_zero])
        (Prod.ext (by change (1 : ℝ) = b⁻¹ * b; exact (inv_mul_cancel₀ hb_ne).symm)
          (by simp [smul3, hqz]))
    exact hne (actRP2_injective g0 (hq_eq.trans hp1.symm))
  let m : Mat3 := Matrix.of ![
    ![1, 0, 0],
    ![-b / a, 1, 0],
    ![0, 0, 1]]
  have hm_det : m.det = 1 := by rw [Matrix.det_fin_three]; simp [m]
  let g1 : GL3 := ⟨m, by rw [hm_det]; norm_num⟩
  refine ⟨g1.mul g0, ?_, ?_, ?_⟩
  · rw [actLine_mul, hg0]
    refine actLine_lineZ0_of_z_zero g1 ?_ ?_ <;>
    · simp [g1, actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [actRP2_mul]
    change actRP2 g1 q = mkRP2 (1, 0, 0) unit_x_ne_zero
    rw [← mkRP2_repVec q, actRP2_mkRP2]
    refine (mkRP2_eq_iff _ _).mpr ⟨a⁻¹, inv_ne_zero ha_ne, ?_⟩
    have hv : actVec m (repVec q) = (a, 0, 0) := by
      simp only [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hqz]
      refine Prod.ext (by change 1 * a + 0 * b + 0 * 0 = a; ring)
        (Prod.ext (by change (-b / a) * a + 1 * b + 0 * 0 = 0; field_simp [ha_ne]; ring) (by ring))
    change (1, 0, 0) = smul3 a⁻¹ (actVec m (repVec q))
    rw [hv]; simp only [smul3, mul_zero, inv_mul_cancel₀ ha_ne]
  · rw [actRP2_mul, hp1, actRP2_mkRP2]
    refine (mkRP2_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
    simp [g1, actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, smul3]

lemma conic_case1_normal_form (Q : QuadForm) (hQ : IsIrredQuad Q) (l p0 : RP2)
    (hp0_v : vanishesQuad Q p0) (hp0_i : incident p0 l)
    (hpts : ∃ p1 : RP2, p1 ≠ p0 ∧ vanishesQuad Q p1)
    (huniq : ∀ p : RP2, vanishesQuad Q p → incident p l → p = p0) :
    ∃ g : GL3, actLine g l = lineZ0 ∧
      actRP2 g p0 = mkRP2 (0, 1, 0) unit_y_ne_zero ∧
      ∀ p : RP2, vanishesQuad Q p ↔
        (repVec (actRP2 g p)).1 ^ 2 =
          (repVec (actRP2 g p)).2.1 * (repVec (actRP2 g p)).2.2 := by
  obtain ⟨g0, hg0, hp0⟩ := exists_gl3_line_point_to_z0_y l p0 hp0_i
  let Q1 := pullbackQuad g0.inv.mat Q
  have hQ1_irred : IsIrredQuad Q1 := isIrredQuad_pullback_inv g0 Q hQ
  have hc0 : Q1 3 = 0 := by
    have hv : vanishesQuad Q1 (mkRP2 (0, 1, 0) unit_y_ne_zero) := by
      rw [← hp0, vanishesQuad_pullback_inv]; exact hp0_v
    change evalQuad Q1 (0, 1, 0) = 0 at hv; simpa [evalQuad] using hv
  have hb0 : Q1 1 = 0 := by
    by_contra hb_ne
    have hv : (-Q1 1, Q1 0, (0 : ℝ)) ≠ (0, 0, 0) := fun h =>
      hb_ne (neg_eq_zero.mp (congrArg (fun v : Vec3 => v.1) h))
    let q := mkRP2 (-Q1 1, Q1 0, 0) hv
    have hqi : incident (actRP2 g0.inv q) l := by
      rw [← incident_actRP2 g0, actRP2_inv_right, hg0, lineZ0, incident_mkRP2]; simp [dot3]
    have hqv : vanishesQuad Q (actRP2 g0.inv q) := by
      rw [← vanishesQuad_pullback_inv g0, actRP2_inv_right]
      change evalQuad Q1 (-Q1 1, Q1 0, 0) = 0; simp only [evalQuad, hc0]; ring
    have heq := congrArg (actRP2 g0) (huniq _ hqv hqi)
    rw [actRP2_inv_right, hp0] at heq
    obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp heq.symm
    have : -Q1 1 = c * 0 := congrArg (fun v : Vec3 => v.1) hc
    exact hb_ne (by linarith)
  have ha_ne : Q1 0 ≠ 0 := by
    intro ha0
    obtain ⟨k, hk, hkv⟩ := (mkRP2_eq_iff unit_z_ne_zero (repVec_ne_zero lineZ0)).mp (mkRP2_repVec lineZ0).symm
    apply hQ1_irred.2 lineZ0 (fun i => k⁻¹ * (![Q1 2, Q1 4, Q1 5] : LinForm) i)
    refine quadForm_ext_eval fun w => ?_
    rw [evalQuad_mulLinLin, evalLin_linOfLine, hkv]
    simp only [evalQuad, evalLin, dot3, smul3, ha0, hb0, hc0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    have hcan : k * w.2.2 * (k⁻¹ * Q1 2 * w.1 + k⁻¹ * Q1 4 * w.2.1 + k⁻¹ * Q1 5 * w.2.2) =
        (k * k⁻¹) * (Q1 2 * w.1 * w.2.2 + Q1 4 * w.2.1 * w.2.2 + Q1 5 * w.2.2 ^ 2) := by ring
    rw [hcan, mul_inv_cancel₀ hk, one_mul]
  have he_ne : Q1 4 ≠ 0 := by
    intro he0
    set a := Q1 0; set d := Q1 2; set f := Q1 5
    have hdisc_neg : d ^ 2 - 4 * a * f < 0 := by
      by_contra hge; push Not at hge
      let r1 := (-d + Real.sqrt (d ^ 2 - 4 * a * f)) / (2 * a)
      let r2 := (-d - Real.sqrt (d ^ 2 - 4 * a * f)) / (2 * a)
      have hv1 : ((1 : ℝ), (0 : ℝ), -r1) ≠ (0, 0, 0) := fun h => one_ne_zero (congrArg (fun v : Vec3 => v.1) h)
      let l1 := mkRP2 (1, 0, -r1) hv1
      obtain ⟨k, hk, hkv⟩ := (mkRP2_eq_iff hv1 (repVec_ne_zero l1)).mp (mkRP2_repVec l1).symm
      apply hQ1_irred.2 l1 (fun i => k⁻¹ * (![a, 0, -a * r2] : LinForm) i)
      refine quadForm_ext_eval fun w => ?_
      rw [evalQuad_mulLinLin, evalLin_linOfLine, hkv]
      simp only [evalQuad, evalLin, dot3, smul3, hb0, hc0, he0, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero]
      have hsq : Real.sqrt (d ^ 2 - 4 * a * f) ^ 2 = d ^ 2 - 4 * a * f := Real.sq_sqrt hge
      have hsum : r1 + r2 = -d / a := by dsimp only [r1, r2]; field_simp [ha_ne]; ring
      have hprod : r1 * r2 = f / a := by
        dsimp only [r1, r2]; field_simp [ha_ne]; linear_combination -hsq
      have hcan : (k * 1 * w.1 + k * -r1 * w.2.2) * (k⁻¹ * a * w.1 + k⁻¹ * (-a * r2) * w.2.2) =
          (k * k⁻¹) * (a * w.1 ^ 2 - a * (r1 + r2) * w.1 * w.2.2 + a * (r1 * r2) * w.2.2 ^ 2) := by ring
      rw [hcan, mul_inv_cancel₀ hk, one_mul, hsum, hprod]
      field_simp [ha_ne]; ring
    obtain ⟨p1, hp1_ne, hp1_v⟩ := hpts
    have hv1 : evalQuad Q1 (repVec (actRP2 g0 p1)) = 0 := by
      rw [← vanishesQuad_iff, vanishesQuad_pullback_inv]; exact hp1_v
    set u := repVec (actRP2 g0 p1)
    have hu_eq : a * u.1 ^ 2 + d * u.1 * u.2.2 + f * u.2.2 ^ 2 = 0 := by
      simp only [evalQuad, hb0, hc0, he0, zero_mul, add_zero] at hv1
      exact hv1
    have huz0 : u.2.2 = 0 := by
      by_contra hz
      have hsq_pos : 0 < (4 * a * f - d ^ 2) * u.2.2 ^ 2 :=
        mul_pos (by linarith) (sq_pos_of_ne_zero hz)
      have hid : (2 * a * u.1 + d * u.2.2) ^ 2 + (4 * a * f - d ^ 2) * u.2.2 ^ 2 =
          4 * a * (a * u.1 ^ 2 + d * u.1 * u.2.2 + f * u.2.2 ^ 2) := by ring
      rw [hu_eq, mul_zero] at hid
      nlinarith [sq_nonneg (2 * a * u.1 + d * u.2.2)]
    have hinc1 : incident p1 l := by
      rw [← incident_actRP2 g0, hg0, ← mkRP2_repVec (actRP2 g0 p1), lineZ0, incident_mkRP2]
      simp [dot3, u, huz0]
    exact hp1_ne (huniq p1 hp1_v hinc1)
  set a := Q1 0; set d := Q1 2; set e := Q1 4; set f := Q1 5
  let m : Mat3 := Matrix.of ![
    ![1, 0, d / (2 * a)],
    ![0, -e / a, -(f - d ^ 2 / (4 * a)) / a],
    ![0, 0, 1]]
  have hm_det : m.det ≠ 0 := by
    rw [Matrix.det_fin_three]; simp only [m, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, sub_zero, add_zero, one_mul, mul_one]
    exact div_ne_zero (neg_ne_zero.mpr he_ne) ha_ne
  let g1 : GL3 := ⟨m, hm_det⟩
  let g : GL3 := g1.mul g0
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [actLine_mul, hg0]
    refine actLine_lineZ0_of_z_zero g1 ?_ ?_ <;>
    · simp [g1, actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [actRP2_mul, hp0, actRP2_mkRP2]
    refine (mkRP2_eq_iff _ _).mpr ⟨(-e / a)⁻¹, inv_ne_zero (div_ne_zero (neg_ne_zero.mpr he_ne) ha_ne), ?_⟩
    have hv : actVec m (0, 1, 0) = (0, -e / a, 0) := by
      simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change (0, 1, 0) = smul3 (-e / a)⁻¹ (actVec m (0, 1, 0))
    rw [hv]; simp only [smul3, mul_zero, inv_mul_cancel₀ (div_ne_zero (neg_ne_zero.mpr he_ne) ha_ne)]
  · intro p
    rw [← vanishesQuad_pullback_inv g0 Q p, vanishesQuad_iff]
    have hrep : actRP2 g p = mkRP2 (actVec m (repVec (actRP2 g0 p)))
        (actVec_ne_zero g1 (repVec_ne_zero (actRP2 g0 p))) := by
      conv_lhs => rw [show actRP2 g p = actRP2 g1 (actRP2 g0 p) from actRP2_mul g1 g0 p,
        ← mkRP2_repVec (actRP2 g0 p), actRP2_mkRP2]
    obtain ⟨k, hk, hkv⟩ := (mkRP2_eq_iff _ (repVec_ne_zero (actRP2 g p))).mp
      (hrep.symm.trans (mkRP2_repVec (actRP2 g p)).symm)
    set u := repVec (actRP2 g0 p)
    have h1 : (actVec m u).1 = u.1 + d / (2 * a) * u.2.2 := by
      simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h2 : (actVec m u).2.1 = (-e / a) * u.2.1 + (-(f - d ^ 2 / (4 * a)) / a) * u.2.2 := by
      simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h3 : (actVec m u).2.2 = u.2.2 := by
      simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hid : a * ((actVec m u).1 ^ 2 - (actVec m u).2.1 * (actVec m u).2.2) = evalQuad Q1 u := by
      rw [h1, h2, h3]
      simp only [evalQuad, hb0, hc0, zero_mul, add_zero]
      change a * ((u.1 + d / (2 * a) * u.2.2) ^ 2 - ((-e / a) * u.2.1 + -(f - d ^ 2 / (4 * a)) / a * u.2.2) * u.2.2) =
        a * u.1 ^ 2 + d * u.1 * u.2.2 + e * u.2.1 * u.2.2 + f * u.2.2 ^ 2
      field_simp [ha_ne]; ring
    have hsq : (repVec (actRP2 g p)).1 ^ 2 - (repVec (actRP2 g p)).2.1 * (repVec (actRP2 g p)).2.2 =
        k ^ 2 * ((actVec m u).1 ^ 2 - (actVec m u).2.1 * (actVec m u).2.2) := by
      rw [hkv]; simp only [smul3]; ring
    constructor
    · intro h0
      have : (actVec m u).1 ^ 2 - (actVec m u).2.1 * (actVec m u).2.2 = 0 :=
        (mul_eq_zero.mp (hid.trans h0)).resolve_left ha_ne
      rw [this, mul_zero] at hsq; linarith
    · intro heq
      have h0 : k ^ 2 * ((actVec m u).1 ^ 2 - (actVec m u).2.1 * (actVec m u).2.2) = 0 := by linarith
      have h1' := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hk)
      rw [← hid, h1', mul_zero]

lemma conic_case2_normal_form (Q : QuadForm) (hQ : IsIrredQuad Q) (l p0 p1 : RP2)
    (hne : p0 ≠ p1) (hp0_v : vanishesQuad Q p0) (hp0_i : incident p0 l)
    (hp1_v : vanishesQuad Q p1) (hp1_i : incident p1 l) :
    ∃ g : GL3, actLine g l = lineZ0 ∧
      actRP2 g p0 = mkRP2 (1, 0, 0) unit_x_ne_zero ∧
      actRP2 g p1 = mkRP2 (0, 1, 0) unit_y_ne_zero ∧
      ∀ p : RP2, vanishesQuad Q p ↔
        (repVec (actRP2 g p)).1 * (repVec (actRP2 g p)).2.1 =
          (repVec (actRP2 g p)).2.2 ^ 2 := by
  obtain ⟨g0, hg0, hp0, hp1⟩ := exists_gl3_line_two_points l p0 p1 hne hp0_i hp1_i
  let Q1 := pullbackQuad g0.inv.mat Q
  have hQ1_irred : IsIrredQuad Q1 := isIrredQuad_pullback_inv g0 Q hQ
  have ha0 : Q1 0 = 0 := by
    have hv : vanishesQuad Q1 (mkRP2 (1, 0, 0) unit_x_ne_zero) := by
      rw [← hp0, vanishesQuad_pullback_inv]; exact hp0_v
    change evalQuad Q1 (1, 0, 0) = 0 at hv; simpa [evalQuad] using hv
  have hc0 : Q1 3 = 0 := by
    have hv : vanishesQuad Q1 (mkRP2 (0, 1, 0) unit_y_ne_zero) := by
      rw [← hp1, vanishesQuad_pullback_inv]; exact hp1_v
    change evalQuad Q1 (0, 1, 0) = 0 at hv; simpa [evalQuad] using hv
  have hb_ne : Q1 1 ≠ 0 := by
    intro hb0
    obtain ⟨k, hk, hkv⟩ := (mkRP2_eq_iff unit_z_ne_zero (repVec_ne_zero lineZ0)).mp (mkRP2_repVec lineZ0).symm
    apply hQ1_irred.2 lineZ0 (fun i => k⁻¹ * (![Q1 2, Q1 4, Q1 5] : LinForm) i)
    refine quadForm_ext_eval fun w => ?_
    rw [evalQuad_mulLinLin, evalLin_linOfLine, hkv]
    simp only [evalQuad, evalLin, dot3, smul3, ha0, hb0, hc0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    have hcan : k * w.2.2 * (k⁻¹ * Q1 2 * w.1 + k⁻¹ * Q1 4 * w.2.1 + k⁻¹ * Q1 5 * w.2.2) =
        (k * k⁻¹) * (Q1 2 * w.1 * w.2.2 + Q1 4 * w.2.1 * w.2.2 + Q1 5 * w.2.2 ^ 2) := by ring
    rw [hcan, mul_inv_cancel₀ hk, one_mul]
  set b := Q1 1; set d := Q1 2; set e := Q1 4; set f := Q1 5
  set f' := f - d * e / b
  have hf'_ne : f' ≠ 0 := by
    intro hf'0
    have hv1 : ((1 : ℝ), (0 : ℝ), e / b) ≠ (0, 0, 0) := fun h => one_ne_zero (congrArg (fun v : Vec3 => v.1) h)
    let l1 := mkRP2 (1, 0, e / b) hv1
    obtain ⟨k, hk, hkv⟩ := (mkRP2_eq_iff hv1 (repVec_ne_zero l1)).mp (mkRP2_repVec l1).symm
    apply hQ1_irred.2 l1 (fun i => k⁻¹ * (![0, b, d] : LinForm) i)
    refine quadForm_ext_eval fun w => ?_
    rw [evalQuad_mulLinLin, evalLin_linOfLine, hkv]
    simp only [evalQuad, evalLin, dot3, smul3, ha0, hc0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, add_zero, zero_add, mul_one]
    have hf_eq : f = d * e / b := sub_eq_zero.mp hf'0
    have hcan : (k * w.1 + k * (e / b) * w.2.2) * (k⁻¹ * b * w.2.1 + k⁻¹ * d * w.2.2) =
        (k * k⁻¹) * (b * w.1 * w.2.1 + d * w.1 * w.2.2 + e * w.2.1 * w.2.2 + (d * e / b) * w.2.2 ^ 2) := by
      field_simp [hb_ne]; ring
    rw [hcan, mul_inv_cancel₀ hk, one_mul]; change b * w.1 * w.2.1 + d * w.1 * w.2.2 + e * w.2.1 * w.2.2 + f * w.2.2 ^ 2 = _; rw [hf_eq]
  let m : Mat3 := Matrix.of ![
    ![1, 0, e / b],
    ![0, -b / f', -d / f'],
    ![0, 0, 1]]
  have hm_det : m.det ≠ 0 := by
    rw [Matrix.det_fin_three]; simp only [m, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, sub_zero, add_zero, one_mul, mul_one]
    exact div_ne_zero (neg_ne_zero.mpr hb_ne) hf'_ne
  let g1 : GL3 := ⟨m, hm_det⟩
  let g : GL3 := g1.mul g0
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · rw [actLine_mul, hg0]
    refine actLine_lineZ0_of_z_zero g1 ?_ ?_ <;>
    · simp [g1, actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · rw [actRP2_mul, hp0, actRP2_mkRP2]
    refine (mkRP2_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
    simp [g1, actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, smul3]
  · rw [actRP2_mul, hp1, actRP2_mkRP2]
    refine (mkRP2_eq_iff _ _).mpr ⟨(-b / f')⁻¹, inv_ne_zero (div_ne_zero (neg_ne_zero.mpr hb_ne) hf'_ne), ?_⟩
    have hv : actVec m (0, 1, 0) = (0, -b / f', 0) := by
      simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change (0, 1, 0) = smul3 (-b / f')⁻¹ (actVec m (0, 1, 0))
    rw [hv]; simp only [smul3, mul_zero, inv_mul_cancel₀ (div_ne_zero (neg_ne_zero.mpr hb_ne) hf'_ne)]
  · intro p
    rw [← vanishesQuad_pullback_inv g0 Q p, vanishesQuad_iff]
    have hrep : actRP2 g p = mkRP2 (actVec m (repVec (actRP2 g0 p)))
        (actVec_ne_zero g1 (repVec_ne_zero (actRP2 g0 p))) := by
      conv_lhs => rw [show actRP2 g p = actRP2 g1 (actRP2 g0 p) from actRP2_mul g1 g0 p,
        ← mkRP2_repVec (actRP2 g0 p), actRP2_mkRP2]
    obtain ⟨k, hk, hkv⟩ := (mkRP2_eq_iff _ (repVec_ne_zero (actRP2 g p))).mp
      (hrep.symm.trans (mkRP2_repVec (actRP2 g p)).symm)
    set u := repVec (actRP2 g0 p)
    have h1 : (actVec m u).1 = u.1 + e / b * u.2.2 := by
      simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h2 : (actVec m u).2.1 = (-b / f') * u.2.1 + (-d / f') * u.2.2 := by
      simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h3 : (actVec m u).2.2 = u.2.2 := by
      simp [actVec, m, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hid : (-f') * ((actVec m u).1 * (actVec m u).2.1 - (actVec m u).2.2 ^ 2) = evalQuad Q1 u := by
      rw [h1, h2, h3]
      simp only [evalQuad, ha0, hc0, zero_mul, add_zero, zero_add]
      change (-f') * ((u.1 + e / b * u.2.2) * ((-b / f') * u.2.1 + (-d / f') * u.2.2) - u.2.2 ^ 2) =
        b * u.1 * u.2.1 + d * u.1 * u.2.2 + e * u.2.1 * u.2.2 + f * u.2.2 ^ 2
      have hff : f = f' + d * e / b := by dsimp only [f']; ring
      rw [hff]; field_simp [hb_ne, hf'_ne]; ring
    have hsq : (repVec (actRP2 g p)).1 * (repVec (actRP2 g p)).2.1 - (repVec (actRP2 g p)).2.2 ^ 2 =
        k ^ 2 * ((actVec m u).1 * (actVec m u).2.1 - (actVec m u).2.2 ^ 2) := by
      rw [hkv]; simp only [smul3]; ring
    constructor
    · intro h0
      have : (actVec m u).1 * (actVec m u).2.1 - (actVec m u).2.2 ^ 2 = 0 :=
        (mul_eq_zero.mp (hid.trans h0)).resolve_left (neg_ne_zero.mpr hf'_ne)
      rw [this, mul_zero] at hsq; linarith
    · intro heq
      have h0 : k ^ 2 * ((actVec m u).1 * (actVec m u).2.1 - (actVec m u).2.2 ^ 2) = 0 := by linarith
      have h1' := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hk)
      rw [← hid, h1', mul_zero]

end Conjectures.Goldbach.GreenTao2013
