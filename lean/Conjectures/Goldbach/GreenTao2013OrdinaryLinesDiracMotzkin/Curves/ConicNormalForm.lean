import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.CubicComponents

namespace Conjectures.Goldbach.GreenTao2013

lemma unit_y_ne_zero : ((0 : ℝ), (1 : ℝ), (0 : ℝ)) ≠ (0, 0, 0) :=
  fun h => one_ne_zero (congrArg (fun v => v.2.1) h)

def GL3.mul (g1 g2 : GL3) : GL3 where
  mat := g1.mat * g2.mat
  det_ne := by rw [Matrix.det_mul]; exact mul_ne_zero g1.det_ne g2.det_ne

lemma actRP2_mul (g1 g2 : GL3) (p : RP2) :
    actRP2 (g1.mul g2) p = actRP2 g1 (actRP2 g2 p) := by
  induction p using Quotient.ind with
  | _ u =>
    simp only [GL3.mul]
    refine (mkRP2_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
    rw [smul3_one, actVec_mul]

lemma actLine_mul (g1 g2 : GL3) (l : RP2) :
    actLine (g1.mul g2) l = actLine g1 (actLine g2 l) := by
  have h1 : (mkRP2 (1, 0, 0) unit_x_ne_zero) ≠ (mkRP2 (0, 1, 0) unit_y_ne_zero) := by
    intro h; obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp h
    have h1' : (1 : ℝ) = c * 0 := congrArg (fun v => v.2.1) hc
    linarith
  obtain ⟨g0, hg0⟩ := exists_gl3_line_to_z0 l
  let p1 := actRP2 g0.inv (mkRP2 (1, 0, 0) unit_x_ne_zero)
  let p2 := actRP2 g0.inv (mkRP2 (0, 1, 0) unit_y_ne_zero)
  have hp12 : p1 ≠ p2 := fun h => h1 (actRP2_injective g0.inv h)
  have hinc1 : incident p1 l := by
    rw [← incident_actRP2 g0, hg0]; dsimp only [p1]; rw [actRP2_inv_right, lineZ0, incident_mkRP2]
    simp [dot3]
  have hinc2 : incident p2 l := by
    rw [← incident_actRP2 g0, hg0]; dsimp only [p2]; rw [actRP2_inv_right, lineZ0, incident_mkRP2]
    simp [dot3]
  rw [join_unique hp12 hinc1 hinc2, actLine_join (g1.mul g2) hp12, actLine_join g2 hp12,
    actLine_join g1 (fun h => hp12 (actRP2_injective g2 h)), actRP2_mul, actRP2_mul]

lemma actLine_lineZ0_of_z_zero (g : GL3)
    (h0 : (actVec g.mat (1, 0, 0)).2.2 = 0) (h1 : (actVec g.mat (0, 1, 0)).2.2 = 0) :
    actLine g lineZ0 = lineZ0 := by
  have hne : mkRP2 (1, 0, 0) unit_x_ne_zero ≠ mkRP2 (0, 1, 0) unit_y_ne_zero := by
    intro h; obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp h
    have : (1 : ℝ) = c * 0 := congrArg (fun v => v.2.1) hc; linarith
  have hi1 : incident (mkRP2 (1, 0, 0) unit_x_ne_zero) lineZ0 := by
    rw [lineZ0, incident_mkRP2]; simp [dot3]
  have hi2 : incident (mkRP2 (0, 1, 0) unit_y_ne_zero) lineZ0 := by
    rw [lineZ0, incident_mkRP2]; simp [dot3]
  have hne' : actRP2 g (mkRP2 (1, 0, 0) unit_x_ne_zero) ≠
      actRP2 g (mkRP2 (0, 1, 0) unit_y_ne_zero) := fun h => hne (actRP2_injective g h)
  have hj1 : incident (actRP2 g (mkRP2 (1, 0, 0) unit_x_ne_zero)) lineZ0 := by
    rw [actRP2_mkRP2, lineZ0, incident_mkRP2]; simp [dot3, h0]
  have hj2 : incident (actRP2 g (mkRP2 (0, 1, 0) unit_y_ne_zero)) lineZ0 := by
    rw [actRP2_mkRP2, lineZ0, incident_mkRP2]; simp [dot3, h1]
  conv_lhs => rw [join_unique hne hi1 hi2, actLine_join g hne]
  exact (join_unique hne' hj1 hj2).symm

lemma vanishesQuad_pullback_inv (g : GL3) (Q : QuadForm) (p : RP2) :
    vanishesQuad (pullbackQuad g.inv.mat Q) (actRP2 g p) ↔ vanishesQuad Q p := by
  induction p using Quotient.ind with
  | _ u =>
    change evalQuad (pullbackQuad g.inv.mat Q) (actVec g.mat u.1) = 0 ↔ evalQuad Q u.1 = 0
    rw [evalQuad_pullback, ← actVec_mul]
    have hm : g.inv.mat * g.mat = 1 := g.inv_mul
    rw [hm, actVec_one]

lemma isIrredQuad_pullback_inv (g : GL3) (Q : QuadForm) (hQ : IsIrredQuad Q) :
    IsIrredQuad (pullbackQuad g.inv.mat Q) := by
  refine ⟨?_, ?_⟩
  · intro h0; apply hQ.1
    refine quadForm_ext_eval fun v => ?_
    have hv := congrArg (fun R => evalQuad R (actVec g.mat v)) h0
    rw [evalQuad_pullback, ← actVec_mul] at hv
    have hm : g.inv.mat * g.mat = 1 := g.inv_mul
    rw [hm, actVec_one] at hv
    simpa [evalQuad] using hv
  · intro l L' hfac
    let l0 := actLine g.inv l
    have hact_l : actLine g l0 = l := by
      dsimp only [l0]; rw [← actLine_mul]
      have h1 : actRP2 (g.mul g.inv) = id := by
        funext x; rw [actRP2_mul, actRP2_inv_right]; rfl
      have hne : mkRP2 (1, 0, 0) unit_x_ne_zero ≠ mkRP2 (0, 1, 0) unit_y_ne_zero := by
        intro h; obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff _ _).mp h
        have : (1 : ℝ) = c * 0 := congrArg (fun v => v.2.1) hc; linarith
      obtain ⟨g1, hg1⟩ := exists_gl3_line_to_z0 l
      let p1 := actRP2 g1.inv (mkRP2 (1, 0, 0) unit_x_ne_zero)
      let p2 := actRP2 g1.inv (mkRP2 (0, 1, 0) unit_y_ne_zero)
      have hp12 : p1 ≠ p2 := fun h => hne (actRP2_injective g1.inv h)
      have hi1 : incident p1 l := by
        rw [← incident_actRP2 g1, hg1]; dsimp only [p1]; rw [actRP2_inv_right, lineZ0, incident_mkRP2]; simp [dot3]
      have hi2 : incident p2 l := by
        rw [← incident_actRP2 g1, hg1]; dsimp only [p2]; rw [actRP2_inv_right, lineZ0, incident_mkRP2]; simp [dot3]
      rw [join_unique hp12 hi1 hi2, actLine_join _ hp12, h1]; rfl
    have hne_l : mkRP2 (actVec g.mat.transpose (repVec l))
        (actVec_ne_zero ⟨g.mat.transpose, by rw [Matrix.det_transpose]; exact g.det_ne⟩ (repVec_ne_zero l)) = l0 := by
      have h2 : actRP2 g.invTranspose l0 = l := hact_l
      have h3 := congrArg (actRP2 g.invTranspose.inv) h2
      rw [actRP2_inv_left, ← mkRP2_repVec l, actRP2_mkRP2] at h3
      rw [h3]
      refine (mkRP2_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
      rw [smul3_one]
      have hmat : g.invTranspose.inv.mat = g.mat.transpose := by
        dsimp only [GL3.inv, GL3.invTranspose]
        rw [← Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_nonsing_inv g.mat (isUnit_iff_ne_zero.mpr g.det_ne)]
      rw [hmat]
    obtain ⟨c, hc, hlin⟩ := (mkRP2_eq_iff _ (repVec_ne_zero l0)).mp (hne_l.trans (mkRP2_repVec l0).symm)
    let L0 : LinForm := fun i => c⁻¹ * pullbackLin g.mat L' i
    apply hQ.2 l0 L0
    refine quadForm_ext_eval fun v => ?_
    rw [evalQuad_mulLinLin]
    have hev : evalQuad Q v = evalQuad (pullbackQuad g.inv.mat Q) (actVec g.mat v) := by
      rw [evalQuad_pullback, ← actVec_mul]; have hm : g.inv.mat * g.mat = 1 := g.inv_mul; rw [hm, actVec_one]
    rw [hev, hfac, evalQuad_mulLinLin]
    have hl1 : evalLin (linOfLine l0) v = c * evalLin (linOfLine l) (actVec g.mat v) := by
      rw [evalLin_linOfLine, evalLin_linOfLine, hlin, dot3_smul_left, dot3_comm, ← dot3_actVec, dot3_comm]
    have hl2 : evalLin L0 v = c⁻¹ * evalLin L' (actVec g.mat v) := by
      rw [← evalLin_pullback]; simp only [evalLin, L0]; ring
    rw [hl1, hl2]
    have hcan : c * evalLin (linOfLine l) (actVec g.mat v) * (c⁻¹ * evalLin L' (actVec g.mat v)) =
        (c * c⁻¹) * (evalLin (linOfLine l) (actVec g.mat v) * evalLin L' (actVec g.mat v)) := by ring
    rw [hcan, mul_inv_cancel₀ hc, one_mul]

lemma conic_line_inter_card_le_two (Q : QuadForm) (hQ : IsIrredQuad Q) (l : RP2) (S : Finset RP2)
    (hL : ∀ p ∈ S, incident p l) (hV : ∀ p ∈ S, vanishesQuad Q p) : S.card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨L', hfac⟩ := line_quad_bezout Q l S hgt hL hV
  exact hQ.2 l L' hfac

lemma quad_complete_square_id (a b c d e f x y z : ℝ) (ha : a ≠ 0)
    (hc' : c - b ^ 2 / (4 * a) ≠ 0) :
    let c' := c - b ^ 2 / (4 * a)
    let e' := e - b * d / (2 * a)
    let f' := f - d ^ 2 / (4 * a)
    let f'' := f' - e' ^ 2 / (4 * c')
    a * x ^ 2 + b * x * y + d * x * z + c * y ^ 2 + e * y * z + f * z ^ 2 =
      a * (x + b / (2 * a) * y + d / (2 * a) * z) ^ 2 +
      c' * (y + e' / (2 * c') * z) ^ 2 + f'' * z ^ 2 := by
  intro c' e' f' f''
  have h1 : a * x ^ 2 + b * x * y + d * x * z + c * y ^ 2 + e * y * z + f * z ^ 2 =
      a * (x + b / (2 * a) * y + d / (2 * a) * z) ^ 2 + c' * y ^ 2 + e' * y * z + f' * z ^ 2 := by
    dsimp only [c', e', f']; field_simp [ha]; ring
  rw [h1]
  have hc'0 : c' ≠ 0 := hc'
  have h2 : c' * y ^ 2 + e' * y * z + f' * z ^ 2 =
      c' * (y + e' / (2 * c') * z) ^ 2 + f'' * z ^ 2 := by
    dsimp only [f'']; field_simp [hc'0]; ring
  linarith

private lemma quad_diag_step (Q1 : QuadForm) (s : ℝ) (ha_pos : 0 < s * Q1 0)
    (hdisc : 0 < 4 * (s * Q1 0) * (s * Q1 3) - (s * Q1 1) ^ 2) :
    ∃ (gm1 : GL3) (a c' f'' : ℝ),
      0 < a ∧ 0 < c' ∧ actLine gm1 lineZ0 = lineZ0 ∧
      ∀ v : Vec3, s * evalQuad Q1 v =
        a * (actVec gm1.mat v).1 ^ 2 + c' * (actVec gm1.mat v).2.1 ^ 2 +
          f'' * (actVec gm1.mat v).2.2 ^ 2 := by
  set a := s * Q1 0
  set b := s * Q1 1
  set d := s * Q1 2
  set c := s * Q1 3
  set e := s * Q1 4
  set f := s * Q1 5
  set c' := c - b ^ 2 / (4 * a)
  have hc'_pos : 0 < c' := by
    dsimp only [c']; rw [sub_pos, div_lt_iff₀ (by linarith)]; linarith
  set e' := e - b * d / (2 * a)
  set f' := f - d ^ 2 / (4 * a)
  set f'' := f' - e' ^ 2 / (4 * c')
  let m1 : Mat3 := Matrix.of ![
    ![1, b / (2 * a), d / (2 * a)],
    ![0, 1, e' / (2 * c')],
    ![0, 0, 1]]
  have hm1_det : m1.det = 1 := by rw [Matrix.det_fin_three]; simp [m1]
  let gm1 : GL3 := ⟨m1, by rw [hm1_det]; norm_num⟩
  refine ⟨gm1, a, c', f'', ha_pos, hc'_pos, ?_, ?_⟩
  · refine actLine_lineZ0_of_z_zero gm1 ?_ ?_ <;>
    · simp [gm1, actVec, m1, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro v
    have h1 : (actVec m1 v).1 = v.1 + b / (2 * a) * v.2.1 + d / (2 * a) * v.2.2 := by
      simp [actVec, m1, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h2 : (actVec m1 v).2.1 = v.2.1 + e' / (2 * c') * v.2.2 := by
      simp [actVec, m1, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h3 : (actVec m1 v).2.2 = v.2.2 := by
      simp [actVec, m1, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    change s * evalQuad Q1 v = a * (actVec m1 v).1 ^ 2 + c' * (actVec m1 v).2.1 ^ 2 + f'' * (actVec m1 v).2.2 ^ 2
    rw [h1, h2, h3]
    have hcs := quad_complete_square_id a b c d e f v.1 v.2.1 v.2.2 (ne_of_gt ha_pos) (ne_of_gt hc'_pos)
    have hlhs : s * evalQuad Q1 v =
        a * v.1 ^ 2 + b * v.1 * v.2.1 + d * v.1 * v.2.2 +
        c * v.2.1 ^ 2 + e * v.2.1 * v.2.2 + f * v.2.2 ^ 2 := by
      simp only [evalQuad, a, b, c, d, e, f]; ring
    rw [hlhs]; exact hcs

lemma conic_case0_normal_form (Q : QuadForm) (_hQ : IsIrredQuad Q) (l : RP2)
    (hpts : ∃ p1 p2 : RP2, p1 ≠ p2 ∧ vanishesQuad Q p1 ∧ vanishesQuad Q p2)
    (hdisj : ∀ p : RP2, vanishesQuad Q p → ¬ incident p l) :
    ∃ g : GL3, actLine g l = lineZ0 ∧
      ∀ p : RP2, vanishesQuad Q p ↔
        (repVec (actRP2 g p)).1 ^ 2 + (repVec (actRP2 g p)).2.1 ^ 2 =
          (repVec (actRP2 g p)).2.2 ^ 2 := by
  obtain ⟨g0, hg0⟩ := exists_gl3_line_to_z0 l
  let Q1 := pullbackQuad g0.inv.mat Q
  have hQ1_disj : ∀ x y : ℝ, (x, y) ≠ (0, 0) →
      Q1 0 * x ^ 2 + Q1 1 * x * y + Q1 3 * y ^ 2 ≠ 0 := by
    intro x y hxy h0
    have hv : (x, y, (0 : ℝ)) ≠ (0, 0, 0) := fun h =>
      hxy (Prod.ext (congrArg (fun v : Vec3 => v.1) h) (congrArg (fun v : Vec3 => v.2.1) h))
    let q := mkRP2 (x, y, 0) hv
    have hinc : incident (actRP2 g0.inv q) l := by
      rw [← incident_actRP2 g0, actRP2_inv_right, hg0, lineZ0, incident_mkRP2]; simp [dot3]
    have hvan : vanishesQuad Q (actRP2 g0.inv q) := by
      rw [← vanishesQuad_pullback_inv g0, actRP2_inv_right]
      change evalQuad Q1 (x, y, 0) = 0
      simp only [evalQuad, mul_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]; exact h0
    exact hdisj _ hvan hinc
  have ha_ne : Q1 0 ≠ 0 := by have := hQ1_disj 1 0 (by simp); simpa using this
  let s : ℝ := if 0 < Q1 0 then 1 else -1
  have hs_ne : s ≠ 0 := by dsimp only [s]; split_ifs <;> norm_num
  have ha_pos : 0 < s * Q1 0 := by
    dsimp only [s]; split_ifs with h
    · linarith
    · push Not at h; have : Q1 0 < 0 := lt_of_le_of_ne h ha_ne; linarith
  have hdisc : 0 < 4 * (s * Q1 0) * (s * Q1 3) - (s * Q1 1) ^ 2 := by
    set a := s * Q1 0
    set b := s * Q1 1
    set c := s * Q1 3
    by_contra hle; push Not at hle
    have hle' : 0 ≤ b ^ 2 - 4 * a * c := by linarith
    let x0 := (-b + Real.sqrt (b ^ 2 - 4 * a * c)) / (2 * a)
    apply hQ1_disj x0 1 (by simp)
    have ha0 : a ≠ 0 := ne_of_gt ha_pos
    have hsq : Real.sqrt (b ^ 2 - 4 * a * c) ^ 2 = b ^ 2 - 4 * a * c := Real.sq_sqrt hle'
    have hnum : a * (-b + Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 +
        b * (-b + Real.sqrt (b ^ 2 - 4 * a * c)) * (2 * a) + c * (2 * a) ^ 2 = 0 := by
      linear_combination a * hsq
    have hquad : a * x0 ^ 2 + b * x0 + c =
        (a * (-b + Real.sqrt (b ^ 2 - 4 * a * c)) ^ 2 +
          b * (-b + Real.sqrt (b ^ 2 - 4 * a * c)) * (2 * a) + c * (2 * a) ^ 2) / (2 * a) ^ 2 := by
      dsimp only [x0]; field_simp [ha0]
    rw [hnum, zero_div] at hquad
    have hs0 : s * (Q1 0 * x0 ^ 2 + Q1 1 * x0 * 1 + Q1 3 * 1 ^ 2) = 0 := by
      dsimp only [a, b, c] at hquad; linarith
    exact (mul_eq_zero.mp hs0).resolve_left hs_ne
  obtain ⟨gm1, a, c', f'', ha_p, hc'_p, hgm1_l, hid_m1⟩ := quad_diag_step Q1 s ha_pos hdisc
  have hf''_neg : f'' < 0 := by
    obtain ⟨p1, p2, hp12, hv1, hv2⟩ := hpts
    by_contra hge; push Not at hge
    have heq_z : ∀ p : RP2, vanishesQuad Q p →
        actRP2 gm1 (actRP2 g0 p) = mkRP2 (0, 0, 1) unit_z_ne_zero := by
      intro p hp
      have hvp : evalQuad Q1 (repVec (actRP2 g0 p)) = 0 := by
        rw [← vanishesQuad_iff, vanishesQuad_pullback_inv]; exact hp
      have hsum := hid_m1 (repVec (actRP2 g0 p))
      rw [hvp, mul_zero] at hsum
      set u := actVec gm1.mat (repVec (actRP2 g0 p))
      have hax : a * u.1 ^ 2 = 0 := by
        nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]
      have hx0 : u.1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hax).resolve_left (ne_of_gt ha_p))
      have hcy : c' * u.2.1 ^ 2 = 0 := by
        nlinarith [sq_nonneg u.1, sq_nonneg u.2.1, sq_nonneg u.2.2]
      have hy0 : u.2.1 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hcy).resolve_left (ne_of_gt hc'_p))
      rw [← mkRP2_repVec (actRP2 g0 p), actRP2_mkRP2]
      have hne : u ≠ (0, 0, 0) := actVec_ne_zero gm1 (repVec_ne_zero (actRP2 g0 p))
      have hz0 : u.2.2 ≠ 0 := fun hz => hne (Prod.ext hx0 (Prod.ext hy0 hz))
      refine (mkRP2_eq_iff _ _).mpr ⟨u.2.2⁻¹, inv_ne_zero hz0, ?_⟩
      change (0, 0, 1) = smul3 u.2.2⁻¹ u
      simp only [smul3, hx0, hy0, mul_zero, inv_mul_cancel₀ hz0]
    exact hp12 (actRP2_injective g0 (actRP2_injective gm1 ((heq_z p1 hv1).trans (heq_z p2 hv2).symm)))
  let m2 : Mat3 := Matrix.of ![
    ![Real.sqrt a, 0, 0],
    ![0, Real.sqrt c', 0],
    ![0, 0, Real.sqrt (-f'')]]
  have hm2_det : m2.det ≠ 0 := by
    rw [Matrix.det_fin_three]; simp only [m2, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mul_zero, zero_mul, sub_zero, add_zero]
    exact mul_ne_zero (mul_ne_zero (ne_of_gt (Real.sqrt_pos.mpr ha_p))
      (ne_of_gt (Real.sqrt_pos.mpr hc'_p))) (ne_of_gt (Real.sqrt_pos.mpr (by linarith)))
  let gm2 : GL3 := ⟨m2, hm2_det⟩
  let g : GL3 := gm2.mul (gm1.mul g0)
  refine ⟨g, ?_, ?_⟩
  · rw [actLine_mul, actLine_mul, hg0, hgm1_l]
    refine actLine_lineZ0_of_z_zero gm2 ?_ ?_ <;>
    · simp [gm2, actVec, m2, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · intro p
    rw [← vanishesQuad_pullback_inv g0 Q p, vanishesQuad_iff]
    have hrep : actRP2 g p = mkRP2 (actVec (gm2.mul gm1).mat (repVec (actRP2 g0 p)))
        (actVec_ne_zero (gm2.mul gm1) (repVec_ne_zero (actRP2 g0 p))) := by
      have h1 : actRP2 g p = actRP2 (gm2.mul gm1) (actRP2 g0 p) := by
        simp only [g, actRP2_mul]
      conv_lhs => rw [h1, ← mkRP2_repVec (actRP2 g0 p), actRP2_mkRP2]
    obtain ⟨k, hk, hkv⟩ := (mkRP2_eq_iff _ (repVec_ne_zero (actRP2 g p))).mp
      (hrep.symm.trans (mkRP2_repVec (actRP2 g p)).symm)
    have hsq : (repVec (actRP2 g p)).1 ^ 2 + (repVec (actRP2 g p)).2.1 ^ 2 -
        (repVec (actRP2 g p)).2.2 ^ 2 = k ^ 2 * (s * evalQuad Q1 (repVec (actRP2 g0 p))) := by
      rw [hkv, hid_m1]
      set u := actVec gm1.mat (repVec (actRP2 g0 p))
      have hm2u : actVec (gm2.mul gm1).mat (repVec (actRP2 g0 p)) =
          (Real.sqrt a * u.1, Real.sqrt c' * u.2.1, Real.sqrt (-f'') * u.2.2) := by
        dsimp only [GL3.mul, gm2, u]; rw [actVec_mul]
        simp [actVec, m2, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      rw [hm2u]
      simp only [smul3]
      have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt (le_of_lt ha_p)
      have h2 : Real.sqrt c' ^ 2 = c' := Real.sq_sqrt (le_of_lt hc'_p)
      have h3 : Real.sqrt (-f'') ^ 2 = -f'' := Real.sq_sqrt (by linarith)
      linear_combination (k * u.1) ^ 2 * h1 + (k * u.2.1) ^ 2 * h2 - (k * u.2.2) ^ 2 * h3
    constructor
    · intro h0; rw [h0, mul_zero, mul_zero] at hsq; linarith
    · intro heq
      have h0 : k ^ 2 * (s * evalQuad Q1 (repVec (actRP2 g0 p))) = 0 := by linarith
      have h1 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hk)
      exact (mul_eq_zero.mp h1).resolve_left hs_ne

end Conjectures.Goldbach.GreenTao2013
