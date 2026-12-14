import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.CubicComponents
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Curves.ConicCircleMap

namespace Conjectures.Goldbach.GreenTao2013

def gradCubic (F : CubicForm) (v : Vec3) : Vec3 :=
  (3 * F 0 * v.1 ^ 2 + 2 * F 1 * v.1 * v.2.1 + 2 * F 2 * v.1 * v.2.2 +
     F 3 * v.2.1 ^ 2 + F 4 * v.2.1 * v.2.2 + F 5 * v.2.2 ^ 2,
   F 1 * v.1 ^ 2 + 2 * F 3 * v.1 * v.2.1 + F 4 * v.1 * v.2.2 +
     3 * F 6 * v.2.1 ^ 2 + 2 * F 7 * v.2.1 * v.2.2 + F 8 * v.2.2 ^ 2,
   F 2 * v.1 ^ 2 + F 4 * v.1 * v.2.1 + 2 * F 5 * v.1 * v.2.2 +
     F 7 * v.2.1 ^ 2 + 2 * F 8 * v.2.1 * v.2.2 + 3 * F 9 * v.2.2 ^ 2)

lemma euler_cubic (F : CubicForm) (v : Vec3) :
    dot3 v (gradCubic F v) = 3 * evalCubic F v := by
  simp only [dot3, gradCubic, evalCubic]; ring

lemma gradCubic_smul (F : CubicForm) (c : ℝ) (v : Vec3) :
    gradCubic F (smul3 c v) = smul3 (c ^ 2) (gradCubic F v) := by
  simp only [gradCubic, smul3]; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

lemma evalCubic_add_taylor (F : CubicForm) (u w : Vec3) (t : ℝ) :
    evalCubic F (u.1 + t * w.1, u.2.1 + t * w.2.1, u.2.2 + t * w.2.2) =
      evalCubic F u + t * dot3 w (gradCubic F u) +
      t ^ 2 * dot3 u (gradCubic F w) + t ^ 3 * evalCubic F w := by
  simp only [evalCubic, dot3, gradCubic]; ring

lemma gradCubic_pullback (M : Mat3) (F : CubicForm) (v : Vec3) :
    gradCubic (pullbackCubic M F) v = actVec M.transpose (gradCubic F (actVec M v)) := by
  have hlin : ∀ w : Vec3, dot3 w (gradCubic (pullbackCubic M F) v) =
      dot3 w (actVec M.transpose (gradCubic F (actVec M v))) := by
    intro w
    have hact : ∀ t : ℝ, actVec M (v.1 + t * w.1, v.2.1 + t * w.2.1, v.2.2 + t * w.2.2) =
        ((actVec M v).1 + t * (actVec M w).1,
         (actVec M v).2.1 + t * (actVec M w).2.1,
         (actVec M v).2.2 + t * (actVec M w).2.2) := by
      intro t
      simp only [actVec, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
    have hpoly : ∀ t : ℝ,
        evalCubic (pullbackCubic M F) v + t * dot3 w (gradCubic (pullbackCubic M F) v) +
          t ^ 2 * dot3 v (gradCubic (pullbackCubic M F) w) + t ^ 3 * evalCubic (pullbackCubic M F) w =
        evalCubic F (actVec M v) + t * dot3 (actVec M w) (gradCubic F (actVec M v)) +
          t ^ 2 * dot3 (actVec M v) (gradCubic F (actVec M w)) + t ^ 3 * evalCubic F (actVec M w) := by
      intro t
      rw [← evalCubic_add_taylor, evalCubic_pullback, hact, evalCubic_add_taylor]
    have h0 := hpoly 0
    have h1 := hpoly 1
    have hm1 := hpoly (-1)
    have h2 := hpoly 2
    have hlin_t : dot3 w (gradCubic (pullbackCubic M F) v) =
        dot3 (actVec M w) (gradCubic F (actVec M v)) := by
      linarith
    rw [hlin_t, dot3_actVec]
  have hx := hlin (1, 0, 0)
  have hy := hlin (0, 1, 0)
  have hz := hlin (0, 0, 1)
  simp only [dot3, one_mul, zero_mul, add_zero, zero_add] at hx hy hz
  exact Prod.ext hx (Prod.ext hy hz)

def IsSingularCubic (F : CubicForm) (p : RP2) : Prop :=
  gradCubic F (repVec p) = (0, 0, 0)

def IsSmoothCubic (F : CubicForm) : Prop :=
  ∀ p : RP2, ¬ IsSingularCubic F p

lemma isSingularCubic_iff_mkRP2 (F : CubicForm) {v : Vec3} (hv : v ≠ (0, 0, 0)) :
    IsSingularCubic F (mkRP2 v hv) ↔ gradCubic F v = (0, 0, 0) := by
  obtain ⟨c, hc, hcv⟩ := (mkRP2_eq_iff hv (repVec_ne_zero (mkRP2 v hv))).mp (mkRP2_repVec _).symm
  simp only [IsSingularCubic, hcv, gradCubic_smul]
  constructor
  · intro h
    have h1 := congrArg (smul3 (c ^ 2)⁻¹) h
    rw [smul3_smul3, inv_mul_cancel₀ (pow_ne_zero 2 hc), smul3_one] at h1
    simpa [smul3] using h1
  · intro h; rw [h]; simp [smul3]

lemma vanishesCubic_of_isSingular (F : CubicForm) (p : RP2) (hs : IsSingularCubic F p) :
    vanishesCubic F p := by
  rw [vanishesCubic_iff]
  have he := euler_cubic F (repVec p)
  rw [hs] at he; simp only [dot3, mul_zero, add_zero] at he; linarith

lemma vanishesCubic_pullback_inv (g : GL3) (F : CubicForm) (p : RP2) :
    vanishesCubic (pullbackCubic g.inv.mat F) (actRP2 g p) ↔ vanishesCubic F p := by
  induction p using Quotient.ind with
  | _ u =>
    change evalCubic (pullbackCubic g.inv.mat F) (actVec g.mat u.1) = 0 ↔ evalCubic F u.1 = 0
    rw [evalCubic_pullback, ← actVec_mul]
    have hm : g.inv.mat * g.mat = 1 := g.inv_mul
    rw [hm, actVec_one]

lemma isSingularCubic_pullback_inv (g : GL3) (F : CubicForm) (p : RP2) :
    IsSingularCubic (pullbackCubic g.inv.mat F) (actRP2 g p) ↔ IsSingularCubic F p := by
  induction p using Quotient.ind with
  | _ u =>
    change IsSingularCubic (pullbackCubic g.inv.mat F) (actRP2 g (mkRP2 u.1 u.2)) ↔ IsSingularCubic F (mkRP2 u.1 u.2)
    rw [actRP2_mkRP2, isSingularCubic_iff_mkRP2, isSingularCubic_iff_mkRP2, gradCubic_pullback,
      ← actVec_mul]
    have hm : g.inv.mat * g.mat = 1 := g.inv_mul
    rw [hm, actVec_one]
    constructor
    · intro h
      by_contra hne
      exact actVec_ne_zero g.invTranspose hne h
    · intro h; rw [h]
      simp [actVec, ofFin3, toFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma isIrredCubic_pullback_inv (g : GL3) (F : CubicForm) (hF : IsIrredCubic F) :
    IsIrredCubic (pullbackCubic g.inv.mat F) := by
  refine ⟨?_, ?_⟩
  · intro h0; apply hF.1
    refine cubicForm_ext_eval fun v => ?_
    have hv := congrArg (fun R => evalCubic R (actVec g.mat v)) h0
    rw [evalCubic_pullback, ← actVec_mul] at hv
    have hm : g.inv.mat * g.mat = 1 := g.inv_mul
    rw [hm, actVec_one] at hv
    simpa [evalCubic] using hv
  · intro l Q hfac
    let l0 := actLine g.inv l
    have hact_l : actLine g l0 = l := by
      dsimp only [l0]; rw [← actLine_mul]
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
      rw [join_unique hp12 hi1 hi2, actLine_join _ hp12, actRP2_mul, actRP2_inv_right,
        actRP2_mul, actRP2_inv_right]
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
    let Q0 : QuadForm := fun i => c⁻¹ * pullbackQuad g.mat Q i
    apply hF.2 l0 Q0
    refine cubicForm_ext_eval fun v => ?_
    rw [evalCubic_mulLinQuad]
    have hev : evalCubic F v = evalCubic (pullbackCubic g.inv.mat F) (actVec g.mat v) := by
      rw [evalCubic_pullback, ← actVec_mul]; have hm : g.inv.mat * g.mat = 1 := g.inv_mul; rw [hm, actVec_one]
    rw [hev, hfac, evalCubic_mulLinQuad]
    have hl1 : evalLin (linOfLine l0) v = c * evalLin (linOfLine l) (actVec g.mat v) := by
      rw [evalLin_linOfLine, evalLin_linOfLine, hlin, dot3_smul_left, dot3_comm, ← dot3_actVec, dot3_comm]
    have hq2 : evalQuad Q0 v = c⁻¹ * evalQuad Q (actVec g.mat v) := by
      rw [← evalQuad_pullback]; simp only [evalQuad, Q0]; ring
    rw [hl1, hq2]
    have hcan : c * evalLin (linOfLine l) (actVec g.mat v) * (c⁻¹ * evalQuad Q (actVec g.mat v)) =
        (c * c⁻¹) * (evalLin (linOfLine l) (actVec g.mat v) * evalQuad Q (actVec g.mat v)) := by ring
    rw [hcan, mul_inv_cancel₀ hc, one_mul]

lemma at_most_one_singular_point (F : CubicForm) (hF : IsIrredCubic F) {p q : RP2}
    (hp : IsSingularCubic F p) (hq : IsSingularCubic F q) : p = q := by
  by_contra hne
  let l := join p q
  obtain ⟨g, -, hgp, hgq⟩ := exists_gl3_line_two_points l p q hne
    (incident_join_left hne) (incident_join_right hne)
  generalize hF1_def : pullbackCubic g.inv.mat F = F1
  have hF1_irred : IsIrredCubic F1 := hF1_def ▸ isIrredCubic_pullback_inv g F hF
  have hs1 : gradCubic F1 (1, 0, 0) = (0, 0, 0) := by
    have := (isSingularCubic_pullback_inv g F p).mpr hp
    rw [hF1_def, hgp, isSingularCubic_iff_mkRP2] at this; exact this
  have hs2 : gradCubic F1 (0, 1, 0) = (0, 0, 0) := by
    have := (isSingularCubic_pullback_inv g F q).mpr hq
    rw [hF1_def, hgq, isSingularCubic_iff_mkRP2] at this; exact this
  have h0 : F1 0 = 0 := by have := congrArg (fun v : Vec3 => v.1) hs1; simp [gradCubic] at this; linarith
  have h1 : F1 1 = 0 := by have := congrArg (fun v : Vec3 => v.2.1) hs1; simp [gradCubic] at this; linarith
  have h3 : F1 3 = 0 := by have := congrArg (fun v : Vec3 => v.1) hs2; simp [gradCubic] at this; linarith
  have h6 : F1 6 = 0 := by have := congrArg (fun v : Vec3 => v.2.1) hs2; simp [gradCubic] at this; linarith
  obtain ⟨k, hk, hkv⟩ := (mkRP2_eq_iff unit_z_ne_zero (repVec_ne_zero lineZ0)).mp (mkRP2_repVec lineZ0).symm
  apply hF1_irred.2 lineZ0 (fun i => k⁻¹ * (![F1 2, F1 4, F1 5, F1 7, F1 8, F1 9] : QuadForm) i)
  refine cubicForm_ext_eval fun w => ?_
  rw [evalCubic_mulLinQuad, evalLin_linOfLine, hkv]
  simp only [evalCubic, evalQuad, dot3, smul3, h0, h1, h3, h6, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, zero_mul, add_zero, zero_add, mul_one, mul_zero]
  have hcan : k * w.2.2 * (k⁻¹ * F1 2 * w.1 ^ 2 + k⁻¹ * F1 4 * w.1 * w.2.1 +
      k⁻¹ * F1 5 * w.1 * w.2.2 + k⁻¹ * F1 7 * w.2.1 ^ 2 + k⁻¹ * F1 8 * w.2.1 * w.2.2 +
      k⁻¹ * F1 9 * w.2.2 ^ 2) =
      (k * k⁻¹) * (F1 2 * w.1 ^ 2 * w.2.2 + F1 4 * w.1 * w.2.1 * w.2.2 +
        F1 5 * w.1 * w.2.2 ^ 2 + F1 7 * w.2.1 ^ 2 * w.2.2 + F1 8 * w.2.1 * w.2.2 ^ 2 +
        F1 9 * w.2.2 ^ 3) := by ring
  rw [hcan, mul_inv_cancel₀ hk, one_mul]

lemma exists_gl3_point_to_z (p : RP2) :
    ∃ g : GL3, actRP2 g p = mkRP2 (0, 0, 1) unit_z_ne_zero := by
  let w := repVec p
  have hw : w ≠ (0, 0, 0) := repVec_ne_zero p
  obtain ⟨u, hu, huw⟩ := exists_orth_ne_zero w
  let v := cross3 w u
  have hdet : det3 u v w ≠ 0 := by
    have hid : det3 u (cross3 w u) w = dot3 w w * dot3 u u - (dot3 w u) ^ 2 := by
      simp only [det3, dot3, cross3]; ring
    dsimp only [v]; rw [hid, huw]
    nlinarith [dot3_self_pos hw, dot3_self_pos hu]
  let M : GL3 := ⟨matOfCols u v w, by rw [matOfCols, det_cols_eq_det3]; exact hdet⟩
  refine ⟨M.inv, ?_⟩
  have hM : actRP2 M (mkRP2 (0, 0, 1) unit_z_ne_zero) = p := by
    rw [actRP2_mkRP2, ← mkRP2_repVec p]
    refine (mkRP2_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
    rw [smul3_one]; exact (actVec_matOfCols_e2 u v w).symm
  rw [← hM, actRP2_inv_left]

end Conjectures.Goldbach.GreenTao2013
