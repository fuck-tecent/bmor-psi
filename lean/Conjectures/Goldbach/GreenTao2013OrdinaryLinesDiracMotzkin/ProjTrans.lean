import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.Melchior

namespace Conjectures.Goldbach.GreenTao2013

def toFin3 (v : Vec3) : Fin 3 → ℝ
  | 0 => v.1
  | 1 => v.2.1
  | 2 => v.2.2

def ofFin3 (f : Fin 3 → ℝ) : Vec3 :=
  (f 0, f 1, f 2)

lemma ofFin3_toFin3 (v : Vec3) : ofFin3 (toFin3 v) = v := rfl

lemma toFin3_ofFin3 (f : Fin 3 → ℝ) : toFin3 (ofFin3 f) = f := by
  funext i; fin_cases i <;> rfl

lemma toFin3_smul3 (c : ℝ) (v : Vec3) : toFin3 (smul3 c v) = c • toFin3 v := by
  funext i; fin_cases i <;> simp [toFin3, smul3]

lemma ofFin3_smul (c : ℝ) (f : Fin 3 → ℝ) : ofFin3 (c • f) = smul3 c (ofFin3 f) := by
  simp [ofFin3, smul3]

lemma dot3_eq_dotProduct (u v : Vec3) : dot3 u v = dotProduct (toFin3 u) (toFin3 v) := by
  simp [dot3, dotProduct, Fin.sum_univ_three, toFin3]

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

def actVec (M : Mat3) (v : Vec3) : Vec3 :=
  ofFin3 (M.mulVec (toFin3 v))

lemma actVec_smul3 (M : Mat3) (c : ℝ) (v : Vec3) :
    actVec M (smul3 c v) = smul3 c (actVec M v) := by
  simp only [actVec, toFin3_smul3, Matrix.mulVec_smul, ofFin3_smul]

lemma actVec_one (v : Vec3) : actVec 1 v = v := by
  simp [actVec, ofFin3_toFin3]

lemma actVec_mul (M N : Mat3) (v : Vec3) :
    actVec (M * N) v = actVec M (actVec N v) := by
  simp [actVec, toFin3_ofFin3, Matrix.mulVec_mulVec]

lemma dot3_actVec (M : Mat3) (u v : Vec3) :
    dot3 (actVec M u) v = dot3 u (actVec M.transpose v) := by
  rw [dot3_eq_dotProduct, dot3_eq_dotProduct]
  simp only [actVec, toFin3_ofFin3]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

structure GL3 where
  mat : Mat3
  det_ne : mat.det ≠ 0

noncomputable def GL3.inv (g : GL3) : GL3 where
  mat := g.mat⁻¹
  det_ne := by
    rw [Matrix.det_nonsing_inv]
    rw [Ring.inverse_eq_inv']; exact inv_ne_zero g.det_ne

noncomputable def GL3.invTranspose (g : GL3) : GL3 where
  mat := g.mat⁻¹.transpose
  det_ne := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv]
    rw [Ring.inverse_eq_inv']; exact inv_ne_zero g.det_ne

lemma GL3.mul_inv (g : GL3) : g.mat * g.mat⁻¹ = 1 :=
  Matrix.mul_nonsing_inv g.mat (isUnit_iff_ne_zero.mpr g.det_ne)

lemma GL3.inv_mul (g : GL3) : g.mat⁻¹ * g.mat = 1 :=
  Matrix.nonsing_inv_mul g.mat (isUnit_iff_ne_zero.mpr g.det_ne)

lemma actVec_ne_zero (g : GL3) {v : Vec3} (hv : v ≠ (0, 0, 0)) :
    actVec g.mat v ≠ (0, 0, 0) := by
  intro h0
  apply hv
  have h1 : actVec g.mat⁻¹ (actVec g.mat v) = actVec g.mat⁻¹ (0, 0, 0) := congrArg _ h0
  rw [← actVec_mul, g.inv_mul, actVec_one] at h1
  rw [h1]
  simp [actVec, toFin3, ofFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

def actRP2 (g : GL3) (p : RP2) : RP2 :=
  Quotient.liftOn p (fun u => mkRP2 (actVec g.mat u.1) (actVec_ne_zero g u.2))
    (by
      rintro u v ⟨c, hc, huv⟩
      exact (mkRP2_eq_iff _ _).mpr ⟨c, hc, by rw [huv, actVec_smul3]⟩)

lemma actRP2_mkRP2 (g : GL3) (v : Vec3) (hv : v ≠ (0, 0, 0)) :
    actRP2 g (mkRP2 v hv) = mkRP2 (actVec g.mat v) (actVec_ne_zero g hv) := rfl

lemma actRP2_inv_left (g : GL3) (p : RP2) : actRP2 g.inv (actRP2 g p) = p := by
  induction p using Quotient.ind with
  | _ u =>
    change mkRP2 (actVec g.mat⁻¹ (actVec g.mat u.1)) _ = mkRP2 u.1 u.2
    refine (mkRP2_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
    rw [← actVec_mul, g.inv_mul, actVec_one, smul3_one]

lemma actRP2_inv_right (g : GL3) (p : RP2) : actRP2 g (actRP2 g.inv p) = p := by
  induction p using Quotient.ind with
  | _ u =>
    change mkRP2 (actVec g.mat (actVec g.mat⁻¹ u.1)) _ = mkRP2 u.1 u.2
    refine (mkRP2_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
    rw [← actVec_mul, g.mul_inv, actVec_one, smul3_one]

lemma actRP2_injective (g : GL3) : Function.Injective (actRP2 g) :=
  Function.LeftInverse.injective (actRP2_inv_left g)

lemma actRP2_surjective (g : GL3) : Function.Surjective (actRP2 g) :=
  Function.RightInverse.surjective (actRP2_inv_right g)

noncomputable def actLine (g : GL3) (l : RP2) : RP2 :=
  actRP2 g.invTranspose l

lemma incident_actRP2 (g : GL3) (p l : RP2) :
    incident (actRP2 g p) (actLine g l) ↔ incident p l := by
  induction p using Quotient.ind with
  | _ u =>
    induction l using Quotient.ind with
    | _ w =>
      change dot3 (actVec g.mat u.1) (actVec g.mat⁻¹.transpose w.1) = 0 ↔ dot3 u.1 w.1 = 0
      rw [dot3_actVec, ← actVec_mul, ← Matrix.transpose_mul, g.inv_mul, Matrix.transpose_one,
        actVec_one]

lemma actLine_join (g : GL3) {p q : RP2} (hne : p ≠ q) :
    actLine g (join p q) = join (actRP2 g p) (actRP2 g q) := by
  have hne' : actRP2 g p ≠ actRP2 g q := fun h => hne (actRP2_injective g h)
  refine join_unique hne' ?_ ?_
  · rw [incident_actRP2]; exact incident_join_left hne
  · rw [incident_actRP2]; exact incident_join_right hne

lemma det_cols_eq_det3 (u v w : Vec3) :
    (Matrix.of (fun i j : Fin 3 => match j with
      | 0 => toFin3 u i
      | 1 => toFin3 v i
      | 2 => toFin3 w i)).det = det3 u v w := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, toFin3, det3, dot3, cross3]
  ring

def matOfCols (u v w : Vec3) : Mat3 :=
  Matrix.of (fun i j : Fin 3 => match j with
    | 0 => toFin3 u i
    | 1 => toFin3 v i
    | 2 => toFin3 w i)

lemma actVec_matOfCols_e0 (u v w : Vec3) : actVec (matOfCols u v w) (1, 0, 0) = u := by
  simp [actVec, matOfCols, toFin3, ofFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma actVec_matOfCols_e1 (u v w : Vec3) : actVec (matOfCols u v w) (0, 1, 0) = v := by
  simp [actVec, matOfCols, toFin3, ofFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma actVec_matOfCols_e2 (u v w : Vec3) : actVec (matOfCols u v w) (0, 0, 1) = w := by
  simp [actVec, matOfCols, toFin3, ofFin3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

lemma unit_z_ne_zero : ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ≠ (0, 0, 0) :=
  fun h => one_ne_zero (congrArg (fun v => v.2.2) h)

def lineZ0 : RP2 := mkRP2 (0, 0, 1) unit_z_ne_zero

lemma exists_gl3_line_to_z0 (l : RP2) :
    ∃ g : GL3, actLine g l = lineZ0 := by
  let w := repVec l
  have hw : w ≠ (0, 0, 0) := repVec_ne_zero l
  obtain ⟨u, hu, huw⟩ := exists_orth_ne_zero w
  let v := cross3 w u
  have hdet : det3 u v w ≠ 0 := by
    have hid : det3 u (cross3 w u) w = dot3 w w * dot3 u u - (dot3 w u) ^ 2 := by
      simp only [det3, dot3, cross3]; ring
    dsimp only [v]
    rw [hid, huw]
    have hp1 := dot3_self_pos hw
    have hp2 := dot3_self_pos hu
    nlinarith
  let M : GL3 := ⟨matOfCols u v w, by rw [matOfCols, det_cols_eq_det3]; exact hdet⟩
  refine ⟨M.inv, ?_⟩
  have hinc1 : incident (actRP2 M.inv (mkRP2 u hu)) lineZ0 := by
    have hact : actRP2 M.inv (mkRP2 u hu) = mkRP2 (1, 0, 0) unit_x_ne_zero := by
      have : actRP2 M (mkRP2 (1, 0, 0) unit_x_ne_zero) = mkRP2 u hu := by
        rw [actRP2_mkRP2]
        refine (mkRP2_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
        rw [smul3_one]; exact (actVec_matOfCols_e0 u v w).symm
      rw [← this, actRP2_inv_left]
    rw [hact, lineZ0, incident_mkRP2]; simp [dot3]
  have hv_ne : v ≠ (0, 0, 0) := by
    intro hz; apply hdet; rw [hz]; simp [det3, dot3, cross3]
  have hinc2 : incident (actRP2 M.inv (mkRP2 v hv_ne)) lineZ0 := by
    have hact : actRP2 M.inv (mkRP2 v hv_ne) = mkRP2 (0, 1, 0) (fun h => one_ne_zero (congrArg (fun p => p.2.1) h)) := by
      have : actRP2 M (mkRP2 (0, 1, 0) (fun h => one_ne_zero (congrArg (fun p => p.2.1) h))) = mkRP2 v hv_ne := by
        rw [actRP2_mkRP2]
        refine (mkRP2_eq_iff _ _).mpr ⟨1, one_ne_zero, ?_⟩
        rw [smul3_one]; exact (actVec_matOfCols_e1 u v w).symm
      rw [← this, actRP2_inv_left]
    rw [hact, lineZ0, incident_mkRP2]; simp [dot3]
  have hne_uv : mkRP2 u hu ≠ mkRP2 v hv_ne := by
    intro heq
    obtain ⟨c, -, hc⟩ := (mkRP2_eq_iff hu hv_ne).mp heq
    apply hdet
    rw [hc]; simp only [det3, dot3, cross3, smul3]; ring
  have hne_act : actRP2 M.inv (mkRP2 u hu) ≠ actRP2 M.inv (mkRP2 v hv_ne) :=
    fun h => hne_uv (actRP2_injective M.inv h)
  have hinc_l1 : incident (actRP2 M.inv (mkRP2 u hu)) (actLine M.inv l) := by
    rw [incident_actRP2, ← mkRP2_repVec l, incident_mkRP2, dot3_comm]; exact huw
  have hinc_l2 : incident (actRP2 M.inv (mkRP2 v hv_ne)) (actLine M.inv l) := by
    rw [incident_actRP2, ← mkRP2_repVec l, incident_mkRP2, dot3_comm]; exact dot3_cross3_left w u
  rw [join_unique hne_act hinc_l1 hinc_l2, join_unique hne_act hinc1 hinc2]

end Conjectures.Goldbach.GreenTao2013
