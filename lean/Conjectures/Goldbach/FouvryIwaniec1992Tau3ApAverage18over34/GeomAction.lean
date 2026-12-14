import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomPoint

noncomputable section

namespace Dwork.Tau.Mean.Geom

open MeasureTheory

instance : IsLocallyFiniteMeasure μ :=
  IsLocallyFiniteMeasure.withDensity_ofReal (f := fun w : Point => |w.1|) (by fun_prop)

theorem μ_box_ne_top (C : ℝ) :
    μ {w : Point | |w.1| ≤ C ∧ |w.2.1| ≤ C ∧ |w.2.2| ≤ C} ≠ ⊤ := by
  have he : {w : Point | |w.1| ≤ C ∧ |w.2.1| ≤ C ∧ |w.2.2| ≤ C} =
      Set.Icc (-C,-C,-C) (C,C,C) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Prod.le_def, abs_le]
    tauto
  rw [he]
  exact isCompact_Icc.measure_ne_top

theorem ae_u_ne : ∀ᵐ w ∂μ, w.1 ≠ 0 := by
  have h : ∀ᵐ w : Point ∂volume, w.1 ≠ 0 :=
    (Measure.quasiMeasurePreserving_fst (ν := volume (α := ℝ × ℝ))).ae
      (volume.ae_ne (0 : ℝ))
  exact h.filter_mono (withDensity_absolutelyContinuous _ _).ae_le

theorem measurable_act (g : SL) : Measurable (act g) := by
  unfold act
  fun_prop

theorem act_one (w : Point) : act 1 w = w := by
  simp [act, Matrix.SpecialLinearGroup.coe_one]

theorem det_pointMat (w : Point) (hu : w.1 ≠ 0) : (pointMat w).det = 1 := by
  simp [pointMat, Matrix.det_fin_two]
  field_simp
  ring

theorem act_image (g : SL) (w : Point) (hu : w.1 ≠ 0) (hu' : (act g w).1 ≠ 0) :
    (g : Matrix (Fin 2) (Fin 2) ℝ) * pointMat w = pointMat (act g w) := by
  have h : g 1 0 * w.2.2 + g 1 1 ≠ 0 := left_ne_zero_of_mul hu'
  have h' : w.2.2 * g 1 0 + g 1 1 ≠ 0 := by rwa [mul_comm]
  have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using g.det_coe
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pointMat, act, Matrix.mul_apply, Fin.sum_univ_two]
  · field_simp [h, h', hu]
  · field_simp [h, h', hu]
    linear_combination -hd
  · ring
  · field_simp [h, h', hu]
    ring

private theorem pointMat_inj {w v : Point} (hu : w.1 ≠ 0) (h : pointMat w = pointMat v) :
    w = v := by
  have h1 : w.1 = v.1 := congrArg (fun m => m 1 0) h
  have h2 : w.1 * w.2.1 = v.1 * v.2.1 := congrArg (fun m => m 1 1) h
  have h3 : w.2.2 * w.1 = v.2.2 * v.1 := congrArg (fun m => m 0 0) h
  rw [← h1] at h2 h3
  exact Prod.ext h1 (Prod.ext (mul_left_cancel₀ hu h2) (mul_right_cancel₀ hu h3))

theorem act_mul (g h : SL) (w : Point) (hu : w.1 ≠ 0) (hh : (act h w).1 ≠ 0)
    (hgh : (act g (act h w)).1 ≠ 0) :
    act (g*h) w = act g (act h w) := by
  have eq : (↑(g * h) : Matrix (Fin 2) (Fin 2) ℝ) * pointMat w = pointMat (act g (act h w)) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_assoc, act_image h w hu hh,
      act_image g (act h w) hh hgh]
  have hne : (act (g*h) w).1 ≠ 0 := by
    have e := congrArg (fun m => m 1 0) eq
    rw [← show (act (g*h) w).1 = (act g (act h w)).1 by
      simpa [pointMat, act, Matrix.mul_apply, Fin.sum_univ_two, add_mul, mul_assoc] using e] at hgh
    exact hgh
  rw [act_image _ _ hu hne] at eq
  exact pointMat_inj hne eq

end Dwork.Tau.Mean.Geom
