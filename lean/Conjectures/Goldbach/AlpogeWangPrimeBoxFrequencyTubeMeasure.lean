import Mathlib
open Set MeasureTheory MeasureTheory.Measure AddCircle
theorem Conjectures.Goldbach.AlpogeWangPrimeBoxFrequencyTubeMeasure : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let Fhat := fun (a : ℤ →₀ ℂ) (α : ℝ) => ∑ n ∈ a.support, a n*e ((n : ℝ)*α)
    let tube := fun (d : ℕ) (w : ℝ) =>
      {α ∈ Set.Ico (0 : ℝ) 1 | ∃ j : ℤ, |(d : ℝ)*α-(j : ℝ)| ≤ w}
    ∀ (d : ℕ) (w : ℝ), 0 < d → 0 ≤ w → w ≤ 1/2 →
      MeasurableSet (tube d w) ∧ MeasureTheory.volume (tube d w) = ENNReal.ofReal (2*w)) := by
  classical
  intro e Fhat tube d w hd hw hw'
  let B := Metric.closedBall (0 : AddCircle (1:ℝ)) w
  let g := fun x : ℝ => (d:ℤ) • (x : AddCircle (1:ℝ))
  have hmk : MeasurePreserving ((↑) : ℝ → AddCircle (1:ℝ))
      (volume.restrict (Ico (0:ℝ) 1)) volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa using AddCircle.measurePreserving_mk (1:ℝ) 0
  have hmap : MeasurePreserving g (volume.restrict (Ico (0:ℝ) 1)) volume :=
    (measurePreserving_zsmul (volume : Measure (AddCircle (1:ℝ))) (by exact_mod_cast hd.ne' : (d:ℤ) ≠ 0)).comp hmk
  have hm : MeasurableSet B := measurableSet_closedBall
  have hp := hm.preimage hmap.measurable
  have eq : tube d w = g ⁻¹' B ∩ Ico 0 1 := by
    ext x
    change (x ∈ Ico (0:ℝ) 1 ∧ ∃ j:ℤ, |(d:ℝ)*x-j| ≤ w) ↔ (g x ∈ B ∧ x ∈ Ico 0 1)
    rw [and_comm]
    apply and_congr_left
    intro _
    change _ ↔ dist ((d:ℤ) • (x : AddCircle (1:ℝ))) 0 ≤ w
    rw [dist_zero_right,←AddCircle.coe_zsmul,zsmul_eq_mul,AddCircle.norm_eq]
    simp only [Int.cast_natCast,inv_one,one_mul,mul_one]
    exact ⟨fun ⟨j,hj⟩ => (round_le _ j).trans hj, fun h => ⟨_,h⟩⟩
  rw [eq]
  refine ⟨hp.inter measurableSet_Ico,?_⟩
  calc
    _ = (volume.restrict (Ico (0:ℝ) 1)) (g ⁻¹' B) := (Measure.restrict_apply hp).symm
    _ = volume B := hmap.measure_preimage hm.nullMeasurableSet
    _ = _ := by rw [AddCircle.volume_closedBall, min_eq_right (by linarith : 2*w ≤ 1)]

