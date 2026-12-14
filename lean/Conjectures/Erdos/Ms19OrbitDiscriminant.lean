import Mathlib
import Conjectures.Erdos.Ms19OrbitRadius
import Conjectures.Erdos.Ms19OrbitGenerator
import Conjectures.Erdos.Ms19PrimitiveDiscriminant

theorem Conjectures.Erdos.Ms19OrbitDiscriminant : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ D : ℕ, 1 ≤ D → Module.finrank ℚ K ≤ D →
    ∀ c z : K,
    (Set.range (fun i : ℕ => (fun w : K => w^2 + c)^[i] z)).Finite →
    IntermediateField.adjoin ℚ ({c,z} : Set K) = ⊤ →
    let h := fun x : K => Height.logHeight₁ x / (Module.finrank ℚ K : ℝ)
    Real.log |(NumberField.discr K : ℝ)| / (Module.finrank ℚ K : ℝ) ≤
      ((D : ℝ)-1) * h c + ((D : ℝ)-1) * (2 * Real.log (2 * (1 + (D : ℝ)^2)) + Real.log 2)) := by
  classical
  intro K _ _ D hD he c z hfin hgen
  obtain ⟨j, hj, hprim⟩ :=
    Conjectures.Erdos.Ms19OrbitGenerator K D hD he c z hgen
  let θ := z + (j : K) * (z^2 + c)
  let e := (Module.finrank ℚ K : ℝ)
  let H := fun x : K => Height.logHeight₁ x / e
  have hradius : H θ ≤ H c / 2 + Real.log (2 * (1 + (j : ℝ))) :=
    (Conjectures.Erdos.Ms19OrbitRadius K c z hfin).2 j
  have hj' : (j : ℝ) ≤ (D : ℝ)^2 := by exact_mod_cast hj
  have hlog : Real.log (2 * (1 + (j : ℝ))) ≤ Real.log (2 * (1 + (D : ℝ)^2)) :=
    Real.log_le_log (by positivity) (by linarith only [hj'])
  have he' : e ≤ (D : ℝ) := Nat.cast_le.mpr he
  have hD' : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hheight : 0 ≤ H θ :=
    div_nonneg (Height.zero_le_logHeight₁ θ) (Nat.cast_nonneg _)
  have hfactor : 0 ≤ 2 * H θ + Real.log 2 := by
    exact add_nonneg (mul_nonneg (by norm_num) hheight) (Real.log_nonneg (by norm_num))
  calc
    Real.log |(NumberField.discr K : ℝ)| / e ≤ (e - 1) * (2 * H θ + Real.log 2) :=
      Conjectures.Erdos.Ms19PrimitiveDiscriminant K θ hprim
    _ ≤ ((D : ℝ) - 1) * (2 * H θ + Real.log 2) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right he' 1) hfactor
    _ ≤ ((D : ℝ) - 1) * H c +
        ((D : ℝ) - 1) * (2 * Real.log (2 * (1 + (D : ℝ)^2)) + Real.log 2) := by
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hD')
      linarith only [hradius, hlog]
