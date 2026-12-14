import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/- Derived from PaperLib.NumberTheory.Analytic.FareyArcs.Defs at v4.36.0.
Adapted to the project module layout for this proof. Apache License 2.0; see the entry file.
-/
section
namespace Real
noncomputable def distInt (β : ℝ) : ℝ := |β - round β|
theorem distInt_def (β : ℝ) : distInt β = |β - round β| := by rfl
theorem distInt_le_half (β : ℝ) : distInt β ≤ 1 / 2 := abs_sub_round β
theorem distInt_le_abs_sub_int (β : ℝ) (m : ℤ) : distInt β ≤ |β - m| := round_le β m
theorem exists_int_distInt_eq (β : ℝ) : ∃ m : ℤ, distInt β = |β - m| := ⟨round β, rfl⟩
@[simp]
theorem distInt_neg (β : ℝ) : distInt (-β) = distInt β := by
  have hle : ∀ x : ℝ, distInt (-x) ≤ distInt x := fun x ↦ by
    calc distInt (-x) ≤ |-x - (-round x : ℤ)| := distInt_le_abs_sub_int (-x) (-round x)
      _ = |-(x - round x)| := by push_cast; ring_nf
      _ = distInt x := abs_neg _
  exact le_antisymm (hle β) (by simpa using hle (-β))
@[simp]
theorem distInt_sub_intCast (β : ℝ) (m : ℤ) : distInt (β - m) = distInt β := by
  simp [distInt, round_sub_intCast, sub_sub_sub_cancel_right]
theorem distInt_sub_one (β : ℝ) : distInt (β - 1) = distInt β := by
  simpa using distInt_sub_intCast β 1
end Real
namespace CircleMethod
noncomputable def stdExp (α : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * α)
theorem stdExp_def (α : ℝ) : stdExp α = Complex.exp (2 * Real.pi * Complex.I * α) := by rfl
theorem stdExp_add (α β : ℝ) : stdExp (α + β) = stdExp α * stdExp β := by
  rw [stdExp_def, stdExp_def, stdExp_def, ← Complex.exp_add]; push_cast; ring_nf
theorem stdExp_sub (α β : ℝ) : stdExp (α - β) = stdExp α / stdExp β := by
  rw [stdExp_def, stdExp_def, stdExp_def, ← Complex.exp_sub]; push_cast; ring_nf
theorem star_stdExp (α : ℝ) : star (stdExp α) = stdExp (-α) := by
  rw [stdExp_def, stdExp_def, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring_nf
@[simp]
theorem norm_stdExp (α : ℝ) : ‖stdExp α‖ = 1 := by
  rw [stdExp_def, show (2 * Real.pi * Complex.I * α : ℂ) =
    ((2 * Real.pi * α : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
@[simp]
theorem stdExp_intCast (m : ℤ) : stdExp m = 1 := by
  rw [stdExp_def, show (2 * Real.pi * Complex.I * (m : ℝ) : ℂ) =
    m * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I m
@[simp]
theorem stdExp_sub_intCast (α : ℝ) (m : ℤ) : stdExp (α - m) = stdExp α := by
  rw [stdExp_sub, stdExp_intCast, div_one]
end CircleMethod
