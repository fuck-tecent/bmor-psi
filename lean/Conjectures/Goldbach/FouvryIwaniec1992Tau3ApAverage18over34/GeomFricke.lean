import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomDotDef

noncomputable section

namespace Dwork.Tau.Mean.Geom

private theorem factor_entry {r : ℕ} (γ : Γ r) :
    (r : ℤ) * (γ.1 1 0 / (r : ℤ)) = γ.1 1 0 :=
  Int.mul_ediv_cancel' (mem_Γ.mp γ.2)

private def flipRows {r : ℕ} (γ : Γ r) : Γ r := by
  refine ⟨⟨!![γ.1 1 1, -(γ.1 1 0 / (r : ℤ)); -(r : ℤ) * γ.1 0 1, γ.1 0 0], ?_⟩, ?_⟩
  · have hd := γ.1.det_coe
    rw [Matrix.det_fin_two] at hd
    rw [Matrix.det_fin_two_of]
    linear_combination hd - γ.1 0 1 * factor_entry γ
  · apply mem_Γ.mpr
    exact ⟨-γ.1 0 1, by change -(r : ℤ) * γ.1 0 1 = _; ring⟩

private theorem flipRows_invol {r : ℕ} (hr : 0 < r) : Function.Involutive (flipRows (r := r)) := by
  intro γ
  apply Subtype.ext
  apply Subtype.ext
  have hrZ : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipRows]
  · rw [neg_mul_eq_mul_neg, Int.mul_ediv_cancel_left _ hrZ, neg_neg]
  · exact factor_entry γ

def frickePerm (r : ℕ) : Equiv.Perm (Γ r) :=
  if hr : 0 < r then
    ⟨flipRows, flipRows, flipRows_invol hr, flipRows_invol hr⟩
  else Equiv.refl _

theorem τ_mul (r : ℕ) (γ : Γ r) :
    τ r * realSL γ = realSL (frickePerm r γ) * τ r := by
  by_cases hr : 0 < r
  · have hs : 0 < Real.sqrt (r : ℝ) := by positivity
    have hsq : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt (by positivity)
    have hdiv : (r : ℝ) * ((γ.1 1 0 / (r : ℤ) : ℤ) : ℝ) = (γ.1 1 0 : ℝ) := by
      exact_mod_cast factor_entry γ
    have he : frickePerm r γ = flipRows γ := by rw [frickePerm, dite_eq_left hr]; rfl
    have hf : (realSL (flipRows γ) : Matrix (Fin 2) (Fin 2) ℝ) =
        !![(γ.1 1 1 : ℝ), ((-(γ.1 1 0 / (r : ℤ)) : ℤ) : ℝ);
          ((-(r : ℤ) * γ.1 0 1 : ℤ) : ℝ), (γ.1 0 0 : ℝ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
      coe_τ hr, he, hf]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, realSL_apply]
    · field_simp
      rw [hsq, ← hdiv]
    · ring
    · ring
    · field_simp
      rw [hsq]
      ring
  · simp [τ, frickePerm, hr]

end Dwork.Tau.Mean.Geom
