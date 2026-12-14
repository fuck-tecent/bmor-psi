import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.Field23

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

open NumberField
noncomputable section
namespace D23

private theorem unit_eq (z : R) (hz : IsUnit z) : z = 1 ∨ z = -1 := by
  have hn := (le_abs_self _).trans
    (Int.isUnit_iff_abs_eq.mp (QuadraticAlgebra.isUnit_iff_norm_isUnit.mp hz)).le
  rw [QuadraticAlgebra.norm_def] at hn
  have hi : z.im = 0 := by
    by_contra h
    have hq : (1 : ℤ) ≤ z.im^2 := by
      have ht := sq_pos_of_ne_zero h
      omega
    nlinarith [sq_nonneg (2*z.re + z.im)]
  rw [hi] at hn
  have hre : z.re ≠ 0 := fun hr => hz.ne_zero (QuadraticAlgebra.ext hr hi)
  have hr : z.re = 1 ∨ z.re = -1 := by
    have : z.re^2 ≤ 1 := by nlinarith
    have l : -1 ≤ z.re := by nlinarith [sq_nonneg (z.re + 1)]
    have h : z.re ≤ 1 := by nlinarith [sq_nonneg (z.re - 1)]
    omega
  rcases hr with h|h
  · exact Or.inl (QuadraticAlgebra.ext h hi)
  · right
    rw [← neg_neg z]
    exact congrArg Neg.neg (QuadraticAlgebra.ext (by change -z.re = 1; omega)
      (by change -z.im = 0; omega) : -z = 1)

theorem finiteUnits : Finite (𝓞 K)ˣ := by
  classical
  let f : (𝓞 K)ˣ → {x : R // x ∈ ({1,-1} : Finset R)} := fun u =>
    ⟨intEquiv.symm u.val, by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        unit_eq _ (u.isUnit.map intEquiv.symm)⟩
  exact Finite.of_injective f (fun _ _ h =>
    Units.ext (intEquiv.symm.injective (congrArg Subtype.val h)))

end D23
end
