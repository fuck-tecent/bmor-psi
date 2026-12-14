import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

private lemma unitNorm (u : QuadraticAlgebra ℤ (-1) (-1)) :
    IsUnit u ↔ u.norm = 1 := by
  rw [QuadraticAlgebra.isUnit_iff_norm_isUnit,Int.isUnit_iff]
  refine ⟨fun h => h.resolve_right ?_, Or.inl⟩
  rw [QuadraticAlgebra.norm_def]
  intro hu
  nlinarith [sq_nonneg (u.re-u.im),sq_nonneg u.re,sq_nonneg u.im]

theorem Conjectures.Goldbach.AgfExcunitZsqrtdUniversalEmptinessAndEisensteinPair : (by
  classical
  exact
    (∀ (d : ℤ) (u : Zsqrtd d), ¬ (IsUnit u ∧ IsUnit (1 - u))) ∧
    (∀ u : QuadraticAlgebra ℤ (-1) (-1),
      (IsUnit u ∧ IsUnit (1 - u)) ↔ (u = ⟨0, -1⟩ ∨ u = ⟨1, 1⟩))) := by
  constructor
  · rintro d u ⟨hu,hv⟩
    have h := Zsqrtd.norm_eq_one_iff.mpr hu
    have h' := Zsqrtd.norm_eq_one_iff.mpr hv
    have he : u.norm - (1-u).norm = 2*u.re-1 := by
      rw [Zsqrtd.norm_def,Zsqrtd.norm_def]
      simp
      <;> ring
    omega
  · intro u
    rw [unitNorm,unitNorm]
    constructor
    · rintro ⟨h1,h2⟩
      have he : u.norm - (1-u).norm = 2*u.re-u.im-1 := by
        rw [QuadraticAlgebra.norm_def,QuadraticAlgebra.norm_def]
        change _ - ((1-u.re)*(1-u.re)+(-1)*(1-u.re)*(0-u.im)-(-1)*(0-u.im)*(0-u.im)) = _
        ring
      have hm : u.im = 2*u.re-1 := by omega
      rw [QuadraticAlgebra.norm_def,hm] at h1
      have hr : u.re = 0 ∨ u.re = 1 := by
        have : u.re*(u.re-1)=0 := by linarith
        rcases mul_eq_zero.mp this with h|h <;> omega
      rw [QuadraticAlgebra.ext_iff,QuadraticAlgebra.ext_iff]
      simp
      omega
    · rintro (rfl|rfl) <;> exact ⟨rfl,rfl⟩
