import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

theorem Conjectures.Cuts.Refute4db84b5b9fd650f4cc5b6377 : ¬ (by
  classical
  exact
    let residues : ℕ → Finset ℕ := fun d =>
      (Finset.Ico 1 d).filter (fun a => 2*a < d)
    let delta : ℕ → ℕ → ℕ → ℝ := fun d k a =>
      (Real.sqrt ((k*d+a : ℕ) : ℝ))⁻¹ - (Real.sqrt ((k*d+(d-a) : ℕ) : ℝ))⁻¹
    let correction : ℕ → ℕ → ℕ → ℝ := fun d K a =>
      (2/(d : ℝ)) * (Real.sqrt ((K*d+(d-a) : ℕ) : ℝ) - Real.sqrt ((K*d+a : ℕ) : ℝ))
    let approximation : (d : ℕ) → ℕ → DirichletCharacter ℂ d → ℂ := fun d K χ =>
      ∑ a ∈ residues d, χ (a : ZMod d) *
        (((∑ k ∈ Finset.range K, delta d k a) + correction d K a : ℝ) : ℂ)
    let radius : ℕ → ℕ → ℝ := fun d K =>
      ∑ a ∈ residues d, delta d K a
    ∀ d : ℕ, d ≤ 64 → ∀ χ : DirichletCharacter ℂ d,
      χ.IsPrimitive → χ (-1 : ZMod d) = -1 →
      ∃ K : ℕ, 0 < K ∧ radius d K < ‖approximation d K χ‖) := by
  intro h
  let f : (ZMod 0)ˣ →* ℂˣ := Units.map (Int.castRingHom ℂ).toMonoidHom
  let chi : DirichletCharacter ℂ 0 := MulChar.ofUnitHom f
  have hp : chi.IsPrimitive :=
    DirichletCharacter.conductor_eq_zero_iff_level_eq_zero.mpr rfl
  have ho : chi (-1 : ZMod 0) = -1 := by
    let u : (ZMod 0)ˣ := -1
    change MulChar.ofUnitHom f (u : ZMod 0) = -1
    rw [MulChar.ofUnitHom_coe]
    change ((-1 : ℤ) : ℂ) = -1
    norm_num
  obtain ⟨K, _, hstrict⟩ := h 0 (by decide) chi hp ho
  simp at hstrict
