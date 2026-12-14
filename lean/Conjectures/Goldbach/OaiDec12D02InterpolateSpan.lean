import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1,
MumfordTate/Companions/Polynomial.lean#L42.
Changes for v4.36.0: make the field and polynomial parameters explicit.
-/

open MvPolynomial

theorem Conjectures.Goldbach.OaiDec12D02InterpolateSpan : (by
  classical
  exact
    ∀ {E : IntermediateField ℚ ℂ} {d R : Type} [CommRing R], ∀ [Algebra E R]
        (P : MvPolynomial d R) (x : d → E) (V : Submodule E R)
        (h : ∀ y : d → ℚ,
          MvPolynomial.eval (algebraMap E R ∘ algebraMap ℚ E ∘ y) P ∈ V), MvPolynomial.eval (algebraMap E R ∘ x) P ∈ V) := by
  classical
  intro E d R _ _ P x V h
  by_contra hh
  obtain ⟨f,ne,z⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hh inferInstance
  have : ∃ Q : MvPolynomial d E, ∀ t : d → E,
      eval t Q = f (eval (algebraMap E R ∘ t) P) := by
    clear ne h hh
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨C (f c), fun _ => by simp⟩
    | add _ _ p q =>
      obtain ⟨a,ha⟩ := p
      obtain ⟨b,hb⟩ := q
      exact ⟨a+b, fun _ => by rw [map_add, map_add, map_add, ha, hb]⟩
    | mul_X _ i p =>
      obtain ⟨a,ha⟩ := p
      refine ⟨X i * a, fun t => ?_⟩
      rw [map_mul, map_mul, eval_X, eval_X, Function.comp_apply,
        mul_comm _ (algebraMap _ _ (t i)), ← Algebra.smul_def, f.map_smul, smul_eq_mul, ha]
  obtain ⟨Q,q⟩ := this
  have e : Q = 0 := by
    refine MvPolynomial.funext_set _
      (fun _ => Set.infinite_range_of_injective (algebraMap ℚ E).injective) ?_
    intro y hy
    choose t et using fun i => hy i (Set.mem_univ _)
    rw [show y = algebraMap ℚ E ∘ t from (funext et).symm, q, map_zero]
    rw [← Submodule.mem_bot (R:=E), ← z]
    exact Submodule.mem_map_of_mem (h t)
  rw [← q, e, map_zero] at ne
  exact ne rfl
