import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisErdos291InversePrimeLogs

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://doi.org/10.5802/crmath.282
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisErdos291PrimeLogRatios : (∀ {ι : Type} (p : ι → ℕ), Function.Injective p →
  (∀ i, (p i).Prime) → (∀ i, p i ≠ 2) →
  LinearIndependent ℚ (fun j : Option ι =>
    match j with | none => (1 : ℝ) | some i => Real.log 2 / Real.log (p i))) := by
  intro ι p hinj hp htwo
  let idx : Option ι → {n : ℕ // n.Prime} := fun j =>
    match j with
    | none => ⟨2, Nat.prime_two⟩
    | some i => ⟨p i, hp i⟩
  have hidx : Function.Injective idx := by
    intro j k h
    have hv := congrArg (fun q : {n : ℕ // n.Prime} => q.val) h
    cases j with
    | none =>
      cases k with
      | none => rfl
      | some k => exact False.elim (htwo k hv.symm)
    | some j =>
      cases k with
      | none => exact False.elim (htwo j hv)
      | some k => exact congrArg Option.some (hinj hv)
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  let scale : ℝ →ₗ[ℚ] ℝ := Algebra.lmul ℚ ℝ (Real.log 2)
  have hs : Function.Injective scale := by
    intro x y h
    change Real.log 2 * x = Real.log 2 * y at h
    exact mul_left_cancel₀ hlog h
  have hscaled := (Conjectures.EmberEdisonNumberTheory.OeisErdos291InversePrimeLogs.comp idx hidx).map' scale (LinearMap.ker_eq_bot.mpr hs)
  have heq :
      (fun j : Option ι => match j with
        | none => (1 : ℝ)
        | some i => Real.log 2 / Real.log (p i)) =
      scale ∘ (fun j => 1 / Real.log ((idx j).val : ℝ)) := by
    funext j
    cases j with
    | none =>
      change (1 : ℝ) = Real.log 2 * (1 / Real.log 2)
      field_simp [hlog]
    | some i =>
      change Real.log 2 / Real.log (p i) = Real.log 2 * (1 / Real.log (p i))
      rw [div_eq_mul_inv, one_div]
  rw [heq]
  exact hscaled
