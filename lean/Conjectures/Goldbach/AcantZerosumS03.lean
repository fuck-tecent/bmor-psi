import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic

theorem Conjectures.Goldbach.AcantZerosumS03 : (by
  classical
  exact ∀ (n : ℕ) [NeZero n] (a : Fin n → ZMod n) (σ : Fin n ≃ Fin n) (S : Finset (Fin n)), (∑ i ∈ S, a i = 0) → ∑ i ∈ S.image σ, a (σ.symm i) = 0) := by
  intro n hn a σ S h
  classical
  rw [Finset.sum_image (fun i _ j _ hij => σ.injective hij)]
  simpa only [Equiv.symm_apply_apply] using h
