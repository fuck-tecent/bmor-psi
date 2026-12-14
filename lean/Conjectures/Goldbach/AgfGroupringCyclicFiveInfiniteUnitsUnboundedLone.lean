import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace FiveRing
open AddMonoidAlgebra
noncomputable section
abbrev R := AddMonoidAlgebra ℤ (ZMod 5)
def U : R := single 0 1 - single 1 1 - single 4 1
def V : R := single 0 1 - single 2 1 - single 3 1

lemma step (x : R) (i : ZMod 5) : (x * U).coeff i =
    x.coeff i - x.coeff (i-1) - x.coeff (i-4) := by
  unfold U
  rw [mul_sub,mul_sub]
  simp [sub_eq_add_neg]

lemma inverse : U * V = 1 := by
  rw [mul_comm]
  suffices h : ∀ i, (V * U).coeff i = (single 0 (1:ℤ) : R).coeff i by
    ext i
    exact h i
  intro i
  rw [step]
  simp only [V,coeff_sub,Finsupp.sub_apply,coeff_single,Finsupp.single_apply]
  fin_cases i <;> decide

lemma grow (n : ℕ) : (n:ℤ)+1 ≤ (U^(n+1)).coeff 0 ∧
    (U^(n+1)).coeff 1 ≤ -1 ∧ (U^(n+1)).coeff 4 = (U^(n+1)).coeff 1 ∧
    0 ≤ (U^(n+1)).coeff 2 ∧ (U^(n+1)).coeff 3 = (U^(n+1)).coeff 2 := by
  induction n with
  | zero =>
    rw [pow_one]
    simp only [U,coeff_sub,Finsupp.sub_apply,coeff_single,Finsupp.single_apply]
    decide
  | succ n ih =>
    let x := U^(n+1)
    rw [pow_succ]
    simp only [step]
    change ((n+1:ℕ):ℤ)+1 ≤ x.coeff 0 - x.coeff 4 - x.coeff 1 ∧
      x.coeff 1 - x.coeff 0 - x.coeff 2 ≤ -1 ∧
      x.coeff 4 - x.coeff 3 - x.coeff 0 = x.coeff 1 - x.coeff 0 - x.coeff 2 ∧
      0 ≤ x.coeff 2 - x.coeff 1 - x.coeff 3 ∧
      x.coeff 3 - x.coeff 2 - x.coeff 4 = x.coeff 2 - x.coeff 1 - x.coeff 3
    unfold x
    omega

lemma bound (x : R) : (x.coeff 0).natAbs ≤ x.coeff.sum (fun _ c => c.natAbs) := by
  by_cases h : x.coeff 0 = 0
  · simp [h]
  · exact Finset.single_le_sum (f := fun i => (x.coeff i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finsupp.mem_support_iff.mpr h)
end
end FiveRing
open FiveRing AddMonoidAlgebra

theorem Conjectures.Goldbach.AgfGroupringCyclicFiveInfiniteUnitsUnboundedLone : (by
  classical
  exact
    let u : AddMonoidAlgebra ℤ (ZMod 5) :=
      AddMonoidAlgebra.single 0 1 - AddMonoidAlgebra.single 1 1 - AddMonoidAlgebra.single 4 1
    let v : AddMonoidAlgebra ℤ (ZMod 5) :=
      AddMonoidAlgebra.single 0 1 - AddMonoidAlgebra.single 2 1 - AddMonoidAlgebra.single 3 1
    u * v = 1 ∧
    ∀ M : ℕ, ∃ w₁ w₂ : AddMonoidAlgebra ℤ (ZMod 5),
      IsUnit w₁ ∧ IsUnit w₂ ∧
      M ≤ (w₁ + w₂).coeff.sum (fun _ c => c.natAbs)) := by
  intro u v
  refine ⟨inverse,?_⟩
  intro M
  have hu : IsUnit U := isUnit_iff_exists_inv.mpr ⟨V,inverse⟩
  refine ⟨U^(M+1),U,hu.pow _,hu,le_trans ?_ (bound _)⟩
  have h := (grow M).1
  change M ≤ ((U^(M+1)).coeff 0 + U.coeff 0).natAbs
  have he : U.coeff 0 = 1 := by simp only [U,coeff_sub,Finsupp.sub_apply,coeff_single,Finsupp.single_apply]; decide
  omega
