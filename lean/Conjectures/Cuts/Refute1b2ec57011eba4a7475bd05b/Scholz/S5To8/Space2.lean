import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Conjectures.Cuts.Refute1b2ec57011eba4a7475bd05b.Scholz.S5To8.Independence

/-
Derived from Alex Gu, A counterexample to the Scholz conjecture on addition chains.
Apache-2.0, pinned source and license:
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/scholz-conjecture/lean
The chain definitions derive from Google DeepMind Formal Conjectures, Apache-2.0.
Copyright 2026 The Formal Conjectures Authors (addition-chain definitions).
Module headers, comments and declaration interfaces adapted for the target checker.
-/

noncomputable section

open Finset

namespace Scholz.S58

theorem no_rel_powers {ι : Type*} [DecidableEq ι] (F : Finset ι) (e : ι → ℕ) (N : ℕ) (Tb H : ℤ)
    (hH : 1 ≤ H) (hT : H * (N + 1) < Tb) (he : ∀ x ∈ F, 1 ≤ e x ∧ e x ≤ N)
    (hinj : Set.InjOn e F) (y0 : ℤ) (y : ι → ℤ) (hy0 : |y0| ≤ H) (hy : ∀ x ∈ F, |y x| ≤ H)
    (hrel : y0 + ∑ x ∈ F, y x * Tb ^ e x = 0) : y0 = 0 ∧ ∀ x ∈ F, y x = 0 := by
  classical
  have hT1 : 1 ≤ Tb := by nlinarith
  set y' : ℕ → ℤ := fun j => ∑ x ∈ F.filter (fun x => e x = j + 1), y x with hy'
  have hfib : ∀ j, ∀ x ∈ F, e x = j + 1 → y' j = y x := by
    intro j x hx hxe
    simp only [hy']
    rw [Finset.sum_eq_single x]
    · intro x' hx' hne
      have := Finset.mem_filter.mp hx'
      exact absurd (hinj this.1 hx (this.2.trans hxe.symm)) hne
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨hx, hxe⟩) h
  have hy'bd : ∀ j < N, |y' j| ≤ H := by
    intro j _
    by_cases hex : ∃ x ∈ F, e x = j + 1
    · obtain ⟨x, hx, hxe⟩ := hex
      rw [hfib j x hx hxe]; exact hy x hx
    · push_neg at hex
      have : y' j = 0 := by
        simp only [hy']
        apply Finset.sum_eq_zero
        intro x hx
        exact absurd (Finset.mem_filter.mp hx).2 (hex x (Finset.mem_filter.mp hx).1)
      rw [this]; simp; linarith
  have hsum : ∑ x ∈ F, y x * Tb ^ e x = ∑ j ∈ range N, y' j * Tb ^ (j + 1) := by
    simp only [hy', Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => e x - 1) (t := range N)
      (fun x hx => by have := he x hx; simp only [Finset.mem_range]; omega)]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr
    · ext x; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, h⟩; exact ⟨hx, by have := he x hx; omega⟩
      · rintro ⟨hx, h⟩; exact ⟨hx, by omega⟩
    · intro x hx
      rw [(Finset.mem_filter.mp hx).2]
  rw [hsum] at hrel
  have hsep : ∀ j < N, H * (N + 1) * prevVal (fun j => Tb ^ (j + 1)) j < Tb ^ (j + 1) := by
    intro j _
    unfold prevVal
    split_ifs with h0
    · subst h0; simpa using hT
    · show H * (N + 1) * Tb ^ (j - 1 + 1) < Tb ^ (j + 1)
      rw [show j - 1 + 1 = j by omega, pow_succ]
      have : 0 < Tb ^ j := by positivity
      nlinarith
  obtain ⟨h0, hall⟩ := scale_sep_no_relation (fun j => Tb ^ (j + 1)) N H hH hsep y0 y' hy0 hy'bd hrel
  refine ⟨h0, fun x hx => ?_⟩
  have := he x hx
  rw [← hfib (e x - 1) x hx (by omega)]
  exact hall _ (by omega)

namespace Coords

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {val : σ → ℤ} {R : ℕ} (C : Coords val R)

theorem coord_unit_abs_le (s : Option σ) (o : Option σ) :
    |C.coord (Pi.single s 1) o| ≤
      ((Fintype.card (Option σ)).factorial * entBound R ^ Fintype.card (Option σ) : ℤ) := by
  rw [C.coord_unit_eq, abs_div]
  have hdet : (1:ℚ) ≤ |(C.MZ.det : ℚ)| := by
    have := C.det_ne
    have h1 : (1:ℤ) ≤ |C.MZ.det| := Int.one_le_abs this
    exact_mod_cast h1
  have hc := C.cramer_unit_bound s (C.kidx o)
  have hc' : |(Matrix.cramer C.MZ (Pi.single s 1) (C.kidx o) : ℚ)| ≤
      ((Fintype.card (Option σ)).factorial * entBound R ^ Fintype.card (Option σ) : ℤ) := by
    exact_mod_cast hc
  calc |(Matrix.cramer C.MZ (Pi.single s 1) (C.kidx o) : ℚ)| / |(C.MZ.det : ℚ)|
      ≤ |(Matrix.cramer C.MZ (Pi.single s 1) (C.kidx o) : ℚ)| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) one_pos hdet
    _ ≤ _ := by rw [div_one]; exact hc'

end Coords

end Scholz.S58
