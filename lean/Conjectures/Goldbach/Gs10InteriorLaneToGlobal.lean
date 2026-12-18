import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Parity
import Mathlib.Logic.Function.Iterate

theorem Conjectures.Goldbach.Gs10InteriorLaneToGlobal : (by
  classical
  exact
    ∀ n : ℕ, 262144 ≤ n → Even n →
      let k := Nat.log 2 n
      let P := (Finset.range n).filter (fun p => 5 ≤ p ∧ Nat.Prime p)
      let D := P.filter (fun p => 2*p<n ∧ n-p ∈ P)
      let B := fun i : ℕ => D.filter (fun p => (D.filter (fun q => q<p)).card % 2=i)
      ∀ u : ℕ → ℕ, (∀ p ∈ D, u p<n ∧ p*u p % n=1) →
      let H := fun (a b : ℤ) (x : ℕ) => a*(x : ℤ)+b*(u x : ℤ)
      let F := fun T : Finset ℕ => T.filter (fun x =>
        ∀ a b : ℤ, a ≠ 0 ∨ b ≠ 0 → ∃ y ∈ T, H a b x < H a b y)
      ∀ i < 2, ∀ j : ℕ, ((F^[j]) (B i)).Nonempty → ((F^[j]) D).Nonempty) := by
  intro n _ _ k P D B u _ H F i _ j
  classical
  have sub : (F^[j]) (B i) ⊆ (F^[j]) D := by
    induction j with
    | zero => exact Finset.filter_subset _ _
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro x hx
      obtain ⟨hx, h⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_filter.mpr ⟨ih hx, ?_⟩
      intro a b hab
      obtain ⟨y, hy, hlt⟩ := h a b hab
      exact ⟨y, ih hy, hlt⟩
  rintro ⟨x, hx⟩
  exact ⟨x, sub hx⟩
