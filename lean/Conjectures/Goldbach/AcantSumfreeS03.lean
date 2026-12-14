import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.Ring.Int.Parity

theorem Conjectures.Goldbach.AcantSumfreeS03 : (by
  classical
  exact ∀ A : Finset ℤ, (∀ x ∈ A, ∀ y ∈ A, Odd x) → (∀ x ∈ A, ∀ y ∈ A, x+y ∉ A)) := by
  intro A hOdd x hx y hy hMem
  have hxOdd : Odd x := hOdd x hx y hy
  have hyOdd : Odd y := hOdd y hy x hx
  have hsumOdd : Odd (x + y) := hOdd (x + y) hMem x hx
  rcases hxOdd with ⟨a, ha⟩
  rcases hyOdd with ⟨b, hb⟩
  rcases hsumOdd with ⟨c, hc⟩
  omega
