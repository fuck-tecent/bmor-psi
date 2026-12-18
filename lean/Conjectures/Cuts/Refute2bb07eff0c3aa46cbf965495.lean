import Mathlib

/-!
The counterexample and common divisor certificate are adapted from
Cameron-Lyons and diptobiswas (Apache-2.0), with the license in the repository.
https://github.com/lefttosolve2/open-math-agents/blob/2f153825f82db7e1b865ffa8e03248b01d91f8fd/proofs/OeisA157237.conjecture.lean
The finite gcd checks certify that each candidate in the required residue is composite.
-/

namespace A157237Counterexample

open Finset

private def representationCount (n : ℕ) : ℕ :=
  if n = 0 then 0
  else
    let N := 2 * n - 1
    ∑ x ∈ Finset.Icc 1 N,
    ∑ y ∈ Finset.Icc 1 N,
      if 2 ^ x + 11 * 2 ^ y < N ∧
         (N - (2 ^ x + 11 * 2 ^ y)).Prime ∧
         (N - (2 ^ x + 11 * 2 ^ y)) % 6 = 1 then 1 else 0

private def certificateProduct : ℕ :=
  55132003097926188030936636010265417476348464347819405256015276477799966482558994420165931273594900527019847982516609104786164423897158407790560375565903948762889669001668945804525950256837278490724623989830716402701595152374601425869818690453251374457981271701695789578173349584688591360319138349912177152819260405

set_option maxHeartbeats 0 in
private theorem certificate : ∀ x : Fin 50, ∀ y : Fin 46,
    let m := 667623212539751 - (2 ^ x.val + 11 * 2 ^ y.val)
    0 < x.val → 0 < y.val → m % 6 = 1 →
      1 < certificateProduct.gcd m ∧ certificateProduct.gcd m < m := by
  decide +kernel

theorem noRepresentation : representationCount 333811606269876 = 0 := by
  unfold representationCount
  rw [ite_eq_right (by decide)]
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ite_eq_right fun ⟨hLt, hPrime, hMod⟩ => ?_
  have hX : x < 50 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
    (lt_of_lt_of_le (Nat.lt_of_add_right_lt hLt) (by decide))
  have hY : y < 46 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1
    (Nat.lt_of_mul_lt_mul_left (a := 11) (lt_of_lt_of_le (Nat.lt_of_add_left_lt hLt) (by decide)))
  have ⟨hNontrivial, hProper⟩ :=
    certificate ⟨x, hX⟩ ⟨y, hY⟩ (mem_Icc.1 hx).1 (mem_Icc.1 hy).1 hMod
  exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_right _ _) hNontrivial hProper hPrime

end A157237Counterexample

theorem Conjectures.Cuts.Refute2bb07eff0c3aa46cbf965495 : ¬ (by
  classical
  exact
    let a (n : ℕ) : ℕ :=
      if n = 0 then 0
      else
        let N := 2 * n - 1
        ∑ x ∈ Finset.Icc 1 N,
        ∑ y ∈ Finset.Icc 1 N,
          if 2 ^ x + 11 * 2 ^ y < N ∧
             (N - (2 ^ x + 11 * 2 ^ y)).Prime ∧
             (N - (2 ^ x + 11 * 2 ^ y)) % 6 = 1 then 1 else 0
    ∀ n : ℕ, 0<n → Iff (a n = 0) (n ≤ 15 ∨ n = 18 ∨ n = 21 ∨ n = 24 ∨ n = 51 ∨ n = 84 ∨ n = 1011 ∨ n = 59586)) := by
  intro h
  have hImpossible := (h 333811606269876 (by decide)).1 A157237Counterexample.noRepresentation
  omega
