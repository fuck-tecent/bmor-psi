import Mathlib

/-
Adapted from yooeonwoo/erdos-145-squarefree-gaps-lean, commit
880fd5d0b540833814f8beff85ecc6356f06030a, file Erdos145Gaps/Defs.lean.
Copyright 2025 The Formal Conjectures Authors. Modifications Copyright 2026 Eonwoo Yoo.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Changes: dropped the module header, renamed the infinitude lemma into the Erdos145 namespace.
-/

namespace Erdos145

theorem squarefree_infinite : Set.Infinite { n : ℕ | Squarefree n } :=
  Set.Infinite.mono (s := {p : ℕ | p.Prime}) (fun _ hp => (Nat.Prime.prime hp).squarefree) Nat.infinite_setOfPred_prime

/-- The sequence of squarefree numbers, `s 0 = 1`. -/
noncomputable abbrev s (n : ℕ) : ℕ := Nat.nth Squarefree n

/-- Indices `n` with `s n ≤ x`. -/
noncomputable abbrev A (x : ℝ) : Finset ℕ :=
  (Finset.Icc 0 ⌊x⌋₊).preimage s (Nat.nth_injective squarefree_infinite).injOn

end Erdos145
