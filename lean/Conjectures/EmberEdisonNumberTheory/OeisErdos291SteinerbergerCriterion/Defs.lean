import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
From Alexander Wilms’s Apache-2.0 formalization. Imports and namespaces adapted for Goldbach.
https://github.com/8xp4jtb47i5h/erdos291-lean/blob/15c8d6a0caa0a09f4bc324d0c4a33d4f33aa1aed/E291/Defs.lean
-/

/-! `L` and `a` from Formal Conjectures (`FormalConjectures/ErdosProblems/291.lean`), copied verbatim. -/

namespace EmberEdison.WuYan

/--
$L_n$ is the least common multiple of $\{1,\ldots,n\}$.
-/
def L (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm (fun x ↦ x)

/--
$a_n$ is defined by $\sum_{1\leq k\leq n}\frac{1}{k}=\frac{a_n}{L_n}$.
-/
def a (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, L n / k

end EmberEdison.WuYan
