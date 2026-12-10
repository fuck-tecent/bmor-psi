import Mathlib
import Conjectures.Goldbach.KcShiftThm111LargeShiftV2.Defs

/-!
Named forms of the sets in the statement of Corollary 1.12 (Theorem 1.11 with `D = 0`,
unweighted counts).  Each definition unfolds to the corresponding `let` of the frozen statement.
-/

namespace KcC112

/-- The multiplier set `msetN k B x N` of the frozen statement. -/
noncomputable def Tset (k : ℕ) (B x : ℝ) (N : ℤ) : Finset ℕ :=
  (@Finset.filter ℕ (KcT111.mult k B x) (Classical.decPred (KcT111.mult k B x))
    (Finset.range (Nat.ceil ((Real.log x) ^ (((7 : ℝ) ^ (k : ℕ) - 1) * B / 3)) + 1))).filter
    (fun a => Nat.Coprime a N.natAbs)

/-- The set `cnt x N a` of the frozen statement: primes `p ≤ x` with `p - N = a q`, `q` prime. -/
noncomputable def cntd (x : ℝ) (N : ℤ) (a : ℕ) : Finset ℕ :=
  @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
    (Classical.decPred _) (Finset.range (Nat.floor x + 1))

/-- The part of `cntd x N a` below `y`. -/
noncomputable def cntLo (x : ℝ) (N : ℤ) (a : ℕ) (y : ℝ) : Finset ℕ :=
  @Finset.filter ℕ (fun p : ℕ => (p : ℝ) < y) (Classical.decPred _) (cntd x N a)

/-- The part of `cntd x N a` at or above `y`. -/
noncomputable def cntHi (x : ℝ) (N : ℤ) (a : ℕ) (y : ℝ) : Finset ℕ :=
  @Finset.filter ℕ (fun p : ℕ => y ≤ (p : ℝ)) (Classical.decPred _) (cntd x N a)

/-- The set `cntP` of the frozen statement, for an arbitrary multiplier set `T`. -/
noncomputable def cntPT (T : Finset ℕ) (x : ℝ) (N : ℤ) (u v : ℝ) : Finset ℕ :=
  @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ u < (p : ℝ) ∧ (p : ℝ) ≤ v ∧
      ∃ a ∈ T, ∃ q : ℕ, Nat.Prime q ∧ (p : ℤ) - N = (a : ℤ) * (q : ℤ))
    (Classical.decPred _) (Finset.range (Nat.floor x + 1))

/-- The set `cntP k B x N u v` of the frozen statement. -/
noncomputable def cntPd (k : ℕ) (B x : ℝ) (N : ℤ) (u v : ℝ) : Finset ℕ :=
  cntPT (Tset k B x N) x N u v

end KcC112
