import Mathlib
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110

/-!
# Block U of Section 11.9: the case split (KOD, statement layer)

For a prime `p < N` with `Ω(N - p) = j` write `n = N - p`, `q = P⁺(n)`, `e = n / q`.
The index blocks `[blkA i, blkB i]` (`i < k`) of width about `B / k` are separated by gaps of at
least `3`; the set `V_i` of (11.19) is the set of the marks with index in the `i`-th block.
* (1)  `p ∈ I`, `q > N^λ`, `e` good: then `W(n) = 1`                         (KOD)
* (2)  `e` not good: `r(e) = 0`, or `n` flawed, or `e` misses some block      (`U2Stmt`)
* (3)  `q ≤ N^λ`                                                              (`U3Stmt`)
* (4)  `p > (1 - η) N`                                                        (`U4Stmt`)
* (5)  `p < η N`, `q > N^λ`, `r(e) ≠ 0`                                       (`U5Stmt`)
-/

namespace KcSatheTarget

namespace U1110

noncomputable section

open Finset
open scoped Classical

/-- the primes `p < N` with `Ω(N - p) = j` (squarefree case: `N - p` squarefree) -/
def Pset (flat : Bool) (j N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (N - p) = j ∧
    (flat = true → Squarefree (N - p)))

/-- the cofactor `e = n / P⁺(n)` of `n = N - p` -/
def cofE (N p : ℕ) : ℕ := (N - p) / Pplus (N - p)

/-- the `i`-th index block `[blkA, blkB]` (`i < k`) -/
def blkA (B k i : ℕ) : ℕ := i * (B / k) + 1
def blkB (B k i : ℕ) : ℕ := i * (B / k) + (B / k - 3)

/-- `e` is good: `r(e) ≠ 0`, `n` is not flawed, and `e` hits every block -/
def Good (lam0 : ℝ) (N B k p : ℕ) : Prop :=
  Nat.Coprime (cofE N p) N ∧ Even (N * cofE N p) ∧
    ¬ (∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ N - p) ∧
    ∀ i, i < k → ∃ h, blkA B k i ≤ h ∧ h ≤ blkB B k i ∧ 1 ≤ omegaI lam0 N h (cofE N p)

/-- the common shape of the four counting statements -/
def UStmt (bad : Bool → ℝ → ℝ → ℝ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (errK : ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ k : ℕ, 1 ≤ k → ∃ γ : ℝ, 0 < γ ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ η : ℝ, 0 < η → η ≤ 1/4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1/8 →
    ∃ Bs₀ : ℝ, 4 ≤ Bs₀ ∧ ∀ Bs : ℝ, Bs₀ ≤ Bs → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (flat : Bool), DivCond flat R N →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi N → ((j : ℝ) - 1 - (varpi N : ℝ)) ≤ R * Real.log (Real.log (N:ℝ)) →
      (((Pset flat j N).filter (fun p => bad flat η lam (lam0Of Bs N) (BOf Bs N) k N j p)).card : ℝ) ≤
        (errK K γ η lam (j - 1 - varpi N) + ε) * Hstar N (j - 1 - varpi N)

/-- (2): `e` is not good -/
def bad2 (_flat : Bool) (_η _lam lam0 : ℝ) (B k N _j p : ℕ) : Prop := ¬ Good lam0 N B k p

/-- (3): `P⁺(N - p) ≤ N^λ` -/
def bad3 (_flat : Bool) (_η lam _lam0 : ℝ) (_B _k N _j p : ℕ) : Prop :=
  (Pplus (N - p) : ℝ) ≤ (N : ℝ) ^ lam

/-- (4): `p > (1 - η) N` -/
def bad4 (_flat : Bool) (η _lam _lam0 : ℝ) (_B _k N _j p : ℕ) : Prop :=
  (1 - η) * (N : ℝ) < (p : ℝ)

/-- (5): `p < η N`, `P⁺(N - p) > N^λ`, `r(e) ≠ 0` -/
def bad5 (_flat : Bool) (η lam _lam0 : ℝ) (_B _k N _j p : ℕ) : Prop :=
  (p : ℝ) < η * (N : ℝ) ∧ (N : ℝ) ^ lam < (Pplus (N - p) : ℝ) ∧
    Nat.Coprime (cofE N p) N ∧ Even (N * cofE N p)

def U2Stmt : Prop := UStmt bad2 (fun K γ _η _lam r' => K * Real.exp (-γ * (r' : ℝ) / 3))
def U3Stmt : Prop := UStmt bad3 (fun K _γ _η lam _r' => K * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)))
def U4Stmt : Prop := UStmt bad4 (fun K _γ η _lam _r' => K * η)
def U5Stmt : Prop := UStmt bad5 (fun K _γ η _lam _r' => K * η)

end

end U1110

end KcSatheTarget
