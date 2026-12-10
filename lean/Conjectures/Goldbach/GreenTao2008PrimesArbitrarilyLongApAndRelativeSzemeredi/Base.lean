import Conjectures.Erdos.P792
import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.HarmonicSquarefree

/-!
Green and Tao (2008), Theorems 1.1 and 1.2: shared definitions.

Route: the Conlon, Fox and Zhao relative Szemeredi theorem (Zhao dense model theorem plus the
densification counting lemma), applied to a Selberg sieve majorant on a W-tricked progression.
The main terms of the majorant are exact finite identities of the Selberg weights.
-/

namespace GreenTao

open Finset BigOperators

noncomputable section

/-! ### Averages and progression counts on `ZMod N` -/

/-- Average of `f` over `ZMod N`. -/
def avg (N : ℕ) [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  (∑ x : ZMod N, f x) / (N : ℝ)

/-- Normalised count of `k`-term progressions weighted by `f` (the `d = 0` terms included). -/
def apCount (k N : ℕ) [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  (∑ x : ZMod N, ∑ d : ZMod N, ∏ j ∈ range k, f (x + (j : ZMod N) * d)) / (N : ℝ) ^ 2

/-! ### Linear forms and hypergraph data -/

/-- The Green and Tao form `gtForm k j y = ∑ i, (j - i) * y i`; it ignores coordinate `j`. -/
def gtForm {N : ℕ} (k : ℕ) (j : Fin k) (y : Fin k → ZMod N) : ZMod N :=
  ∑ i : Fin k, (((j : ℕ) : ZMod N) - ((i : ℕ) : ZMod N)) * y i

/-- Coordinate `i` is taken from `x1` when `ω i` holds and from `x0` otherwise. -/
def selPt {α : Type*} {k : ℕ} (ω : Fin k → Bool) (x0 x1 : Fin k → α) : Fin k → α :=
  fun i => cond (ω i) (x1 i) (x0 i)

/-- `g` does not depend on coordinate `j` (so it lives on the edge `univ.erase j`). -/
def IndepOf {α : Type*} {k : ℕ} (j : Fin k) (g : (Fin k → α) → ℝ) : Prop :=
  ∀ x y : Fin k → α, (∀ i, i ≠ j → x i = y i) → g x = g y

/-- The `k`-linear forms condition with tolerance `η` (Conlon, Fox and Zhao, Definition 4.2):
every sub-product of the `k * 2^(k-1)` factors of the 2-blow-up of the simplex averages to
`1` up to `η`.  The normalisation `s.2 s.1 = false` removes duplicated factors. -/
def LinearForms (k N : ℕ) [NeZero N] (ν : ZMod N → ℝ) (η : ℝ) : Prop :=
  (∀ x, 0 ≤ ν x) ∧
    ∀ S : Finset (Fin k × (Fin k → Bool)), (∀ s ∈ S, s.2 s.1 = false) →
      |(∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N,
          ∏ s ∈ S, ν (gtForm k s.1 (selPt s.2 x0 x1))) / (N : ℝ) ^ (2 * k) - 1| ≤ η

/-- Hypergraph form of the linear forms condition; `ν j` lives on the edge `univ.erase j`. -/
def HLinearForms (k N : ℕ) [NeZero N] (ν : Fin k → (Fin k → ZMod N) → ℝ) (η : ℝ) : Prop :=
  (∀ j x, 0 ≤ ν j x) ∧ (∀ j, IndepOf j (ν j)) ∧
    ∀ S : Finset (Fin k × (Fin k → Bool)), (∀ s ∈ S, s.2 s.1 = false) →
      |(∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N,
          ∏ s ∈ S, ν s.1 (selPt s.2 x0 x1)) / (N : ℝ) ^ (2 * k) - 1| ≤ η

/-- The cut norm of `g` on the edge `univ.erase j` is at most `ε` (test functions with values
in `[0,1]`, the one with index `i` ignoring coordinates `i` and `j`). -/
def HCutSmall (k N : ℕ) [NeZero N] (j : Fin k) (g : (Fin k → ZMod N) → ℝ) (ε : ℝ) : Prop :=
  ∀ u : Fin k → (Fin k → ZMod N) → ℝ,
    (∀ i x, 0 ≤ u i x ∧ u i x ≤ 1) → (∀ i, IndepOf i (u i)) → (∀ i, IndepOf j (u i)) →
      |(∑ x : Fin k → ZMod N, g x * ∏ i ∈ univ.erase j, u i x) / (N : ℝ) ^ k| ≤ ε

/-- Gowers box power of `F` on the edge `univ.erase j`. -/
def boxPow (k N : ℕ) [NeZero N] (j : Fin k) (F : (Fin k → ZMod N) → ℝ) : ℝ :=
  (∑ x0 : Fin k → ZMod N, ∑ x1 : Fin k → ZMod N,
    ∏ ω ∈ univ.filter (fun ω : Fin k → Bool => ω j = false), F (selPt ω x0 x1)) /
      (N : ℝ) ^ (2 * k)

/-! ### Arithmetic cut norm -/

/-- Test families for the arithmetic cut norm in `r` variables. -/
def CutTest {α : Type*} (r : ℕ) (u : Fin r → (Fin r → α) → ℝ) : Prop :=
  (∀ i x, 0 ≤ u i x ∧ u i x ≤ 1) ∧ ∀ i, IndepOf i (u i)

/-- Correlation of `x ↦ f (∑ i, x i)` with a test family. -/
def cutCorr (r N : ℕ) [NeZero N] (f : ZMod N → ℝ) (u : Fin r → (Fin r → ZMod N) → ℝ) : ℝ :=
  (∑ x : Fin r → ZMod N, f (∑ i, x i) * ∏ i, u i x) / (N : ℝ) ^ r

/-- The arithmetic cut norm of `f` with `r` summands is at most `ε`. -/
def CutSmall (r N : ℕ) [NeZero N] (f : ZMod N → ℝ) (ε : ℝ) : Prop :=
  ∀ u : Fin r → (Fin r → ZMod N) → ℝ, CutTest r u → |cutCorr r N f u| ≤ ε

/-! ### Selberg sieve weights -/

/-- Support of the weights: squarefree `d ≤ R` coprime to `W`. -/
def selbergSupp (W R : ℕ) : Finset ℕ :=
  (Finset.Icc 1 R).filter (fun d => Squarefree d ∧ Nat.Coprime d W)

/-- Normalising constant `G = ∑_{e ∈ supp} 1 / φ(e)`. -/
def selbergG (W R : ℕ) : ℝ := TZPS.sqfHarmonic W R

/-- Diagonal variables `z e = μ(e) / (φ(e) G)` on the support. -/
def selbergZ (W R e : ℕ) : ℝ :=
  if e ∈ selbergSupp W R then
    (ArithmeticFunction.moebius e : ℝ) / ((e.totient : ℝ) * selbergG W R)
  else 0

/-- Selberg weights `λ d = d ∑_{d ∣ e} μ(e / d) z e`. -/
def selbergLam (W R d : ℕ) : ℝ :=
  (d : ℝ) * ∑ e ∈ (selbergSupp W R).filter (fun e => d ∣ e),
    (ArithmeticFunction.moebius (e / d) : ℝ) * selbergZ W R e

/-- Truncated divisor sum `∑_{d ∣ m, d ∈ supp} λ d`. -/
def selbergSum (W R m : ℕ) : ℝ :=
  ∑ d ∈ (selbergSupp W R).filter (fun d => d ∣ m), selbergLam W R d

/-- The Selberg majorant `G (∑_{d ∣ W n + b} λ d)^2`. -/
def selbergNu (W R b n : ℕ) : ℝ :=
  selbergG W R * selbergSum W R (W * n + b) ^ 2

/-! ### Parameters of the construction -/

/-- The level is `R = N^(1 / gtExpo k)`. -/
def gtExpo (k : ℕ) : ℕ := 16 * k * 2 ^ k

/-- Sieve level. -/
def gtR (k N : ℕ) : ℕ := ⌊(N : ℝ) ^ ((1 : ℝ) / (gtExpo k : ℝ))⌋₊

/-- W-trick modulus. -/
def gtW (w : ℕ) : ℕ := TZPS.primorial w

/-- The pseudorandom majorant on `ZMod N`. -/
def gtNu (k w N b : ℕ) (x : ZMod N) : ℝ :=
  selbergNu (gtW w) (gtR k N) b x.val

/-- The W-tricked set inside the window `2 n < N`, above the sieve level. -/
def gtWindow (k : ℕ) (A : ℕ → Prop) [DecidablePred A] (w N b : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => 2 * n < N ∧ A (gtW w * n + b) ∧ gtR k N < gtW w * n + b)

end

end GreenTao
