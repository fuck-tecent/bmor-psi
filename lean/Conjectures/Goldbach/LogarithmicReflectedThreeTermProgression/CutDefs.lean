import Mathlib

/-! Cut and progression averages from the project GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.Base, restricted to the arithmetic definitions and placed in a separate namespace. -/

namespace ShortGT

open Finset BigOperators

noncomputable section

/-! ### Averages and progression counts on `ZMod N` -/

/-- Average of `f` over `ZMod N`. -/
def avg (N : ℕ) [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  (∑ x : ZMod N, f x) / (N : ℝ)

/-- Normalised count of `k`-term progressions weighted by `f` (the `d = 0` terms included). -/
def apCount (k N : ℕ) [NeZero N] (f : ZMod N → ℝ) : ℝ :=
  (∑ x : ZMod N, ∑ d : ZMod N, ∏ j ∈ range k, f (x + (j : ZMod N) * d)) / (N : ℝ) ^ 2

/-- `g` does not depend on coordinate `j` (so it lives on the edge `univ.erase j`). -/
def IndepOf {α : Type*} {k : ℕ} (j : Fin k) (g : (Fin k → α) → ℝ) : Prop :=
  ∀ x y : Fin k → α, (∀ i, i ≠ j → x i = y i) → g x = g y

/-- Test families for the arithmetic cut norm in `r` variables. -/
def CutTest {α : Type*} (r : ℕ) (u : Fin r → (Fin r → α) → ℝ) : Prop :=
  (∀ i x, 0 ≤ u i x ∧ u i x ≤ 1) ∧ ∀ i, IndepOf i (u i)

/-- Correlation of `x ↦ f (∑ i, x i)` with a test family. -/
def cutCorr (r N : ℕ) [NeZero N] (f : ZMod N → ℝ) (u : Fin r → (Fin r → ZMod N) → ℝ) : ℝ :=
  (∑ x : Fin r → ZMod N, f (∑ i, x i) * ∏ i, u i x) / (N : ℝ) ^ r

/-- The arithmetic cut norm of `f` with `r` summands is at most `ε`. -/
def CutSmall (r N : ℕ) [NeZero N] (f : ZMod N → ℝ) (ε : ℝ) : Prop :=
  ∀ u : Fin r → (Fin r → ZMod N) → ℝ, CutTest r u → |cutCorr r N f u| ≤ ε

end
end ShortGT
