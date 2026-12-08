
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique

section

/-!
# Erdős Problem 1066 — Core Definitions

Core definitions matching `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/1066.lean`, Lean4 `v4.33.1`).
All theorems in this file are strictly `sorri`-free.
-/

open SimpleGraph

namespace Erdos1066

/-- The Euclidean plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`). -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A unit distance graph in `ℝ²`: two points in `V` are adjacent iff their
Euclidean distance is exactly `1`. Matches DeepMind's `SimpleGraph.UnitDistancePlaneGraph`. -/
def UnitDistancePlaneGraph (V : Set Plane) : SimpleGraph V where
  Adj x y := dist x y = 1
  symm.symm x y := by simp [dist_comm]
  loopless.irrefl x := by simp

/-- `g n` is the largest `m` such that every set `X` of `n` points in `ℝ²` with
pairwise distances at least `1` has unit-distance graph independence number at least `m`. -/
noncomputable def g (n : ℕ) : ℕ :=
  sSup {m : ℕ | ∀ X : Finset Plane, X.card = n →
    (X : Set Plane).Pairwise (fun x y ↦ 1 ≤ dist x y) →
      m ≤ (UnitDistancePlaneGraph (X : Set Plane)).indepNum}

/-- For every admissible point set `X`, `g X.card` is bounded above by the independence
number of its unit-distance graph. -/
theorem g_le (X : Finset Plane) (hX : (X : Set Plane).Pairwise (fun x y ↦ 1 ≤ dist x y)) :
    g X.card ≤ (UnitDistancePlaneGraph (X : Set Plane)).indepNum := by
  refine csSup_le ⟨0, fun _ _ _ => Nat.zero_le _⟩ ?_
  intro m hm
  exact hm X rfl hX

end Erdos1066
