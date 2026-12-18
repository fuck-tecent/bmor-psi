import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ENat.Lattice
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Push
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Contrapose

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/

namespace SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
noncomputable def degreeSequence (G : SimpleGraph V) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : V => G.degree v).sort (· ≤ ·)
noncomputable def secondSmallestDegree (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (degreeSequence G).getD 1 0
noncomputable def distEven (G : SimpleGraph V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun w => Even (G.dist v w)).card
def cycleLengths (G : SimpleGraph V) : Set ℕ :=
  {m | ∃ (a : V) (w : G.Walk a a), w.IsCycle ∧ w.length = m}
noncomputable def circumference (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  sSup G.cycleLengths
def IsKConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  k < Fintype.card V ∧ ∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected
noncomputable def vertexConnectivity (G : SimpleGraph V) : ℕ := by
  classical
  exact if Fintype.card V ≤ 1 then 0
    else sInf {k | ∃ S : Finset V, S.card = k ∧
      (¬ (G.induce ((S : Set V)ᶜ)).Connected ∨ S.card = Fintype.card V - 1)}
end SimpleGraph
