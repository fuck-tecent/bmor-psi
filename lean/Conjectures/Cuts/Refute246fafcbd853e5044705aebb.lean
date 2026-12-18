import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.Check
import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.Connectivity
import Conjectures.Cuts.Refute246fafcbd853e5044705aebb.Witness

-- Uses the explicit graph of Rong Du and Xingzhi Zhan, The ST conjecture on
-- longest paths and its revised version, arXiv:2612.21926v1, Theorem 1.
-- The graph and its required properties are checked by the kernel.
theorem Conjectures.Cuts.Refute246fafcbd853e5044705aebb : ¬ (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ), 2 ≤ k → k < Fintype.card V → (∀ S : Finset V, S.card < k → (G.induce ((S : Set V)ᶜ)).Connected) → ∀ x y : V, x ≠ y → ∀ P : G.Walk x y, P.IsPath → (∀ Q : G.Walk x y, Q.IsPath → Q.length ≤ P.length) → k-1 ≤ {v : V | v ∈ P.support ∧ v ≠ x ∧ v ≠ y ∧ ∀ w, G.Adj v w → w ∈ P.support}.ncard) := by
  intro h
  have hlong : ∀ Q : Zhan62.G.Walk (0 : Fin 62) 36, Q.IsPath →
      Q.length ≤ Zhan62.line.length := by
    intro Q hQ
    rw [Zhan62.line_length]
    exact Zhan62.longest_of_check Zhan62.checked Q hQ
  have hcard : 2 < Fintype.card (Fin 62) := by simp
  have hbad := h (Fin 62) Zhan62.G 2 (by omega) hcard
    Zhan62.connected_small_delete 0 36 (by decide) Zhan62.line Zhan62.line_path hlong
  rw [Zhan62.no_bound, Set.ncard_empty] at hbad
  omega
