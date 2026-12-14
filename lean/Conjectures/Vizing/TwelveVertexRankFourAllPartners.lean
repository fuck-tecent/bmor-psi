import Mathlib
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Covered

theorem Conjectures.Vizing.TwelveVertexRankFourAllPartners : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Fintype.card V = 12 →
    let minD (F : SimpleGraph V) (T : Finset V) (n : ℕ) :=
      IsLeast {k : ℕ | ∃ X : Finset V, X.card = k ∧ ∀ v ∈ T, ∃ u ∈ X, u = v ∨ F.Adj u v} n
    minD G Finset.univ 4 →
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (D : Finset (V × W)),
    let domH (Q : Finset W) := ∀ y : W, ∃ z ∈ Q, z = y ∨ H.Adj z y
    (∀ z : V × W, ∃ u ∈ D, u = z ∨ (G.boxProd H).Adj u z) →
    ∀ h : ℕ, IsLeast {k : ℕ | ∃ Q : Finset W, Q.card = k ∧ domH Q} h →
    4 * h ≤ D.card) := by
  simpa only [Vizing12.Dom, Finset.mem_univ, true_implies] using
    Vizing12.reduction (Vizing12.reduction_normal Vizing12.covered)
