import Mathlib
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Reduction
import Conjectures.Vizing.ThirteenVertexFourAllPartners.Covered

theorem Conjectures.Vizing.ThirteenVertexFourAllPartners : (by
  classical
  exact ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    let dom := fun {A : Type} [Fintype A] (F : SimpleGraph A) (S : Finset A) =>
      ∀ x : A, ∃ y ∈ S, y = x ∨ F.Adj y x
    let mn := fun {A : Type} [Fintype A] (F : SimpleGraph A) (k : ℕ) =>
      IsLeast {n : ℕ | ∃ S : Finset A, S.card = n ∧ dom F S} k
    mn G 4 →
    Fintype.card V = 13 →
    ∀ (W : Type) [Fintype W] (H : SimpleGraph W) (h : ℕ), mn H h →
    ∀ D : Finset (V × W), dom (G.boxProd H) D → 4 * h ≤ D.card) :=
  Vizing13.conditional_result_strong Vizing13.covered
