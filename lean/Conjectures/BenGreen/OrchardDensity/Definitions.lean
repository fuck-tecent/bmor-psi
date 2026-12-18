import Mathlib

noncomputable section
open scoped Finset
namespace Green69
def AtMostOnLine (k : ℕ) (A : Finset (ℝ × ℝ)) : Prop :=
  ∀ S ⊆ A, Collinear ℝ (S : Set (ℝ × ℝ)) → #S ≤ k
open scoped Classical in
noncomputable def numPairsWithThird (A : Finset (ℝ × ℝ)) : ℕ :=
  #{p ∈ A ×ˢ A | p.1 ≠ p.2 ∧ ∃ z ∈ A, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2]}
def OnCubic (S : Finset (ℝ × ℝ)) : Prop :=
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ 3 ∧
    ∀ a ∈ S, MvPolynomial.eval ![a.1, a.2] F = 0
def tripleLines (A : Finset (ℝ × ℝ)) : Set (AffineSubspace ℝ (ℝ × ℝ)) :=
  {L | ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A,
    x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ z ∈ line[ℝ, x, y] ∧ L = line[ℝ, x, y]}
end Green69
end
