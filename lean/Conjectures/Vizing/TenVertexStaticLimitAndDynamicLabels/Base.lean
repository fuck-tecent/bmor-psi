import Mathlib

namespace VizingTen

abbrev V := Fin 10
abbrev Λ := Fin 4
def arcs : Finset (V × V) := {(0,1),(1,5),(2,5),(3,6),(4,7),(2,8),(3,8),(4,8),
  (2,9),(3,9),(4,9),(5,6),(5,7),(6,7)}
def adj (u v : V) : Prop := (u,v) ∈ arcs ∨ (v,u) ∈ arcs
instance (u v : V) : Decidable (adj u v) := by unfold adj; infer_instance
def T : Λ → Finset V := ![{0},{6,7},{8},{9}]
def rows : Fin 8 → Finset V := ![{0},{4,5},{3,7},{6,9},{1,2,6},{1,3,8},{1,7,8},{1,4,9}]
def covered (X : Finset V) (v : V) := ∃ u ∈ X, u = v ∨ adj u v
instance (X : Finset V) (v : V) : Decidable (covered X v) := by unfold covered; infer_instance
def covers (X Y : Finset V) := ∀ v ∈ Y, covered X v
instance (X Y : Finset V) : Decidable (covers X Y) := by unfold covers; infer_instance
def hit (X Y : Finset V) := ∃ v ∈ Y, v ∈ X
instance (X Y : Finset V) : Decidable (hit X Y) := by unfold hit; infer_instance
def recv (X Y : Finset V) := hit X Y ∨ covers X Y
instance (X Y : Finset V) : Decidable (recv X Y) := by unfold recv; infer_instance
def tests := (Finset.univ : Finset (Finset V)).filter fun X => X.Nonempty
def feasible (w : Finset V → ℝ) :=
  (∀ U ∈ tests, 0 ≤ w U) ∧ ∀ X : Finset V,
    (∑ U ∈ tests, if recv X U then w U else 0) ≤ (X.card : ℝ)
def finsetOf (t : Fin 1024) : Finset V := Finset.univ.filter (fun i => t.val.testBit i.val)

def agrees (R O R' O' : Finset Λ) :=
      (∃ i ∈ O, i ∈ R' ∧ ∃ j ∈ O', j ∈ R ∧ i ≠ j) ∧
      (∀ j ∈ O', ∃ i ∈ O, i ∈ R' ∧ i ≠ j) ∧
      (∀ i ∈ O, ∃ j ∈ O', j ∈ R ∧ i ≠ j)
def fee (S : Finset Λ) (B : Finset (Finset Λ × Finset Λ)) :=
      S.card + ∑ b ∈ B, (b.1.card - 1)
def valid (T : Λ → Finset V) (M : ℕ) (S : Finset V → Finset Λ)
        (B : Finset V → Finset (Finset Λ × Finset Λ)) (E : Finset V → Finset (Λ × Λ)) :=
      ∀ X : Finset V,
        (∀ b ∈ B X, b.2.Nonempty ∧ b.2 ⊆ b.1 ∧ 2 ≤ b.1.card ∧ Disjoint b.1 (S X) ∧
          (∀ a ∈ B X, a ≠ b → Disjoint a.1 b.1)) ∧
        (∀ e ∈ E X, e.2 ∉ S X ∧ ∀ b ∈ B X, e.2 ∉ b.1) ∧
        fee (S X) (B X) ≤ M * X.card ∧
        (∀ i, recv X (T i) → i ∈ S X ∨ (∃ b ∈ B X, i ∈ b.1) ∨ ∃ j, (j,i) ∈ E X) ∧
        (∀ i, hit X (T i) → i ∈ S X ∨ ∃ b ∈ B X, i ∈ b.1 ∧ i ∉ b.2) ∧
        (∀ b ∈ B X, ∃ t, ¬ covered X t ∧ ∀ Y : Finset V, t ∈ Y →
          (∃ i ∈ b.2, i ∈ S Y) ∨ ∃ a ∈ B Y, agrees b.1 b.2 a.1 a.2) ∧
        (∀ e ∈ E X, e.1 ∈ S X ∧ ∃ t, ¬ covered X t ∧ ∀ Y : Finset V, t ∈ Y →
          e.2 ∈ S Y ∨ ∃ a ∈ B Y, e.1 ∈ a.2 ∧ e.2 ∈ a.1) ∧
        (∀ b ∈ B X, ∃ rank : Λ → Fin (Fintype.card Λ),
          ∀ Y : Finset V, ∀ e ∈ E Y, e.1 ∈ b.2 → e.2 ∈ b.1 → rank e.1 < rank e.2)

end VizingTen
