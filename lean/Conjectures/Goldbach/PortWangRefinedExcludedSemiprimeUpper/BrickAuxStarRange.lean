import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarLedger

/- BrickAuxStarRange -/
section

/-! Different ranges of the first coordinate may use different hints. -/
namespace EXBrick.Star

private theorem transfer {f g : ℕ → ℕ} {a b t : ℕ} (h : Ledger f a b t)
    (hab : a ≤ b) (hfg : ∀ i, a ≤ i → i < b → f i = g i) :
    Ledger g a b t := by
  have H (i : ℕ) (hi : a ≤ i) (hi' : i ≤ b) :
      tab f i + tab g a = tab g i + tab f a := by
    induction i, hi using Nat.le_induction with
    | base => exact add_comm ..
    | succ i hi ih =>
      rw [tab,tab, hfg i hi hi']
      have hs := ih (by omega)
      omega
  have hx := H b hab le_rfl
  unfold Ledger at *
  omega

def Piece {α : Type} (r : ℕ → α → ℕ) (a b t : ℕ) : Prop :=
  a ≤ b ∧ ∃ H : ℕ → α, Ledger (fun i => r i (H i)) a b t

theorem Piece.join {α : Type} {r : ℕ → α → ℕ} {a b c u v : ℕ}
    (h : Piece r a b u) (j : Piece r b c v) : Piece r a c (u+v) := by
  obtain ⟨h₁,F,hF⟩ := h
  obtain ⟨h₂,G,hG⟩ := j
  refine ⟨h₁.trans h₂,fun i => if i < b then F i else G i,
    Ledger.join (transfer hF h₁ ?_) (transfer hG h₂ ?_)⟩
  · intro i _ hi
    simp [hi]
  · intro i hi _
    simp [not_lt.mpr hi]

def Tri.testRow (lo : ℕ → ℕ) (i : ℕ) (R : ℕ → ℕ) : ℕ :=
  row lo (fun _ => R) i

def Five.testRow (lo : ℕ → ℕ) (i : ℕ) (R : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  row lo (fun _ => R) i

end EXBrick.Star

end
