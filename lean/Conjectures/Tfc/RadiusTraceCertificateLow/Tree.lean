import Conjectures.Tfc.RadiusTraceCertificateLow.FixedDefs

namespace LowTree
open LowFixed

def cutX (b : BoxZ) : Bool := decide (b.1.2 - b.1.1 > b.2.2 - b.2.1)
def front (b : BoxZ) : BoxZ :=
  if cutX b then ((b.1.1, (b.1.1+b.1.2)/2), b.2)
  else (b.1, (b.2.1, (b.2.1+b.2.2)/2))
def back (b : BoxZ) : BoxZ :=
  if cutX b then (((b.1.1+b.1.2)/2, b.1.2), b.2)
  else (b.1, ((b.2.1+b.2.2)/2, b.2.2))

theorem split_mem (b : BoxZ) (x y : ℝ) (h : CertBox.InB (box b) x y) :
    CertBox.InB (box (front b)) x y ∨ CertBox.InB (box (back b)) x y := by
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := h
  by_cases hx : cutX b = true
  · rw [front,back,if_pos hx,if_pos hx]
    rcases le_total x ((Q ((b.1.1+b.1.2)/2)) : ℝ) with hc|hc
    · exact Or.inl ⟨⟨h₁,hc⟩,h₃,h₄⟩
    · exact Or.inr ⟨⟨hc,h₂⟩,h₃,h₄⟩
  · rw [front,back,if_neg hx,if_neg hx]
    rcases le_total y ((Q ((b.2.1+b.2.2)/2)) : ℝ) with hc|hc
    · exact Or.inl ⟨⟨h₁,h₂⟩,h₃,hc⟩
    · exact Or.inr ⟨⟨h₁,h₂⟩,hc,h₄⟩

/-- Preorder bits, least significant first. A zero bit invokes the leaf checker.
The depth cutoff also checks a leaf, so arbitrary bit strings are safe. -/
def replay (r : Row) (t : Bounds) (U : ℤ) : ℕ → ℕ → BoxZ → Bool × ℕ
  | 0, code, b => (check r t b U, code/2)
  | n+1, code, b =>
    if code % 2 = 0 then (check r t b U, code/2)
    else
      let left := replay r t U n (code/2) (front b)
      let right := replay r t U n left.2 (back b)
      (left.1 && right.1, right.2)

theorem cover (r : Row) (t : Bounds) (U : ℤ) (n code : ℕ) (b : BoxZ) (x y : ℝ)
    (h : CertBox.InB (box b) x y) (e : (replay r t U n code b).1 = true) :
    ∃ a : BoxZ, CertBox.InB (box a) x y ∧ check r t a U = true := by
  induction n generalizing b code with
  | zero => exact ⟨b,h,e⟩
  | succ n ih =>
    rw [replay] at e
    split at e
    · exact ⟨b,h,e⟩
    · obtain ⟨el,er⟩ := Bool.and_eq_true_iff.mp e
      rcases split_mem b x y h with hl|hr
      · exact ih _ _ hl el
      · exact ih _ _ hr er
end LowTree
