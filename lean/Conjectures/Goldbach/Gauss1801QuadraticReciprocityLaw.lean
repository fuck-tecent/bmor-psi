import Mathlib

theorem Conjectures.Goldbach.Gauss1801QuadraticReciprocityLaw : (letI := Classical.propDecidable;
∀ (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q),
  p ≠ 2 → q ≠ 2 → p ≠ q →
  letI : Fact p.Prime := ⟨hp⟩;
  letI : Fact q.Prime := ⟨hq⟩;
  legendreSym p (q : ℤ) * legendreSym q (p : ℤ) = (-1 : ℤ) ^ ((p / 2) * (q / 2))) := by
  intro p q hp hq hp2 hq2 hpq
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  have h := legendreSym.quadratic_reciprocity (p := p) (q := q) hp2 hq2 hpq
  calc legendreSym p (q : ℤ) * legendreSym q (p : ℤ)
      = legendreSym q (p : ℤ) * legendreSym p (q : ℤ) := mul_comm _ _
    _ = (-1 : ℤ) ^ ((p / 2) * (q / 2)) := h
