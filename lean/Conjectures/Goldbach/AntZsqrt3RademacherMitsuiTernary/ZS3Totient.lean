import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic

namespace ZS3Mitsui

open scoped BigOperators Classical

/-- Number of elements of `ZS3 / (q)` coprime to `(q : ZS3)`, for `q : ℕ`. -/
noncomputable def qTotientNat (q : ℕ) : ℕ :=
  (((Finset.range q) ×ˢ (Finset.range q)).filter
    (fun p => IsCoprime (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : ZS3) (q : ZS3))).card

end ZS3Mitsui
