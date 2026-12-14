import Conjectures.Goldbach.OaiDec12B14AlgebraicindependentLogarithms.B14Matrix

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math, commit 0a7d702ba75db81ba09de7600adeefcd637588c1.
OAI/NumberTheory/Transcendence/PadicLogarithms/
../Shared/Matrix/RankMinor.lean
Ported to 4.36.0 with the verified B14 declarations and explicit instance choices.
-/

/-! Rank and specialization. -/

namespace Matrix

variable {m n K : Type*} [Fintype m] [Fintype n] [Field K]
variable {R L : Type*} [CommRing R] [Field L]

/-- Rank can only drop on specializing from one field-valued point to another. -/
lemma rank_map_le_of_ker_le (M : Matrix m n R) (f : R →+* K) (g : R →+* L)
    (h : RingHom.ker f ≤ RingHom.ker g) : (M.map g).rank ≤ (M.map f).rank := by
  obtain ⟨r, c, hne⟩ := ((M.map g).le_rank_iff_minor _).mp le_rfl
  refine ((M.map f).le_rank_iff_minor _).mpr ⟨r, c, fun he => hne ?_⟩
  exact (g.map_det (M.submatrix r c)).symm.trans (RingHom.mem_ker.mp
    (h (RingHom.mem_ker.mpr ((f.map_det (M.submatrix r c)).trans he))))

lemma rank_map_le_of_injective (M : Matrix m n R) (f : R →+* K) (g : R →+* L)
    (h : Function.Injective f) : (M.map g).rank ≤ (M.map f).rank :=
  M.rank_map_le_of_ker_le f g (by rw [(RingHom.injective_iff_ker_eq_bot _).mp h]; exact bot_le)

end Matrix
