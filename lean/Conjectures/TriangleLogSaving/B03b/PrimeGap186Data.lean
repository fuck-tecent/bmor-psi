import Conjectures.TriangleLogSaving.B03b.PrimeGap186Data.CapData03
import Conjectures.TriangleLogSaving.B03b.PrimeGap186Data.CapData04
import Conjectures.TriangleLogSaving.B03b.PrimeGap186Data.CapData05

namespace Physical186.PackedNat

theorem data_03_fields (i : ℕ) :
    get 192 Physical186.FaceCache.capPiece61 i < 2^192 ∧
    get 192 Physical186.Raw192.capPiece383 i < 2^192 ∧
    get 192 Physical186.Raw192.capPiece427 i < 2^192 := by
  have hd (x : ℕ) : get 192 x i < 2^192 := by
    rw [get_eq_div_mod]
    exact Nat.mod_lt _ (by decide)
  exact ⟨hd Physical186.FaceCache.capPiece61, hd Physical186.Raw192.capPiece383, hd Physical186.Raw192.capPiece427⟩

end Physical186.PackedNat
