import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Table6
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Table8
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Table10
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Table12
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Table14
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Table16
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Table18
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Table20
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Table22
import Conjectures.Goldbach.AgfPolyCapelliSquareSubstPoscoeffConjecture.Triple

namespace CapelliSplit.Low
open Polynomial PosSplit

theorem smallEven {f : ℤ[X]} {n : ℕ} (hn : 6 ≤ n) (hu : n < 24)
    (he : Even n) (hf : Good f n) (hs : ∃ k ≤ n, f.coeff k ≤ 6) : Solved f n := by
  rcases he with ⟨k,rfl⟩
  have h₁ : 3 ≤ k := by omega
  have h₂ : k ≤ 11 := by omega
  interval_cases k
  · exact degree6 hf hs
  · exact degree8 hf hs
  · exact tableSound (by decide) (by decide) (by decide) checked10 hf hs
  · exact tableSound (by decide) (by decide) (by decide) checked12 hf hs
  · exact tableSound (by decide) (by decide) (by decide) checked14 hf hs
  · exact tableSound (by decide) (by decide) (by decide) checked16 hf hs
  · exact tableSound (by decide) (by decide) (by decide) checked18 hf hs
  · exact tableSound (by decide) (by decide) (by decide) checked20 hf hs
  · exact tableSound (by decide) (by decide) (by decide) checked22 hf hs

end CapelliSplit.Low
