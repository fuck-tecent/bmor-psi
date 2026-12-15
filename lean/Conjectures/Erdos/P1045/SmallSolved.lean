import Mathlib
import Conjectures.Erdos.P1045.Defs
import Conjectures.Erdos.P1045.FastCore
import Conjectures.Erdos.P1045.FastSmallSound
import Conjectures.Erdos.P1045.SmallAll

namespace Conjectures.Erdos.P1045.SmallSolved

theorem small_solved (n : ℕ) (ho : Odd n) (h5 : 5 ≤ n) (hle : n ≤ 323) :
    ∃ p H : ℕ → ℕ → ℝ,
      SymmetricSplittingLaw n ((n - 1) / 2) p ∧
      RowMasses n ((n - 1) / 2) p H ∧
      RowCriterion n H 1 := by
  obtain ⟨law,plans,check⟩ := SmallAll.small_all_odd n (by obtain ⟨witness,hw⟩ := ho; omega) h5 hle
  exact FastSmallSound.checkSmall_sound n law plans ho h5 hle check

end Conjectures.Erdos.P1045.SmallSolved
