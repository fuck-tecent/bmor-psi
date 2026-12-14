import Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree.Sound
import Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree.Rows00
import Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree.Rows01
import Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree.Rows02
import Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree.Rows10
import Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree.Rows11
import Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree.Rows12

open Strip443

/- The two certificates use the slope triples (1,9,71) and (1,135,150).
For every cell the witness stores 443 point weights as base 65536 digits
and twelve separate bounds for the weights of the strips. -/
theorem Conjectures.LonelyRunner.TwelveStripsModuloFourHundredFortyThree : (by
  classical
  exact
    let avoidsCover : (Fin 12 → ZMod 443) → Prop := fun v =>
      ∀ s : Fin 12 → ZMod 443, ∃ x : ZMod 443,
        ∀ i : Fin 12, 43 ≤ (v i * x - s i).val
    let v₁ : Fin 12 → ZMod 443 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 71]
    let v₂ : Fin 12 → ZMod 443 := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 135, 150]
    avoidsCover v₁ ∧ avoidsCover v₂) := by
  constructor
  · refine certified ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 71] a0 k0 m0 n0 8
      rfl ?_ kernels0 masks0 ?_
    · intro i
      fin_cases i <;> decide +kernel
    · intro r
      fin_cases r
      · exact valid_row0_0
      · exact valid_row0_1
      · exact valid_row0_2
      · exact valid_row0_3
      · exact valid_row0_4
      · exact valid_row0_5
      · exact valid_row0_6
      · exact valid_row0_7
      · exact valid_row0_8
      · exact valid_row0_9
      · exact valid_row0_10
      · exact valid_row0_11
  · refine certified ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 135, 150] a1 k1 m1 n1 10
      rfl ?_ kernels1 masks1 ?_
    · intro i
      fin_cases i <;> decide +kernel
    · intro r
      fin_cases r
      · exact valid_row1_0
      · exact valid_row1_1
      · exact valid_row1_2
      · exact valid_row1_3
      · exact valid_row1_4
      · exact valid_row1_5
      · exact valid_row1_6
      · exact valid_row1_7
      · exact valid_row1_8
      · exact valid_row1_9
      · exact valid_row1_10
      · exact valid_row1_11
