import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.CMBasic

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on gfhdhytghd, goldbach-proofs, AntCycloOddPrimePidMitsuiTernary,
-- revision 6e2fb3b128feca4ab03224dd2d7a03832891534b.

open scoped Classical
noncomputable section
namespace CMGold

def circleE (t : ℝ) : ℂ := (AddCircle.toCircle (t : AddCircle (1 : ℝ)) : ℂ)

def freqBox (ι : Type) [Fintype ι] (M : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(M : ℤ)) (M : ℤ)

def fourierWave {ι : Type} [Fintype ι] (m : ι → ℤ) (s : ι → ℝ) : ℂ :=
  circleE (∑ i, (m i : ℝ) * s i)

theorem card_freqBox (ι : Type) [Fintype ι] (M : ℕ) :
    (freqBox ι M).card = (2 * M + 1) ^ Fintype.card ι := by
  simp only [freqBox, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
    Finset.card_univ]
  congr 1
  omega

theorem circleE_add (x y : ℝ) : circleE (x+y) = circleE x * circleE y := by
  simp [circleE, AddCircle.toCircle_add]

theorem circleE_zero : circleE 0 = 1 := by
  simp [circleE]

theorem norm_circleE (x : ℝ) : ‖circleE x‖ = 1 := Circle.norm_coe _

theorem norm_fourierWave {ι : Type} [Fintype ι] (m : ι → ℤ) (s : ι → ℝ) :
    ‖fourierWave m s‖ = 1 := norm_circleE _

end CMGold
end
