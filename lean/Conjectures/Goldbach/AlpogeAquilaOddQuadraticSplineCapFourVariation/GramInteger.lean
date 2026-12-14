import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.ProfileDerivative

noncomputable section

namespace AquilaSpline
namespace Fit

def signedPlace (i : JumpIndex) : ℤ := if i.2 then placeNum i.1 else -(placeNum i.1)

def jumpNum (i : JumpIndex) : ℤ := changeNum i.1

def gramNumerator (q : ℕ) (D t : ℤ) : ℤ :=
  ∑ i : JumpIndex, ∑ j : JumpIndex, jumpNum i*jumpNum j *
    max ((signedPlace j - signedPlace i)*D-4*t) 0 ^ q

theorem signedPlace_cast (i : JumpIndex) : (signedPlace i : ℝ) = 4*place i := by
  rcases i with ⟨j,b⟩
  cases b <;> simp [signedPlace,place,node] <;> ring

theorem jumpNum_cast (i : JumpIndex) : (jumpNum i : ℝ) = 1703936*change i := by
  simp [jumpNum,change]
  ring

theorem positive_part_scale {d : ℝ} (hd : 0 < d) (x : ℝ) :
    max (x*d) 0 = max x 0*d := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h,max_eq_right (mul_nonpos_of_nonpos_of_nonneg h hd.le),zero_mul]
  · rw [max_eq_left h,max_eq_left (mul_nonneg h hd.le)]

theorem gram_cast (q : ℕ) {D : ℤ} (hD : 0 < D) (t : ℤ) :
    (gramNumerator q D t : ℝ) = 1703936^2 * (4*D:ℝ)^q *
      ∑ i : JumpIndex, ∑ j : JumpIndex, change i*change j *
        max (place j-place i-(t:ℝ)/D) 0 ^ q := by
  unfold gramNumerator
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hD' : (0:ℝ) < D := Int.cast_pos.mpr hD
  simp only [signedPlace_cast,jumpNum_cast]
  rw [show (4*place j-4*place i)*D-4*t = (place j-place i-(t:ℝ)/D)*(4*D) by field_simp,
    positive_part_scale (by positivity),mul_pow]
  ring

theorem cancel_fifth (X D : ℝ) (hd : D ≠ 0) : (-1/120:ℝ)*X =
    -(1703936^2*(4*D)^5*X)/(120*1703936^2*(4*D)^5) := by field_simp

theorem cancel_first (X D : ℝ) (hd : D ≠ 0) : -X =
    -(1703936^2*(4*D)*X)/(1703936^2*(4*D)) := by field_simp

theorem corr_B_integer {D : ℤ} (hD : 0 < D) (t : ℤ) :
    corrReal B ((t:ℝ)/D) = -(gramNumerator 5 D t : ℝ)/(120*1703936^2*(4*D)^5) := by
  have hd : (D:ℝ) ≠ 0 := (Int.cast_pos.mpr hD).ne'
  rw [corr_B,gram_cast 5 hD]
  calc
    _ = (-1/120:ℝ)*(∑ i : JumpIndex, ∑ j : JumpIndex, change i*change j*
        max (place j-place i-(t:ℝ)/D) 0 ^ 5) := by
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := cancel_fifth _ _ hd

theorem corr_B2_integer {D : ℤ} (hD : 0 < D) (t : ℤ) :
    corrReal B2 ((t:ℝ)/D) = -(gramNumerator 1 D t : ℝ)/(1703936^2*(4*D)) := by
  have hd : (D:ℝ) ≠ 0 := (Int.cast_pos.mpr hD).ne'
  rw [corr_B2,gram_cast 1 hD,pow_one]
  calc
    _ = -(∑ i : JumpIndex, ∑ j : JumpIndex, change i*change j*
        max (place j-place i-(t:ℝ)/D) 0 ^ 1) := by
      simp_rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by simp only [pow_one]; exact cancel_first _ _ hd

theorem gramCurvature_zero_value : gramNumerator 1 1 0 = -12155873578960 := by decide

end Fit
end AquilaSpline
