import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.PowerGram
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylBadFrequencyCountV1

noncomputable section
open Finset
open scoped Classical
namespace KcNpcShift.Gram

def rowCost (L B : ℝ) : ℝ := (5 + 2 * L) * (1 + 2 * L) * B ^ 3 + 1

theorem rowCost_pos {L B : ℝ} (hL : 0 ≤ L) (hB : 1 ≤ B) : 0 < rowCost L B := by
  have : 0 < B := by linarith
  unfold rowCost
  positivity

private theorem to_label {J q : ℕ} {j a : ℤ} {Y U L : ℝ}
    (hJ : 1 ≤ J) (hY : 0 < Y) (hU : 1 ≤ U) (hJY : (J : ℝ) ≤ L * Y)
    (he : |(q : ℝ) * tone J j - (a : ℝ)| ≤ U / Y) :
    |((2 * (q : ℤ) * j - a * (J : ℤ) : ℤ) : ℝ)| ≤ L * U := by
  have hJ0 : 0 < (J : ℝ) := by exact_mod_cast (show 0 < J from hJ)
  have hU0 : 0 ≤ U := by linarith
  have heq : ((2 * (q : ℤ) * j - a * (J : ℤ) : ℤ) : ℝ) =
      ((q : ℝ) * tone J j - (a : ℝ)) * (J : ℝ) := by
    unfold tone
    push_cast
    field_simp
    <;> ring
  rw [heq, abs_mul, abs_of_pos hJ0]
  calc
    _ ≤ (U / Y) * (L * Y) := mul_le_mul he hJY hJ0.le (by positivity)
    _ = L * U := by field_simp <;> ring

/-- A level set estimate on the signed frequency grid. -/
theorem row_sum (J : ℕ) (Y L A B m w : ℝ) (f : ℤ → ℝ)
    (hJ : 1 ≤ J) (hY : 0 < Y) (hL : 0 ≤ L) (hJY : (J : ℝ) ≤ L * Y)
    (hA : 0 ≤ A) (hB : 1 ≤ B) (hm : 0 ≤ m) (hexp : 3 * m ≤ 1 - 2*w)
    (hbound : ∀ j ∈ Icc (-(J : ℤ)) (J : ℤ), f j ≤ A)
    (hpeak : ∀ t : ℕ, 1 ≤ t → t ≤ J → ∀ j ∈ Icc (-(J : ℤ)) (J : ℤ),
      A * (t : ℝ) ^ (-(2*w)) < f j →
      ∃ q : ℕ, ∃ a : ℤ, 1 ≤ q ∧ (q : ℝ) ≤ B * (t : ℝ) ^ m ∧
        |(q : ℝ) * tone J j - (a : ℝ)| ≤ (B * (t : ℝ) ^ m) / Y)
    (D : Finset ℤ) (hD : D ⊆ Icc (-(J : ℤ)) (J : ℤ))
    (hne : D.Nonempty) (hcard : D.card ≤ J) :
    ∑ j ∈ D, f j ≤ rowCost L B * A * (D.card : ℝ) ^ (1 - 2*w) := by
  let t : ℝ := D.card
  let U := B * t ^ m
  let Z := (5 + 2 * L) * (1 + 2 * L)
  let v := A * t ^ (-(2*w))
  let S := D.filter (fun j => v < f j)
  have hB0 : 0 ≤ B := by linarith
  have ht1 : 1 ≤ D.card := Finset.card_pos.mpr hne
  have ht : 1 ≤ t := by unfold t; exact_mod_cast ht1
  have ht0 : 0 < t := by linarith
  have hU : 1 ≤ U := one_le_mul_of_one_le_of_one_le hB (Real.one_le_rpow ht hm)
  have hS : S ⊆ D := filter_subset _ _
  have hc : (S.card : ℝ) ≤ Z * U ^ 3 := by
    apply bad_frequency_card S J U L hJ hU hL (fun _ h => hD (hS h))
    intro j hj
    obtain ⟨q,a,hq,hqu,he⟩ := hpeak D.card ht1 hcard j (hD (hS hj)) (mem_filter.mp hj).2
    exact ⟨q,a,hq,hqu,to_label hJ hY hU hJY he⟩
  have hc' : (S.card : ℝ) ≤ Z * B ^ 3 * t ^ (1 - 2*w) := by
    apply hc.trans
    calc
      _ = Z * B ^ 3 * t ^ (3*m) := by
        unfold U
        rw [mul_pow, ← Real.rpow_natCast (t ^ m) 3, ← Real.rpow_mul ht0.le,
          show m * ((3 : ℕ) : ℝ) = 3*m by push_cast; ring]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht hexp)
        (by unfold Z; positivity)
  have hv : 0 ≤ v := by unfold v; positivity
  have he : t * v = A * t ^ (1 - 2*w) := by
    unfold v
    rw [sub_eq_add_neg, Real.rpow_add ht0, Real.rpow_one]
    ring
  calc
    _ ≤ ∑ j ∈ D, ((if v < f j then A else 0) + v) := by
      apply sum_le_sum
      intro j hj
      split
      · exact (hbound j (hD hj)).trans (le_add_of_nonneg_right hv)
      · rw [zero_add]; exact le_of_not_gt (by assumption)
    _ = (S.card : ℝ) * A + t * v := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ Z * B ^ 3 * t ^ (1 - 2*w) * A + t * v :=
      by linarith only [mul_le_mul_of_nonneg_right hc' hA]
    _ = _ := by
      rw [he]
      change _ = (Z * B ^ 3 + 1) * A * t ^ (1 - 2*w)
      ring

end KcNpcShift.Gram
end
