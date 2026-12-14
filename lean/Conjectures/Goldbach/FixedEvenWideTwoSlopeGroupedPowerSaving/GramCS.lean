import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.GramDefs

/-! Cauchy's inequality in the three outer indices and the Gram expansion. -/

open Finset
namespace Slope.Data

variable {p : Data}

private theorem outer_le (hp : p.OK) (f u y t : ℕ) : ‖p.outer f u y t‖ ≤ 1 := by
  rw [outer, norm_mul, norm_mul, norm_star, norm_star]
  exact (mul_le_of_le_one_right (by positivity) (hp.L_le t)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (hp.α_le y)).trans (hp.α_le _))

private theorem total_card (hp : p.OK) :
    ((p.Y ×ˢ (p.U ×ˢ p.S)).card : ℝ) ≤ 8*p.X^41003 := by
  have hx : 0 ≤ p.X := le_trans (by norm_num) hp.big
  rw [card_product, card_product, Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ 2*p.X^20000 * (2*p.X^10923 * (2*p.X^10080)) :=
      mul_le_mul hp.Y_card (mul_le_mul hp.U_card hp.S_card (by positivity)
        (by positivity)) (by positivity) (by positivity)
    _ = 8*(p.X^20000 * (p.X^10923 * p.X^10080)) := by ring
    _ = _ := by rw [← pow_add, ← pow_add]

theorem osc_sq (hp : p.OK) (f : ℕ) (h : ℤ) :
    ‖p.osc f h‖^2 ≤ 8*p.X^41003 * p.gram f h := by
  let A (z : ℕ × ℕ × ℕ) :=
    if p.valid f z.2.1 z.1 ∧ ¬ z.2.2 ∣ z.1 then ‖p.inner f z.2.1 z.1 z.2.2 h‖ else 0
  have hl : ‖p.osc f h‖ ≤ ∑ z ∈ p.Y ×ˢ (p.U ×ˢ p.S), A z := by
    simp only [osc, sum_product]
    refine (norm_sum_le _ _).trans (sum_le_sum fun y _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_))
    by_cases hv : p.valid f u y
    · simp only [A, hv, ite_true, true_and, piece, ss]
      rw [← sum_filter]
      refine (norm_sum_le _ _).trans (sum_le_sum fun t _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (outer_le hp f u y t)
    · simp [A, hv]
  have he : (∑ z ∈ p.Y ×ˢ (p.U ×ˢ p.S), A z ^ 2) = p.gram f h := by
    simp only [sum_product, gram, ss]
    refine sum_congr rfl fun y _ => sum_congr rfl fun u _ => ?_
    by_cases hv : p.valid f u y <;> simp [A, hv, sum_filter, ite_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans
    (sq_sum_le_card_mul_sum_sq.trans ?_)
  rw [he]
  exact mul_le_mul_of_nonneg_right (total_card hp) (by unfold gram; positivity)

private theorem sum_erase' (S : Finset ℕ) (t : ℕ) (g : ℕ → ℂ) :
    (∑ j ∈ S.erase t, g j) = ∑ j ∈ S, if j ≠ t then g j else 0 := by
  rw [← sum_filter]
  congr 1
  ext j
  simp [and_comm]

private theorem inner_expand (p : Data) (f u y t : ℕ) (h : ℤ) :
    ((‖p.inner f u y t h‖ ^ 2 : ℝ) : ℂ) =
      ∑ s ∈ p.S, ∑ r ∈ p.S,
        if (¬ s ∣ p.nth f u y ∧ s ≠ t) ∧ (¬ r ∣ p.nth f u y ∧ r ≠ t) then
          p.atom f u y s t h * star (p.atom f u y r t h) else 0 := by
  rw [Complex.sq_norm, ← Complex.mul_conj]
  change p.inner f u y t h * star (p.inner f u y t h) = _
  rw [inner, star_sum, sum_mul_sum]
  simp only [sum_erase', ss, sum_filter, ite_sum_zero, ite_and]

private theorem transpose_four (A B C D : Finset ℕ) (g : ℕ → ℕ → ℕ → ℕ → ℂ) :
    (∑ u ∈ A, ∑ t ∈ B, ∑ s ∈ C, ∑ r ∈ D, g u t s r) =
      ∑ s ∈ C, ∑ r ∈ D, ∑ u ∈ A, ∑ t ∈ B, g u t s r := by
  simpa only [sum_product] using
    (sum_comm (s := A ×ˢ B) (t := C ×ˢ D)
      (f := fun a b => g a.1 a.2 b.1 b.2))

theorem gram_eq (p : Data) (f : ℕ) (h : ℤ) :
    (p.gram f h:ℂ) = ∑ y ∈ p.Y, ∑ s ∈ p.S, ∑ r ∈ p.S, p.cross f y s r h := by
  simp only [gram, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_zero,
    inner_expand, ite_sum_zero]
  refine sum_congr rfl fun y _ => ?_
  rw [transpose_four]
  simp only [cross, rows, cols, sum_erase', sum_filter, ite_sum_zero]
  refine sum_congr rfl fun s _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun u _ => sum_congr rfl fun t _ => ?_
  simp only [← ite_and, ne_comm (a := t)]
  congr 1
  simp only [and_assoc, and_left_comm, and_comm]

end Slope.Data
