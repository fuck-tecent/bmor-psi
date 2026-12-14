import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.OscDefs
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.OscSame
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.OscDistinct

/-! Sum the equal- and distinct-prime estimates for a single correlation. -/

open Finset
noncomputable section
namespace Slope.Data
variable {p : Data}

private theorem fixed_center (s r k : ℕ) : star (center s r k) = center s r k := by
  unfold center hit
  split <;> simp

private theorem tri_sum (D : ℕ) (I : Finset ℕ) (F : ℕ → ℕ → ℂ) :
    tri D (fun k => ∑ i ∈ I, F i k) = ∑ i ∈ I, tri D (F i) := by
  simp only [tri, ← mul_sum]
  congr 1
  rw [sum_comm (s := I)]
  exact sum_congr rfl fun i _ => sum_comm

private theorem tri_mul (D : ℕ) (c : ℂ) (F : ℕ → ℂ) :
    tri D (fun k => c * F k) = c * tri D F := by
  simp only [tri, ← mul_sum]
  ring

private def joint (p : Data) (f u y s t : ℕ) (k : ℕ) : ℂ :=
  center s (p.res u (p.nth f u y) s) k * center t (p.res u y t) k

private theorem mul_lines (p : Data) (f u y k : ℕ) :
    p.line u (p.nth f u y) k * star (p.line u y k) =
      ∑ t ∈ p.ss y, star (p.L t) * ∑ s ∈ p.ss (p.nth f u y), p.L s * p.joint f u y s t k := by
  simp only [line, star_sum, star_mul, fixed_center, mul_sum, sum_mul]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  unfold joint
  ring

private theorem corr_expand (p : Data) (f u y : ℕ) :
    p.corr u (p.nth f u y) y =
      ∑ t ∈ p.ss y, p.outer f u y t *
        ∑ s ∈ p.ss (p.nth f u y), p.L s * tri p.D (p.joint f u y s t) := by
  unfold corr
  simp_rw [mul_lines, tri_sum, tri_mul, tri_sum, tri_mul]
  simp only [outer, mul_sum, mul_assoc]

private theorem piece_expand (p : Data) (f u y : ℕ) (H : Finset ℤ) :
    (∑ h ∈ H, p.piece f u y h) =
      ∑ t ∈ p.ss y, p.outer f u y t *
        ∑ s ∈ (p.ss (p.nth f u y)).erase t, ∑ h ∈ H, p.atom f u y s t h := by
  unfold piece inner
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_sum, sum_comm]

private theorem sum_erase_err (A : Finset ℕ) (t : ℕ) (F G : ℕ → ℂ)
    {B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hs : t ∈ A → ‖F t‖ ≤ B)
    (hd : ∀ s ∈ A, s ≠ t → ‖F s - G s‖ ≤ C) :
    ‖(∑ s ∈ A, F s) - ∑ s ∈ A.erase t, G s‖ ≤ B + A.card * C := by
  have h : ‖(∑ s ∈ A.erase t, F s) - ∑ s ∈ A.erase t, G s‖ ≤ (A.card : ℝ) * C := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ C (fun s hh =>
      hd s (mem_erase.mp hh).2 (mem_erase.mp hh).1)).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_erase_le) hc
  by_cases ht : t ∈ A
  · rw [← add_sum_erase A F ht, add_sub_assoc]
    exact (norm_add_le _ _).trans (add_le_add (hs ht) h)
  · rw [erase_eq_of_notMem ht] at h ⊢
    exact h.trans (le_add_of_nonneg_left hb)

private theorem outer_le (hp : p.OK) (f u y t : ℕ) : ‖p.outer f u y t‖ ≤ 1 := by
  simp only [outer, norm_mul, norm_star]
  exact (mul_le_of_le_one_right (by positivity) (hp.L_le _)).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (hp.α_le _)).trans (hp.α_le _))

private theorem ss_card_le (hp : p.OK) (y : ℕ) :
    ((p.ss y).card : ℝ) ≤ 2 * p.X ^ 10080 :=
  (Nat.cast_le.mpr (card_filter_le _ _)).trans hp.S_card

private theorem pair_cost {X A : ℝ} (hx : 1 ≤ X) (hA : A ≤ 2 * X ^ 10080) :
    2 / X ^ 80 + A * (3 / X ^ 94) ≤ 8 * X ^ 9986 := by
  have hx' : 0 < X := zero_lt_one.trans_le hx
  have h₁ : 2 / X ^ 80 ≤ 2 * X ^ 9986 :=
    (div_le_self (by norm_num) (one_le_pow₀ hx)).trans
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hx))
  have h₂ : A * (3 / X ^ 94) ≤ 6 * X ^ 9986 := by
    refine (mul_le_mul_of_nonneg_right hA (by positivity)).trans_eq ?_
    rw [show 10080 = 9986 + 94 from rfl, pow_add]
    field_simp
    ring
  exact (add_le_add h₁ h₂).trans_eq (by ring)

private theorem piece_bound_of (hp : p.OK) {f u y : ℕ}
    (hsame : ∀ t ∈ p.ss (p.nth f u y), t ∈ p.ss y →
      ‖tri p.D (p.joint f u y t t)‖ ≤ 2 / p.X ^ 80)
    (hdistinct : ∀ s ∈ p.ss (p.nth f u y), ∀ t ∈ p.ss y, s ≠ t →
      ‖p.L s * tri p.D (p.joint f u y s t) -
        ∑ h ∈ freq ⌊p.X ^ 180⌋₊, p.atom f u y s t h‖ ≤ 3 / p.X ^ 94) :
    ‖p.corr u (p.nth f u y) y - ∑ h ∈ freq ⌊p.X ^ 180⌋₊, p.piece f u y h‖ ≤
      20 * p.X ^ 20066 := by
  have hx : 1 ≤ p.X := (by norm_num : (1 : ℝ) ≤ 1000000).trans hp.big
  have hx₀ : 0 ≤ p.X := zero_le_one.trans hx
  rw [corr_expand, piece_expand, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (8 * p.X ^ 9986) ?_).trans ?_
  · intro t ht
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (outer_le hp _ _ _ _)).trans ?_
    refine (sum_erase_err _ t _ _ (B := 2 / p.X ^ 80) (C := 3 / p.X ^ 94)
      (by positivity) (by positivity) ?_ ?_).trans (pair_cost hx (ss_card_le hp _))
    · intro hs
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hp.L_le t)).trans (hsame t hs ht)
    · exact fun s hs hne => hdistinct s hs t ht hne
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (ss_card_le hp y) (by positivity)).trans ?_
    calc
      _ = 16 * p.X ^ (10080 + 9986 : ℕ) := by rw [pow_add]; ring
      _ ≤ 20 * p.X ^ 20066 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

theorem piece_bound (hp : p.OK) {f u y : ℕ} (hf : f ∈ p.shifts) (hu : u ∈ p.U)
    (hv : p.valid f u y) :
    ‖p.corr u (p.nth f u y) y - ∑ h ∈ freq ⌊p.X^180⌋₊, p.piece f u y h‖ ≤ 20 * p.X^20066 :=
  piece_bound_of hp (fun _ hs ht => same_bound hp hf hu hv hs ht)
    (fun _ hs _ ht hne => distinct_bound hp hu hv hs ht hne)

end Slope.Data
end
