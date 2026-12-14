import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37Tile
import Conjectures.Goldbach.AntoQuatThreeSevenAllspaceOddprimeIffConjecture.Q37First

-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,3,7,21).

namespace Q37
open Q37MaxCore Finset Filter Joint
open scoped Classical
noncomputable section

lemma d2_bound (P : Params) {q : ℕ} (i j : ℕ) (hq : 1 ≤ q) :
    ‖D2 P q i j‖ ≤ (P.D:ℝ)*P.A := by
  unfold D2
  split
  · rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_natCast]
    exact div_le_self (by positivity) (by
      exact_mod_cast (show 1 ≤ (P.D*P.A*q).totient from
        Nat.totient_pos.mpr (Nat.mul_pos (Nat.mul_pos P.hD P.hA) hq)))
  · rw [norm_zero]; positivity

lemma combine_tile {I : Finset ℕ} {u g : ℕ → ℂ} {δ φ d Jm : ℂ} {T : ℕ} {C E B : ℝ}
    (hB : 0 ≤ B) (hδ : ‖δ‖ ≤ B) (hφ : ‖φ‖ = 1)
    (h₁ : ‖(∑ n ∈ I,u n)-d*Jm‖ ≤ C*(T:ℝ)^2/L T^200)
    (h₂ : ‖∑ n ∈ I, u n*(g n - δ*(H T:ℂ))‖ ≤ E * H T * (T:ℝ)^2 / L T ^ 200) :
    ‖φ * (∑ n ∈ I,u n*g n) - φ*δ*d*Jm*(H T:ℂ)‖ ≤ (E+B*C)*H T*(T:ℝ)^2/L T ^200 := by
  have hiden : φ * (∑ n ∈ I,u n*g n) - φ*δ*d*Jm*(H T:ℂ) =
      φ *((∑ n ∈ I,u n*(g n-δ*H T)) + δ*H T*((∑ n ∈ I,u n)-d*Jm)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  rw [hiden,norm_mul,hφ,one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_natCast]
  exact (add_le_add h₂ (mul_le_mul (mul_le_mul_of_nonneg_right hδ (by positivity)) h₁
    (norm_nonneg _) (by positivity))).trans_eq (by ring)

end
end Q37
