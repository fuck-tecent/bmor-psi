import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Quant

/-! A pointwise bound absorbs the repeated target in the second moment. -/

namespace FixedCluster
open Finset Filter
noncomputable section

namespace RangeData
variable {X K B b : ℕ} {C ε : ℝ} {A G : Finset ℤ} {f g : ℤ → ℝ}

theorem lpos (r : RangeData X K B C ε) : 1 ≤ lev X :=
  (wh_pos X).trans_le (Nat.le_floor (wh_le_scale r.hx1))

theorem fpos (r : RangeData X K B C ε) : 1 ≤ fullLevel X :=
  (short_pos r.hx1).trans (short_le_full r.hx1)

theorem diag (r : RangeData X K B C ε) {E : Finset ℕ}
    (hz : (scale X)^998 ≤ (E.card:ℝ))
    (hf : Poly (cut X) (shortLevel X) A C ε f)
    (hg : Poly (cut X) (fullLevel X) G C ε g) :
    (∑ n ∈ block X b, f n * (g n)^2) ≤ 33 * ε * E.card * (block X b).card := by
  have he := r.he
  have hs := r.hs1
  have hfl := r.fpos
  have hC := le_trans (by norm_num : (0:ℝ) ≤ 1) r.hC
  have hg' := hg.raise_level hC (show fullLevel X ≤ (fullLevel X)^2 by
    simpa only [pow_one] using pow_le_pow_right₀ hfl (by decide : 1 ≤ (2:ℕ)))
  have hbudget : 27 * (scale X)^692 ≤ 33 * ε * E.card := by
    calc
      _ ≤ (ε * scale X) * (scale X)^692 := by
        apply mul_le_mul_of_nonneg_right (le_trans (by norm_num) r.hbudget) (by positivity)
      _ = ε * (scale X)^693 := by rw [mul_assoc, ← pow_succ']
      _ ≤ ε * (scale X)^998 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs (by decide)) he.le
      _ ≤ _ := mul_le_mul (by linarith) hz (by positivity) (by positivity)
  refine (sum_le_sum (g := fun _ => 33 * ε * E.card) fun n _ => ?_).trans_eq ?_
  · calc
      _ ≤ |f n| * |g n|^2 := by
        rw [sq_abs]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ (3*(lev X:ℝ)^4) * (3*(fullLevel X:ℝ)^4)^2 :=
        mul_le_mul (hf.abs_le r.lpos r.hD r.hsml _) (pow_le_pow_left₀ (abs_nonneg _)
          (hg'.abs_le hfl r.hD r.hsml _) _) (by positivity) (by positivity)
      _ ≤ (3*(scale X)^4) * (3*((scale X)^86)^4)^2 := by
        gcongr
        · exact lev_le_scale X
        · exact full_size r.hx1
      _ = 27 * (scale X)^692 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_mul_mul_comm, ← pow_add]
        norm_num
      _ ≤ _ := hbudget
  · rw [sum_const, nsmul_eq_mul, mul_comm]

end RangeData

end
end FixedCluster
