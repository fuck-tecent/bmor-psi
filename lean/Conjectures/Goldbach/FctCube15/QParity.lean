import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Tactic

namespace FctCube15.Quintic

variable {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]

private theorem profile (v : Valuation L Γ) {a b c f g d x : L}
    (ha : v a = 1) (hb : v b ≤ 1) (hc : v c ≤ 1) (hf : v f ≤ 1) (hg : v g = 1)
    (hx : x ^ 2 = a * d ^ 5 + b * d ^ 4 + c * d ^ 3 + f * d ^ 2 + g * d) :
    (v d < 1 → v x ^ 2 = v d) ∧ (v d = 1 → v x ≤ 1) ∧ (1 < v d → v x ^ 2 = v d ^ 5) := by
  refine ⟨fun hd => ?_, fun hd => ?_, fun hd => ?_⟩
  · have lt (z : L) (hz : v z ≤ 1) (n : ℕ) (hn : n ≠ 0) : v (z * d ^ n) < 1 := by
      rw [v.map_mul, v.map_pow]
      exact (mul_le_of_le_one_left zero_le hz).trans_lt (pow_lt_one₀ zero_le hd hn)
    have hs : v (a * d ^ 4 + b * d ^ 3 + c * d ^ 2 + f * d ^ 1) < v g := by
      rw [hg]
      exact v.map_add_lt (v.map_add_lt (v.map_add_lt (lt a ha.le 4 (by decide))
        (lt b hb 3 (by decide))) (lt c hc 2 (by decide))) (lt f hf 1 (by decide))
    have hx' : x ^ 2 = (a * d ^ 4 + b * d ^ 3 + c * d ^ 2 + f * d ^ 1 + g) * d := by
      rw [hx]; ring
    rw [← v.map_pow, hx', v.map_mul, v.map_add_eq_of_lt_right hs, hg, one_mul]
  · apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) zero_le
    rw [one_pow, ← v.map_pow, hx]
    repeat' apply v.map_add_le
    all_goals simp only [v.map_mul, v.map_pow, hd, ha, hg, mul_one, one_pow]
    all_goals first | assumption | exact le_rfl
  · have lt (z : L) (hz : v z ≤ 1) (n : ℕ) (hn : n < 5) : v (z * d ^ n) < v d ^ 5 := by
      rw [v.map_mul, v.map_pow]
      exact (mul_le_of_le_one_left zero_le hz).trans_lt (pow_lt_pow_right₀ hd hn)
    have hs : v (b * d ^ 4 + c * d ^ 3 + f * d ^ 2 + g * d ^ 1) < v (a * d ^ 5) := by
      rw [v.map_mul a, v.map_pow, ha, one_mul]
      exact v.map_add_lt (v.map_add_lt (v.map_add_lt (lt b hb 4 (by decide))
        (lt c hc 3 (by decide))) (lt f hf 2 (by decide))) (lt g hg.le 1 (by decide))
    have hx' : x ^ 2 = a * d ^ 5 + (b * d ^ 4 + c * d ^ 3 + f * d ^ 2 + g * d ^ 1) := by
      rw [hx]; ring
    rw [← v.map_pow, hx', v.map_add_eq_of_lt_left hs, v.map_mul, ha, v.map_pow, one_mul]

private theorem small_unit (v : Valuation L Γ) {d e x y : L}
    (hd0 : d ≠ 0) (hd : v d < 1) (he : v e = 1) (hx : v x ^ 2 = v d) (hy : v y ≤ 1) :
    v (d * e) = v (e * x + d * y) ^ 2 := by
  have hlt : v d < v x := by
    apply lt_of_pow_lt_pow_left₀ 2 zero_le
    rw [hx, sq]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hd (v.pos_iff.mpr hd0)
  have hlt' : v (d * y) < v (e * x) := by
    rw [v.map_mul, v.map_mul, he, one_mul]
    exact (mul_le_of_le_one_right zero_le hy).trans_lt hlt
  rw [v.map_add_eq_of_lt_left hlt', v.map_mul, v.map_mul, he, mul_one, one_mul, hx]

private theorem fifth_cancel {a b : Γ} (ha : 1 < a) (hb : b ^ 2 = a ^ 5) :
    a = (b / a ^ 2) ^ 2 := by
  rw [div_pow, hb, ← pow_mul]
  apply (eq_div_iff (pow_ne_zero _ (zero_lt_one.trans ha).ne')).mpr
  exact (pow_succ' a 4).symm

private theorem large_unit (v : Valuation L Γ) {d e x y : L}
    (hd : 1 < v d) (he : v e = 1) (hx : v x ^ 2 = v d ^ 5) (hy : v y ≤ 1) :
    v (d * e) = (v (x + y) / v (d + e) ^ 2) ^ 2 := by
  have hlt : 1 < v x := by
    apply lt_of_pow_lt_pow_left₀ 2 zero_le
    rw [one_pow, hx]
    exact one_lt_pow₀ hd (by decide)
  rw [v.map_add_eq_of_lt_left (hy.trans_lt hlt), v.map_add_eq_of_lt_left (he.trans_lt hd),
    v.map_mul, he, mul_one]
  exact fifth_cancel hd hx

private theorem small_large (v : Valuation L Γ) {d e x y : L}
    (hd : v d < 1) (he : 1 < v e) (hx : v x ^ 2 = v d) (hy : v y ^ 2 = v e ^ 5) :
    v (d * e) = (v (x * y) / v (d + e) ^ 2) ^ 2 := by
  rw [v.map_add_eq_of_lt_right (hd.trans he), v.map_mul, v.map_mul, div_pow, mul_pow,
    hx, hy, ← pow_mul]
  apply (eq_div_iff (pow_ne_zero _ (zero_lt_one.trans he).ne')).mpr
  rw [mul_assoc, pow_succ' (v e) 4]

theorem parity (v : Valuation L Γ) {a b c f g d e x y : L}
    (ha : v a = 1) (hb : v b ≤ 1) (hc : v c ≤ 1) (hf : v f ≤ 1) (hg : v g = 1)
    (hx : x ^ 2 = a * d ^ 5 + b * d ^ 4 + c * d ^ 3 + f * d ^ 2 + g * d)
    (hy : y ^ 2 = a * e ^ 5 + b * e ^ 4 + c * e ^ 3 + f * e ^ 2 + g * e) :
    v (d * e) = v (x * y) ^ 2 ∨
    v (d * e) = (v (x * y) / v (d * e) ^ 2) ^ 2 ∨
    v (d * e) = (v (x * y) / v (d + e) ^ 2) ^ 2 ∨
    v (d * e) = v (e * x + d * y) ^ 2 ∨
    v (d * e) = (v (x + y) / v (d + e) ^ 2) ^ 2 ∨
    v (d * e) = 1 := by
  by_cases hd0 : d = 0
  · simp [hd0] at hx
    exact .inl (by simp [hd0, hx])
  by_cases he0 : e = 0
  · simp [he0] at hy
    exact .inl (by simp [he0, hy])
  obtain ⟨xd, xu, xl⟩ := profile v ha hb hc hf hg hx
  obtain ⟨ye, yu, yl⟩ := profile v ha hb hc hf hg hy
  rcases lt_trichotomy (v d) 1 with hd | hd | hd <;>
    rcases lt_trichotomy (v e) 1 with he | he | he
  · exact .inl (by rw [v.map_mul, v.map_mul, mul_pow, xd hd, ye he])
  · exact .inr (.inr (.inr (.inl (small_unit v hd0 hd he (xd hd) (yu he)))))
  · exact .inr (.inr (.inl (small_large v hd he (xd hd) (yl he))))
  · refine .inr (.inr (.inr (.inl ?_)))
    rw [mul_comm d e, add_comm]
    exact small_unit v he0 he hd (ye he) (xu hd)
  · exact .inr (.inr (.inr (.inr (.inr (by rw [v.map_mul, hd, he, mul_one])))))
  · refine .inr (.inr (.inr (.inr (.inl ?_))))
    rw [mul_comm d e, add_comm x y, add_comm d e]
    exact large_unit v he hd (yl he) (xu hd)
  · refine .inr (.inr (.inl ?_))
    rw [mul_comm d e, mul_comm x y, add_comm d e]
    exact small_large v he hd (ye he) (xl hd)
  · exact .inr (.inr (.inr (.inr (.inl (large_unit v hd he (xl hd) (yu he))))))
  · refine .inr (.inl (fifth_cancel ?_ ?_))
    · rw [v.map_mul]
      exact hd.trans_le (le_mul_of_one_le_right zero_le he.le)
    · rw [v.map_mul, v.map_mul, mul_pow, xl hd, yl he, mul_pow]

end FctCube15.Quintic
