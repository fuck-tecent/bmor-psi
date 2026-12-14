import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.CorrDefs
import Conjectures.Goldbach.FixedEvenWideTwoSlopeGroupedPowerSaving.TauBound

/-! Pass from the physical dyadic interval to the triangular weight. -/

open Finset
namespace Slope.Data

private theorem quotient_bounds {q D m : ℕ} {M : ℝ} (hq : 0 < q)
    (hw : 2 * M ≤ (q : ℝ) * D ∧ (q : ℝ) * D ≤ 10 * M) (hm : m ∈ dy M) :
    D / 10 ≤ m / q ∧ m / q ≤ D := by
  constructor
  · apply (Nat.le_div_iff_mul_le hq).mpr
    have h : (10 : ℝ) * ↑(D / 10) ≤ (D : ℝ) := by
      exact_mod_cast Nat.mul_div_le D 10
    have h' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg q)
    have hx : (↑(D / 10) : ℝ) * q ≤ m := by
      linarith only [h', hw.2, dy_lower hm]
    exact_mod_cast hx
  · apply Nat.div_le_of_le_mul
    exact_mod_cast (dy_upper hm).trans hw.1

/-- For quotient D we start at i+1, so the complementary index always lies below D. -/
private def slots (q D : ℕ) (x : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let k := x.1 / q
  let i := if k = D then x.2 + 1 else x.2
  (x.1 % q, i, k - i)

private theorem tri_cover {q D : ℕ} {M : ℝ} (hq : 0 < q) (hD : 2 ≤ D)
    (hw : 2 * M ≤ (q : ℝ) * D ∧ (q : ℝ) * D ≤ 10 * M) (F : ℕ → ℕ → ℂ) :
    (∑ m ∈ dy M, ‖F (m % q) (m / q)‖ ^ 2) ≤
      10 * ∑ r ∈ range q, (D : ℝ)⁻¹ * ∑ i ∈ range D, ∑ j ∈ range D, ‖F r (i+j)‖ ^ 2 := by
  let I := dy M ×ˢ range (D / 10 + 1)
  let J := range q ×ˢ (range D ×ˢ range D)
  have prop (x : ℕ × ℕ) (hx : x ∈ I) :
      slots q D x ∈ J ∧ (slots q D x).2.1 + (slots q D x).2.2 = x.1 / q := by
    obtain ⟨hm, hi⟩ := mem_product.mp hx
    obtain ⟨hk, hk'⟩ := quotient_bounds hq hw hm
    have hi' := mem_range.mp hi
    simp only [slots, J, mem_product, mem_range]
    split <;> exact ⟨⟨Nat.mod_lt _ hq, by omega, by omega⟩, by omega⟩
  have inj : Set.InjOn (slots q D) (I : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    have hk : x.1 / q = y.1 / q := by rw [← (prop x hx).2, hxy, (prop y hy).2]
    have hr : x.1 % q = y.1 % q := congrArg Prod.fst hxy
    have hi := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) hxy
    apply Prod.ext
    · rw [← Nat.mod_add_div x.1 q, ← Nat.mod_add_div y.1 q, hk, hr]
    · simp only [slots, hk] at hi
      split at hi <;> omega
  have h : (∑ x ∈ I, ‖F (x.1 % q) (x.1 / q)‖ ^ 2) ≤
      ∑ t ∈ J, ‖F t.1 (t.2.1 + t.2.2)‖ ^ 2 := by
    refine sum_le_sum_of_injOn (slots q D) inj ?_ ?_ (fun _ _ _ => sq_nonneg _)
    · intro t ht
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ht
      exact (prop x hx).1
    · intro x hx
      rw [(prop x hx).2]
      exact le_rfl
  simp only [I, J, sum_product, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at h
  have hD' : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have hw' : (D : ℝ) ≤ 10 * (↑(D / 10 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show D ≤ 10 * (D / 10 + 1) by omega)
  rw [← mul_sum]
  apply le_of_mul_le_mul_left _ hD'
  rw [mul_left_comm (D : ℝ) 10, mul_inv_cancel_left₀ hD'.ne']
  exact (mul_le_mul_of_nonneg_right hw' (by positivity)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (by norm_num))

variable {p : Data}

private theorem core_count (hp : p.OK) :
    ((p.U ×ˢ dy p.M).card : ℝ) * 10 ≤ p.X ^ 50926 := by
  have hX : 1000000 ≤ p.X := hp.big
  have hX₀ : 0 ≤ p.X := by linarith
  have hm : 0 ≤ p.M := (pow_nonneg hX₀ _).trans hp.M_lo
  have hs := (dy_card hm).trans (mul_le_mul_of_nonneg_left hp.M_hi (by norm_num))
  have hu := hp.U_card
  have h40 : 40 ≤ p.X ^ 2 := by
    exact (show (40 : ℝ) ≤ 1000000 ^ 2 by norm_num).trans
      (pow_le_pow_left₀ (by norm_num) hX 2)
  rw [card_product, Nat.cast_mul]
  calc
    _ ≤ (2 * p.X ^ 10923) * (2 * p.X ^ 40001) * 10 := by gcongr
    _ = (p.X ^ 10923 * p.X ^ 40001) * 40 := by ring
    _ ≤ (p.X ^ 10923 * p.X ^ 40001) * p.X ^ 2 :=
      mul_le_mul_of_nonneg_left h40 (by positivity)
    _ = p.X ^ 50926 := by rw [← pow_add, ← pow_add]

theorem core_sq (hp : p.OK) : ‖p.core‖ ^ 2 ≤ p.X ^ 50926 * p.second := by
  have hX : 2 ≤ p.X := (show (2 : ℝ) ≤ 1000000 by norm_num).trans hp.big
  have hD : 2 ≤ p.D := by
    have hx : p.X ^ 1 ≤ p.X ^ 20075 :=
      pow_le_pow_right₀ ((by norm_num : (1 : ℝ) ≤ 2).trans hX) (by decide)
    rw [pow_one] at hx
    exact_mod_cast hX.trans (hx.trans hp.D_lo)
  let I := p.U ×ˢ dy p.M
  let A (z : ℕ × ℕ) := ‖p.block z.1 (z.2 % p.q z.1) (z.2 / p.q z.1)‖
  have hl : ‖p.core‖ ≤ ∑ z ∈ I, A z := by
    rw [core, show I = p.U ×ˢ dy p.M from rfl, sum_product]
    refine (norm_sum_le _ _).trans (sum_le_sum fun u _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_))
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_right (norm_nonneg _) (hp.β_le m)).trans (hp.g_le _))
  have hs : (∑ z ∈ I, A z ^ 2) ≤ 10 * p.second := by
    rw [second, mul_sum, show I = p.U ×ˢ dy p.M from rfl, sum_product]
    exact sum_le_sum fun u hu => tri_cover (hp.q_pos u hu) hD (hp.q_win u hu) (p.block u)
  have hpos : 0 ≤ p.second := by unfold second mass; positivity
  refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans
    (sq_sum_le_card_mul_sum_sq.trans ?_)
  refine (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (core_count hp) hpos

end Slope.Data
