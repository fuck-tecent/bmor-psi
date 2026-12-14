import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Filter Finset

theorem Conjectures.GoldbachOther.EarlyScarcity : (by
  classical
  exact ∀ f : ℕ → ℕ,
    Filter.Tendsto (fun X : ℕ => (f X : ℝ) / Real.log X) Filter.atTop (nhds 0) →
    Filter.Tendsto (fun X : ℕ =>
      (((Finset.Icc 1 X).filter (fun n => (Odd n ∧ 1 < n ∧ ¬ Nat.Prime n) ∧
        ∃ a : ℕ, 1 ≤ a ∧ a ≤ f X ∧ Nat.Prime (n - 2 * a ^ 2))).card : ℝ) / X)
      Filter.atTop (nhds 0)) := by
  classical
  intro f hf
  have hlim := hf.const_mul (Real.log 4 + 1)
  rw [mul_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun X => by positivity) ?_
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hu, eventually_ge_atTop 1] with X hx hX
  rw [Nat.floor_natCast] at hx
  have hpos : (0 : ℝ) < X := by positivity
  have hsub : ((Icc 1 X).filter (fun n => (Odd n ∧ 1 < n ∧ ¬ Nat.Prime n) ∧
        ∃ a : ℕ, 1 ≤ a ∧ a ≤ f X ∧ Nat.Prime (n - 2 * a ^ 2))) ⊆
        ((Icc 1 (f X)) ×ˢ (Nat.primesLE X)).image (fun b => b.2 + 2 * b.1 ^ 2) := by
    intro n hn
    obtain ⟨hn, _, a, ha, hb, hp⟩ := mem_filter.mp hn
    have hnx := (mem_Icc.mp hn).2
    refine mem_image.mpr ⟨(a, n - 2 * a ^ 2), mem_product.mpr
      ⟨mem_Icc.mpr ⟨ha,hb⟩, Nat.mem_primesLE.mpr ⟨by omega, hp⟩⟩, ?_⟩
    have := hp.pos
    change n - 2 * a ^ 2 + 2 * a ^ 2 = n
    omega
  have hc := (card_le_card hsub).trans card_image_le
  rw [card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.primesLE_card_eq_primeCounting] at hc
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) hpos.le).trans ?_
  rw [Nat.cast_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx
    (Nat.cast_nonneg (f X))) hpos.le).trans_eq ?_
  rw [← mul_div_assoc, ← mul_assoc, div_right_comm, mul_div_cancel_right₀ _ hpos.ne']
  ring
