import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

theorem Conjectures.TriangleLogSaving.Z04a : (∀ (a b x : ℝ) (k : ℕ), 0 < a → a ≤ b → b ≤ 16384*a → 0 < x →
 let u := fun i : ℕ => x / 2^i
 let f := (Finset.range k).filter (fun i => a ≤ u i ∧ u i ≤ b)
 f.card ≤ 15 ∧ (f.card = 15 → (∃ i ∈ f, u i = a) ∧ ∃ j ∈ f, u j = b)) := by
  intro a b x k ha _ hb _ u f
  by_cases hf : f.Nonempty
  · let i := f.min' hf
    let j := f.max' hf
    have hi : i ∈ f := Finset.min'_mem _ _
    have hj : j ∈ f := Finset.max'_mem _ _
    have hij : i ≤ j := Finset.min'_le _ _ hj
    have hc : f.card ≤ j+1-i := by
      rw [← Nat.card_Icc]
      exact Finset.card_le_card (fun l hl => Finset.mem_Icc.mpr
        ⟨Finset.min'_le _ _ hl, Finset.le_max' _ _ hl⟩)
    have h₁ : a ≤ u j := (Finset.mem_filter.mp hj).2.1
    have h₂ : u i ≤ b := (Finset.mem_filter.mp hi).2.2
    have he : u i = 2^(j-i) * u j := by
      unfold u
      have hpow : (2 : ℝ)^j = 2^(j-i) * 2^i := by
        rw [← pow_add, Nat.sub_add_cancel hij]
      rw [hpow]
      field_simp
    have hd : j-i ≤ 14 := by
      by_contra! h
      have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
        (show 15 ≤ j-i by omega)
      have ht := mul_le_mul_of_nonneg_right hpow (ha.le.trans h₁)
      rw [← he] at ht
      linarith
    refine ⟨by omega, fun heq => ?_⟩
    rw [show j-i = 14 by omega] at he
    exact ⟨⟨j, hj, by linarith⟩, ⟨i, hi, by linarith⟩⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hf]
