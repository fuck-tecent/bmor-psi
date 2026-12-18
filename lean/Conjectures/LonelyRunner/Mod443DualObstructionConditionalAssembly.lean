import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
theorem Conjectures.LonelyRunner.Mod443DualObstructionConditionalAssembly : (by
  classical
  exact
    let mult : (Fin 12 → ℕ) → (Fin 12 → Fin 443) → Fin 443 → ℕ := fun r t x =>
      (Finset.univ.filter (fun i : Fin 12 => (r i * x.val + 443 - (t i).val) % 443 < 43)).card
    let U : (Fin 12 → ℕ) → (Fin 12 → Fin 443) → ℕ → ℕ := fun r t k =>
      ∑ x : Fin 443, (mult r t x).choose k
    let Q : ℝ → (Fin 12 → ℝ) → (Fin 12 → ℝ) → (Fin 12 → ℝ) → (Fin 12 → ℝ) → (Fin 12 → ℕ) → Fin 443 → ℝ :=
      fun a₀ a b c d r x =>
        a₀ + ∑ i : Fin 12,
          (a i * Real.cos (2 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443) +
           b i * Real.sin (2 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443) +
           c i * Real.cos (4 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443) +
           d i * Real.sin (4 * Real.pi * (r i : ℝ) * (x.val : ℝ) / 443))
    ((∀ (r : Fin 12 → ℕ) (t : Fin 12 → Fin 443),
        Function.Injective r →
        (∀ i : Fin 12, 1 ≤ r i ∧ r i ≤ 221) →
        (∀ i j : Fin 12, i ≠ j → (2 * r i) % 443 ≠ r j ∧ (2 * r i + r j) % 443 ≠ 0) →
        8 * U r t 3 + 1460 < 15 * U r t 2 + 2 * U r t 4) ∨
     (∀ (r : Fin 12 → ℕ) (t : Fin 12 → Fin 443),
        Function.Injective r →
        (∀ i : Fin 12, 1 ≤ r i ∧ r i ≤ 221) →
        (∀ i j : Fin 12, i ≠ j → (2 * r i) % 443 ≠ r j ∧ (2 * r i + r j) % 443 ≠ 0) →
        ∃ (a₀ : ℝ) (a b c d : Fin 12 → ℝ),
          ∑ x : Fin 443, ((mult r t x : ℝ) - 1) * (Q a₀ a b c d r x) ^ 2 < 0)) →
    ¬ (∃ (r : Fin 12 → ℕ) (t : Fin 12 → Fin 443), Function.Injective r ∧
        (∀ i, 1 ≤ r i ∧ r i ≤ 221) ∧
        (∀ i j, i ≠ j → (2 * r i) % 443 ≠ r j ∧ (2 * r i + r j) % 443 ≠ 0) ∧
        ∀ x : Fin 443, ∃ i, (r i * x.val + 443 - (t i).val) % 443 < 43)) := by
  classical
  intro mult U Q h
  rintro ⟨r, t, hir, hr, hdouble, hcover⟩
  have hpos (x : Fin 443) : 1 ≤ mult r t x := by
    obtain ⟨i, hi⟩ := hcover x
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  rcases h with h | h
  · have hstrip (i : Fin 12) :
        (Finset.univ.filter (fun x : Fin 443 =>
          (r i * x.val + 443 - (t i).val) % 443 < 43)).card ≤ 43 := by
      have hp : Nat.Prime 443 := by decide
      have hc : Nat.Coprime 443 (r i) :=
        hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (hr i).1
          (lt_of_le_of_lt (hr i).2 (by decide)))
      let f : Fin 443 → ℕ := fun x => (r i * x.val + 443 - (t i).val) % 443
      suffices hle : (Finset.univ.filter (fun x => f x < 43)).card ≤
          (Finset.range 43).card by
        rw [Finset.card_range] at hle
        exact hle
      apply Finset.card_le_card_of_injOn f
      · intro x hx
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
      · intro x _ y _ he
        change r i * x.val + 443 - (t i).val ≡ r i * y.val + 443 - (t i).val [MOD 443] at he
        rw [Nat.add_sub_assoc (t i).isLt.le (r i * x.val), Nat.add_sub_assoc (t i).isLt.le (r i * y.val)] at he
        have hxy := Nat.ModEq.cancel_left_of_coprime hc
          (Nat.ModEq.add_right_cancel' _ he)
        exact Fin.ext (hxy.eq_of_lt_of_lt x.isLt y.isLt)
    have hm : (∑ x : Fin 443, mult r t x) ≤ 516 := by
      calc
        _ = ∑ x : Fin 443, ∑ i : Fin 12,
            if (r i * x.val + 443 - (t i).val) % 443 < 43 then 1 else 0 := by
              simp only [Finset.sum_boole, Nat.cast_id, mult]
        _ = ∑ i : Fin 12, ∑ x : Fin 443,
            if (r i * x.val + 443 - (t i).val) % 443 < 43 then 1 else 0 :=
              Finset.sum_comm
        _ ≤ ∑ _ : Fin 12, (43 : ℕ) := by
              apply Finset.sum_le_sum
              intro i _
              simpa only [Finset.sum_boole, Nat.cast_id] using hstrip i
        _ = 516 := by simp
    have hlocal (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 12) :
        15 * k.choose 2 + 2 * k.choose 4 + 20 ≤ 8 * k.choose 3 + 20 * k := by
      interval_cases k <;> decide
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun (x : Fin 443) _ =>
      hlocal (mult r t x) (hpos x) (by
        exact (Finset.card_filter_le _ _).trans (by simp)))
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] at hle
    have hbad := h r t hir hr hdouble
    dsimp only [U] at hbad
    omega
  · refine Exists.elim (h r t hir hr hdouble) (fun a₀ ha => ?_)
    refine Exists.elim ha (fun a hb => ?_)
    refine Exists.elim hb (fun b hc => ?_)
    refine Exists.elim hc (fun c hd => ?_)
    refine Exists.elim hd (fun d => ?_)
    have signs (Y : Fin 443 → ℝ) :
        0 ≤ ∑ x : Fin 443, ((mult r t x : ℝ) - 1) * (Y x)^2 := by
      refine Finset.sum_nonneg ?_
      intro x _
      have hp : (1 : ℝ) ≤ (mult r t x : ℝ) := by exact_mod_cast hpos x
      exact mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg _)
    exact not_lt_of_ge (signs (Q a₀ a b c d r))
