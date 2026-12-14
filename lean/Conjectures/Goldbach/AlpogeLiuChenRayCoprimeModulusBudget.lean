import Mathlib

namespace RayCoprime

private def tick (n : ℕ) : ℕ := if n.Coprime 330 then 1 else 0

private def count : ℕ → ℕ
  | 0 => 0
  | n+1 => count n + tick (n+1)

private lemma tick_period (n : ℕ) : tick (n+330) = tick n := by
  simp [tick]

set_option maxRecDepth 16384 in
private lemma period_count (n : ℕ) : count (n+330) = count n + 80 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change count (n+330) + tick (n+330+1) = count n + tick (n+1) + 80
    rw [show n+330+1=n+1+330 by omega, tick_period, ih]
    omega

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
private lemma first_period : ∀ i : Fin 330, 33 * count i.val ≤ 8*i.val+66 := by decide

private lemma count_bound (n : ℕ) : 33 * count n ≤ 8*n+66 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < 330
    · exact first_period ⟨n, hn⟩
    · have he : n-330+330=n := by omega
      have hp := period_count (n-330)
      rw [he] at hp
      have := ih (n-330) (by omega)
      omega

private def members (n : ℕ) : Finset ℕ := (Finset.Icc 1 n).filter (fun m => m.Coprime 330)

private lemma members_succ (n : ℕ) : members (n+1) =
    if (n+1).Coprime 330 then insert (n+1) (members n) else members n := by
  ext m
  by_cases h : (n+1).Coprime 330
  · simp only [members, ite_eq_left h, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hm1, hm2⟩, hm3⟩
      rcases Nat.eq_or_lt_of_le hm2 with he|hl
      · exact Or.inl he
      · exact Or.inr ⟨⟨hm1, by omega⟩, hm3⟩
    · rintro (rfl|⟨⟨hm1, hm2⟩, hm3⟩)
      · exact ⟨⟨by omega, le_rfl⟩, h⟩
      · exact ⟨⟨hm1, by omega⟩, hm3⟩
  · simp only [members, ite_eq_right h, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hm1, hm2⟩, hm3⟩
      have : m ≠ n+1 := fun he => h (he ▸ hm3)
      exact ⟨⟨hm1, by omega⟩, hm3⟩
    · rintro ⟨⟨hm1, hm2⟩, hm3⟩
      exact ⟨⟨hm1, by omega⟩, hm3⟩

private lemma new_mem (n : ℕ) : n+1 ∉ members n := by simp [members]

private lemma card_eq (n : ℕ) : (members n).card = count n := by
  induction n with
  | zero => simp [members, count]
  | succ n ih =>
    rw [members_succ, count]
    by_cases h : (n+1).Coprime 330
    · rw [ite_eq_left h, Finset.card_insert_of_notMem (new_mem n), ih]
      simp only [tick, ite_eq_left h]
    · rw [ite_eq_right h, ih]
      simp only [tick, ite_eq_right h, add_zero]

private lemma card_le (n : ℕ) : (count n : ℝ) ≤ (8/33)*(n : ℝ)+2 := by
  have h : (33 : ℝ) * (count n : ℝ) ≤ 8*(n : ℝ)+66 := by exact_mod_cast count_bound n
  linarith

private noncomputable def weight (n : ℕ) : ℝ := (Real.sqrt ((n : ℝ)+1))⁻¹

private noncomputable def total (n : ℕ) : ℝ :=
  ∑ m ∈ members n, (Real.sqrt (m : ℝ))⁻¹

private lemma total_succ (n : ℕ) : total (n+1) = total n + (tick (n+1) : ℝ)*weight n := by
  unfold total
  rw [members_succ]
  by_cases h : (n+1).Coprime 330
  · rw [ite_eq_left h, Finset.sum_insert (new_mem n)]
    simp only [tick, ite_eq_left h, Nat.cast_one, one_mul, Nat.cast_add, weight, add_comm]
  · rw [ite_eq_right h]
    simp only [tick, ite_eq_right h, Nat.cast_zero, zero_mul, add_zero]

private lemma weight_anti (n : ℕ) : weight (n+1) ≤ weight n := by
  unfold weight
  apply inv_anti₀ (Real.sqrt_pos.2 (by positivity))
  apply Real.sqrt_le_sqrt
  push_cast
  linarith

private lemma weight_step (n : ℕ) :
    weight n ≤ 2*(Real.sqrt (((n+1 : ℕ) : ℝ)) - Real.sqrt (n : ℝ)) := by
  rw [Nat.cast_add, Nat.cast_one]
  unfold weight
  have h : 0 < Real.sqrt ((n : ℝ)+1) := Real.sqrt_pos.2 (by positivity)
  rw [inv_le_iff_one_le_mul₀ h]
  nlinarith [Real.sq_sqrt (show 0 ≤ (n : ℝ)+1 by positivity),
    Real.sq_sqrt (Nat.cast_nonneg n), sq_nonneg (Real.sqrt ((n : ℝ)+1)-Real.sqrt (n : ℝ))]

private noncomputable def slack (n : ℕ) : ℝ := (8/33)*(n : ℝ)+2-(count n : ℝ)

private lemma slack_nonneg (n : ℕ) : 0 ≤ slack n := sub_nonneg.mpr (card_le n)

private lemma weighted_bound (n : ℕ) :
    total n + slack n * weight n ≤ (16/33)*Real.sqrt (n : ℝ)+2 := by
  induction n with
  | zero => norm_num [total, members, slack, count, weight]
  | succ n ih =>
    calc
      total (n+1) + slack (n+1)*weight (n+1)
        ≤ total (n+1) + slack (n+1)*weight n := by
          linarith [mul_le_mul_of_nonneg_left (weight_anti n) (slack_nonneg (n+1))]
      _ = total n + slack n * weight n + (8/33)*weight n := by
        rw [total_succ]
        simp only [slack, count, Nat.cast_add, Nat.cast_one]
        ring
      _ ≤ (16/33)*Real.sqrt ((n+1 : ℕ) : ℝ)+2 := by
        linarith [weight_step n]

end RayCoprime

open RayCoprime
theorem Conjectures.Goldbach.AlpogeLiuChenRayCoprimeModulusBudget : (by
  classical
  exact
    let S := fun X : ℝ =>
      (Finset.Icc 1 ⌊X⌋₊).filter (fun m : ℕ => m.Coprime 330)
    ∀ X : ℝ, 0 ≤ X →
      ((S X).card : ℝ) ≤ (8/33)*X+2 ∧
      (∑ m ∈ S X, (Real.sqrt (m : ℝ))⁻¹) ≤ (16/33)*Real.sqrt X+2) := by
  dsimp only
  intro X hX
  change ((members ⌊X⌋₊).card : ℝ) ≤ _ ∧ total ⌊X⌋₊ ≤ _
  have hf : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX
  constructor
  · rw [card_eq]
    linarith [card_le ⌊X⌋₊]
  · have hw : 0 ≤ weight ⌊X⌋₊ := by unfold weight; positivity
    linarith [weighted_bound ⌊X⌋₊, mul_nonneg (slack_nonneg ⌊X⌋₊) hw,
      Real.sqrt_le_sqrt hf]
