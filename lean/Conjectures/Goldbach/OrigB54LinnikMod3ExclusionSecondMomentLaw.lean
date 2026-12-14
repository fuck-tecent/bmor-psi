import Mathlib

open Finset

theorem linnikThreeKey : ∀ n a b k : ZMod 3, n ≠ 0 → a ≠ 0 → b ≠ 0 → a ≠ b → k ≠ 0 →
    n - a * k = 0 ∨ n - b * k = 0 := by
  have h : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = 2 := by
    intro x
    fin_cases x
    · exact fun hx => (hx rfl).elim
    · exact fun _ => Or.inl rfl
    · exact fun _ => Or.inr rfl
  intro n a b k hn ha hb hab hk
  rcases h n hn with rfl|rfl <;> rcases h a ha with rfl|rfl <;>
    rcases h b hb with rfl|rfl <;> rcases h k hk with rfl|rfl <;>
    first | exact (hab rfl).elim | decide

set_option maxHeartbeats 1000000 in

theorem Conjectures.Goldbach.OrigB54LinnikMod3ExclusionSecondMomentLaw : (letI := Classical.propDecidable;
(∀ (N q1 q2 : ℕ) (K : Finset ℕ) (f : ℤ → ℝ),
  ¬ (3 ∣ N) → ¬ (3 ∣ q1) → ¬ (3 ∣ q2) → q1 % 3 ≠ q2 % 3 →
  (∀ k ∈ K, ¬ (3 ∣ k)) → (∀ m : ℤ, (3 : ℤ) ∣ m → f m = 0) →
  K.sum (fun k => f ((N : ℤ) - (q1 : ℤ) * (k : ℤ)) * f ((N : ℤ) - (q2 : ℤ) * (k : ℤ))) = 0) ∧
(∀ (p N : ℕ) [NeZero p], p.Prime → 3 ≤ p → ¬ (p ∣ N) →
  let U : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p => x ≠ 0)
  let Sp : ZMod p → ZMod p → ℕ := fun a b =>
    (U.filter (fun k => (N : ZMod p) - a * k ≠ 0 ∧ (N : ZMod p) - b * k ≠ 0)).card
  (∀ a ∈ U, Sp a a = p - 2) ∧
  (∀ a ∈ U, ∀ b ∈ U, a ≠ b → Sp a b = p - 3) ∧
  (U.sum (fun a => U.sum (fun b => Sp a b)) = (p - 1) * (p - 2) ^ 2))) := by
  classical
  constructor
  · intro N a b K f hn ha hb hab hK hf
    apply sum_eq_zero
    intro k hk
    have h := linnikThreeKey N a b k (mt (ZMod.natCast_eq_zero_iff _ _).mp hn)
      (mt (ZMod.natCast_eq_zero_iff _ _).mp ha) (mt (ZMod.natCast_eq_zero_iff _ _).mp hb)
      (mt (ZMod.natCast_eq_natCast_iff _ _ _).mp hab)
      (mt (ZMod.natCast_eq_zero_iff _ _).mp (hK k hk))
    apply mul_eq_zero.mpr
    rcases h with h|h
    · left
      apply hf
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd ((N : ℤ) - a * (k : ℤ)) 3).mp (by simpa using h)
      exact_mod_cast hh
    · right
      apply hf
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd ((N : ℤ) - b * (k : ℤ)) 3).mp (by simpa using h)
      exact_mod_cast hh
  intro p N inst hp h3 hn U Sp
  let _ : Fact p.Prime := ⟨hp⟩
  have hn' : (N : ZMod p) ≠ 0 := mt (ZMod.natCast_eq_zero_iff _ _).mp hn
  have mem (x : ZMod p) : x ∈ U ↔ x ≠ 0 := by simp [U]
  have cu : U.card = p - 1 := by
    have h : U = univ.erase 0 := by ext; simp [mem]
    rw [h, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
  let r := fun a : ZMod p => (N : ZMod p) / a
  have hr (a) (ha : a ∈ U) : r a ∈ U := (mem _).2 (div_ne_zero hn' ((mem _).1 ha))
  have he (a) (ha : a ∈ U) (k : ZMod p) :
      (N : ZMod p) - a * k ≠ 0 ↔ k ≠ r a := by
    rw [Ne, sub_eq_zero, Ne, eq_comm (a := k), div_eq_iff ((mem _).1 ha), mul_comm]
  have hs (a) (ha : a ∈ U) (b) (hb : b ∈ U) :
      Sp a b = ((U.erase (r a)).erase (r b)).card := by
    apply congrArg Finset.card
    ext k
    simp only [mem_filter, mem_erase, he a ha, he b hb]
    tauto
  have diag (a) (ha : a ∈ U) : Sp a a = p - 2 := by
    rw [hs a ha a ha, erase_idem, card_erase_of_mem (hr a ha), cu]
    omega
  have off (a) (ha : a ∈ U) (b) (hb : b ∈ U) (hab : a ≠ b) : Sp a b = p - 3 := by
    have h : r b ∈ U.erase (r a) :=
      mem_erase.mpr ⟨fun e => by
        apply hab
        unfold r at e
        rw [div_eq_mul_inv, div_eq_mul_inv] at e
        exact inv_injective (mul_left_cancel₀ hn' e.symm), hr b hb⟩
    rw [hs a ha b hb, card_erase_of_mem h, card_erase_of_mem (hr a ha), cu]
    omega
  refine ⟨diag, off, ?_⟩
  have row (a) (ha : a ∈ U) : U.sum (Sp a) = (p - 2) ^ 2 := by
    rw [← add_sum_erase U (Sp a) ha, diag a ha,
      sum_congr (s₂ := U.erase a) (g := fun _ => p - 3) rfl
        (fun b hb => off a ha b (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm),
      sum_const, smul_eq_mul, card_erase_of_mem ha, cu]
    rw [show p - 1 - 1 = p - 2 by omega, pow_two]
    calc
      _ = (p - 2) * (1 + (p - 3)) := by ring
      _ = _ := by rw [show 1 + (p - 3) = p - 2 by omega]
  rw [sum_congr rfl row, sum_const, smul_eq_mul, cu]
