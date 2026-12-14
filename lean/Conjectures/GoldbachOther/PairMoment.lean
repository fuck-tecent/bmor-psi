import Mathlib

namespace DotPairMoment
open Finset

theorem pairs (S : Finset ℕ) :
    S.card * (S.card - 1) =
      2 * ∑ b ∈ S, ∑ a ∈ S, if a < b then 1 else 0 := by
  have aux (b : ℕ) (hb : b ∈ S) : (S.card - 1) =
      (∑ a ∈ S, if a < b then 1 else 0) + (∑ a ∈ S, if b < a then 1 else 0) := by
    rw [← sum_add_distrib, ← card_erase_of_mem hb]
    have he : S.erase b = S.filter (fun a => a ≠ b) := by ext a; simp [and_comm]
    have hsum : (S.erase b).card = ∑ _ ∈ S.filter (fun a => a ≠ b), (1:ℕ) := by simp [he]
    rw [hsum, sum_filter]
    exact sum_congr rfl fun a _ => by split_ifs <;> omega
  calc
    S.card * (S.card - 1) = ∑ _ ∈ S, (S.card - 1) := by simp
    _ = _ := by
      rw [sum_congr rfl aux, sum_add_distrib, two_mul]
      congr 1
      rw [sum_comm]

theorem row (H n : ℕ) (hn : n ≤ 2*H^2) :
    let R := ((Icc 1 n).filter (fun a => Nat.Prime (n - 2 * a ^ 2))).card
    (if Odd n then R * (R - 1) else 0) =
      2 * ∑ b ∈ Icc 1 H, ∑ a ∈ Ico 1 b,
        if Odd n ∧ Nat.Prime (n - 2*b^2) ∧ Nat.Prime (n - 2*a^2) then 1 else 0 := by
  intro R
  by_cases ho : Odd n
  · simp only [ho, ite_true, true_and, R, pairs]
    have hsets : (Icc 1 n).filter (fun a => Nat.Prime (n - 2 * a ^ 2)) =
        (Icc 1 H).filter (fun a => Nat.Prime (n - 2 * a ^ 2)) := by
      ext a
      simp only [mem_filter, mem_Icc]
      by_cases ha : Nat.Prime (n - 2 * a ^ 2)
      · have hy := ha.two_le
        have ha2 : a ≤ a^2 := Nat.le_self_pow (by decide) a
        simp only [ha, and_true]
        by_cases haH : a ≤ H
        · omega
        · have := Nat.pow_le_pow_left (le_of_not_ge haH) 2
          omega
      · simp [ha]
    rw [hsets, sum_filter]
    congr 1
    apply sum_congr rfl
    intro b hb
    by_cases hp : Nat.Prime (n - 2 * b ^ 2)
    · rw [ite_eq_left hp, ←sum_filter]
      have hf : ((Icc 1 H).filter (fun a => Nat.Prime (n - 2 * a ^ 2))).filter (fun a => a < b) =
          (Ico 1 b).filter (fun a => Nat.Prime (n - 2 * a ^ 2)) := by
        ext a
        simp only [mem_filter,mem_Ico,mem_Icc]
        have := mem_Icc.mp hb
        grind
      rw [hf, sum_filter]
      simp [hp]
    · simp [hp]
  · simp [ho]

theorem cell (H b a : ℕ) (hb : b ≤ H) (ha : a ≤ b) :
    (∑ n ∈ Icc 1 (2*H^2),
      if Odd n ∧ Nat.Prime (n - 2*b^2) ∧ Nat.Prime (n - 2*a^2) then 1 else 0) =
      ((Icc 3 (2 * (H ^ 2 - b ^ 2))).filter
        (fun p => Nat.Prime p ∧ Nat.Prime (p + 2 * (b ^ 2 - a ^ 2)))).card := by
  rw [←sum_filter, sum_const, smul_eq_mul, mul_one]
  have hb2 := Nat.pow_le_pow_left hb 2
  have ha2 := Nat.pow_le_pow_left ha 2
  apply card_bij (fun n _ => n - 2*b^2)
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    rcases hn with ⟨⟨_, h⟩, ⟨k,hk⟩, hp, hp'⟩
    have := hp.two_le
    refine ⟨⟨by omega, by omega⟩, hp, ?_⟩
    rwa [show n - 2*b^2 + 2*(b^2-a^2) = n - 2*a^2 by omega]
  · intro n hn n' hn' he
    have h1 := (mem_filter.mp hn).2.2.1.two_le
    have h2 := (mem_filter.mp hn').2.2.1.two_le
    omega
  · intro p hp
    simp only [mem_filter, mem_Icc] at hp
    rcases hp with ⟨⟨h3,h⟩, hpr, hpr'⟩
    refine ⟨p+2*b^2, ?_, by omega⟩
    simp only [mem_filter, mem_Icc, Nat.add_sub_cancel]
    obtain ⟨k,hk⟩ := hpr.odd_of_ne_two (by omega)
    refine ⟨⟨by omega, by omega⟩, ⟨k + b^2, by omega⟩, hpr, ?_⟩
    rwa [show p + 2*b^2 - 2*a^2 = p + 2*(b^2-a^2) by omega]

end DotPairMoment
open Finset DotPairMoment

theorem Conjectures.GoldbachOther.PairMoment : (
by
  classical
  exact let R : ℕ → ℕ := fun n => ((Finset.Icc 1 n).filter (fun a => Nat.Prime (n - 2 * a ^ 2))).card
    ∀ H : ℕ,
      (∑ n ∈ Finset.Icc 1 (2 * H ^ 2), if Odd n then R n * (R n - 1) else 0) =
      2 * (∑ b ∈ Finset.Icc 1 H, ∑ a ∈ Finset.Ico 1 b,
        ((Finset.Icc 3 (2 * (H ^ 2 - b ^ 2))).filter
          (fun p => Nat.Prime p ∧ Nat.Prime (p + 2 * (b ^ 2 - a ^ 2)))).card)
  ) := by
  classical
  intro R H
  unfold R
  rw [sum_congr rfl (fun n hn => row H n (mem_Icc.mp hn).2), ← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl
  intro b hb
  rw [sum_comm]
  exact sum_congr rfl fun a ha => cell H b a (mem_Icc.mp hb).2 (mem_Ico.mp ha).2.le
