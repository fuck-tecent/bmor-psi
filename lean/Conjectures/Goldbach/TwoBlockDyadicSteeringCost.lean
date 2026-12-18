import Mathlib
open Finset

private theorem extendBlock {a b : ℕ} (h : a ≤ b) : Ico a (b+1) = insert b (Ico a b) := by
  ext i
  simp only [mem_Ico, mem_insert]
  omega

private theorem blockSum (a b : ℕ) (h : a ≤ b) :
    (∑ i ∈ Ico a b, (2:ℕ)^i) + 2^a = 2^b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [extendBlock h, sum_insert (by simp), pow_succ]
    omega

private theorem splitBlock (a b : ℕ) (h : a ≤ b) (x : ℕ) (hx : x < 2^b) :
    ∃ S ⊆ Ico a b, ∃ r < 2^a, x = r + ∑ i ∈ S, 2^i := by
  induction b, h using Nat.le_induction generalizing x with
  | base => exact ⟨∅, empty_subset _, x, hx, by simp⟩
  | succ b h ih =>
    rw [extendBlock h]
    rw [pow_succ] at hx
    by_cases e : x < 2^b
    · obtain ⟨S, hs, r, hr, he⟩ := ih x e
      exact ⟨S, hs.trans (subset_insert _ _), r, hr, he⟩
    obtain ⟨S, hs, r, hr, he⟩ := ih (x-2^b) (by omega)
    have hn : b ∉ S := fun hb => by simpa using hs hb
    refine ⟨insert b S, insert_subset_insert b hs, r, hr, ?_⟩
    rw [sum_insert hn]
    omega

private theorem blockDiv (a : ℕ) (S : Finset ℕ) (h : ∀ i ∈ S, a ≤ i) :
    2^a ∣ ∑ i ∈ S, (2:ℕ)^i :=
  Finset.dvd_sum fun i hi => pow_dvd_pow _ (h i hi)

theorem Conjectures.Goldbach.TwoBlockDyadicSteeringCost : (by
  classical
  exact
    ∀ J g d : ℕ, 1 ≤ J → J ≤ g → 1 ≤ d →
    ∀ A : ℕ, 2^g ∣ A →
      let good := fun (N τ : ℕ) (S : Finset ℕ) =>
        S ⊆ Finset.Ico 1 J ∪ Finset.Ico g (g+d) ∧
        ∃ y ∈ Finset.Ico A (A+2^g), y % 2^J = τ ∧ N = y + ∑ j ∈ S, 2^j
      (∀ N ∈ Finset.Ico (A+2^g) (A+2^(g+d)), Even N →
        ∀ τ < 2^J, Even τ → ∃ S, good N τ S ∧ S.card ≤ d+(J-1)) ∧
      (∃ N ∈ Finset.Ico (A+2^g) (A+2^(g+d)), Even N ∧
        ∀ S, good N 0 S → S.card = d+(J-1))) := by
  intro J g d hj hg hd A ha
  dsimp only
  have dj : (2:ℕ)^J ∣ A := dvd_trans (pow_dvd_pow _ hg) ha
  have dg : (2:ℕ)^J ∣ 2^g := pow_dvd_pow _ hg
  have ev : 2 ∣ A := dvd_trans (dvd_pow_self 2 (by omega : J ≠ 0)) dj
  have big : (2:ℕ)^g * 2 ≤ 2^(g+d) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have two : 2 ≤ (2:ℕ)^J := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hj
  have le := Nat.pow_le_pow_right (by decide : 0 < 2) hg
  have dis : Disjoint (Ico 1 J) (Ico g (g+d)) := by
    simp only [disjoint_left, mem_Ico]
    omega
  have card := card_union_of_disjoint dis
  rw [Nat.card_Ico, Nat.card_Ico] at card
  constructor
  · intro N hn en t ht et
    rw [mem_Ico] at hn
    obtain ⟨H, hh, r, hr, er⟩ := splitBlock g (g+d) (by omega) (N-A-t) (by omega)
    obtain ⟨M, hm, s, hs, es⟩ := splitBlock J g hg r hr
    obtain ⟨L, hl, u, hu, eu⟩ := splitBlock 1 J hj s hs
    have dm := blockDiv J M fun i hi => (mem_Ico.mp (hm hi)).1
    have dh := blockDiv 1 H fun i hi => by have := mem_Ico.mp (hh hi); omega
    have dl := blockDiv 1 L fun i hi => (mem_Ico.mp (hl hi)).1
    have dm2 := dvd_trans (dvd_pow_self 2 (by omega : J ≠ 0)) dm
    rw [even_iff_two_dvd] at en et
    simp only [pow_one] at dh dl hu
    have uz : u = 0 := by omega
    have sub := union_subset_union hl hh
    refine ⟨L ∪ H, ⟨sub, A + (∑ i ∈ M, 2^i) + t, ?_, ?_, ?_⟩, ?_⟩
    · rw [mem_Ico]
      have bound : (∑ i ∈ M, 2^i) + 2^J ≤ 2^g := by
        rw [← blockSum J g hg]
        exact Nat.add_le_add_right (sum_le_sum_of_subset hm) _
      omega
    · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_add dj dm), zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht]
    · rw [sum_union (dis.mono hl hh)]
      omega
    · have := card_le_card sub
      omega
  · refine ⟨A+2^(g+d)-2, mem_Ico.mpr (by omega), ?_, ?_⟩
    · have := dvd_pow_self 2 (by omega : g+d ≠ 0)
      rw [even_iff_two_dvd]
      omega
    rintro S ⟨sub, y, hy, ey, eq⟩
    rw [mem_Ico] at hy
    have dy := Nat.dvd_of_mod_eq_zero ey
    have b : y + 2^J ≤ A + 2^g := by
      have h := Nat.le_of_dvd (show 0 < A + 2^g - y by omega)
        (Nat.dvd_sub (dvd_add dj dg) dy)
      omega
    have e : S = Ico 1 J ∪ Ico g (g+d) := by
      by_contra ne
      obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp (show ¬ (Ico 1 J ∪ Ico g (g+d) ⊆ S) from fun h => ne (Subset.antisymm sub h))
      have lt : (∑ i ∈ S, (2:ℕ)^i) < ∑ i ∈ Ico 1 J ∪ Ico g (g+d), (2:ℕ)^i :=
        lt_of_lt_of_le (show (∑ j ∈ S, (2:ℕ)^j) < ∑ j ∈ insert i S, (2:ℕ)^j by rw [sum_insert hn]; exact Nat.lt_add_of_pos_left (by positivity)) (sum_le_sum_of_subset (insert_subset hi sub))
      rw [sum_union dis] at lt
      have l := blockSum 1 J hj
      have k := blockSum g (g+d) (by omega)
      rw [pow_one] at l
      omega
    rw [e, card]
    omega
