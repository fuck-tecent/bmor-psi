import Conjectures.Goldbach.MoebiusGoldbachComplement

/- SPDX-License-Identifier: Apache-2.0
Dyadic decomposition and character counts adapted from Goldbach-Proofs contributors,
ChowlaTypicalLiouvilleCancellation at the ambient scale H. -/
namespace CU.MA.Spot
open Finset
open scoped Classical

theorem nchar (q : ℕ) [NeZero q] : Fintype.card (DirichletCharacter ℂ q) ≤ q := by
  have h : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  exact h.le.trans (Nat.totient_le q)

theorem bad {q Q R : ℕ} [NeZero q] [NeZero Q] [NeZero R]
    (hQ : Q ∣ R) (hq : q ∣ R)
    (h : ∀ η : DirichletCharacter ℂ R,
      Function.Injective (fun χ : DirichletCharacter ℂ Q => χ.changeLevel hQ * η)) :
    ∃ B : Finset (DirichletCharacter ℂ Q), B.card ≤ q ∧
      ∀ χ, χ ∈ B ↔ ∃ ψ : DirichletCharacter ℂ q, χ.changeLevel hQ * ψ.changeLevel hq = 1 := by
  let S (ψ : DirichletCharacter ℂ q) := univ.filter (fun χ : DirichletCharacter ℂ Q =>
    χ.changeLevel hQ * ψ.changeLevel hq = 1)
  refine ⟨univ.biUnion S, ?_, ?_⟩
  · calc
      _ ≤ ∑ ψ : DirichletCharacter ℂ q, (S ψ).card := card_biUnion_le
      _ ≤ ∑ _ψ : DirichletCharacter ℂ q, 1 := by
        refine sum_le_sum fun ψ _ => card_le_one.mpr ?_
        intro χ hχ χ' hχ'
        exact h (ψ.changeLevel hq) ((mem_filter.mp hχ).2.trans (mem_filter.mp hχ').2.symm)
      _ ≤ q := by simpa using nchar q
  · intro χ
    simp [S]

def cuts (s : Finset ℕ) : Finset ℕ := s.image (fun p => 2 ^ Nat.log 2 p)

theorem upper (p : ℕ) : p < 2 * 2 ^ Nat.log 2 p := by
  simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) p

theorem cover {s : Finset ℕ} (hs : ∀ p ∈ s, 0 < p) :
    ∀ p ∈ s, ∃ b ∈ cuts s, b ≤ p ∧ p < 2 * b := by
  intro p hp
  exact ⟨_, mem_image.mpr ⟨p, hp, rfl⟩, Nat.pow_log_le_self 2 (hs p hp).ne', upper p⟩

theorem disj (s : Finset ℕ) : ∀ b ∈ cuts s, ∀ c ∈ cuts s, b ≠ c →
    Disjoint (s.filter (fun p => b ≤ p ∧ p < 2 * b))
      (s.filter (fun p => c ≤ p ∧ p < 2 * c)) := by
  intro b hb c hc hne
  obtain ⟨p₁, _, rfl⟩ := mem_image.mp hb
  obtain ⟨p₂, _, rfl⟩ := mem_image.mp hc
  refine disjoint_left.mpr ?_
  intro p hp₁ hp₂
  have h₁ := (mem_filter.mp hp₁).2
  have h₂ := (mem_filter.mp hp₂).2
  have hn : Nat.log 2 p₁ ≠ Nat.log 2 p₂ := fun h => hne (by rw [h])
  rcases lt_or_gt_of_ne hn with h | h
  · have hle : 2 * 2 ^ Nat.log 2 p₁ ≤ 2 ^ Nat.log 2 p₂ := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt h)
    exact h₁.2.not_ge (hle.trans h₂.1)
  · have hle : 2 * 2 ^ Nat.log 2 p₂ ≤ 2 ^ Nat.log 2 p₁ := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt h)
    exact h₂.2.not_ge (hle.trans h₁.1)

theorem size {H : ℕ} (hH : 0 < H) (hl : 1 ≤ Real.log (H : ℝ)) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p ≤ H) : ((cuts s).card : ℝ) ≤ 3 * Real.log (H : ℝ) := by
  have hsub : cuts s ⊆ (range (Nat.log 2 H + 1)).image (fun r => 2 ^ r) := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨Nat.log 2 p, mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right (hs p hp))), rfl⟩
  have hcard : (cuts s).card ≤ Nat.log 2 H + 1 :=
    (card_le_card hsub).trans (card_image_le.trans (card_range _).le)
  have hcard' : ((cuts s).card : ℝ) ≤ (Nat.log 2 H : ℝ) + 1 := by exact_mod_cast hcard
  have hpow : (2 : ℝ) ^ Nat.log 2 H ≤ (H : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 hH.ne'
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (α := ℝ) (Nat.log 2 H))]

theorem pay {A D L ω : ℝ} {q : ℕ} [NeZero q] {s : Finset ℕ}
    (hA : 1 ≤ A) (hL : 10^8 ≤ L) (hq : (q : ℝ) ≤ L ^ A)
    (hs : (s.card : ℝ) ≤ 3 * L) (hω : |ω| ≤ 2 * L ^ A)
    (f : DirichletCharacter ℂ q → ℕ → ℝ)
    (hf : ∀ ψ, ∀ b ∈ s, f ψ b ≤ L ^ (-(D + 3*A + 3))) :
    (64 * (q : ℝ) * (s.card : ℝ) * (12020 * (1 + |ω|))) *
      (∑ ψ : DirichletCharacter ℂ q, ∑ b ∈ s, f ψ b) ≤ L ^ (-D) := by
  have hl : 1 ≤ L := by linarith
  have hl' : 0 < L := by linarith
  have hq' : (Fintype.card (DirichletCharacter ℂ q) : ℝ) ≤ L ^ A :=
    (Nat.cast_le.mpr (nchar q)).trans hq
  have hω' : 1 + |ω| ≤ 3 * L ^ A := by
    linarith [Real.one_le_rpow hl (show 0 ≤ A by linarith)]
  have hsum : (∑ ψ : DirichletCharacter ℂ q, ∑ b ∈ s, f ψ b) ≤
      (Fintype.card (DirichletCharacter ℂ q) : ℝ) *
        ((s.card : ℝ) * L ^ (-(D + 3*A + 3))) := by
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      sum_le_sum (s := (univ : Finset (DirichletCharacter ℂ q)))
        (fun ψ _ => sum_le_sum (s := s) (hf ψ))
  have hpow : L^A * L^A * L^A * L * L * L^(-(D+3*A+3)) = L^(-D-1) := by
    rw [← Real.rpow_add hl', ← Real.rpow_add hl', ← Real.rpow_add_one hl'.ne',
      ← Real.rpow_add_one hl'.ne', ← Real.rpow_add hl']
    congr 1
    ring
  calc
    _ ≤ (64 * (q : ℝ) * (s.card : ℝ) * (12020 * (1 + |ω|))) *
        ((Fintype.card (DirichletCharacter ℂ q) : ℝ) *
          ((s.card : ℝ) * L ^ (-(D + 3*A + 3)))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (64 * L^A * (3*L) * (12020 * (3 * L^A))) *
        (L^A * ((3*L) * L ^ (-(D + 3*A + 3)))) := by gcongr
    _ = 20770560 * L^(-D-1) := by rw [← hpow]; ring
    _ ≤ L * L^(-D-1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = L^(-D) := by rw [mul_comm, ← Real.rpow_add_one hl'.ne', sub_add_cancel]

end CU.MA.Spot
