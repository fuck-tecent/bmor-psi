import Mathlib

/-!
# Finite van der Waerden from Hales–Jewett

Give each word the color of one plus its digit sum. Each free coordinate of a
combinatorial line contributes the varying digit once. The ambient
dimension supplied by Hales–Jewett is uniform over all colorings, so
the largest possible shifted digit sum gives a single endpoint W.
-/

open Finset

theorem Conjectures.Goldbach.VanDerWaerden1927MonochromaticArithmeticProgressions : (letI := Classical.propDecidable;
∀ r k : ℕ, 1 ≤ r → 1 ≤ k →
  ∃ W : ℕ, 1 ≤ W ∧
    ∀ c : ℕ → Fin r,
      ∃ a d : ℕ, 1 ≤ d ∧ 1 ≤ a ∧ a + (k - 1) * d ≤ W ∧
        ∀ j : Fin k, c (a + j.val * d) = c a) := by

  classical
  intro r k _ hk
  obtain ⟨ι, fi, H⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin k) (Fin r)
  let val (w : ι → Fin k) := 1 + ∑ i, (w i).val
  refine ⟨1 + Fintype.card ι * (k-1), by omega, ?_⟩
  intro c
  obtain ⟨l, color, hl⟩ := H (fun w => c (val w))
  let z : Fin k := ⟨0, hk⟩
  let s := univ.filter (fun i => l.idxFun i = none)
  have hs : 0 < s.card := by
    obtain ⟨i,hi⟩ := l.proper
    exact card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have line (j : Fin k) : val (l j) = val (l z) + j.val * s.card := by
    have h (i : ι) :
        (l j i).val = (l z i).val + if l.idxFun i = none then j.val else 0 := by
      cases e : l.idxFun i <;> simp [e, z]
    unfold val
    simp_rw [h]
    rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul, mul_comm s.card, add_assoc]
  refine ⟨val (l z),s.card,hs,by unfold val; omega,?_,?_⟩
  · let m : Fin k := ⟨k-1, by omega⟩
    change val (l z) + m.val * s.card ≤ _
    rw [← line]
    unfold val
    apply Nat.add_le_add_left
    simpa only [card_univ, smul_eq_mul] using
      sum_le_card_nsmul (univ : Finset ι) (fun i => (l m i).val) (k-1)
        (fun i _ => Nat.le_sub_one_of_lt (l m i).isLt)
  · intro j
    rw [← line]
    exact (hl j).trans (hl z).symm
