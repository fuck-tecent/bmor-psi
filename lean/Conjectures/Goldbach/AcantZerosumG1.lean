import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic

private lemma acant_zerosum_lt_of_lt_succ {n j k : ℕ} (hjk : j < k) (hk : k < n + 1) : j < n := by
  omega

theorem Conjectures.Goldbach.AcantZerosumG1 : (by
  classical
  exact ∀ (n : ℕ) [NeZero n] (a : Fin n → ZMod n), ∃ S : Finset (Fin n), S.Nonempty ∧ ∑ i ∈ S, a i = 0) := by
  classical
  intro n _ a
  let s : Fin (n + 1) → ZMod n := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k.val), a i
  have hcard : Fintype.card (ZMod n) < Fintype.card (Fin (n + 1)) := by
    rw [ZMod.card, Fintype.card_fin]
    exact Nat.lt_succ_self n
  obtain ⟨j₁, j₂, hne, hseq⟩ := Fintype.exists_ne_map_eq_of_card_lt s hcard
  have hpair : ∃ j k : Fin (n + 1), j.val < k.val ∧ s j = s k := by
    rcases lt_trichotomy j₁.val j₂.val with hlt | heq | hgt
    · exact ⟨j₁, j₂, hlt, hseq⟩
    · exact absurd (Fin.ext heq) hne
    · exact ⟨j₂, j₁, hgt, hseq.symm⟩
  obtain ⟨j, k, hjk, hsjk⟩ := hpair
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => j.val ≤ i.val ∧ i.val < k.val)
  have hS_ne : S.Nonempty := by
    refine ⟨⟨j.val, acant_zerosum_lt_of_lt_succ hjk k.isLt⟩, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_refl _, hjk⟩
  have hunion : Finset.univ.filter (fun i : Fin n => i.val < k.val) =
      Finset.univ.filter (fun i : Fin n => i.val < j.val) ∪ S := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hik
      rcases lt_or_ge i.val j.val with hij | hji
      · exact Or.inl hij
      · exact Or.inr ⟨hji, hik⟩
    · rintro (hij | ⟨_, hik⟩)
      · exact lt_trans hij hjk
      · exact hik
  have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => i.val < j.val)) S := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    exact not_le_of_gt (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2.1
  have hsum_split : s k = s j + ∑ i ∈ S, a i := by
    dsimp only [s]
    rw [hunion, Finset.sum_union hdisj]
  have hS_sum : ∑ i ∈ S, a i = 0 := by
    have h0 : s j + ∑ i ∈ S, a i = s j + 0 := by
      rw [← hsum_split, hsjk, add_zero]
    exact add_left_cancel h0
  exact ⟨S, hS_ne, hS_sum⟩
