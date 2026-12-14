import Conjectures.Erdos.P1110.Classification

/-
Adapted from https://github.com/ben-cresswell4-crypto/erdos-1110
Revision 4c889214cbaad7d085bdf2564ce9f07e040a1dc6. Distributed under the Apache License, Version 2.0.
This entry derives the five positive lower bounds from the published exact densities.

The density of sums of divisibility antichains
Copyright 2026 Ben Cresswell

This work includes definitions adapted from Formal Conjectures.
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.

The generating set Gamma and the predicate Representable are adapted from
https://github.com/google-deepmind/formal-conjectures/blob/d64b8535113561f1fc9ebe3f369a62ba55275b63/FormalConjectures/ErdosProblems/246.lean
https://github.com/google-deepmind/formal-conjectures/blob/d64b8535113561f1fc9ebe3f369a62ba55275b63/FormalConjectures/ErdosProblems/1110.lean

The definitions are placed in the Erdos1110 namespace. This development
adds the natural-density definitions, statements and proofs.

In the upstream repository, Companion.lean also adapts the statement of problem 1110 from the above
Formal Conjectures source and proves a stronger assertion on local
representation and pairwise coprimality.
-/

namespace Erdos1110Desk

open Filter Topology

private def rep (p q n : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ s ∈ S, ∃ k l : ℕ, s = p ^ k * q ^ l) ∧
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → ¬ (s ∣ t)) ∧ n = ∑ s ∈ S, s

private theorem rep_of_swapped {p q n : ℕ} (h : Erdos1110.Representable q p n) :
    rep p q n := by
  obtain ⟨S, hS, hanti, hsum⟩ := h
  refine ⟨S, ?_, ?_, hsum.symm⟩
  · intro s hs
    obtain ⟨k, l, e⟩ := hS hs
    exact ⟨l, k, e.trans (Nat.mul_comm _ _)⟩
  · intro s hs t ht hne
    exact hanti hs ht hne

private theorem positive_lower_bound {p q : ℕ} {d : ℝ} (hd : 0 < d)
    (h : Erdos1110.HasRepresentedDensity q p d) :
    letI := Classical.propDecidable
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      c * (N : ℝ) ≤ (((Finset.Icc 1 N).filter (rep p q)).card : ℝ) := by
  classical
  refine ⟨d / 2, half_pos hd, ?_⟩
  change Tendsto (fun N : ℕ => (Erdos1110.count q p N : ℝ) / (N : ℝ)) atTop (𝓝 d) at h
  have hr : ∀ᶠ N : ℕ in atTop, d / 2 < (Erdos1110.count q p N : ℝ) / (N : ℝ) :=
    h.eventually (lt_mem_nhds (half_lt_self hd))
  filter_upwards [hr, eventually_gt_atTop (0 : ℕ)] with N hN hNpos
  have hcast : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hsub : ((Finset.Icc 1 N).filter (Erdos1110.Representable q p)) ⊆
      ((Finset.Icc 1 N).filter (rep p q)) := by
    intro n hn
    obtain ⟨hi, hrn⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hi, rep_of_swapped hrn⟩
  have hcard : Erdos1110.count q p N ≤ ((Finset.Icc 1 N).filter (rep p q)).card :=
    Finset.card_le_card hsub
  exact ((lt_div_iff₀ hcast).mp hN).le.trans (by exact_mod_cast hcard)

end Erdos1110Desk

theorem Conjectures.Erdos.P1110 :
(
letI := Classical.propDecidable;
let Rep (p q n : ℕ) : Prop :=
  ∃ S : Finset ℕ, (∀ s ∈ S, ∃ k l : ℕ, s = p ^ k * q ^ l) ∧
    (∀ s ∈ S, ∀ t ∈ S, s ≠ t → ¬ (s ∣ t)) ∧ n = ∑ s ∈ S, s;
∀ p q : ℕ, 2 ≤ q → q < p → Nat.Coprime p q → ¬ (p = 3 ∧ q = 2) →
  ((q = 2 ∧ p ≤ 10) ∨ (q = 3 ∧ p ≤ 6)) →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in Filter.atTop,
    c * (N : ℝ) ≤ (((Finset.Icc 1 N).filter (fun n => Rep p q n)).card : ℝ)
) := by
  dsimp only
  intro p q _ hlt hcop hexcl hwin
  rcases hwin with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · have hnd : ¬ 2 ∣ p := Nat.prime_two.coprime_iff_not_dvd.mp hcop.symm
    obtain rfl | rfl | rfl : p = 5 ∨ p = 7 ∨ p = 9 := by omega
    · exact Erdos1110Desk.positive_lower_bound (by norm_num) Erdos1110.density_25
    · exact Erdos1110Desk.positive_lower_bound (by norm_num) Erdos1110.density_27
    · exact Erdos1110Desk.positive_lower_bound (by norm_num) Erdos1110.density_29
  · have hnd : ¬ 3 ∣ p := Nat.prime_three.coprime_iff_not_dvd.mp hcop.symm
    obtain rfl | rfl : p = 4 ∨ p = 5 := by omega
    · exact Erdos1110Desk.positive_lower_bound (by norm_num) Erdos1110.density_34
    · exact Erdos1110Desk.positive_lower_bound (by norm_num) Erdos1110.density_35
