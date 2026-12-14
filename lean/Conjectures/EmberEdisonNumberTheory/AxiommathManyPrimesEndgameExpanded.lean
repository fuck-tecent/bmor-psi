import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.AxiommathManyPrimesEndgameExpanded.PrimeGapsTheory.Endgame.ManyPrimes
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardSecondMoment
import Conjectures.EmberEdisonNumberTheory.AxiommathMaynardTransforms

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Axiom Math.
https://github.com/AxiomMath/PrimeGapsLib
-/

theorem Conjectures.EmberEdisonNumberTheory.AxiommathManyPrimesEndgameExpanded :
    ((∀ (k : ℕ) (h : Fin k → ℕ), Function.Injective h →
    ∀ (ρ : ℝ) (v₀ : ∀ N : ℕ, ZMod (PrimeGaps.sieveModulus N)),
    (∀ᶠ N : ℕ in Filter.atTop, ∃ l : (Fin k → ℕ) →₀ ℝ,
      let weight : ℕ → ℝ := fun n ↦
        (Finset.sum (Fintype.piFinset fun i : Fin k ↦ (n + h i).divisors) fun d ↦ l d) ^ 2
      let S₁ : ℝ := Finset.sum
        ((Finset.Ioc N (2 * N)).filter fun n : ℕ ↦
          (n : ZMod (PrimeGaps.sieveModulus N)) = v₀ N)
        fun n ↦ weight n
      let S₂ : ℝ := Finset.sum
        ((Finset.Ioc N (2 * N)).filter fun n : ℕ ↦
          (n : ZMod (PrimeGaps.sieveModulus N)) = v₀ N)
        fun n ↦
          (Finset.card (Finset.univ.filter fun i : Fin k ↦ Nat.Prime (n + h i)) : ℝ) *
            weight n
      0 < S₂ - ρ * S₁) →
    ∃ᶠ m : ℕ in Filter.atTop,
      Nat.nth Nat.Prime (m + (⌊ρ + 1⌋₊ - 1)) - Nat.nth Nat.Prime m ≤
        (⨆ i : Fin k, h i) - (⨅ i : Fin k, h i))) := by
  intro k h hh ρ v₀ hpos
  change (∀ᶠ N : ℕ in Filter.atTop, ∃ l : (Fin k → ℕ) →₀ ℝ,
    0 < PrimeGaps.S₂ h l N (v₀ N) - ρ * PrimeGaps.S₁ h l N (v₀ N)) at hpos
  set L : ℕ := (⨆ i : Fin k, h i) - (⨅ i : Fin k, h i)
  rcases Nat.eq_zero_or_pos ⌊ρ + 1⌋₊ with hr0 | hrpos
  · refine Filter.frequently_atTop.mpr fun M ↦ ⟨M, le_rfl, ?_⟩
    rw [hr0]
    simp
  · refine PrimeGaps.frequently_prime_gap_le_of_frequently_interval ⌊ρ + 1⌋₊ L hrpos ?_
    refine Filter.frequently_atTop.mpr fun M ↦ ?_
    obtain ⟨N, ⟨l, hS⟩, hNM⟩ := (hpos.and (Filter.eventually_ge_atTop M)).exists
    obtain ⟨n, hn_mem, hn_gt⟩ := PrimeGaps.exists_prime_count_gt_of_S_pos h l ρ N (v₀ N) hS
    have hnN : M ≤ n :=
      hNM.trans (Nat.le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn_mem).1).1)
    have hcard : ⌊ρ + 1⌋₊ ≤ (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card := by
      by_contra hlt
      have h1 : (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card + 1 ≤ ⌊ρ + 1⌋₊ :=
        Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
      have h2 : (({i : Fin k | (n + h i).Prime} : Finset (Fin k)).card : ℝ) + 1 ≤ ρ + 1 := by
        have h1' : (({i : Fin k | (n + h i).Prime} : Finset (Fin k)).card : ℝ) + 1 ≤
            ((⌊ρ + 1⌋₊ : ℕ) : ℝ) := by exact_mod_cast h1
        exact h1'.trans (Nat.floor_le (zero_le_one.trans (Nat.floor_pos.mp hrpos)))
      exact (not_le_of_gt hn_gt) (le_of_add_le_add_right h2)
    obtain ⟨i₀, _⟩ :=
      Finset.card_pos.mp (lt_of_lt_of_le Nat.zero_lt_one (le_trans (Nat.succ_le_of_lt hrpos) hcard))
    haveI : Nonempty (Fin k) := ⟨i₀⟩
    have hBddAbove : BddAbove (Set.range h) := (Set.finite_range h).bddAbove
    have hBddBelow : BddBelow (Set.range h) := ⟨0, by rintro _ ⟨j, rfl⟩; exact Nat.zero_le _⟩
    set n' : ℕ := n + ⨅ i : Fin k, h i
    have hinf_le : ∀ i : Fin k, (⨅ j : Fin k, h j) ≤ h i := fun i ↦ ciInf_le hBddBelow i
    have hsup_le : ∀ i : Fin k, h i ≤ (⨆ j : Fin k, h j) := fun i ↦ le_ciSup hBddAbove i
    have hinf_sup : (⨅ j : Fin k, h j) ≤ (⨆ j : Fin k, h j) :=
      (hinf_le i₀).trans (hsup_le i₀)
    have hn'L : n' + L = n + (⨆ i : Fin k, h i) := by
      change n + (⨅ i : Fin k, h i) +
        ((⨆ i : Fin k, h i) - (⨅ i : Fin k, h i)) = n + (⨆ i : Fin k, h i)
      rw [Nat.add_assoc, Nat.add_sub_of_le hinf_sup]
    have hsub : (Finset.univ.filter (fun i : Fin k ↦ (n + h i).Prime)).image (fun i ↦ n + h i) ⊆
        (Finset.Icc n' (n' + L)).filter Nat.Prime := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have hi' : (n + h i).Prime := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hi'⟩
      · exact Nat.add_le_add_left (hinf_le i) n
      · rw [hn'L]
        exact Nat.add_le_add_left (hsup_le i) n
    have hcard_image : ((Finset.univ.filter (fun i : Fin k ↦ (n + h i).Prime)).image
        (fun i ↦ n + h i)).card = (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card :=
      Finset.card_image_of_injective _ (fun a b hab ↦ hh (Nat.add_left_cancel hab))
    have hle : (Finset.univ.filter (fun i : Fin k => (n + h i).Prime)).card ≤ ((Finset.Icc n' (n' + L)).filter Nat.Prime).card :=
      le_trans (le_of_eq hcard_image.symm) (Finset.card_le_card hsub)
    refine ⟨n', hnN.trans (Nat.le_add_right n _), ?_⟩
    show ⌊ρ + 1⌋₊ ≤ ((Finset.Icc n' (n' + L)).filter Nat.Prime).card
    exact hcard.trans hle
