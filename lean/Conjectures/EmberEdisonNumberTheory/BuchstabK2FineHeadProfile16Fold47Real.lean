import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineHeadProfile16Fold47Real.Evaluator
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile16Fold47

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.HeadProfSwarSound (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.HeadProfile16Fold47Real

open HeadProfSwar HeadProfSwarProof

private lemma getLastD_eq_getD_sub_one {α : Type*} (l : List α) (d : α) (hne : l ≠ []) :
    l.getLastD d = l.getD (l.length - 1) d := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a xs ih =>
    cases xs with
    | nil => simp [List.getLastD]
    | cons b ys =>
      have h1 : (a :: b :: ys).getLastD d = (b :: ys).getLastD d := rfl
      rw [h1, ih (List.cons_ne_nil b ys)]
      simp

private lemma div_ordS18_eq_mul_zpow (x : ℝ) :
    x / (OrdS18 : ℝ) = x * (10 : ℝ) ^ (-18 : ℤ) := by
  have h18 : (OrdS18 : ℝ) = (10 : ℝ) ^ (18 : ℕ) := by
    unfold OrdS18; norm_num
  rw [div_eq_mul_inv, h18, zpow_neg]; norm_cast

theorem headProfValid_of_exact_cover
    (stepInv foldPrime : ℕ) (prim : Bool) (prof0 prof1 : List (ℤ × ℤ))
    (h3 : ∀ q ∈ (ordFoldBlock stepInv foldPrime).2, 3 ≤ q.1)
    (hnod : ((ordFoldBlock stepInv foldPrime).2.map Prod.fst).Nodup)
    (h0_len : 0 < prof0.length) (h1_len : 0 < prof1.length)
    (hmax0 : (maxThreshUB (ordFoldBlock stepInv foldPrime).2).1 ≤ prof0.length - 1)
    (hmax1 : (maxThreshUB (ordFoldBlock stepInv foldPrime).2).2 ≤ prof1.length - 1)
    (hcov0 : ∀ k, 0 ≤ k → k ≤ prof0.length - 1 →
      prof0.getD k (0, 0) = evalHeadProfileAt (ordFoldBlock stepInv foldPrime).2 0 prim k)
    (hcov1 : ∀ k, 0 ≤ k → k ≤ prof1.length - 1 →
      prof1.getD k (0, 0) = evalHeadProfileAt (ordFoldBlock stepInv foldPrime).2 1 prim k) :
    ∀ cap, HeadProfValid stepInv foldPrime prim cap prof0 prof1 := by
  have h0_ne : prof0 ≠ [] := List.ne_nil_of_length_pos h0_len
  have h1_ne : prof1 ≠ [] := List.ne_nil_of_length_pos h1_len
  intro cap
  refine ⟨h0_ne, h1_ne, ?_, ?_⟩
  · intro k _
    have hpr : (if k < prof0.length then prof0.getD k (0, 0) else prof0.getLastD (0, 0)) =
        evalHeadProfileAt (ordFoldBlock stepInv foldPrime).2 0 prim k := by
      split_ifs with hk
      · exact hcov0 k (Nat.zero_le k) (by lia)
      · rw [getLastD_eq_getD_sub_one prof0 (0, 0) h0_ne,
          hcov0 (prof0.length - 1) (Nat.zero_le _) le_rfl]
        exact evalHeadProfileAt_saturate _ h3 0 prim (prof0.length - 1) k (by simpa using hmax0) (by lia)
    dsimp only
    rw [hpr]
    have hs := evalHeadProfileAt_sound (ordFoldBlock stepInv foldPrime).2 hnod h3 false prim k
    simpa [div_ordS18_eq_mul_zpow] using hs
  · intro k _
    have hpr : (if k < prof1.length then prof1.getD k (0, 0) else prof1.getLastD (0, 0)) =
        evalHeadProfileAt (ordFoldBlock stepInv foldPrime).2 1 prim k := by
      split_ifs with hk
      · exact hcov1 k (Nat.zero_le k) (by lia)
      · rw [getLastD_eq_getD_sub_one prof1 (0, 0) h1_ne,
          hcov1 (prof1.length - 1) (Nat.zero_le _) le_rfl]
        exact evalHeadProfileAt_saturate _ h3 1 prim (prof1.length - 1) k (by simpa using hmax1) (by lia)
    dsimp only
    rw [hpr]
    have hs := evalHeadProfileAt_sound (ordFoldBlock stepInv foldPrime).2 hnod h3 true prim k
    simpa [div_ordS18_eq_mul_zpow] using hs

theorem foldedHeadProf18_16_47_valid :
    (∀ cap, HeadProfValid 16 47 false cap (headProf18 16 47 false).2.1 (headProf18 16 47 false).2.2) ∧
    (∀ cap, HeadProfValid 16 47 true cap (headProf18 16 47 true).2.1 (headProf18 16 47 true).2.2) := by
  have h3 : ∀ q ∈ blk_16_47, 3 ≤ q.1 := by decide
  have hnod : (blk_16_47.map Prod.fst).Nodup := by decide
  have coverage := Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryHeadProfile16Fold47
  refine ⟨?_, ?_⟩
  · exact headProfValid_of_exact_cover 16 47 false _ _ h3 hnod
      (by rw [hp18_16_47_s0_len.1]; decide) (by rw [hp18_16_47_s1_len.1]; decide)
      (by rw [hp18_16_47_s0_len.1]; change (maxThreshUB blk_16_47).1 ≤ _; rw [maxThreshUB_16_47])
      (by rw [hp18_16_47_s1_len.1]; change (maxThreshUB blk_16_47).2 ≤ _; rw [maxThreshUB_16_47])
      (fun k h0 hk => (coverage.1 k h0 (by rw [hp18_16_47_s0_len.1] at hk; exact hk)).1)
      (fun k h0 hk => (coverage.2 k h0 (by rw [hp18_16_47_s1_len.1] at hk; exact hk)).1)
  · exact headProfValid_of_exact_cover 16 47 true _ _ h3 hnod
      (by rw [hp18_16_47_s0_len.2]; decide) (by rw [hp18_16_47_s1_len.2]; decide)
      (by rw [hp18_16_47_s0_len.2]; change (maxThreshUB blk_16_47).1 ≤ _; rw [maxThreshUB_16_47])
      (by rw [hp18_16_47_s1_len.2]; change (maxThreshUB blk_16_47).2 ≤ _; rw [maxThreshUB_16_47])
      (fun k h0 hk => (coverage.1 k h0 (by rw [hp18_16_47_s0_len.2] at hk; exact hk)).2)
      (fun k h0 hk => (coverage.2 k h0 (by rw [hp18_16_47_s1_len.2] at hk; exact hk)).2)

private theorem rosserDivisorCoeff_eq_foldr (head : List (ℕ × ℕ)) (side : Bool) (k : ℕ) :
    rosserDivisorCoeff side k head =
      head.foldr
        (fun q (next : Bool → ℕ → Finset ℕ → ℝ) side k c =>
          match side with
          | false =>
            next false k c -
              if q.2 ≤ k ∧ 3 * q.2 < k ∧ q.1 ∈ c then
                (1 / ((q.1 : ℝ) - 1)) * next true (k - q.2) (c.erase q.1)
              else 0
          | true =>
            next true k c -
              if q.2 ≤ k ∧ q.1 ∈ c then
                (1 / ((q.1 : ℝ) - 1)) * next false (k - q.2) (c.erase q.1)
              else 0)
        (fun _ _ c => if c = ∅ then 1 else 0) side k := by
  induction head generalizing side k with
  | nil => rfl
  | cons q rest ih =>
    rcases q with ⟨p, cost⟩
    funext c
    cases side <;> simp only [rosserDivisorCoeff, List.foldr_cons, ih]

private theorem valid_as_foldr (stepInv foldPrime : ℕ)
    (hValid : (∀ cap, HeadProfValid stepInv foldPrime false cap (headProf18 stepInv foldPrime false).2.1 (headProf18 stepInv foldPrime false).2.2) ∧
    (∀ cap, HeadProfValid stepInv foldPrime true cap (headProf18 stepInv foldPrime true).2.1 (headProf18 stepInv foldPrime true).2.2)) :
    let block := (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock stepInv foldPrime).2
    let primes := (block.map Prod.fst).toFinset
    let rosser := block.reverse.foldr
      (fun q (next : Bool → ℕ → Finset ℕ → ℝ) side k c =>
        match side with
        | false =>
          next false k c -
            if q.2 ≤ k ∧ 3 * q.2 < k ∧ q.1 ∈ c then
              (1 / ((q.1 : ℝ) - 1)) * next true (k - q.2) (c.erase q.1)
            else 0
        | true =>
          next true k c -
            if q.2 ≤ k ∧ q.1 ∈ c then
              (1 / ((q.1 : ℝ) - 1)) * next false (k - q.2) (c.erase q.1)
            else 0)
      (fun _ _ c => if c = ∅ then 1 else 0)
    let valid := fun (prim : Bool) (cap : ℕ) =>
      let table := (BuchstabSwitchingK2.FiniteSlabs.headProf18 stepInv foldPrime prim).2
      let weight := fun (u : Finset ℕ) =>
        u.prod (fun p => if prim then (p : ℝ) - 2 else (p : ℝ) - 1)
      let bounded := fun (side : Bool) (profile : List (ℤ × ℤ)) =>
        ∀ k ≤ cap,
          let pr := if k < profile.length then profile.getD k (0, 0) else profile.getLastD (0, 0)
          let coeff := BuchstabSwitchingK2.FiniteSlabs.upperConductorCoeff (rosser side k) primes
          0 ≤ pr.1 ∧ 0 ≤ pr.2 ∧
          BuchstabSwitchingK2.FiniteSlabs.fullConductorSum coeff weight primes ≤ (pr.1 : ℝ) * (10 : ℝ) ^ (-18 : ℤ) ∧
          BuchstabSwitchingK2.FiniteSlabs.fullConductorSum coeff
            (fun u => weight u * (block.map fun q => if q.1 ∈ u then (q.2 : ℝ) else 0).sum)
            primes ≤ (pr.2 : ℝ) * (10 : ℝ) ^ (-18 : ℤ)
      table.1 ≠ [] ∧ table.2 ≠ [] ∧ bounded false table.1 ∧ bounded true table.2
    (∀ cap, valid false cap) ∧ (∀ cap, valid true cap) := by
  simpa only [HeadProfValid, headProfileMass, headProfileDeg,
    rosserDivisorCoeff_eq_foldr] using hValid

end BuchstabSwitchingK2.FiniteSlabs.HeadProfile16Fold47Real

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineHeadProfile16Fold47Real :
    let block := (BuchstabSwitchingK2.FiniteSlabs.ordFoldBlock 16 47).2
    let primes := (block.map Prod.fst).toFinset
    let rosser := block.reverse.foldr
      (fun q (next : Bool → ℕ → Finset ℕ → ℝ) side k c =>
        match side with
        | false =>
          next false k c -
            if q.2 ≤ k ∧ 3 * q.2 < k ∧ q.1 ∈ c then
              (1 / ((q.1 : ℝ) - 1)) * next true (k - q.2) (c.erase q.1)
            else 0
        | true =>
          next true k c -
            if q.2 ≤ k ∧ q.1 ∈ c then
              (1 / ((q.1 : ℝ) - 1)) * next false (k - q.2) (c.erase q.1)
            else 0)
      (fun _ _ c => if c = ∅ then 1 else 0)
    let valid := fun (prim : Bool) (cap : ℕ) =>
      let table := (BuchstabSwitchingK2.FiniteSlabs.headProf18 16 47 prim).2
      let weight := fun (u : Finset ℕ) =>
        u.prod (fun p => if prim then (p : ℝ) - 2 else (p : ℝ) - 1)
      let bounded := fun (side : Bool) (profile : List (ℤ × ℤ)) =>
        ∀ k ≤ cap,
          let pr := if k < profile.length then profile.getD k (0, 0) else profile.getLastD (0, 0)
          let coeff := BuchstabSwitchingK2.FiniteSlabs.upperConductorCoeff (rosser side k) primes
          0 ≤ pr.1 ∧ 0 ≤ pr.2 ∧
          BuchstabSwitchingK2.FiniteSlabs.fullConductorSum coeff weight primes ≤ (pr.1 : ℝ) * (10 : ℝ) ^ (-18 : ℤ) ∧
          BuchstabSwitchingK2.FiniteSlabs.fullConductorSum coeff
            (fun u => weight u * (block.map fun q => if q.1 ∈ u then (q.2 : ℝ) else 0).sum)
            primes ≤ (pr.2 : ℝ) * (10 : ℝ) ^ (-18 : ℤ)
      table.1 ≠ [] ∧ table.2 ≠ [] ∧ bounded false table.1 ∧ bounded true table.2
    (∀ cap, valid false cap) ∧ (∀ cap, valid true cap) :=
  BuchstabSwitchingK2.FiniteSlabs.HeadProfile16Fold47Real.valid_as_foldr 16 47 BuchstabSwitchingK2.FiniteSlabs.HeadProfile16Fold47Real.foldedHeadProf18_16_47_valid
