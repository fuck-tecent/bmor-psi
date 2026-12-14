import Mathlib

/-
Independent proof of a statement motivated by Visio-Vanitas and collaborators.
Visio-Vanitas/buchstab-switching/blob/bd6b2eeb802459cd7be6f2c1a357faed43134ae9/1+a/OnePlusA/Sieve/MultiBandSieve.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabMultibandSieve :
    (by
  classical
  exact
    ∀ (N M R : ℕ) (P : Finset ℕ) (band : ℕ → Fin M)
        (root : Fin R → Fin M) (a : Fin R → ℕ) (b : Fin M → ℕ)
        (c : Fin M → Fin M → ℕ) (d : Fin M → Fin M → Fin M → ℕ) (D : ℕ),
      let S := P.filter (fun p => p.Prime ∧ 2 ≤ N-p)
      let v := fun (L : List ℕ) (i : Fin M) => L.countP (fun q => decide (band q = i))
      let e := fun (i j : Fin M) => if i = j then (1 : ℕ) else 0
      let pair := fun (f : Fin M → ℕ) (i j : Fin M) =>
        if j ≤ i then (if i = j then (f i).choose 2 else f i * f j) else 0
      let triple := fun (f : Fin M → ℕ) (i j k : Fin M) =>
        if k ≤ j ∧ j ≤ i then
          (if i = j ∧ j = k then (f i).choose 3
           else if i = j then (f i).choose 2 * f k
           else if j = k then f i * (f j).choose 2
           else f i * f j * f k) else 0
      let w := fun (f : Fin M → ℕ) =>
        (∑ r : Fin R, if (∀ i < root r, f i = 0) then (a r : ℤ) else 0) -
        (∑ i : Fin M, (b i : ℤ) * (f i : ℤ)) +
        (∑ i : Fin M, ∑ j : Fin M, (c i j : ℤ) * (pair f i j : ℤ)) -
        (∑ i : Fin M, ∑ j : Fin M, ∑ k : Fin M, (d i j k : ℤ) * (triple f i j k : ℤ))
      w (fun _ => 0) ≤ (D : ℤ) →
      (∀ i, w (e i) ≤ (D : ℤ)) →
      (∀ i j, j ≤ i → w (fun t => e i t + e j t) ≤ (D : ℤ)) →
      let factors := fun p : ℕ => (N-p).primeFactorsList
      let W := fun p : ℕ => w (v (factors p))
      (∑ p ∈ S, W p) - (∑ p ∈ S, if 3 ≤ (factors p).length then max 0 (W p) else 0) ≤
        (D : ℤ) * ((S.filter fun p => (factors p).length ≤ 2).card : ℤ)) := by
  classical
  intro N M R P band root a b c d D S v e pair triple w hZero hOne hTwo factors W
  have hSmall (L : List ℕ) (hL : L.length ≤ 2) : w (v L) ≤ (D : ℤ) := by
    cases L with
    | nil =>
      have hVector : v [] = fun _ => 0 := by funext i; simp [v]
      rw [hVector]
      exact hZero
    | cons q tail =>
      cases tail with
      | nil =>
        have hVector : v [q] = e (band q) := by
          funext i
          by_cases hq : band q = i <;> simp [v, e, List.countP_cons, hq]
        rw [hVector]
        exact hOne (band q)
      | cons r tail =>
        have hTail : tail = [] := by
          apply List.eq_nil_of_length_eq_zero
          simp only [List.length_cons] at hL
          omega
        subst tail
        have hVector : v [q, r] = fun t => e (band q) t + e (band r) t := by
          funext i
          by_cases hq : band q = i <;> by_cases hr : band r = i <;>
            simp [v, e, List.countP_cons, hq, hr]
        rw [hVector]
        rcases le_total (band r) (band q) with h | h
        · exact hTwo (band q) (band r) h
        · simpa only [add_comm] using hTwo (band r) (band q) h
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ S, if (factors p).length ≤ 2 then (D : ℤ) else 0 := by
      apply Finset.sum_le_sum
      intro p _
      by_cases h : (factors p).length ≤ 2
      · have hNot : ¬ 3 ≤ (factors p).length := by omega
        simpa only [h, hNot, if_true, if_false, sub_zero] using hSmall (factors p) h
      · have hLarge : 3 ≤ (factors p).length := by omega
        simp only [h, hLarge, if_true, if_false]
        exact sub_nonpos.mpr (le_max_right _ _)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul, mul_comm]
