import Mathlib

open Finset

theorem Conjectures.Erdos.SmoothTriplesClosedThresholdPrefixDiscrepancy : (by
  classical
  exact
    let S := fun (X : ℝ) (n : ℕ) =>
      ∀ p : ℕ, p.Prime → p ∣ n → ((p ^ 2 : ℕ) : ℝ) ≤ X
    let x : ℝ → ℕ → ℤ := fun X n => if 0 < n ∧ S X n then 1 else 0
    ∀ X Y : ℝ, 0 ≤ Y → Y ≤ X →
      ((Finset.Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => x X n ≠ x Y n)).card ≤
        ⌊Real.sqrt Y⌋₊ * Nat.primeCounting ⌊Real.sqrt X⌋₊) := by
  classical
  intro S x X Y hY hYX
  let K := Icc 1 ⌊Real.sqrt Y⌋₊
  let P := (range (⌊Real.sqrt X⌋₊ + 1)).filter Nat.Prime
  let f := fun z : ℕ × ℕ => z.2 * z.1
  have hs : ((Icc 1 ⌊Y⌋₊).filter (fun n : ℕ => x X n ≠ x Y n)) ⊆
      (K ×ˢ P).image f := by
    intro n hn
    obtain ⟨hnI, hne⟩ := mem_filter.mp hn
    obtain ⟨hn1, hnY⟩ := mem_Icc.mp hnI
    have hn0 : 0 < n := hn1
    have hny : (n : ℝ) ≤ Y := (Nat.le_floor_iff hY).mp hnY
    have hbad : ¬ S Y n := by
      intro h
      have h' : S X n := fun p hp hd => (h p hp hd).trans hYX
      exact hne (by simp [x, hn0, h, h'])
    have hgood : S X n := by
      by_contra h
      exact hne (by simp [x, h, hbad])
    unfold S at hbad
    push Not at hbad
    obtain ⟨p, hp, hd, hl⟩ := hbad
    have hu := hgood p hp hd
    have hpp : p ≤ ⌊Real.sqrt X⌋₊ := by
      apply Nat.le_floor
      apply (Real.le_sqrt (by positivity) (hY.trans hYX)).2
      simpa using hu
    obtain ⟨k, rfl⟩ := hd
    have hkk : k ^ 2 ≤ p * k := by
      have hlt : p * k < p ^ 2 := by exact_mod_cast hny.trans_lt hl
      have hkp : k ≤ p := by
        by_contra! h
        exact (not_le.mpr hlt) (by rw [pow_two]; exact Nat.mul_le_mul_left p h.le)
      rw [pow_two]
      exact Nat.mul_le_mul_right k hkp
    have hk : k ≤ ⌊Real.sqrt Y⌋₊ := by
      apply Nat.le_floor
      apply (Real.le_sqrt (by positivity) hY).2
      exact le_trans (by exact_mod_cast hkk : (k : ℝ)^2 ≤ ((p*k : ℕ) : ℝ)) hny
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero (fun h => by simp [h] at hn0)
    exact mem_image.mpr ⟨(k,p), mem_product.mpr ⟨mem_Icc.mpr ⟨hk1, hk⟩,
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpp), hp⟩⟩, rfl⟩
  have hcard : P.card = Nat.primeCounting ⌊Real.sqrt X⌋₊ := by
    unfold P
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [card_product, hcard]
  simp [K]
