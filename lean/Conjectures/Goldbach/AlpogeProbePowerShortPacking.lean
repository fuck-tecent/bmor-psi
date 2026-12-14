import Mathlib

theorem Conjectures.Goldbach.AlpogeProbePowerShortPacking : (by
  classical
  exact
    ∀ A H k : ℕ, 2 ≤ k →
      let S := (Finset.Icc (A+1) (A+H)).filter fun x => ∃ p : ℕ, p.Prime ∧ x = p^k
      (S.card-1)^k ≤ H) := by
  classical
  intro A H k hk S
  have hpow_add : ∀ a b m : ℕ, 1 ≤ m → a ^ m + b ^ m ≤ (a + b) ^ m := by
    intro a b m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hmul : a * a ^ n + b * b ^ n ≤ (a + b) * (a ^ n + b ^ n) := by
        have h : (a + b) * (a ^ n + b ^ n) = (a * a ^ n + b * b ^ n) + (a * b ^ n + b * a ^ n) := by ring
        omega
      calc a ^ (n + 1) + b ^ (n + 1) = a * a ^ n + b * b ^ n := by rw [pow_succ', pow_succ']
        _ ≤ (a + b) * (a ^ n + b ^ n) := hmul
        _ ≤ (a + b) * (a + b) ^ n := Nat.mul_le_mul_left (a + b) ih
        _ = (a + b) ^ (n + 1) := by rw [pow_succ']
  by_cases hcard : S.card ≤ 1
  · have h0 : S.card - 1 = 0 := by omega
    rw [h0, zero_pow (by omega : k ≠ 0)]
    exact Nat.zero_le H
  · push Not at hcard
    let P : Finset ℕ := (Finset.range (A + H + 1)).filter fun p => p.Prime ∧ p ^ k ∈ S
    have hS_eq : S = P.image (fun p => p ^ k) := by
      ext x
      simp only [Finset.mem_image, P, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro hx
        have hx' := hx
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hx'
        rcases hx' with ⟨⟨_, hxR⟩, p, hp, rfl⟩
        have hple : p ≤ p ^ k := Nat.le_self_pow (by omega) p
        exact ⟨p, ⟨by omega, hp, hx⟩, rfl⟩
      · rintro ⟨p, ⟨_, _, hpk⟩, rfl⟩
        exact hpk
    have hinj : Function.Injective (fun p : ℕ => p ^ k) := fun a b hab => by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact False.elim ((Nat.pow_lt_pow_left hlt (by omega : k ≠ 0)).ne hab)
      · rfl
      · exact False.elim ((Nat.pow_lt_pow_left hgt (by omega : k ≠ 0)).ne hab.symm)
    have hPcard : P.card = S.card := by
      rw [hS_eq, Finset.card_image_of_injective _ hinj]
    have hPne : P.Nonempty := Finset.card_pos.mp (by omega)
    let m := P.min' hPne
    let M := P.max' hPne
    have hm_mem : m ∈ P := Finset.min'_mem P hPne
    have hM_mem : M ∈ P := Finset.max'_mem P hPne
    have hsub : P ⊆ Finset.Icc m M := fun p hp =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le P p hp, Finset.le_max' P p hp⟩
    have hmM : m ≤ M := Finset.min'_le P M hM_mem
    have hdiff : S.card - 1 ≤ M - m := by
      have h1 : P.card ≤ (Finset.Icc m M).card := Finset.card_le_card hsub
      rw [Nat.card_Icc] at h1
      omega
    have hmk : m ^ k ∈ S := (Finset.mem_filter.mp hm_mem).2.2
    have hMk : M ^ k ∈ S := (Finset.mem_filter.mp hM_mem).2.2
    have hm_ge : A + 1 ≤ m ^ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmk).1).1
    have hM_le : M ^ k ≤ A + H := (Finset.mem_Icc.mp (Finset.mem_filter.mp hMk).1).2
    have hpow_le : (M - m) ^ k + m ^ k ≤ M ^ k := by
      have h1 := hpow_add (M - m) m k (by omega)
      rwa [Nat.sub_add_cancel hmM] at h1
    calc (S.card - 1) ^ k ≤ (M - m) ^ k := Nat.pow_le_pow_left hdiff k
      _ ≤ M ^ k - m ^ k := by omega
      _ ≤ H := by omega
