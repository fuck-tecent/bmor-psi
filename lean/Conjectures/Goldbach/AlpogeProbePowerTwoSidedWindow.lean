import Mathlib

theorem Conjectures.Goldbach.AlpogeProbePowerTwoSidedWindow : (by
  classical
  exact
    ∀ N A H k : ℕ, A+H ≤ N → 2 ≤ k →
     let B := (Finset.Icc (A+1) (A+H)).filter fun x => ∃ p : ℕ, p.Prime ∧ (x=p^k ∨ N-x=p^k)
     (B.card / 2 - 1)^k ≤ H) := by
  classical
  intro N A H k hAHN hk B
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
  have hpack : ∀ L R : ℕ,
      let S := (Finset.Icc L R).filter fun x => ∃ p : ℕ, p.Prime ∧ x = p ^ k
      (S.card - 1) ^ k ≤ R - L := by
    intro L R S
    by_cases hcard : S.card ≤ 1
    · have h0 : S.card - 1 = 0 := by omega
      rw [h0, zero_pow (by omega : k ≠ 0)]
      exact Nat.zero_le _
    · push Not at hcard
      let P : Finset ℕ := (Finset.range (R + 1)).filter fun p => p.Prime ∧ p ^ k ∈ S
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
      have hm_ge : L ≤ m ^ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmk).1).1
      have hM_le : M ^ k ≤ R := (Finset.mem_Icc.mp (Finset.mem_filter.mp hMk).1).2
      have hpow_le : (M - m) ^ k + m ^ k ≤ M ^ k := by
        have h1 := hpow_add (M - m) m k (by omega)
        rwa [Nat.sub_add_cancel hmM] at h1
      calc (S.card - 1) ^ k ≤ (M - m) ^ k := Nat.pow_le_pow_left hdiff k
        _ ≤ M ^ k - m ^ k := by omega
        _ ≤ R - L := by omega
  let B1 := (Finset.Icc (A + 1) (A + H)).filter fun x => ∃ p : ℕ, p.Prime ∧ x = p ^ k
  let B2 := (Finset.Icc (A + 1) (A + H)).filter fun x => ∃ p : ℕ, p.Prime ∧ N - x = p ^ k
  have hBsub : B ⊆ B1 ∪ B2 := by
    intro x hx
    simp only [B, B1, B2, Finset.mem_union, Finset.mem_filter] at hx ⊢
    rcases hx with ⟨hxI, p, hp, h1 | h2⟩
    · exact Or.inl ⟨hxI, p, hp, h1⟩
    · exact Or.inr ⟨hxI, p, hp, h2⟩
  have hBcard : B.card ≤ B1.card + B2.card :=
    (Finset.card_le_card hBsub).trans (Finset.card_union_le B1 B2)
  have hB1 : (B1.card - 1) ^ k ≤ H := (hpack (A + 1) (A + H)).trans (by omega)
  let B2' := (Finset.Icc (N - (A + H)) (N - (A + 1))).filter fun y => ∃ p : ℕ, p.Prime ∧ y = p ^ k
  have hB2_le : B2.card ≤ B2'.card := by
    refine Finset.card_le_card_of_injOn (fun x => N - x) ?_ ?_
    · intro x hx
      simp only [Finset.mem_coe, B2, B2', Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      rcases hx with ⟨⟨hx1, hx2⟩, p, hp, hNx⟩
      exact ⟨⟨by omega, by omega⟩, p, hp, hNx⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, B2, Finset.mem_filter, Finset.mem_Icc] at hx hy
      dsimp only at hxy
      omega
  have hB2 : (B2.card - 1) ^ k ≤ H := by
    calc (B2.card - 1) ^ k ≤ (B2'.card - 1) ^ k := Nat.pow_le_pow_left (Nat.sub_le_sub_right hB2_le 1) k
      _ ≤ (N - (A + 1)) - (N - (A + H)) := hpack (N - (A + H)) (N - (A + 1))
      _ ≤ H := by omega
  rcases le_total B1.card B2.card with hle | hle
  · have hhalf : B.card / 2 ≤ B2.card := by omega
    exact (Nat.pow_le_pow_left (Nat.sub_le_sub_right hhalf 1) k).trans hB2
  · have hhalf : B.card / 2 ≤ B1.card := by omega
    exact (Nat.pow_le_pow_left (Nat.sub_le_sub_right hhalf 1) k).trans hB1
