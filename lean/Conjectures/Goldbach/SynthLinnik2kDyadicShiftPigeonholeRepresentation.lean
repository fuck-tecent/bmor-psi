import Mathlib

private lemma sum_Icc_two_pow (L : ℕ) :
    (∑ v ∈ Finset.Icc 1 L, 2 ^ v) + 2 = 2 ^ (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1)]
    have hpow : 2 ^ (L + 2) = 2 ^ (L + 1) + 2 ^ (L + 1) := by ring
    omega

private lemma two_pow_sum_inj (L : ℕ) :
    ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ Finset.Icc 1 L → T₂ ⊆ Finset.Icc 1 L →
      (∑ v ∈ T₁, 2 ^ v) = (∑ v ∈ T₂, 2 ^ v) → T₁ = T₂ := by
  induction L with
  | zero =>
    intro T₁ T₂ h₁ h₂ _
    have h1 : T₁ = ∅ := Finset.subset_empty.mp (by simpa using h₁)
    have h2 : T₂ = ∅ := Finset.subset_empty.mp (by simpa using h₂)
    exact h1.trans h2.symm
  | succ L ih =>
    intro T₁ T₂ h₁ h₂ hsum
    have hmem_aux : ∀ A B : Finset ℕ, A ⊆ Finset.Icc 1 (L + 1) → B ⊆ Finset.Icc 1 (L + 1) →
        (∑ v ∈ A, 2 ^ v) = (∑ v ∈ B, 2 ^ v) → L + 1 ∈ A → L + 1 ∈ B := by
      intro A B _ hB hAB hA
      by_contra hnot
      have hB' : B ⊆ Finset.Icc 1 L := by
        intro x hx
        have hxI := Finset.mem_Icc.mp (hB hx)
        have hxne : x ≠ L + 1 := fun h => hnot (h ▸ hx)
        exact Finset.mem_Icc.mpr ⟨hxI.1, by omega⟩
      have hle1 : 2 ^ (L + 1) ≤ ∑ v ∈ A, 2 ^ v :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hA
      have hle2 : ∑ v ∈ B, 2 ^ v ≤ ∑ v ∈ Finset.Icc 1 L, 2 ^ v :=
        Finset.sum_le_sum_of_subset hB'
      have hlt : ∑ v ∈ Finset.Icc 1 L, 2 ^ v < 2 ^ (L + 1) := by
        have := sum_Icc_two_pow L
        omega
      omega
    have hiff : L + 1 ∈ T₁ ↔ L + 1 ∈ T₂ :=
      ⟨hmem_aux T₁ T₂ h₁ h₂ hsum, hmem_aux T₂ T₁ h₂ h₁ hsum.symm⟩
    have hsub : ∀ T : Finset ℕ, T ⊆ Finset.Icc 1 (L + 1) → T.erase (L + 1) ⊆ Finset.Icc 1 L := by
      intro T hT x hx
      have hx' := Finset.mem_erase.mp hx
      have hxI := Finset.mem_Icc.mp (hT hx'.2)
      exact Finset.mem_Icc.mpr ⟨hxI.1, by omega⟩
    have herase_sum : (∑ v ∈ T₁.erase (L + 1), 2 ^ v) = ∑ v ∈ T₂.erase (L + 1), 2 ^ v := by
      by_cases hL : L + 1 ∈ T₁
      · have hL2 : L + 1 ∈ T₂ := hiff.mp hL
        have hs1 := Finset.add_sum_erase T₁ (fun v => 2 ^ v) hL
        have hs2 := Finset.add_sum_erase T₂ (fun v => 2 ^ v) hL2
        omega
      · have hL2 : L + 1 ∉ T₂ := mt hiff.mpr hL
        rw [Finset.erase_eq_of_notMem hL, Finset.erase_eq_of_notMem hL2]
        exact hsum
    have heq : T₁.erase (L + 1) = T₂.erase (L + 1) :=
      ih _ _ (hsub T₁ h₁) (hsub T₂ h₂) herase_sum
    ext x
    by_cases hx : x = L + 1
    · subst hx; exact hiff
    · have := Finset.ext_iff.mp heq x
      simpa [Finset.mem_erase, hx] using this

theorem Conjectures.Goldbach.SynthLinnik2kDyadicShiftPigeonholeRepresentation : (letI := Classical.propDecidable;
∀ (N H L K : ℕ),
  2 ∣ N → 1 ≤ K → K ≤ L → 2 ^ (L + 1) ≤ H → H < N →
  ((Finset.Ioc (N - H) N).filter (fun m : ℕ =>
    2 ∣ m ∧ ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = m)).card <
    Nat.choose L K →
  ∃ (p₁ p₂ : ℕ) (T : Finset ℕ),
    Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ T ⊆ Finset.Icc 1 L ∧ T.card = K ∧
    p₁ + p₂ + (∑ v ∈ T, 2 ^ v) = N) := by
  classical
  intro N H L K hN2 hK1 hKL hHL hHN hcard
  let S : Finset (Finset ℕ) := (Finset.Icc 1 L).powersetCard K
  let f : Finset ℕ → ℕ := fun T => N - ∑ v ∈ T, 2 ^ v
  let Bad : Finset ℕ := (Finset.Ioc (N - H) N).filter (fun m : ℕ =>
    2 ∣ m ∧ ¬ ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁ + p₂ = m)
  have hsum_lt : ∀ T ∈ S, ∑ v ∈ T, 2 ^ v < H := by
    intro T hT
    have hsub : T ⊆ Finset.Icc 1 L := (Finset.mem_powersetCard.mp hT).1
    have hle : ∑ v ∈ T, 2 ^ v ≤ ∑ v ∈ Finset.Icc 1 L, 2 ^ v :=
      Finset.sum_le_sum_of_subset hsub
    have hpow := sum_Icc_two_pow L
    omega
  have hdvd : ∀ T ∈ S, 2 ∣ ∑ v ∈ T, 2 ^ v := by
    intro T hT
    apply Finset.dvd_sum
    intro v hv
    have hsub : T ⊆ Finset.Icc 1 L := (Finset.mem_powersetCard.mp hT).1
    have hv1 : 1 ≤ v := (Finset.mem_Icc.mp (hsub hv)).1
    exact dvd_pow_self 2 (by omega)
  by_contra hno
  have himg : S.image f ⊆ Bad := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨T, hT, rfl⟩
    have hTsub : T ⊆ Finset.Icc 1 L := (Finset.mem_powersetCard.mp hT).1
    have hTcard : T.card = K := (Finset.mem_powersetCard.mp hT).2
    have hs_lt_H : ∑ v ∈ T, 2 ^ v < H := hsum_lt T hT
    have hs_lt_N : ∑ v ∈ T, 2 ^ v < N := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by dsimp [f]; omega, Nat.sub_le _ _⟩, ?_, ?_⟩
    · exact Nat.dvd_sub hN2 (hdvd T hT)
    · rintro ⟨p₁, p₂, hp₁, hp₂, hsum⟩
      dsimp [f] at hsum
      apply hno
      exact ⟨p₁, p₂, T, hp₁, hp₂, hTsub, hTcard, by omega⟩
  have hinj : Set.InjOn f S := by
    intro T₁ hT₁ T₂ hT₂ heq
    have h1 : ∑ v ∈ T₁, 2 ^ v < N := lt_trans (hsum_lt T₁ hT₁) hHN
    have h2 : ∑ v ∈ T₂, 2 ^ v < N := lt_trans (hsum_lt T₂ hT₂) hHN
    have hsum_eq : ∑ v ∈ T₁, 2 ^ v = ∑ v ∈ T₂, 2 ^ v := by
      dsimp [f] at heq
      omega
    exact two_pow_sum_inj L T₁ T₂
      (Finset.mem_powersetCard.mp hT₁).1
      (Finset.mem_powersetCard.mp hT₂).1
      hsum_eq
  have hS_card : S.card = Nat.choose L K := by
    simp [S, Finset.card_powersetCard, Nat.card_Icc]
  have hle : S.card ≤ Bad.card := by
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Bad.card := Finset.card_le_card himg
  rw [hS_card] at hle
  have hBad : Bad.card < Nat.choose L K := by convert hcard
  exact absurd hle (not_le_of_gt hBad)