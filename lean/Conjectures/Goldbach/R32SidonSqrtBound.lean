import Mathlib

theorem Conjectures.Goldbach.R32SidonSqrtBound : (by
    classical
    have Sidon : Finset ℕ → Prop := fun A =>
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d →
        Multiset.ofList [a, b] = Multiset.ofList [c, d]
    exact ∀ (N : ℕ) (A : Finset ℕ), A ⊆ Finset.Icc 1 N → Sidon A →
      A.card ≤ Nat.sqrt (2 * N) + 1) := by
  dsimp only
  intro N A hA hs
  let d : ℕ × ℕ → ℤ := fun t => (t.1 : ℤ) - t.2
  have hcard : A.offDiag.card ≤ (Finset.Icc (-(N : ℤ)) N).card := by
    apply Finset.card_le_card_of_injOn d
    · rintro ⟨a,b⟩ ht
      obtain ⟨ha,hb,_⟩ := Finset.mem_offDiag.mp ht
      have haN := (Finset.mem_Icc.mp (hA ha)).2
      have hbN := (Finset.mem_Icc.mp (hA hb)).2
      apply Finset.mem_Icc.mpr
      dsimp [d]
      omega
    · rintro ⟨a,b⟩ hab ⟨c,e⟩ hce heq
      obtain ⟨ha,hb,hab'⟩ := Finset.mem_offDiag.mp hab
      obtain ⟨hc,he,_⟩ := Finset.mem_offDiag.mp hce
      change (a : ℤ) - b = (c : ℤ) - e at heq
      have hm := hs a ha e he c hc b hb (by omega)
      have hmem : a ∈ Multiset.ofList [c,b] := hm ▸ (by simp : a ∈ Multiset.ofList [a,e])
      have hac : a = c ∨ a = b := by simpa using hmem
      exact Prod.ext (hac.resolve_right hab') (by omega)
  rw [Finset.offDiag_card, Int.card_Icc] at hcard
  have h : (A.card - 1) ^ 2 ≤ 2 * N := by
    cases hk : A.card with
    | zero => simp
    | succ k =>
      rw [hk] at hcard
      simp only [Nat.add_one_sub_one]
      by_cases hzero : k = 0
      · simp [hzero]
      · have hl : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
        simp_all [Nat.succ_eq_add_one, Nat.add_mul, Nat.mul_add, pow_two]
        omega
  have := Nat.le_sqrt'.2 h
  omega
