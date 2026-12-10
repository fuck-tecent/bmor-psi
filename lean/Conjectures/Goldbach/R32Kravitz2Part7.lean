import Mathlib

open scoped Pointwise

theorem Conjectures.Goldbach.R32Kravitz2Part7 : (by
    classical
    exact ∀ (p : ℕ) [NeZero p], p.Prime → 3 < p → ∀ A : Finset (ZMod p),
      (∃ c : ZMod p, ¬ ∃ a₁ a₂ a₃ a₄ : ZMod p,
        a₁ ∈ A ∧ a₂ ∈ A ∧ a₃ ∈ A ∧ a₄ ∈ A ∧ a₁ + a₂ - a₃ - a₄ = c) →
      7 * A.card ≤ 2 * p) := by

  classical
  intro p _ hp hp3 A h
  by_contra hcon
  have hgt : 2 * p < 7 * A.card := by omega
  obtain ⟨c, hc⟩ := h
  have hp5 : 5 ≤ p := by
    have h2 := hp.two_le
    rcases hp.eq_two_or_odd with h | h
    · omega
    · omega
  have hAne : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp at hgt
    · exact hne
  have h64 : p + 3 ≤ 4 * A.card := by
    by_contra hbad
    push Not at hbad
    have hp10 : p ≤ 10 := by omega
    interval_cases p <;> first | omega | exact absurd hp (by decide)
  set T : Finset (ZMod p) := A.image (fun a => -a) with hTdef
  have hTne : T.Nonempty := hAne.image _
  have hTcard : T.card = A.card := Finset.card_image_of_injective _ neg_injective
  have hSne : (A + T).Nonempty := hAne.add hTne
  have hScard : p + 1 ≤ 2 * (A + T).card := by
    have hcd := ZMod.cauchy_davenport hp hAne hTne
    rw [hTcard] at hcd
    have h1 : p + 1 ≤ 2 * min p (A.card + A.card - 1) := by omega
    omega
  have hSSeq : (A + T) + (A + T) = Finset.univ := by
    have hcd2 := ZMod.cauchy_davenport hp hSne hSne
    have hbig : p ≤ (A + T).card + (A + T).card - 1 := by omega
    rw [min_eq_left hbig] at hcd2
    have hle : ((A + T) + (A + T)).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    rw [ZMod.card] at hle
    refine Finset.eq_univ_of_card _ ?_
    rw [ZMod.card]
    omega
  have hmem : c ∈ (A + T) + (A + T) := by rw [hSSeq]; exact Finset.mem_univ c
  rw [Finset.mem_add] at hmem
  obtain ⟨s1, hs1, s2, hs2, hs12⟩ := hmem
  rw [Finset.mem_add] at hs1 hs2
  obtain ⟨a1, ha1, t1, ht1, rfl⟩ := hs1
  obtain ⟨a2, ha2, t2, ht2, rfl⟩ := hs2
  rw [hTdef] at ht1 ht2
  rw [Finset.mem_image] at ht1 ht2
  obtain ⟨a3, ha3, h3⟩ := ht1
  obtain ⟨a4, ha4, h4⟩ := ht2
  rw [← h3, ← h4] at hs12
  exact hc ⟨a1, a2, a3, a4, ha1, ha2, ha3, ha4, by rw [← hs12]; ring⟩
