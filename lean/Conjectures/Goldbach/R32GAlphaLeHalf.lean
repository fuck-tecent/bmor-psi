import Mathlib

namespace R32AlphaHalf

def Good (n : ℕ) (E : Finset (ℕ × ℕ)) : Prop :=
  (∀ e ∈ E, e.1 ∈ Finset.Icc 1 n ∧ e.2 ∈ Finset.Icc 1 n ∧ e.1 ≠ e.2 ∧ (e.1 + e.2).Prime) ∧
  (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ →
    e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2)

theorem main (n : ℕ) : ∃ E : Finset (ℕ × ℕ), E.card = n / 2 ∧ Good n E := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hn : n ≤ 1
  · refine ⟨∅, by simp; omega, by simp [Good]⟩
  obtain ⟨p, hp, hnp, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hp2 : p ≠ 2 := by omega
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
  obtain ⟨E', hcard', hgood'⟩ := ih (p - n - 1) (by omega)
  set B : Finset (ℕ × ℕ) := (Finset.Icc (p - n) ((p - 1) / 2)).image (fun k => (k, p - k)) with hB
  have hBcard : B.card = (p - 1) / 2 + 1 - (p - n) := by
    rw [hB, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Nat.card_Icc]
  have hmemB : ∀ e ∈ B, p - n ≤ e.1 ∧ e.1 ≤ (p - 1) / 2 ∧ e.2 = p - e.1 := by
    intro e he
    rw [hB, Finset.mem_image] at he
    obtain ⟨k, hk, rfl⟩ := he
    rw [Finset.mem_Icc] at hk
    exact ⟨hk.1, hk.2, rfl⟩
  have hmemE' : ∀ e ∈ E', 1 ≤ e.1 ∧ e.1 ≤ p - n - 1 ∧ 1 ≤ e.2 ∧ e.2 ≤ p - n - 1 := by
    intro e he
    obtain ⟨h1, h2, -, -⟩ := hgood'.1 e he
    rw [Finset.mem_Icc] at h1 h2
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  have hdisj : Disjoint E' B := by
    rw [Finset.disjoint_left]
    intro e he heB
    have := hmemE' e he
    have := hmemB e heB
    omega
  refine ⟨E' ∪ B, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hcard', hBcard]
    omega
  · intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨h1, h2, h3, h4⟩ := hgood'.1 e he
      simp only [Finset.mem_Icc] at h1 h2 ⊢
      refine ⟨⟨h1.1, by omega⟩, ⟨h2.1, by omega⟩, h3, h4⟩
    · obtain ⟨a, b, c⟩ := hmemB e he
      rw [Finset.mem_Icc, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, ?_⟩
      rw [c, Nat.add_sub_cancel' (by omega)]
      exact hp
  · intro e₁ h₁ e₂ h₂ hne
    rcases Finset.mem_union.mp h₁ with h₁ | h₁ <;> rcases Finset.mem_union.mp h₂ with h₂ | h₂
    · exact hgood'.2 e₁ h₁ e₂ h₂ hne
    · have := hmemE' e₁ h₁; have := hmemB e₂ h₂; omega
    · have := hmemB e₁ h₁; have := hmemE' e₂ h₂; omega
    · obtain ⟨a1, b1, c1⟩ := hmemB e₁ h₁
      obtain ⟨a2, b2, c2⟩ := hmemB e₂ h₂
      have h12 : e₁.1 ≠ e₂.1 := by
        intro h
        apply hne
        exact Prod.ext h (by rw [c1, c2, h])
      omega

end R32AlphaHalf

theorem Conjectures.Goldbach.R32GAlphaLeHalf : (by
    classical
    exact ∀ n : ℕ, 4 ≤ n →
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 n →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ (i + j).Prime) → S.card ≤ (n + 1) / 2) := by
  classical
  intro n _ S hS hind
  obtain ⟨E, hEc, hE1, hE2⟩ := R32AlphaHalf.main n
  set V : Finset ℕ := E.biUnion (fun e => {e.1, e.2}) with hV
  have hVcard : V.card = 2 * E.card := by
    rw [hV, Finset.card_biUnion]
    · rw [Finset.sum_const_nat (m := 2)]
      · ring
      intro e he
      exact Finset.card_pair (hE1 e he).2.2.1
    · intro e₁ h₁ e₂ h₂ hne
      have := hE2 e₁ h₁ e₂ h₂ hne
      show Disjoint ({e₁.1, e₁.2} : Finset ℕ) {e₂.1, e₂.2}
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;> simp_all
  have hVsub : V ⊆ Finset.Icc 1 n := by
    intro x hx
    rw [hV, Finset.mem_biUnion] at hx
    obtain ⟨e, he, hx⟩ := hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (hE1 e he).1
    · exact (hE1 e he).2.1
  have h1 : (S ∩ V).card ≤ E.card := by
    calc (S ∩ V).card
        ≤ (E.biUnion (fun e => S.filter (fun x => x = e.1 ∨ x = e.2))).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_inter, hV, Finset.mem_biUnion] at hx
          obtain ⟨hxS, e, he, hxe⟩ := hx
          rw [Finset.mem_biUnion]
          refine ⟨e, he, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
          simp only [Finset.mem_filter]
          exact ⟨hxS, hxe⟩
      _ ≤ ∑ e ∈ E, (S.filter (fun x => x = e.1 ∨ x = e.2)).card := Finset.card_biUnion_le
      _ ≤ ∑ e ∈ E, 1 := by
          apply Finset.sum_le_sum
          intro e he
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_filter] at ha hb
          by_contra hab
          have hp := (hE1 e he).2.2.2
          rcases ha.2 with rfl | rfl <;> rcases hb.2 with h | h
          · exact hab h.symm
          · exact hind _ ha.1 _ hb.1 hab (by rw [h]; exact hp)
          · exact hind _ ha.1 _ hb.1 hab (by rw [h, add_comm]; exact hp)
          · exact hab h.symm
      _ = E.card := by simp
  have h2 : (S \ V).card ≤ n - 2 * E.card := by
    calc (S \ V).card ≤ (Finset.Icc 1 n \ V).card :=
          Finset.card_le_card (Finset.sdiff_subset_sdiff hS le_rfl)
      _ = n - 2 * E.card := by
          rw [Finset.card_sdiff_of_subset hVsub, hVcard, Nat.card_Icc]
          omega
  have h3 : S.card = (S ∩ V).card + (S \ V).card := by
    rw [add_comm, Finset.card_sdiff_add_card_inter]
  have h4 : 2 * E.card ≤ n := by
    have := Finset.card_le_card hVsub
    rw [hVcard, Nat.card_Icc] at this
    omega
  omega
