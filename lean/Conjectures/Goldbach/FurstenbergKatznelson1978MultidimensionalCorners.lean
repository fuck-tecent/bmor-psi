import Mathlib

namespace CornersAdapter

open Finset

theorem main (δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∀ A : Finset (ℕ × ℕ),
      (∀ p ∈ A, p.1 < N ∧ p.2 < N) →
      δ * ((N : ℝ) ^ 2) ≤ (A.card : ℝ) →
      ∃ x y d : ℕ, 0 < d ∧ (x, y) ∈ A ∧ (x + d, y) ∈ A ∧ (x, y + d) ∈ A := by
  classical
  refine ⟨max (cornersTheoremBound (δ ^ 2 / 4 / 9)) 1, fun N hN A hA hcard => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNb : cornersTheoremBound (δ ^ 2 / 4 / 9) ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  let t : Finset (ℕ × ℕ) := range (2 * N) ×ˢ range (2 * N)
  let f : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun p => (p.1.1 + p.2.1, p.1.2 + p.2.2)
  have hmaps : ∀ p ∈ A ×ˢ A, f p ∈ t := by
    intro p hp
    rw [mem_product] at hp
    have h1 := hA _ hp.1
    have h2 := hA _ hp.2
    simp only [t, f, mem_product, mem_range]
    omega
  have htne : t.Nonempty := ⟨(0, 0), by simp only [t, mem_product, mem_range]; omega⟩
  have htcard : (t.card : ℝ) = 4 * (N : ℝ) ^ 2 := by
    simp only [t, card_product, card_range]
    push_cast
    ring
  have hmul : (4 * (N : ℝ) ^ 2) * ((A.card : ℝ) ^ 2 / (4 * (N : ℝ) ^ 2)) = (A.card : ℝ) ^ 2 := by
    field_simp
  obtain ⟨v, hv, hvb⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to
    (b := (A.card : ℝ) ^ 2 / (4 * (N : ℝ) ^ 2)) hmaps htne (by
      rw [nsmul_eq_mul, htcard, hmul, card_product]
      push_cast
      exact le_of_eq (by ring))
  let B : Finset (ℕ × ℕ) :=
    A.filter (fun a => a.1 ≤ v.1 ∧ a.2 ≤ v.2 ∧ (v.1 - a.1, v.2 - a.2) ∈ A)
  have hfib : ((A ×ˢ A).filter (fun p => f p = v)).card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun p => p.1)
    · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hp
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      obtain ⟨hpA, hpv⟩ := hp'
      rw [mem_product] at hpA
      simp only [f] at hpv
      subst hpv
      refine mem_filter.mpr ?_
      refine ⟨hpA.1, Nat.le_add_right _ _, Nat.le_add_right _ _, ?_⟩
      simpa using hpA.2
    · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hp ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩ hq hpq
      have hp' := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2
      have hq' := (Finset.mem_filter.mp (Finset.mem_coe.mp hq)).2
      simp only [f] at hp' hq'
      rw [← hq'] at hp'
      simp only [Prod.mk.injEq] at hp' hpq ⊢
      omega
  have hBcard : δ ^ 2 / 4 * (N : ℝ) ^ 2 ≤ (B.card : ℝ) := by
    have h2 : (δ * (N : ℝ) ^ 2) ^ 2 ≤ (A.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hcard 2
    have h3 : δ ^ 2 / 4 * (N : ℝ) ^ 2 ≤ (A.card : ℝ) ^ 2 / (4 * (N : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      calc δ ^ 2 / 4 * (N : ℝ) ^ 2 * (4 * (N : ℝ) ^ 2) = (δ * (N : ℝ) ^ 2) ^ 2 := by ring
        _ ≤ _ := h2
    have h4 : (((A ×ˢ A).filter (fun p => f p = v)).card : ℝ) ≤ (B.card : ℝ) := by
      exact_mod_cast hfib
    exact h3.trans (hvb.trans h4)
  have hBsub : B ⊆ range N ×ˢ range N := by
    intro a ha
    have := hA a (mem_filter.mp ha).1
    simp only [mem_product, mem_range]
    exact this
  have hnc := corners_theorem_nat (ε := δ ^ 2 / 4) (by positivity) hNb B hBsub hBcard
  simp only [IsCornerFree, not_forall] at hnc
  obtain ⟨x₁, y₁, x₂, y₂, hc, hne⟩ := hnc
  have h1 := mem_filter.mp (mem_coe.mp hc.fst_fst_mem)
  have h2 := mem_filter.mp (mem_coe.mp hc.fst_snd_mem)
  have h3 := mem_filter.mp (mem_coe.mp hc.snd_fst_mem)
  have h4 := hc.add_eq_add
  simp only at h1 h2 h3
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨x₁, y₁, x₂ - x₁, by omega, h1.1, ?_, ?_⟩
    · have e : x₁ + (x₂ - x₁) = x₂ := by omega
      rw [e]; exact h3.1
    · have e : y₁ + (x₂ - x₁) = y₂ := by omega
      rw [e]; exact h2.1
  · refine ⟨v.1 - x₁, v.2 - y₁, x₁ - x₂, by omega, h1.2.2.2, ?_, ?_⟩
    · have e : v.1 - x₁ + (x₁ - x₂) = v.1 - x₂ := by omega
      rw [e]; exact h3.2.2.2
    · have e : v.2 - y₁ + (x₁ - x₂) = v.2 - y₂ := by omega
      rw [e]; exact h2.2.2.2

end CornersAdapter

theorem Conjectures.Goldbach.FurstenbergKatznelson1978MultidimensionalCorners : (letI := Classical.propDecidable;
∀ δ : ℝ, 0 < δ →
  ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∀ A : Finset (ℕ × ℕ),
      (∀ p ∈ A, p.1 < N ∧ p.2 < N) →
      δ * ((N : ℝ) ^ 2) ≤ (A.card : ℝ) →
      ∃ x y d : ℕ, 0 < d ∧ (x, y) ∈ A ∧ (x + d, y) ∈ A ∧ (x, y + d) ∈ A) := by
  exact CornersAdapter.main
