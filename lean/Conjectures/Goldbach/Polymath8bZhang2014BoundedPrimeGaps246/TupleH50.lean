import Conjectures.Goldbach.Polymath8bZhang2014BoundedPrimeGaps246.Base

namespace Polymath246
noncomputable section
open Finset BigOperators

private lemma blk1_prime_le_50_cases {p : ℕ} (hp : p.Prime) (hle : p ≤ 50) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨
      p = 23 ∨ p = 29 ∨ p = 31 ∨ p = 37 ∨ p = 41 ∨ p = 43 ∨ p = 47 := by
  have hmem : p ∈ Finset.Icc 2 50 := Finset.mem_Icc.mpr ⟨hp.two_le, hle⟩
  have hdec : ∀ q ∈ Finset.Icc 2 50,
      q % 2 ≠ 0 → q % 3 ≠ 0 → q % 5 ≠ 0 → q % 7 ≠ 0 →
      q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨
        q = 41 ∨ q = 43 ∨ q = 47 := by decide
  by_cases h2 : p = 2
  · exact Or.inl h2
  by_cases h3 : p = 3
  · exact Or.inr (Or.inl h3)
  by_cases h5 : p = 5
  · exact Or.inr (Or.inr (Or.inl h5))
  by_cases h7 : p = 7
  · exact Or.inr (Or.inr (Or.inr (Or.inl h7)))
  have hm2 : p % 2 ≠ 0 := fun h =>
    h2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have hm3 : p % 3 ≠ 0 := fun h =>
    h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have hm5 : p % 5 ≠ 0 := fun h =>
    h5 ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  have hm7 : p % 7 ≠ 0 := fun h =>
    h7 ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  exact Or.inr (Or.inr (Or.inr (Or.inr (hdec p hmem hm2 hm3 hm5 hm7))))

private lemma blk1_image_mod_card_lt_of_missing {H : Finset ℕ} {p r : ℕ}
    (hr : r < p) (hmiss : ∀ h ∈ H, h % p ≠ r) :
    (H.image (fun h : ℕ => h % p)).card < p := by
  have hp_pos : 0 < p := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have hsub : H.image (fun h : ℕ => h % p) ⊆ (Finset.range p).erase r := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨h, hh, rfl⟩
    exact Finset.mem_erase.mpr ⟨hmiss h hh, Finset.mem_range.mpr (Nat.mod_lt h hp_pos)⟩
  have hcard_le : (H.image (fun h : ℕ => h % p)).card ≤ ((Finset.range p).erase r).card :=
    Finset.card_le_card hsub
  have hr_mem : r ∈ Finset.range p := Finset.mem_range.mpr hr
  rw [Finset.card_erase_of_mem hr_mem, Finset.card_range] at hcard_le
  omega

/-- Explicit admissible 50-tuple H50 in [0, 246]. -/
theorem H50_properties :
    H50.card = 50 ∧ 0 ∈ H50 ∧ 246 ∈ H50 ∧ (∀ h ∈ H50, h ≤ 246) ∧
      (∀ p : ℕ, p.Prime → ((H50.image (fun h : ℕ => h % p)).card < p)) := by
  have hcard : H50.card = 50 := by decide
  have h0 : 0 ∈ H50 := by decide
  have h246 : 246 ∈ H50 := by decide
  have hle : ∀ h ∈ H50, h ≤ 246 := by decide
  refine ⟨hcard, h0, h246, hle, ?_⟩
  intro p hp
  by_cases hgt : 50 < p
  · exact Finset.card_image_le.trans_lt (by rw [hcard]; exact hgt)
  · have hp_le : p ≤ 50 := Nat.le_of_not_lt hgt
    rcases blk1_prime_le_50_cases hp hp_le with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact blk1_image_mod_card_lt_of_missing (r := 1) (by omega) (by decide)
    · exact blk1_image_mod_card_lt_of_missing (r := 2) (by omega) (by decide)
    · exact blk1_image_mod_card_lt_of_missing (r := 2) (by omega) (by decide)
    · exact blk1_image_mod_card_lt_of_missing (r := 5) (by omega) (by decide)
    · exact blk1_image_mod_card_lt_of_missing (r := 10) (by omega) (by decide)
    · exact blk1_image_mod_card_lt_of_missing (r := 11) (by omega) (by decide)
    · exact blk1_image_mod_card_lt_of_missing (r := 1) (by omega) (by decide)
    · exact blk1_image_mod_card_lt_of_missing (r := 9) (by omega) (by decide)
    · exact blk1_image_mod_card_lt_of_missing (r := 5) (by omega) (by decide)
    · exact blk1_image_mod_card_lt_of_missing (r := 9) (by omega) (by decide)
    · exact blk1_image_mod_card_lt_of_missing (r := 14) (by omega) (by decide)
    · exact blk1_image_mod_card_lt_of_missing (r := 1) (by omega) (by decide)
    · exact blk1_image_mod_card_lt_of_missing (r := 1) (by omega) (by decide)
    · exact blk1_image_mod_card_lt_of_missing (r := 9) (by omega) (by decide)
    · exact blk1_image_mod_card_lt_of_missing (r := 18) (by omega) (by decide)

/-- Bridge from Finset admissibility to indexed TZPS.Admissible on Fin 50. -/
theorem finset_admissible_to_TZPS (H : Finset ℕ) (hcard : H.card = 50)
    (hadm : ∀ p : ℕ, p.Prime → ((H.image (fun h : ℕ => h % p)).card < p)) :
    ∃ h : Fin 50 → ℕ,
      Function.Injective h ∧
      (∀ i : Fin 50, h i ∈ H) ∧
      (∀ x ∈ H, ∃ i : Fin 50, h i = x) ∧
      TZPS.Admissible h := by
  let e : {x // x ∈ H} ≃ Fin 50 := H.equivFinOfCardEq hcard
  let h : Fin 50 → ℕ := fun i => (e.symm i).1
  have hinj : Function.Injective h := by
    intro i j hij
    exact e.symm.injective (Subtype.ext hij)
  have hmem : ∀ i : Fin 50, h i ∈ H := fun i => (e.symm i).2
  have hsurj : ∀ x ∈ H, ∃ i : Fin 50, h i = x := by
    intro x hx
    refine ⟨e ⟨x, hx⟩, ?_⟩
    change (e.symm (e ⟨x, hx⟩)).1 = x
    rw [Equiv.symm_apply_apply]
  have hadm_h : TZPS.Admissible h := by
    intro p hp
    have hlt : (H.image (fun x : ℕ => x % p)).card < p := hadm p hp
    have hnot_sub : ¬ Finset.range p ⊆ H.image (fun x : ℕ => x % p) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [Finset.card_range] at hle
      omega
    obtain ⟨r0, hr0_range, hr0_not_mem⟩ := Finset.not_subset.mp hnot_sub
    have hr0_lt : r0 < p := Finset.mem_range.mp hr0_range
    refine ⟨p - r0, ?_⟩
    intro i hdvd
    have hmod_zero : ((p - r0) + h i) % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hdvd
    have hmod_eq : ((p - r0) + h i % p) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hmod_zero]
    have hdvd_mod : p ∣ (p - r0) + h i % p := Nat.dvd_of_mod_eq_zero hmod_eq
    rcases hdvd_mod with ⟨k, hk⟩
    have hhi_lt : h i % p < p := Nat.mod_lt (h i) hp.pos
    have hk_eq : k = 1 := by
      rcases k with _ | _ | k
      · omega
      · rfl
      · have h2p : 2 * p ≤ p * (k + 1 + 1) := by
          rw [mul_comm 2 p]
          exact Nat.mul_le_mul_left p (by omega)
        omega
    have hsum_eq : (p - r0) + h i % p = p := by
      rw [hk, hk_eq, mul_one]
    have hhi_eq : h i % p = r0 := by omega
    exact hr0_not_mem (Finset.mem_image.mpr ⟨h i, hmem i, hhi_eq⟩)
  exact ⟨h, hinj, hmem, hsurj, hadm_h⟩

/-- Reduction of Part (3) (bounded prime gaps <= 246) from Part (1) (DHL[50, 2]) and H50_properties. -/
theorem prime_gap_246_of_dhl50
    (hdhl : ∀ H : Finset ℕ,
      H.card = 50 →
      (∀ p : ℕ, p.Prime → ((H.image (fun h : ℕ => h % p)).card < p)) →
      ∀ N₀ : ℕ,
        ∃ n : ℕ, N₀ ≤ n ∧
          2 ≤ ((H.filter (fun h : ℕ => (n + h).Prime)).card)) :
    ∀ N₀ : ℕ,
      ∃ (p q : ℕ),
        N₀ ≤ p ∧ p < q ∧ q - p ≤ 246 ∧ p.Prime ∧ q.Prime := by
  intro N₀
  obtain ⟨hcard, _, _, hle246, hadm⟩ := H50_properties
  obtain ⟨n, hn, h2⟩ := hdhl H50 hcard hadm N₀
  have h1lt : 1 < (H50.filter (fun h : ℕ => (n + h).Prime)).card := by omega
  obtain ⟨h1, hh1, h2_val, hh2, hne⟩ := Finset.one_lt_card.mp h1lt
  rcases Finset.mem_filter.mp hh1 with ⟨h1_mem, hp1⟩
  rcases Finset.mem_filter.mp hh2 with ⟨h2_mem, hp2⟩
  have h1_le : h1 ≤ 246 := hle246 h1 h1_mem
  have h2_le : h2_val ≤ 246 := hle246 h2_val h2_mem
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨n + h1, n + h2_val, by omega, by omega, by omega, hp1, hp2⟩
  · exact ⟨n + h2_val, n + h1, by omega, by omega, by omega, hp2, hp1⟩

end
end Polymath246

