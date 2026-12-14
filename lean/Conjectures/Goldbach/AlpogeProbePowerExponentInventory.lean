import Mathlib

theorem Conjectures.Goldbach.AlpogeProbePowerExponentInventory : (by
  classical
  exact
    ∀ N : ℕ,
    let T := (Finset.Icc 1 (N-1)).filter fun x => ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ x = p^k
    T.card = ∑ k ∈ Finset.Icc 2 (Nat.log 2 N),
      ((Finset.range N).filter fun p => p.Prime ∧ p^k < N).card) := by
  classical
  intro N T
  let f : ℕ → Finset ℕ := fun k =>
    ((Finset.range N).filter fun p => p.Prime ∧ p ^ k < N).image (fun p => p ^ k)
  have hT_eq : T = (Finset.Icc 2 (Nat.log 2 N)).biUnion f := by
    ext x
    simp only [T, Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, f, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hx1, hxN⟩, p, k, hp, hk2, rfl⟩
      have hlt : p ^ k < N := by omega
      have h2k : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
      have hk_le : k ≤ Nat.log 2 N := Nat.le_log_of_pow_le Nat.one_lt_two (h2k.trans hlt.le)
      have hp_lt : p < N := lt_of_le_of_lt (Nat.le_self_pow (by omega) p) hlt
      exact ⟨k, ⟨hk2, hk_le⟩, p, ⟨hp_lt, hp, hlt⟩, rfl⟩
    · rintro ⟨k, ⟨hk2, _⟩, p, ⟨_, hp, hlt⟩, rfl⟩
      have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      exact ⟨⟨h1, by omega⟩, p, k, hp, hk2, rfl⟩
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 2 (Nat.log 2 N) : Set ℕ) f := by
    intro k1 hk1 k2 hk2 hne
    change Disjoint (f k1) (f k2)
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [f, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx1 hx2
    rcases hx1 with ⟨p1, ⟨_, hp1, _⟩, rfl⟩
    rcases hx2 with ⟨p2, ⟨_, hp2, _⟩, heq⟩
    have hdvd : p1 ∣ p2 ^ k2 := by
      rw [heq]
      exact dvd_pow_self p1 (by simp only [Finset.mem_coe, Finset.mem_Icc] at hk1; omega)
    have hp_eq : p1 = p2 := (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp (hp1.dvd_of_dvd_pow hdvd)
    subst hp_eq
    exact hne (Nat.pow_right_injective hp1.two_le heq.symm)
  rw [hT_eq, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
  refine Finset.card_image_of_injective _ fun a b hab => ?_
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exact False.elim ((Nat.pow_lt_pow_left hlt (by omega : k ≠ 0)).ne hab)
  · rfl
  · exact False.elim ((Nat.pow_lt_pow_left hgt (by omega : k ≠ 0)).ne hab.symm)
