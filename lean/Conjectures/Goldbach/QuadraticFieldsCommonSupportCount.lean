import Mathlib

theorem Conjectures.Goldbach.QuadraticFieldsCommonSupportCount : by
  classical
  exact
    ∀ (A : Finset ℕ) (d : ℕ → ℕ) (M B : ℕ), 0 < M →
    (∀ a ∈ A, Squarefree (d a) ∧
      (∀ p ∈ (d a).primeFactors, p ∣ M)) →
    (∀ a ∈ A, ((A.filter (fun b => d b = d a)).card ≤ B)) →
    (A.card ≤ B * 2 ^ M.primeFactors.card) ∧
    ((∀ a ∈ A, 1 < d a) → A.card ≤ B * (2 ^ M.primeFactors.card - 1)) := by
  intro A d M B hM hsq hfib
  have hinj : Set.InjOn (fun n : ℕ => n.primeFactors) ((A.image d : Finset ℕ) : Set ℕ) := by
    intro x hx y hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hxy' : (d a).primeFactors = (d b).primeFactors := hxy
    refine (Nat.Squarefree.ext_iff (hsq a ha).1 (hsq b hb).1).2 ?_
    intro p hp
    have h := Finset.ext_iff.1 hxy' p
    simp only [Nat.mem_primeFactors, hp, true_and, (hsq a ha).1.ne_zero, (hsq b hb).1.ne_zero,
      ne_eq, not_false_eq_true, and_true] at h
    exact h
  have hsub : ∀ a ∈ A, (d a).primeFactors ∈ M.primeFactors.powerset := by
    intro a ha
    rw [Finset.mem_powerset]
    intro p hp
    exact Nat.mem_primeFactors.2 ⟨(Nat.mem_primeFactors.1 hp).1, (hsq a ha).2 p hp, hM.ne'⟩
  have hn : ∀ y ∈ A.image d, (A.filter (fun x => d x = y)).card ≤ B := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
    exact hfib a ha
  have hmul := Finset.card_le_mul_card_image A B hn
  constructor
  · have h1 : (A.image d).card ≤ (M.primeFactors.powerset).card := by
      refine Finset.card_le_card_of_injOn (fun n : ℕ => n.primeFactors) ?_ hinj
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      exact hsub a ha
    rw [Finset.card_powerset] at h1
    exact hmul.trans (Nat.mul_le_mul_left B h1)
  · intro h1d
    have h1 : (A.image d).card ≤ ((M.primeFactors.powerset).erase ∅).card := by
      refine Finset.card_le_card_of_injOn (fun n : ℕ => n.primeFactors) ?_ hinj
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      refine Finset.mem_erase.2 ⟨?_, hsub a ha⟩
      exact (Nat.nonempty_primeFactors.2 (h1d a ha)).ne_empty
    rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset] at h1
    exact hmul.trans (Nat.mul_le_mul_left B h1)
