import Mathlib
open scoped Pointwise

theorem Conjectures.Goldbach.AcantModsumG1 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p], p.Prime → ∀ A B : Finset (ZMod p),
    p + 1 ≤ A.card + B.card →
    (((A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2)) = Finset.univ)) := by
  intro p _ hp A B hAB
  have hbridge : (A ×ˢ B).image (fun x : ZMod p × ZMod p => x.1 + x.2) = A + B := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
      obtain ⟨hz1, hz2⟩ := Finset.mem_product.mp hz
      exact Finset.mem_add.mpr ⟨z.1, hz1, z.2, hz2, hzx⟩
    · intro hx
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.mem_add.mp hx
      exact Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩
  have hneA : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with h | h
    · subst h
      simp only [Finset.card_empty, zero_add] at hAB
      have : B.card ≤ p := by simpa using Finset.card_le_univ B
      omega
    · exact h
  have hneB : B.Nonempty := by
    rcases B.eq_empty_or_nonempty with h | h
    · subst h
      simp only [Finset.card_empty, add_zero] at hAB
      have : A.card ≤ p := by simpa using Finset.card_le_univ A
      omega
    · exact h
  have hcd := ZMod.cauchy_davenport hp hneA hneB
  have hmin : min p (A.card + B.card - 1) = p := by
    apply min_eq_left
    omega
  rw [hmin] at hcd
  have hle : (A + B).card ≤ p := by
    have := Finset.card_le_univ (A + B)
    simpa [ZMod.card] using this
  have huniv : A + B = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [ZMod.card]
    omega
  rw [hbridge, huniv]
