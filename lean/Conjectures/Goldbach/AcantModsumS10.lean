import Mathlib

theorem Conjectures.Goldbach.AcantModsumS10 : (by
  classical
  exact ∀ (p : ℕ) [NeZero p] (A B : Finset (ZMod p)), p.Prime → p+2 ≤ A.card+B.card → ∀ c : ZMod p, ∃ u v : ZMod p × ZMod p, u ∈ A ×ˢ B ∧ v ∈ A ×ˢ B ∧ u ≠ v ∧ u.1+u.2=c ∧ v.1+v.2=c) := by
  classical
  intro p _ A B _ hcard c
  let B' : Finset (ZMod p) := B.image (fun b => c - b)
  have hB' : B'.card = B.card := by
    apply Finset.card_image_of_injective B
    intro x y hxy
    exact sub_right_injective hxy
  have hunion : (A ∪ B').card ≤ p := by
    calc (A ∪ B').card ≤ (Finset.univ : Finset (ZMod p)).card := Finset.card_le_univ _
      _ = p := ZMod.card p
  have hinter : 1 < (A ∩ B').card := by
    have hadd := Finset.card_union_add_card_inter A B'
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hinter
  rw [Finset.mem_inter] at hx hy
  obtain ⟨b1, hb1, hxb⟩ := Finset.mem_image.mp hx.2
  obtain ⟨b2, hb2, hyb⟩ := Finset.mem_image.mp hy.2
  refine ⟨(x, b1), (y, b2), Finset.mem_product.mpr ⟨hx.1, hb1⟩,
    Finset.mem_product.mpr ⟨hy.1, hb2⟩, ?_, ?_, ?_⟩
  · intro h; exact hxy (congrArg Prod.fst h)
  · rw [← hxb]; ring
  · rw [← hyb]; ring
