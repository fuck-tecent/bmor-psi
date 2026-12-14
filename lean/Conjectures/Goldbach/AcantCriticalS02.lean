import Mathlib

theorem Conjectures.Goldbach.AcantCriticalS02 : (by
  classical
  exact ∀ (p k l : ℕ) [NeZero p], p.Prime → 1 ≤ k → 1 ≤ l → k+l-1 ≤ p → ∀ a b d : ZMod p, d ≠ 0 → (((((Finset.range k).image (fun i => a+(i:ZMod p)*d)) ×ˢ ((Finset.range l).image (fun i => b+(i:ZMod p)*d))).image (fun x : ZMod p × ZMod p => x.1+x.2)).card) = k+l-1) := by
  intro p k l _ hp hk1 hl1 hklp a b d hd
  have : Fact p.Prime := ⟨hp⟩
  symm
  rw [← Finset.card_range (k + l - 1)]
  refine Finset.card_bij (fun m _ => (a + b) + (m : ZMod p) * d) ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_range] at hm
    rw [Finset.mem_image]
    have hex : ∃ i j : ℕ, i < k ∧ j < l ∧ i + j = m := by
      rcases lt_or_ge m k with hmk | hkm
      · exact ⟨m, 0, hmk, hl1, add_zero m⟩
      · exact ⟨k - 1, m - (k - 1), by omega, by omega, by omega⟩
    rcases hex with ⟨i, j, hi, hj, hij⟩
    refine ⟨(a + (i : ZMod p) * d, b + (j : ZMod p) * d), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [Finset.mem_image]; refine ⟨(i : ZMod p), ?_, rfl⟩; simp; exact ⟨i, hi, rfl⟩
    · rw [Finset.mem_image]; refine ⟨(j : ZMod p), ?_, rfl⟩; simp; exact ⟨j, hj, rfl⟩
    · rw [← hij, Nat.cast_add]; ring
  · intro m₁ hm₁ m₂ hm₂ hmeq
    rw [Finset.mem_range] at hm₁ hm₂
    have h1 : ((m₁ : ℕ) : ZMod p) = ((m₂ : ℕ) : ZMod p) := mul_right_cancel₀ hd (add_left_cancel hmeq)
    have hval := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt (hm₁.trans_le hklp), ZMod.val_natCast_of_lt (hm₂.trans_le hklp)] at hval
  · intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨⟨x, y⟩, hxy, rfl⟩
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    rw [Finset.mem_image] at hx hy
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨v, hv, rfl⟩
    simp at hu hv
    rcases hu with ⟨i, hi, rfl⟩
    rcases hv with ⟨j, hj, rfl⟩
    refine ⟨i + j, Finset.mem_range.mpr (by omega), ?_⟩
    push_cast
    ring
