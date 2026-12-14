import Mathlib

theorem Conjectures.Goldbach.AcantCriticalS01 : (by
  classical
  exact ∀ (p k : ℕ) [NeZero p], p.Prime → 1 ≤ k → k ≤ p → ∀ a d : ZMod p, d ≠ 0 → ((Finset.range k).image (fun i => a+(i:ZMod p)*d)).card = k) := by
  intro p k _ hp hk1 hkp a d hd
  have : Fact p.Prime := ⟨hp⟩
  symm
  rw [← Finset.card_range k]
  refine Finset.card_bij (fun i _ => a + (i : ZMod p) * d) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_image]
    refine ⟨(i : ZMod p), ?_, rfl⟩
    simp only [Finset.mem_range] at *
    simp
    exact ⟨i, hi, rfl⟩
  · intro i hi j hj hij
    simp only [Finset.mem_range] at hi hj
    have h1 : ((i : ℕ) : ZMod p) = ((j : ℕ) : ZMod p) := mul_right_cancel₀ hd (add_left_cancel hij)
    have hval := congrArg ZMod.val h1
    rwa [ZMod.val_natCast_of_lt (hi.trans_le hkp), ZMod.val_natCast_of_lt (hj.trans_le hkp)] at hval
  · intro z hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨x, hx, rfl⟩
    simp at hx
    rcases hx with ⟨i, hi, rfl⟩
    exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
