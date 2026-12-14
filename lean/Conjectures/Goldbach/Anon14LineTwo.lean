import Mathlib

theorem Conjectures.Goldbach.Anon14LineTwo : (by
  classical
  exact
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (S : Finset (ZMod p × ZMod p)),
    let W := ((Finset.univ : Finset (ZMod p)).filter (fun a => ∀ v ∈ S, v.2 = a * v.1)).card + (if ∀ v ∈ S, v.1 = 0 then 1 else 0)
    (∃ v ∈ S, ∃ w ∈ S, v.1*w.2 ≠ v.2*w.1) → W = 0) := by
  classical
  intro p hp S W h
  obtain ⟨v, hv, w, hw, hne⟩ := h
  have hvert : ¬ ∀ u ∈ S, u.1 = 0 := by
    intro H
    apply hne
    rw [H v hv, H w hw, zero_mul, mul_zero]
  unfold W
  rw [if_neg hvert, Nat.add_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro a _ H
  apply hne
  rw [H w hw, H v hv, ← mul_assoc, mul_comm v.1 a, mul_assoc]
