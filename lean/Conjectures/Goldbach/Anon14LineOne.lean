import Mathlib

theorem Conjectures.Goldbach.Anon14LineOne : (by
  classical
  exact
    ∀ (p : ℕ) [Fact (Nat.Prime p)] (S : Finset (ZMod p × ZMod p)),
    let W := ((Finset.univ : Finset (ZMod p)).filter (fun a => ∀ v ∈ S, v.2 = a * v.1)).card + (if ∀ v ∈ S, v.1 = 0 then 1 else 0)
    (∃ v ∈ S, v ≠ 0) → (∀ v ∈ S, ∀ w ∈ S, v.1*w.2 = v.2*w.1) → W = 1) := by
  classical
  intro p hp S W hex hdet
  dsimp only [W]
  by_cases h : ∀ v ∈ S, v.1 = 0
  · rw [if_pos h]
    obtain ⟨v, hv, hn⟩ := hex
    have hempty : ((Finset.univ : Finset (ZMod p)).filter (fun a => ∀ w ∈ S, w.2 = a * w.1)) = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      have hy := (Finset.mem_filter.mp ha).2 v hv
      rw [h v hv, mul_zero] at hy
      exact hn (Prod.ext (h v hv) hy)
    rw [hempty, Finset.card_empty, zero_add]
  · rw [if_neg h, add_zero]
    push Not at h
    obtain ⟨v, hv, hx⟩ := h
    apply Finset.card_eq_one.mpr
    refine ⟨v.2 / v.1, ?_⟩
    ext a
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro ha
      exact (eq_div_iff hx).mpr ((ha.2 v hv).symm)
    · rintro rfl
      refine ⟨Finset.mem_univ _, fun w hw => ?_⟩
      rw [div_mul_eq_mul_div, eq_div_iff hx, mul_comm w.2, hdet v hv w hw]
