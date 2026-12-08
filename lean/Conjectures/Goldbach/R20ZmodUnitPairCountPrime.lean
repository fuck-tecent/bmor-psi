import Mathlib

theorem Conjectures.Goldbach.R20ZmodUnitPairCountPrime : (by
    classical
    exact ∀ (p : ℕ) [Fact p.Prime] (c : ZMod p),
      ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = c)).card =
      if c = 0 then p - 1 else p - 2) := by
  intro p hp c
  have hcard : (Finset.univ : Finset (ZMod p)).card = p := ZMod.card p
  have hUcard : (Finset.univ.filter (fun a : ZMod p => a ≠ 0)).card = p - 1 := by
    rw [show (Finset.univ.filter (fun a : ZMod p => a ≠ 0)) = Finset.univ.erase 0 from by
        ext a
        simp [Finset.mem_erase],
      Finset.card_erase_of_mem (Finset.mem_univ _), hcard]
  have hmain : ((Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = c)).card =
      (Finset.univ.filter (fun a : ZMod p => a ≠ 0 ∧ c - a ≠ 0)).card := by
    refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isUnit_iff_ne_zero] at hx ⊢
      refine ⟨hx.1, ?_⟩
      rw [show c - x.1 = x.2 from by rw [← hx.2.2, add_sub_cancel_left]]
      exact hx.2.1
    · intro a ha b hb h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have ha2 : a.2 = c - a.1 := by rw [← ha.2.2, add_sub_cancel_left]
      have hb2 : b.2 = c - b.1 := by rw [← hb.2.2, add_sub_cancel_left]
      exact Prod.ext h (by rw [ha2, hb2, h])
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨(b, c - b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, isUnit_iff_ne_zero]
      exact ⟨hb.1, hb.2, add_sub_cancel b c⟩
  rw [hmain]
  by_cases hc : c = 0
  · have hval : (if c = 0 then p - 1 else p - 2) = p - 1 := by simp [hc]
    rw [hval, show (Finset.univ.filter (fun a : ZMod p => a ≠ 0 ∧ c - a ≠ 0)) =
        Finset.univ.filter (fun a : ZMod p => a ≠ 0) from by
      ext a
      rw [hc]
      simp, hUcard]
  · have hval : (if c = 0 then p - 1 else p - 2) = p - 2 := by simp [hc]
    rw [hval, show (Finset.univ.filter (fun a : ZMod p => a ≠ 0 ∧ c - a ≠ 0)) =
        (Finset.univ.erase 0).erase c from by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h2 (by rw [h, sub_self]), h1, trivial⟩
      · rintro ⟨hac, h1, -⟩
        exact ⟨h1, fun h0 => hac (sub_eq_zero.mp h0).symm⟩,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), hcard, Nat.sub_sub]
