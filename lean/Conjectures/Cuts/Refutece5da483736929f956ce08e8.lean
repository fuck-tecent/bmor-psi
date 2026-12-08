import Mathlib

theorem Conjectures.Cuts.Refutece5da483736929f956ce08e8 : ¬ (by
    classical
    exact ∀ (p k : ℕ) [Fact p.Prime] [NeZero (p ^ k)] (c : ZMod (p ^ k)),
      ((Finset.univ : Finset (ZMod (p ^ k) × ZMod (p ^ k))).filter
        (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = c)).card =
      p ^ (k - 1) * (if (p : ZMod (p ^ k)) ∣ c then p - 1 else p - 2)) := by
  intro h
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h0 := h 3 0 (0 : ZMod (3 ^ 0))
  simp only [dvd_zero, ↓reduceIte] at h0
  have hcard :
      ((Finset.univ : Finset (ZMod (3 ^ 0) × ZMod (3 ^ 0))).filter
        (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = 0)).card ≤
      (Finset.univ : Finset (ZMod (3 ^ 0) × ZMod (3 ^ 0))).card :=
    Finset.card_filter_le _ _
  have huniv : (Finset.univ : Finset (ZMod (3 ^ 0) × ZMod (3 ^ 0))).card = 1 := by
    simp
  rw [huniv] at hcard
  have hrhs : 3 ^ (0 - 1) * (3 - 1) = 2 := by norm_num
  omega
