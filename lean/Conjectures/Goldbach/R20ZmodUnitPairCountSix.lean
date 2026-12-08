import Mathlib

theorem Conjectures.Goldbach.R20ZmodUnitPairCountSix : (by
    classical
    exact ∀ c : ZMod 6,
      ((Finset.univ : Finset (ZMod 6 × ZMod 6)).filter
        (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = c)).card =
      if c = 0 then 2 else if Even c then 1 else 0) := by
  intro c
  rw [← ZMod.natCast_zmod_val c]
  have hu : ∀ x : ZMod 6, IsUnit x ↔ x = 1 ∨ x = 5 := by
    intro x
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    have hx : x.val < 6 := ZMod.val_lt x
    interval_cases x.val <;> decide
  have hfilter :
      ((Finset.univ : Finset (ZMod 6 × ZMod 6)).filter
        (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = (c.val : ZMod 6))) =
      ((Finset.univ : Finset (ZMod 6 × ZMod 6)).filter
        (fun x => (x.1 = 1 ∨ x.1 = 5) ∧ (x.2 = 1 ∨ x.2 = 5) ∧ x.1 + x.2 = (c.val : ZMod 6))) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hu x.1, hu x.2]
  rw [hfilter]
  have e2 : Even (2 : ZMod 6) := ⟨1, by norm_num⟩
  have e4 : Even (4 : ZMod 6) := ⟨2, by norm_num⟩
  have n1 : ¬ Even (1 : ZMod 6) := by
    rintro ⟨k, hk⟩
    fin_cases k <;> exact (by decide : ¬ (_ = _)) hk
  have n3 : ¬ Even (3 : ZMod 6) := by
    rintro ⟨k, hk⟩
    fin_cases k <;> exact (by decide : ¬ (_ = _)) hk
  have n5 : ¬ Even (5 : ZMod 6) := by
    rintro ⟨k, hk⟩
    fin_cases k <;> exact (by decide : ¬ (_ = _)) hk
  have hc : c.val < 6 := ZMod.val_lt c
  interval_cases c.val
  · norm_num
    decide
  · rw [if_neg (by decide : ((1 : ℕ) : ZMod 6) ≠ 0)]
    rw [if_neg (by simpa using n1)]
    decide
  · rw [if_neg (by decide : ((2 : ℕ) : ZMod 6) ≠ 0)]
    rw [if_pos (by simpa using e2)]
    decide
  · rw [if_neg (by decide : ((3 : ℕ) : ZMod 6) ≠ 0)]
    rw [if_neg (by simpa using n3)]
    decide
  · rw [if_neg (by decide : ((4 : ℕ) : ZMod 6) ≠ 0)]
    rw [if_pos (by simpa using e4)]
    decide
  · rw [if_neg (by decide : ((5 : ℕ) : ZMod 6) ≠ 0)]
    rw [if_neg (by simpa using n5)]
    decide
