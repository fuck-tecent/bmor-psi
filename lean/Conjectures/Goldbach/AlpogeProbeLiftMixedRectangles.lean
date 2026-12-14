import Mathlib

theorem Conjectures.Goldbach.AlpogeProbeLiftMixedRectangles : (by
  classical
  exact
    ∀ N p : ℕ, p.Prime → ∀ i j : ℕ,
      ((Finset.range (p^(i+j))).filter fun x => p^i ∣ x ∧ (p:ℤ)^j ∣ (N:ℤ)-x).card =
        if p^(min i j) ∣ N then p^(min i j) else 0) := by
  classical
  intro N p hp i j
  have hc (m d r : ℕ) (hd : 0 < d) :
      ((Finset.range (m * d)).filter fun x => x ≡ r [MOD d]).card = m := by
    calc
      _ = (Finset.range m).card := by
        apply Finset.card_bij (fun x _ => x / d)
        · intro x hx
          exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hd).mpr
            (Finset.mem_range.mp (Finset.mem_filter.mp hx).1))
        · intro x hx y hy h
          have ex : x % d = r % d := (Finset.mem_filter.mp hx).2
          have ey : y % d = r % d := (Finset.mem_filter.mp hy).2
          calc
            x = x % d + d * (x / d) := (Nat.mod_add_div x d).symm
            _ = y % d + d * (y / d) := by rw [ex, ey, h]
            _ = y := Nat.mod_add_div y d
        · intro b hb
          refine ⟨r % d + b * d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, ?_⟩
          · calc
              _ < d + b * d := Nat.add_lt_add_right (Nat.mod_lt r hd) _
              _ = (b + 1) * d := by ring
              _ ≤ m * d := Nat.mul_le_mul_right d (Finset.mem_range.mp hb)
          · show (r % d + b * d) % d = r % d
            rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
          · rw [Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt (Nat.mod_lt r hd), zero_add]
      _ = m := Finset.card_range _
  simp only [← Nat.cast_pow, ← Nat.modEq_iff_dvd]
  split_ifs with hn
  · rcases le_total i j with h | h
    · rw [min_eq_left h] at hn ⊢
      rw [pow_add]
      refine Eq.trans ?_ (hc (p ^ i) (p ^ j) N (pow_pos hp.pos _))
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro x _
      exact ⟨fun h' => h'.2, fun hx => ⟨(hx.dvd_iff (pow_dvd_pow p h)).mpr hn, hx⟩⟩
    · rw [min_eq_right h] at hn ⊢
      rw [add_comm i j, pow_add]
      refine Eq.trans ?_ (hc (p ^ j) (p ^ i) 0 (pow_pos hp.pos _))
      apply congrArg Finset.card
      apply Finset.filter_congr
      intro x _
      rw [Nat.modEq_zero_iff_dvd]
      exact ⟨fun h' => h'.1, fun hx => ⟨hx,
        (Nat.modEq_zero_iff_dvd.mpr (dvd_trans (pow_dvd_pow p h) hx)).trans
          (Nat.modEq_zero_iff_dvd.mpr hn).symm⟩⟩
  · apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨_, hx₁, hx₂⟩ := Finset.mem_filter.mp hx
    exact hn ((hx₂.dvd_iff (pow_dvd_pow p (min_le_right i j))).mp
      (dvd_trans (pow_dvd_pow p (min_le_left i j)) hx₁))
