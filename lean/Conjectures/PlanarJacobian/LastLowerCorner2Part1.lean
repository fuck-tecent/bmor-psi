import Mathlib

theorem Conjectures.PlanarJacobian.LastLowerCorner2Part1 : (by
  classical
  exact
    ∀ (n : ℕ) (C : ℕ → ℕ × ℕ) (ρ τ : ℕ → ℤ),
      0 < (C 0).1 → (C 0).2 = 0 →
      (∀ i < n, 0 < ρ i ∧ ρ i < τ i ∧ (C i).2 < (C (i+1)).2 ∧
        ρ i * ((C i).1 : ℤ) - τ i * ((C i).2 : ℤ) =
          ρ i * ((C (i+1)).1 : ℤ) - τ i * ((C (i+1)).2 : ℤ)) →
      C n ≠ (2, 1)) := by
  intro n C ρ τ hx hy hchain hlast
  have growth (i : ℕ) (hi : i < n) : (C i).1 + 2 ≤ (C (i + 1)).1 := by
    obtain ⟨hr, ht, hdy, he⟩ := hchain i hi
    have dy : (0 : ℤ) < ((C (i + 1)).2 : ℤ) - (C i).2 := by omega
    have hd : ((C (i + 1)).2 : ℤ) - (C i).2 <
        ((C (i + 1)).1 : ℤ) - (C i).1 := by
      by_contra! h
      have hm := mul_le_mul_of_nonneg_left h hr.le
      nlinarith only [he, hm, mul_pos (sub_pos.mpr ht) dy]
    omega
  have bound (i : ℕ) (hi : i ≤ n) : 1 + 2 * i ≤ (C i).1 := by
    induction i with
    | zero => omega
    | succ j ih =>
      have hprev := ih (by omega)
      have hnext := growth j (by omega)
      omega
  have hxn : (C n).1 = 2 := congrArg Prod.fst hlast
  have hyn : (C n).2 = 1 := congrArg Prod.snd hlast
  have hn := bound n le_rfl
  have : n = 0 := by omega
  subst n
  omega
