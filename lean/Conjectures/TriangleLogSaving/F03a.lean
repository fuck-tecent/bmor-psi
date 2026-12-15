import Mathlib

theorem Conjectures.TriangleLogSaving.F03a : (∀ (s : Finset ℝ) (R N L : ℝ), 0 < R → 0 < N →
 (∀ x ∈ s, L ≤ x ∧ x ≤ L + 1/N ∧ ∃ (a : ℤ) (q : ℕ), R < q ∧ (q : ℝ) ≤ 2*R ∧ x = (a : ℝ)/q) →
 (s.card : ℝ) ≤ 1 + 4 * R^2 / N) := by
  intro s R N L hR hN hs
  let u := fun x : ℝ => 4 * R^2 * (x-L)
  have sep : ∀ x ∈ s, ∀ y ∈ s, x < y → ⌊u x⌋₊ < ⌊u y⌋₊ := by
    intro x hx y hy hxy
    obtain ⟨hl, _, a, q, hq, hq', ex⟩ := hs x hx
    obtain ⟨_, _, b, r, hr, hr', ey⟩ := hs y hy
    have hq0 : (0 : ℝ) < q := hR.trans hq
    have hr0 : (0 : ℝ) < r := hR.trans hr
    have hlt : a * (r : ℤ) < b * (q : ℤ) := by
      rw [ex, ey] at hxy
      exact_mod_cast (div_lt_div_iff₀ hq0 hr0).mp hxy
    have hone : (a:ℝ)*r + 1 ≤ (b:ℝ)*q := by
      exact_mod_cast Int.add_one_le_of_lt hlt
    have hdist : 1 ≤ (q : ℝ)*r*(y-x) := by
      rw [ex, ey, show (q:ℝ)*r*((b:ℝ)/r - (a:ℝ)/q) = b*q - a*r by field_simp]
      linarith
    have hden : (q:ℝ)*r ≤ 4*R^2 := by
      nlinarith [mul_le_mul hq' hr' hr0.le (by positivity)]
    have hlx : 0 ≤ u x := mul_nonneg (by positivity) (sub_nonneg.mpr hl)
    have hgap : u x + 1 ≤ u y := by
      unfold u
      linarith [mul_le_mul_of_nonneg_right hden (sub_nonneg.mpr hxy.le)]
    apply Nat.le_floor
    push_cast
    linarith [Nat.floor_le hlx]
  have hcard : s.card ≤ (Finset.range (⌊4*R^2/N⌋₊+1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => ⌊u x⌋₊)
    · intro x hx
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.floor_mono
      have hu := (hs x hx).2.1
      unfold u
      calc
        _ ≤ 4 * R^2 * (1/N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = _ := by ring
    · intro x hx y hy he
      rcases lt_trichotomy x y with h|h|h
      · exact ((sep x hx y hy h).ne he).elim
      · exact h
      · exact ((sep y hy x hx h).ne he.symm).elim
  rw [Finset.card_range] at hcard
  have hc : (s.card : ℝ) ≤ (⌊4*R^2/N⌋₊ : ℝ)+1 := by exact_mod_cast hcard
  linarith [Nat.floor_le (by positivity : 0 ≤ 4*R^2/N)]
