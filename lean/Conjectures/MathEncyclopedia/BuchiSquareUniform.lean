import Conjectures.MathEncyclopedia.BuchiSquareUniform.UltrafilterSetup

theorem Conjectures.MathEncyclopedia.BuchiSquareUniform : (by
  classical
  exact
    ∃ M : ℕ, 1 ≤ M ∧ ∀ x a : ℤ, (∀ n ∈ Finset.range M, IsSquare ((x + (n : ℤ)) ^ 2 + a)) → a = 0) := by
  classical
  have hfin := BuchiSquareUniform.buchi_set_finite
  let S : Finset (ℤ × ℤ) := hfin.toFinset
  let M : ℕ := max 26 (1 + ∑ p ∈ S, (p.1.natAbs + p.2.natAbs + 2))
  refine ⟨M, le_trans (by decide : 1 ≤ 26) (le_max_left _ _), ?_⟩
  intro x a hall
  by_contra ha
  have hmemS : (x, a) ∈ S := by
    rw [Set.Finite.mem_toFinset]
    refine ⟨ha, fun n hn => hall n (Finset.mem_range.mpr ?_)⟩
    exact lt_of_lt_of_le (Finset.mem_range.mp hn) (le_max_left _ _)
  let n : ℕ := x.natAbs + a.natAbs + 2
  have hn_lt : n < M := by
    have hle : n ≤ ∑ p ∈ S, (p.1.natAbs + p.2.natAbs + 2) :=
      Finset.single_le_sum (f := fun p : ℤ × ℤ => p.1.natAbs + p.2.natAbs + 2)
        (fun _ _ => Nat.zero_le _) hmemS
    have hlt1 : n < 1 + ∑ p ∈ S, (p.1.natAbs + p.2.natAbs + 2) := by omega
    exact lt_of_lt_of_le hlt1 (le_max_right _ _)
  obtain ⟨r, hr⟩ := hall n (Finset.mem_range.mpr hn_lt)
  let y : ℤ := |r|
  have hy_nn : 0 ≤ y := abs_nonneg r
  have hy_sq : y ^ 2 = (x + (n : ℤ)) ^ 2 + a := by
    simp only [y, sq_abs]
    linarith [show r * r = r ^ 2 from (sq r).symm]
  let m : ℤ := x + (n : ℤ)
  have hm_ge : (a.natAbs : ℤ) + 2 ≤ m := by
    have hn_eq : (n : ℤ) = (x.natAbs : ℤ) + (a.natAbs : ℤ) + 2 := by
      simp only [n]; push_cast; ring
    have hneg : -(x.natAbs : ℤ) ≤ x := by omega
    linarith
  have hm_pos : 2 ≤ m := by omega
  have hne : y ≠ m := by
    intro heq
    rw [heq] at hy_sq
    exact ha (by linarith)
  have habs_a : |a| = (a.natAbs : ℤ) := Int.abs_eq_natAbs a
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : y ≤ m - 1 := by omega
    have hysq_le : y ^ 2 ≤ (m - 1) ^ 2 := by nlinarith
    have ha_le : a ≤ -(2 * m - 1) := by nlinarith
    have ha_ge : -(a.natAbs : ℤ) ≤ a := by omega
    omega
  · have hge : m + 1 ≤ y := by omega
    have hysq_ge : (m + 1) ^ 2 ≤ y ^ 2 := by nlinarith
    have ha_ge : 2 * m + 1 ≤ a := by nlinarith
    have ha_le : a ≤ (a.natAbs : ℤ) := by omega
    omega
