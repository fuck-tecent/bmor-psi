import Mathlib

theorem Conjectures.Goldbach.AgfQuatIndefinitePosOrthantRayIffFour : (by
  classical
  exact
    let isPosSplitPrime : QuaternionAlgebra ℤ 1 0 (-1) → Prop := fun q =>
      0 < q.re ∧ 0 < q.imI ∧ 0 < q.imJ ∧ 0 < q.imK ∧
      0 < q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2 ∧
      (q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2).natAbs.Prime
    ∀ a : ℤ,
      ((∃ p q : QuaternionAlgebra ℤ 1 0 (-1), isPosSplitPrime p ∧ isPosSplitPrime q ∧ p + q = ⟨2, 2, a, 2⟩) ↔
        a = 4)) := by
  classical
  dsimp only
  intro a
  constructor
  · rintro ⟨p, q, ⟨hpre, hpI, hpJ, hpK, _, hpP0⟩, ⟨hqre, hqI, hqJ, hqK, _, hqP0⟩, hsum⟩
    have e1 : p.re + q.re = 2 := by
      have h := congrArg (fun z => z.re) hsum
      simpa only [QuaternionAlgebra.re_add] using h
    have e2 : p.imI + q.imI = 2 := by
      have h := congrArg (fun z => z.imI) hsum
      simpa only [QuaternionAlgebra.imI_add] using h
    have e3 : p.imJ + q.imJ = a := by
      have h := congrArg (fun z => z.imJ) hsum
      simpa only [QuaternionAlgebra.imJ_add] using h
    have e4 : p.imK + q.imK = 2 := by
      have h := congrArg (fun z => z.imK) hsum
      simpa only [QuaternionAlgebra.imK_add] using h
    have hpEq : p.re ^ 2 - p.imI ^ 2 + p.imJ ^ 2 - p.imK ^ 2 = p.imJ ^ 2 - 1 := by
      have h1 : p.re = 1 := by omega
      have h2 : p.imI = 1 := by omega
      have h3 : p.imK = 1 := by omega
      rw [h1, h2, h3]
      ring
    have hpP : (p.imJ ^ 2 - 1).natAbs.Prime := by
      rw [← hpEq]
      exact hpP0
    have hpFac : (p.imJ ^ 2 - 1).natAbs = (p.imJ - 1).natAbs * (p.imJ + 1).natAbs := by
      have h : p.imJ ^ 2 - 1 = (p.imJ - 1) * (p.imJ + 1) := by ring
      rw [h, Int.natAbs_mul]
    have hpJ2 : p.imJ = 2 := by
      have hnot : ¬ 3 ≤ p.imJ := by
        intro hge
        have ha2 : 2 ≤ (p.imJ - 1).natAbs := by
          have hz : ((2 : ℕ) : ℤ) ≤ ((p.imJ - 1).natAbs : ℤ) := by
            rw [Int.natCast_natAbs, abs_of_nonneg (by omega : (0 : ℤ) ≤ p.imJ - 1)]
            norm_num
            omega
          exact_mod_cast hz
        have hb2 : 2 ≤ (p.imJ + 1).natAbs := by
          have hz : ((2 : ℕ) : ℤ) ≤ ((p.imJ + 1).natAbs : ℤ) := by
            rw [Int.natCast_natAbs, abs_of_nonneg (by omega : (0 : ℤ) ≤ p.imJ + 1)]
            norm_num
            omega
          exact_mod_cast hz
        have haPos : 0 < (p.imJ - 1).natAbs := by omega
        have hbPos : 0 < (p.imJ + 1).natAbs := by omega
        have hltA : (p.imJ - 1).natAbs < (p.imJ ^ 2 - 1).natAbs := by
          rw [hpFac]
          calc (p.imJ - 1).natAbs = (p.imJ - 1).natAbs * 1 := (Nat.mul_one _).symm
            _ < (p.imJ - 1).natAbs * (p.imJ + 1).natAbs := by
                exact mul_lt_mul_of_pos_left (by omega : 1 < (p.imJ + 1).natAbs) haPos
        have hltB : (p.imJ + 1).natAbs < (p.imJ ^ 2 - 1).natAbs := by
          rw [hpFac]
          calc (p.imJ + 1).natAbs = 1 * (p.imJ + 1).natAbs := (Nat.one_mul _).symm
            _ < (p.imJ - 1).natAbs * (p.imJ + 1).natAbs := by
                exact mul_lt_mul_of_pos_right (by omega : 1 < (p.imJ - 1).natAbs) hbPos
        exact (Nat.prime_iff_not_exists_mul_eq.mp hpP).2
          ⟨(p.imJ - 1).natAbs, (p.imJ + 1).natAbs, hltA, hltB, hpFac.symm⟩
      have hne : p.imJ ≠ 1 := by
        intro h1
        have hz0 : p.imJ ^ 2 - 1 = 0 := by rw [h1]; norm_num
        have hz : (p.imJ ^ 2 - 1).natAbs = 0 := by rw [hz0]; simp
        have h2 := hpP.two_le
        rw [hz] at h2
        omega
      have hge1 : 1 ≤ p.imJ := by omega
      omega
    have hqEq : q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2 = q.imJ ^ 2 - 1 := by
      have h1 : q.re = 1 := by omega
      have h2 : q.imI = 1 := by omega
      have h3 : q.imK = 1 := by omega
      rw [h1, h2, h3]
      ring
    have hqP : (q.imJ ^ 2 - 1).natAbs.Prime := by
      rw [← hqEq]
      exact hqP0
    have hqFac : (q.imJ ^ 2 - 1).natAbs = (q.imJ - 1).natAbs * (q.imJ + 1).natAbs := by
      have h : q.imJ ^ 2 - 1 = (q.imJ - 1) * (q.imJ + 1) := by ring
      rw [h, Int.natAbs_mul]
    have hqJ2 : q.imJ = 2 := by
      have hnot : ¬ 3 ≤ q.imJ := by
        intro hge
        have ha2 : 2 ≤ (q.imJ - 1).natAbs := by
          have hz : ((2 : ℕ) : ℤ) ≤ ((q.imJ - 1).natAbs : ℤ) := by
            rw [Int.natCast_natAbs, abs_of_nonneg (by omega : (0 : ℤ) ≤ q.imJ - 1)]
            norm_num
            omega
          exact_mod_cast hz
        have hb2 : 2 ≤ (q.imJ + 1).natAbs := by
          have hz : ((2 : ℕ) : ℤ) ≤ ((q.imJ + 1).natAbs : ℤ) := by
            rw [Int.natCast_natAbs, abs_of_nonneg (by omega : (0 : ℤ) ≤ q.imJ + 1)]
            norm_num
            omega
          exact_mod_cast hz
        have haPos : 0 < (q.imJ - 1).natAbs := by omega
        have hbPos : 0 < (q.imJ + 1).natAbs := by omega
        have hltA : (q.imJ - 1).natAbs < (q.imJ ^ 2 - 1).natAbs := by
          rw [hqFac]
          calc (q.imJ - 1).natAbs = (q.imJ - 1).natAbs * 1 := (Nat.mul_one _).symm
            _ < (q.imJ - 1).natAbs * (q.imJ + 1).natAbs := by
                exact mul_lt_mul_of_pos_left (by omega : 1 < (q.imJ + 1).natAbs) haPos
        have hltB : (q.imJ + 1).natAbs < (q.imJ ^ 2 - 1).natAbs := by
          rw [hqFac]
          calc (q.imJ + 1).natAbs = 1 * (q.imJ + 1).natAbs := (Nat.one_mul _).symm
            _ < (q.imJ - 1).natAbs * (q.imJ + 1).natAbs := by
                exact mul_lt_mul_of_pos_right (by omega : 1 < (q.imJ - 1).natAbs) hbPos
        exact (Nat.prime_iff_not_exists_mul_eq.mp hqP).2
          ⟨(q.imJ - 1).natAbs, (q.imJ + 1).natAbs, hltA, hltB, hqFac.symm⟩
      have hne : q.imJ ≠ 1 := by
        intro h1
        have hz0 : q.imJ ^ 2 - 1 = 0 := by rw [h1]; norm_num
        have hz : (q.imJ ^ 2 - 1).natAbs = 0 := by rw [hz0]; simp
        have h2 := hqP.two_le
        rw [hz] at h2
        omega
      have hge1 : 1 ≤ q.imJ := by omega
      omega
    omega
  · intro ha
    subst a
    have hP : (0 : ℤ) < 1 ∧ (0 : ℤ) < 1 ∧ (0 : ℤ) < 2 ∧ (0 : ℤ) < 1 ∧
        0 < ((1 : ℤ) ^ 2 - (1 : ℤ) ^ 2 + (2 : ℤ) ^ 2 - (1 : ℤ) ^ 2) ∧
        (((1 : ℤ) ^ 2 - (1 : ℤ) ^ 2 + (2 : ℤ) ^ 2 - (1 : ℤ) ^ 2).natAbs).Prime := by
      refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
      have hN : (1 : ℤ) ^ 2 - (1 : ℤ) ^ 2 + (2 : ℤ) ^ 2 - (1 : ℤ) ^ 2 = 3 := by norm_num
      rw [hN]
      show Nat.Prime 3
      norm_num
    exact ⟨⟨1, 1, 2, 1⟩, ⟨1, 1, 2, 1⟩, hP, hP, rfl⟩
