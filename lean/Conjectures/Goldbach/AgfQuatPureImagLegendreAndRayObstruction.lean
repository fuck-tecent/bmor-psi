import Mathlib

theorem Conjectures.Goldbach.AgfQuatPureImagLegendreAndRayObstruction : (by
  classical
  exact
    (∀ q : Quaternion ℤ, q.re = 0 →
      (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) % 8 ≠ 7) ∧
    (∀ a : ℤ, 1 ≤ a →
      ¬ ∃ p q : Quaternion ℤ,
        p.re = 0 ∧ q.re = 0 ∧
        0 < p.imI ∧ 0 < p.imJ ∧ 0 < p.imK ∧
        0 < q.imI ∧ 0 < q.imJ ∧ 0 < q.imK ∧
        (p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2).natAbs.Prime ∧
        (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2).natAbs.Prime ∧
        p + q = ⟨0, 2, 2, 6 * a + 2⟩)) := by
  constructor
  · intro q _
    have sq (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
      have e : x ≡ x % 8 [ZMOD 8] := by show x % 8 = x % 8 % 8; simp
      have f := e.pow 2
      unfold Int.ModEq at f
      rw [f]
      have lo : 0 ≤ x % 8 := by omega
      have hi : x % 8 ≤ 7 := by omega
      interval_cases x % 8 <;> norm_num
    have := sq q.imI
    have := sq q.imJ
    have := sq q.imK
    omega
  · rintro a ha ⟨p,q,_,_,pi,pj,pk,qi,qj,qk,pP,qP,h⟩
    have im : p.imI + q.imI = 2 := congrArg QuaternionAlgebra.imI h
    have jm : p.imJ + q.imJ = 2 := congrArg QuaternionAlgebra.imJ h
    have km : p.imK + q.imK = 6 * a + 2 := congrArg QuaternionAlgebra.imK h
    have aux (i j k : ℤ) (hi : i = 1) (hj : j = 1) (hk : 0 < k)
        (hp : (i ^ 2 + j ^ 2 + k ^ 2).natAbs.Prime) : k = 1 ∨ k % 3 = 0 := by
      by_contra! hc
      subst i j
      have h3 : (3 : ℤ) ∣ (1 ^ 2 + 1 ^ 2 + k ^ 2) := by
        have e : k ≡ k % 3 [ZMOD 3] := by show k % 3 = k % 3 % 3; simp
        have f := (Int.ModEq.refl (n := (3 : ℤ)) (1 ^ 2 + 1 ^ 2)).add (e.pow 2)
        rw [Int.dvd_iff_emod_eq_zero]
        unfold Int.ModEq at f
        rw [f]
        rcases (show k % 3 = 1 ∨ k % 3 = 2 by omega) with h|h <;> rw [h] <;> decide
      have hd : 3 ∣ (1 ^ 2 + 1 ^ 2 + k ^ 2 : ℤ).natAbs := Int.natAbs_dvd_natAbs.mpr h3
      have := hp.eq_one_or_self_of_dvd 3 hd
      have big : 3 < (1 ^ 2 + 1 ^ 2 + k ^ 2 : ℤ) := by nlinarith [show 2 ≤ k by omega]
      omega
    have ep := aux p.imI p.imJ p.imK (by omega) (by omega) pk pP
    have eq := aux q.imI q.imJ q.imK (by omega) (by omega) qk qP
    omega
