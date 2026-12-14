import Mathlib

theorem Conjectures.Goldbach.AgfQuatOneFiveModFivePlaneObstruction : (by
  classical
  exact
    let isPosPrime15 : QuaternionAlgebra ℤ (-1) 0 (-5) → Prop := fun q =>
      0 < q.re ∧ 0 < q.imI ∧ 0 < q.imJ ∧ 0 < q.imK ∧
      (q.re ^ 2 + q.imI ^ 2 + 5 * q.imJ ^ 2 + 5 * q.imK ^ 2).natAbs.Prime
    ∀ a b : ℤ,
      ¬ ∃ p q : QuaternionAlgebra ℤ (-1) 0 (-5), isPosPrime15 p ∧ isPosPrime15 q ∧ p + q = ⟨2, 4, a, b⟩) := by
  dsimp only
  rintro a b ⟨p,q,⟨pr,pi,pj,pk,pP⟩,⟨qr,qi,qj,qk,qP⟩,h⟩
  have re : p.re + q.re = 2 := congrArg QuaternionAlgebra.re h
  have im : p.imI + q.imI = 4 := congrArg QuaternionAlgebra.imI h
  have aux (r i j k : ℤ) (hr : r = 1) (hi : i = 2 ∨ i = 3)
      (hj : 0 < j) (hk : 0 < k)
      (hp : (r ^ 2 + i ^ 2 + 5 * j ^ 2 + 5 * k ^ 2).natAbs.Prime) : False := by
    let m := r ^ 2 + i ^ 2 + 5 * j ^ 2 + 5 * k ^ 2
    have big : 5 < m := by
      dsimp [m]
      nlinarith [sq_nonneg r, sq_nonneg i, sq_nonneg (j-1), sq_nonneg (k-1)]
    have hd : (5 : ℤ) ∣ m := by
      dsimp [m]
      rcases hi with h|h <;> rw [hr,h] <;> norm_num
    have hd' : 5 ∣ m.natAbs := Int.natAbs_dvd_natAbs.mpr hd
    change m.natAbs.Prime at hp
    have := hp.eq_one_or_self_of_dvd 5 hd'
    omega
  by_cases hpi : p.imI = 1
  · exact aux _ _ _ _ (by omega : q.re = 1) (by omega : q.imI = 2 ∨ q.imI = 3) qj qk qP
  · exact aux _ _ _ _ (by omega : p.re = 1) (by omega : p.imI = 2 ∨ p.imI = 3) pj pk pP
