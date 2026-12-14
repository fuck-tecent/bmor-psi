import Mathlib

theorem Conjectures.Goldbach.AgfQuatTwoThreeRamanujanPlaneObstructions : (by
  classical
  exact
    let nm23 : QuaternionAlgebra ℤ (-2) 0 (-3) → ℤ :=
      fun q => q.re ^ 2 + 2 * q.imI ^ 2 + 3 * q.imJ ^ 2 + 6 * q.imK ^ 2
    let isPosPrime23 : QuaternionAlgebra ℤ (-2) 0 (-3) → Prop := fun q =>
      0 < q.re ∧ 0 < q.imI ∧ 0 < q.imJ ∧ 0 < q.imK ∧ (nm23 q).natAbs.Prime
    (∀ p q : QuaternionAlgebra ℤ (-2) 0 (-3), nm23 (p * q) = nm23 p * nm23 q) ∧
    (∀ q : QuaternionAlgebra ℤ (-2) 0 (-3), isPosPrime23 q →
      Odd (q.re + q.imJ) ∧ ((3 : ℤ) ∣ q.re ∨ (3 : ℤ) ∣ q.imI)) ∧
    (∀ c d : ℤ, ¬ ∃ p q : QuaternionAlgebra ℤ (-2) 0 (-3), isPosPrime23 p ∧ isPosPrime23 q ∧ p + q = ⟨3, 3, c, d⟩)) := by
  dsimp only
  have aux (x y z t : ℤ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (ht : 0 < t)
      (hp : (x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 6 * t ^ 2).natAbs.Prime) :
      Odd (x+z) ∧ ((3 : ℤ) ∣ x ∨ (3 : ℤ) ∣ y) := by
    have big : 3 < x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 + 6 * t ^ 2 := by
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z, sq_nonneg (t-1)]
    constructor
    · have sq (u : ℤ) : u ^ 2 % 2 = u % 2 := by
        have e : u ≡ u % 2 [ZMOD 2] := by show u % 2 = u % 2 % 2; simp
        have h := e.pow 2
        unfold Int.ModEq at h
        rw [h]
        rcases (show u % 2 = 0 ∨ u % 2 = 1 by omega) with he|he <;> rw [he] <;> decide
      rw [Int.odd_iff]
      have ex := sq x
      have ez := sq z
      by_contra h
      have := hp.eq_one_or_self_of_dvd 2 (by omega)
      omega
    · by_contra! hd
      have sq (x : ℤ) (hx : ¬ (3 : ℤ) ∣ x) : x ^ 2 % 3 = 1 := by
        have e : x ≡ x % 3 [ZMOD 3] := by show x % 3 = x % 3 % 3; simp
        have t := e.pow 2
        unfold Int.ModEq at t
        rw [t]
        rcases (show x % 3 = 1 ∨ x % 3 = 2 by omega) with he|he <;> rw [he] <;> decide
      have ex := sq x hd.1
      have ey := sq y hd.2
      have := hp.eq_one_or_self_of_dvd 3 (by omega)
      omega
  refine ⟨?_,?_,?_⟩
  · intro p q
    simp
    ring
  · rintro q ⟨a,b,c,d,hp⟩
    exact aux _ _ _ _ a b c d hp
  · rintro c d ⟨p,q,⟨pr,pi,pj,pk,hp⟩,⟨qr,qi,_⟩,h⟩
    have re : p.re + q.re = 3 := congrArg QuaternionAlgebra.re h
    have im : p.imI + q.imI = 3 := congrArg QuaternionAlgebra.imI h
    have := (aux _ _ _ _ pr pi pj pk hp).2
    omega
