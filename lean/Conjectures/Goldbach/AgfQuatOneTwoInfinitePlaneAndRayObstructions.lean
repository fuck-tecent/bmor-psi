import Mathlib

theorem Conjectures.Goldbach.AgfQuatOneTwoInfinitePlaneAndRayObstructions : (by
  classical
  exact
    let isPosPrime12 : QuaternionAlgebra ℤ (-1) 0 (-2) → Prop := fun q =>
      0 < q.re ∧ 0 < q.imI ∧ 0 < q.imJ ∧ 0 < q.imK ∧
      (q.re ^ 2 + q.imI ^ 2 + 2 * q.imJ ^ 2 + 2 * q.imK ^ 2).natAbs.Prime
    (∀ a b : ℤ, ¬ ∃ p q : QuaternionAlgebra ℤ (-1) 0 (-2), isPosPrime12 p ∧ isPosPrime12 q ∧ p + q = ⟨2, 2, a, b⟩) ∧
    (∀ k : ℤ, ¬ ((3 : ℤ) ∣ k) →
      ¬ ∃ p q : QuaternionAlgebra ℤ (-1) 0 (-2), isPosPrime12 p ∧ isPosPrime12 q ∧ p + q = ⟨3, 3, 3, k⟩)) := by
  dsimp only
  have big (r i j k : ℤ) (a : 0 < r) (b : 0 < i) (c : 0 < j) (e : 0 < k) :
      3 < r ^ 2 + i ^ 2 + 2 * j ^ 2 + 2 * k ^ 2 := by
    nlinarith [sq_nonneg (r-1), sq_nonneg (i-1), sq_nonneg (j-1), sq_nonneg (k-1)]
  constructor
  · rintro a b ⟨p,q,⟨pr,pi,pj,pk,hp⟩,⟨qr,qi,_⟩,h⟩
    have re : p.re + q.re = 2 := congrArg QuaternionAlgebra.re h
    have im : p.imI + q.imI = 2 := congrArg QuaternionAlgebra.imI h
    have hb := big _ _ _ _ pr pi pj pk
    rw [show p.re = 1 by omega, show p.imI = 1 by omega] at hb hp
    have := hp.eq_one_or_self_of_dvd 2 (by omega)
    omega
  · rintro k hk ⟨p,q,⟨pr,pi,pj,pk,hp⟩,⟨qr,qi,qj,qk,hq⟩,h⟩
    have re : p.re + q.re = 3 := congrArg QuaternionAlgebra.re h
    have im : p.imI + q.imI = 3 := congrArg QuaternionAlgebra.imI h
    have jm : p.imJ + q.imJ = 3 := congrArg QuaternionAlgebra.imJ h
    have km : p.imK + q.imK = k := congrArg QuaternionAlgebra.imK h
    have sq (x : ℤ) (hx : ¬ (3 : ℤ) ∣ x) : x ^ 2 % 3 = 1 := by
      have e : x ≡ x % 3 [ZMOD 3] := by show x % 3 = x % 3 % 3; simp
      have t := e.pow 2
      unfold Int.ModEq at t
      rw [t]
      rcases (show x % 3 = 1 ∨ x % 3 = 2 by omega) with he|he <;> rw [he] <;> decide
    have aux (x y z t : ℤ) (hx : x ∈ Set.Icc 1 2) (hy : y ∈ Set.Icc 1 2)
        (hz : z ∈ Set.Icc 1 2) (ht : 0 < t)
        (hP : (x ^ 2 + y ^ 2 + 2 * z ^ 2 + 2 * t ^ 2).natAbs.Prime) : (3 : ℤ) ∣ t := by
      by_contra hd
      simp only [Set.mem_Icc] at hx hy hz
      have hb := big x y z t (by omega) (by omega) (by omega) ht
      have ex := sq x (by omega)
      have ey := sq y (by omega)
      have ez := sq z (by omega)
      have et := sq t hd
      have := hP.eq_one_or_self_of_dvd 3 (by omega)
      omega
    have lp := aux p.re p.imI p.imJ p.imK (by constructor <;> omega)
      (by constructor <;> omega) (by constructor <;> omega) pk hp
    have lq := aux q.re q.imI q.imJ q.imK (by constructor <;> omega)
      (by constructor <;> omega) (by constructor <;> omega) qk hq
    exact hk (km ▸ dvd_add lp lq)
