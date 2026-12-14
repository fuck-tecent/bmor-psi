import Mathlib

theorem Conjectures.Goldbach.AntoCayleyEisensteinShiftTwoModThreeLock : (by
  classical
  exact
    let R3 := QuadraticAlgebra ℤ (-1) 1
    let nm3 : R3 → ℤ := fun z => z.re ^ 2 + z.re * z.im + z.im ^ 2
    (∀ p : R3, Prime p → 3 < nm3 p → Prime (p + ⟨2, 0⟩) → 3 < nm3 (p + ⟨2, 0⟩) →
      (3 : ℤ) ∣ (p.re - p.im - 2)) ∧
    (∀ z : R3,
      (∃ p q : R3, Prime p ∧ 3 < nm3 p ∧ Prime (p + ⟨2, 0⟩) ∧ 3 < nm3 (p + ⟨2, 0⟩) ∧
        Prime q ∧ 3 < nm3 q ∧ Prime (q + ⟨2, 0⟩) ∧ 3 < nm3 (q + ⟨2, 0⟩) ∧ p + q = z) →
      (3 : ℤ) ∣ (z.re - z.im - 1))) := by
  let R := QuadraticAlgebra ℤ (-1) 1
  let n : R → ℤ := fun z => z.re ^ 2 + z.re * z.im + z.im ^ 2
  have avoid (p : R) (hp : Prime p) (h : 3 < n p) : ¬ (3 : ℤ) ∣ p.re - p.im := by
    rintro ⟨k, hk⟩
    let a : R := ⟨1,1⟩
    let b : R := ⟨p.im + 2*k,-k⟩
    have e : p = a * b := by
      apply QuadraticAlgebra.ext <;> simp [R,a,b,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> omega
    have hn : 3 < p.norm := by
      rw [QuadraticAlgebra.norm_def]
      dsimp [n] at h
      linarith
    have ha : a.norm = 3 := by decide
    have he := congrArg QuadraticAlgebra.norm e
    rw [map_mul, ha] at he
    rcases hp.dvd_or_dvd (dvd_of_eq e) with d | d
    · have hd := map_dvd QuadraticAlgebra.norm d
      rw [ha] at hd
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 3) hd
      omega
    · have hd := map_dvd QuadraticAlgebra.norm d
      have := Int.le_of_dvd (by omega : 0 < b.norm) hd
      omega
  have lock (p : R) (hp : Prime p) (h : 3 < n p) (ht : Prime (p + ⟨2,0⟩))
      (u : 3 < n (p + ⟨2,0⟩)) : (3 : ℤ) ∣ p.re - p.im - 2 := by
    have h₁ := avoid p hp h
    have h₂ := avoid _ ht u
    change ¬ (3 : ℤ) ∣ p.re + 2 - (p.im + 0) at h₂
    omega
  refine ⟨lock, ?_⟩
  rintro _ ⟨p,q,h,i,j,k,l,m,o,r,rfl⟩
  have hp := lock p h i j k
  have hq := lock q l m o r
  change (3 : ℤ) ∣ p.re + q.re - (p.im + q.im) - 1
  omega

