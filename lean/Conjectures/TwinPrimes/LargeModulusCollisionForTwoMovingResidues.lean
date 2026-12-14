import Mathlib

theorem Conjectures.TwinPrimes.LargeModulusCollisionForTwoMovingResidues : (by
  classical
  exact
    ∀ P T B r t u p q : ℕ, 0 < r → r ≤ T → 0 < t → t ≤ T → 0 < u → u ≤ T →
      r ≠ t → r ≠ u → p.Prime → q.Prime → T < p → p ≤ P → T < q → q ≤ P →
      (p,t) ≠ (q,u) → 2*P*T^2 ≤ B^2 →
      let N : ℤ := ((r:ℤ)-t)*q*u - ((r:ℤ)-u)*p*t
      N ≠ 0 ∧ N.natAbs ≤ 2*P*T^2 ∧
        ∀ a b : ℕ, a.Prime → b.Prime → B < a → B < b →
          a ∣ N.natAbs → b ∣ N.natAbs → a = b) := by
  intro P T B r t u p q hr hrT ht htT hu huT hrt _ hp hq hTp hpP _ hqP hne hB N
  have dt : ((r:ℤ)-t).natAbs ≤ T := by omega
  have du : ((r:ℤ)-u).natAbs ≤ T := by omega
  have nz : N ≠ 0 := by
    intro he
    have eq : ((r:ℤ)-t)*q*u = ((r:ℤ)-u)*p*t := sub_eq_zero.mp he
    have h := congrArg Int.natAbs eq
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h
    have dv : p ∣ ((r:ℤ)-t).natAbs * q * u := by
      rw [h]
      exact dvd_mul_of_dvd_left (dvd_mul_left p _) _
    have pq : p = q := by
      rcases hp.dvd_mul.mp dv with h' | h'
      · rcases hp.dvd_mul.mp h' with e|e
        · have := Nat.le_of_dvd (by omega : 0 < ((r:ℤ)-t).natAbs) e
          omega
        · exact (Nat.prime_dvd_prime_iff_eq hp hq).mp e
      · have := Nat.le_of_dvd hu h'
        omega
    subst q
    have h0 : (r:ℤ)*p*((u:ℤ)-t) = 0 := by linear_combination eq
    have h1 := (mul_eq_zero.mp h0).resolve_left (by have := hp.pos; positivity)
    have hut : u = t := by omega
    exact hne (by rw [hut])
  have bound : N.natAbs ≤ 2*P*T^2 := by
    unfold N
    apply (Int.natAbs_sub_le _ _).trans
    simp only [Int.natAbs_mul, Int.natAbs_natCast]
    calc
      _ ≤ T*P*T + T*P*T :=
        Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul dt hqP) huT)
          (Nat.mul_le_mul (Nat.mul_le_mul du hpP) htT)
      _ = _ := by ring
  refine ⟨nz, bound, ?_⟩
  intro a b ha hb haB hbB da db
  by_contra hab
  have co := ha.coprime_iff_not_dvd.mpr (fun e => hab ((Nat.prime_dvd_prime_iff_eq ha hb).mp e))
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (co.mul_dvd_of_dvd_of_dvd da db)
  have hgt : B^2 < a*b := by rw [sq]; exact Nat.mul_lt_mul_of_lt_of_lt haB hbB
  exact hgt.not_ge (hle.trans (bound.trans hB))
