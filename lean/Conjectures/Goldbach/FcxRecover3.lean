import Mathlib

theorem Conjectures.Goldbach.FcxRecover3 : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    ∀ x a y b z c : ℕ, sol x a y b z c → (x^a,y^b,z^c) ∈ ({(794537372728, 234466010672089, 235260548044817),(11688200277601, 890888060733048, 902576261010649),(1406408618241, 2399506333156, 3805914951397)} : Finset (ℕ × ℕ × ℕ)) →
    (x,a,y,b,z,c) ∈ ({(9262, 3, 15312283, 2, 113, 7),(43, 8, 96222, 3, 30042907, 2),(33, 8, 1549034, 2, 15613, 3)} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))) := by
  have expDvd (x i n p k : ℕ) (e : x^i = n) (h : n ≠ 0) (hp : p.Prime)
      (hl : p^k ∣ n) (hu : ¬ p^(k+1) ∣ n) : i ∣ k := by
    have le := (hp.pow_dvd_iff_le_factorization h).mp hl
    have lt := mt (hp.pow_dvd_iff_le_factorization h).mpr hu
    have eq : n.factorization p = k := by omega
    rw [← e, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at eq
    exact ⟨x.factorization p, eq.symm⟩
  intro sol x a y b z c hs ht
  obtain ⟨_, _, _, ha, hb, hc, hyp, _⟩ := hs
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at ht
  rcases ht with ⟨ex, ey, ez⟩ | ⟨ex, ey, ez⟩ | ⟨ex, ey, ez⟩
  · have da := expDvd x a _ 2 3 ex (by decide) (by norm_num) (by decide) (by decide)
    have va := ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp da).resolve_left (by omega)
    subst a
    have hx : x = 9262 := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (ex.trans (by decide))
    subst x
    have db := expDvd y b _ 7 2 ey (by decide) (by norm_num) (by decide) (by decide)
    have vb := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp db).resolve_left (by omega)
    subst b
    have hy : y = 15312283 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (ey.trans (by decide))
    subst y
    have dc := expDvd z c _ 113 7 ez (by decide) (by norm_num) (by decide) (by decide)
    have vc := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp dc).resolve_left (by omega)
    subst c
    have hz : z = 113 := (Nat.pow_left_inj (by decide : 7 ≠ 0)).mp (ez.trans (by decide))
    subst z
    decide
  · have db := expDvd y b _ 2 3 ey (by decide) (by norm_num) (by decide) (by decide)
    have vb := ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp db).resolve_left (by omega)
    subst b
    have hy : y = 96222 := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (ey.trans (by decide))
    subst y
    have dc := expDvd z c _ 109 2 ez (by decide) (by norm_num) (by decide) (by decide)
    have vc := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp dc).resolve_left (by omega)
    subst c
    have hz : z = 30042907 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (ez.trans (by decide))
    subst z
    have da := expDvd x a _ 43 8 ex (by decide) (by norm_num) (by decide) (by decide)
    have va : a = 8 := by
      have hi := Nat.le_of_dvd (by decide : 0 < 8) da
      interval_cases a <;> first | rfl | exact absurd da (by decide) | exact absurd hyp (by decide)
    subst a
    have hx : x = 43 := (Nat.pow_left_inj (by decide : 8 ≠ 0)).mp (ex.trans (by decide))
    subst x
    decide
  · have db := expDvd y b _ 2 2 ey (by decide) (by norm_num) (by decide) (by decide)
    have vb := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp db).resolve_left (by omega)
    subst b
    have hy : y = 1549034 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (ey.trans (by decide))
    subst y
    have dc := expDvd z c _ 13 3 ez (by decide) (by norm_num) (by decide) (by decide)
    have vc := ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp dc).resolve_left (by omega)
    subst c
    have hz : z = 15613 := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (ez.trans (by decide))
    subst z
    have da := expDvd x a _ 3 8 ex (by decide) (by norm_num) (by decide) (by decide)
    have va : a = 8 := by
      have hi := Nat.le_of_dvd (by decide : 0 < 8) da
      interval_cases a <;> first | rfl | exact absurd da (by decide) | exact absurd hyp (by decide)
    subst a
    have hx : x = 33 := (Nat.pow_left_inj (by decide : 8 ≠ 0)).mp (ex.trans (by decide))
    subst x
    decide
