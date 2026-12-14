import Mathlib

theorem Conjectures.Goldbach.FcxRecover2 : (by
  classical
  exact
    let sol := fun (x a y b z c : ℕ) =>
      0 < x ∧ 0 < y ∧ 0 < z ∧ 2 ≤ a ∧ 2 ≤ b ∧ 2 ≤ c ∧
      a*b + b*c + c*a < a*b*c ∧ Nat.Coprime x y ∧
      x^a ≤ y^b ∧ x^a + y^b = z^c
    ∀ x a y b z c : ℕ, sol x a y b z c → (x^a,y^b,z^c) ∈ ({(410338673, 443688652450511, 443689062789184),(2827145944, 4899400744681, 4902227890625)} : Finset (ℕ × ℕ × ℕ)) →
    (x,a,y,b,z,c) ∈ ({(17, 7, 76271, 3, 21063928, 2),(1414, 3, 2213459, 2, 65, 7)} : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))) := by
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
  rcases ht with ⟨ex, ey, ez⟩ | ⟨ex, ey, ez⟩
  · have da := expDvd x a _ 17 7 ex (by decide) (by norm_num) (by decide) (by decide)
    have va := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp da).resolve_left (by omega)
    subst a
    have hx : x = 17 := (Nat.pow_left_inj (by decide : 7 ≠ 0)).mp (ex.trans (by decide))
    subst x
    have db := expDvd y b _ 13 3 ey (by decide) (by norm_num) (by decide) (by decide)
    have vb := ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp db).resolve_left (by omega)
    subst b
    have hy : y = 76271 := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (ey.trans (by decide))
    subst y
    have dc := expDvd z c _ 79 2 ez (by decide) (by norm_num) (by decide) (by decide)
    have vc := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp dc).resolve_left (by omega)
    subst c
    have hz : z = 21063928 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (ez.trans (by decide))
    subst z
    decide
  · have da := expDvd x a _ 2 3 ex (by decide) (by norm_num) (by decide) (by decide)
    have va := ((Nat.dvd_prime (by norm_num : Nat.Prime 3)).mp da).resolve_left (by omega)
    subst a
    have hx : x = 1414 := (Nat.pow_left_inj (by decide : 3 ≠ 0)).mp (ex.trans (by decide))
    subst x
    have db := expDvd y b _ 479 2 ey (by decide) (by norm_num) (by decide) (by decide)
    have vb := ((Nat.dvd_prime (by norm_num : Nat.Prime 2)).mp db).resolve_left (by omega)
    subst b
    have hy : y = 2213459 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (ey.trans (by decide))
    subst y
    have dc := expDvd z c _ 5 7 ez (by decide) (by norm_num) (by decide) (by decide)
    have vc := ((Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp dc).resolve_left (by omega)
    subst c
    have hz : z = 65 := (Nat.pow_left_inj (by decide : 7 ≠ 0)).mp (ez.trans (by decide))
    subst z
    decide
