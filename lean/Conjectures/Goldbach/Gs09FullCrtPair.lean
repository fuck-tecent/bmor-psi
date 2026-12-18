import Mathlib

theorem Conjectures.Goldbach.Gs09FullCrtPair : (by
  classical
  exact
    let Q := fun r a : ℕ => ((a^(r-1)-1)/r) % r
    let W := fun r k a : ℕ => 0<Q r a ∧ k*Q r a<r ∧ 4*(r-Q r (a+1))<r
    ∀ p q k a b : ℕ, Nat.Prime p → Nat.Prime q → p≠q → 0<k →
      ¬ p ∣ a*(a+1) → ¬ q ∣ b*(b+1) → W p k a → W q k b →
      ∃ c : ℕ, c<p^2*q^2 ∧ W p k c ∧ W q k c) := by
  intro Q W p q k a b hp hq hne _ ha hb wa wb
  have periodic {r x y : ℕ} (h : x ≡ y [MOD r^2]) (hy : ¬ r ∣ y) :
      Q r x = Q r y := by
    have hx : 0 < x := Nat.pos_of_ne_zero fun e =>
      hy ((h.dvd_iff (dvd_pow_self r (by decide : 2 ≠ 0))).mp (e ▸ dvd_zero r))
    have hy' : 0 < y := Nat.pos_of_ne_zero fun e => hy (e ▸ dvd_zero r)
    have hs := (h.pow (r-1)).sub_right (Nat.pow_pos hx) (Nat.pow_pos hy')
    unfold Q
    rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_two]
    exact congrArg (fun z : ℕ => z / r) hs
  have transfer {r x y : ℕ} (h : x ≡ y [MOD r^2]) (hy : ¬ r ∣ y*(y+1))
      (w : W r k y) : W r k x := by
    unfold W
    rw [periodic h (fun d => hy (dvd_mul_of_dvd_left d _)),
        periodic (h.add_right 1) (fun d => hy (dvd_mul_of_dvd_right d _))]
    exact w
  have co := ((Nat.coprime_primes hp hq).mpr hne).pow 2 2
  let c := Nat.chineseRemainder co a b
  exact ⟨c.val, Nat.chineseRemainder_lt_mul co a b (pow_ne_zero _ hp.ne_zero)
    (pow_ne_zero _ hq.ne_zero), transfer c.prop.1 ha wa, transfer c.prop.2 hb wb⟩
