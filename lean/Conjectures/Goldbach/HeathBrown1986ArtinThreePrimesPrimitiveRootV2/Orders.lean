import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRootV2.Residues

/-!
# Multiplicative orders at the sifted primes

Euler's criterion excludes 2 as a divisor of the index of a nonsquare.
Every proper order therefore omits an odd prime factor of the group size.
If a base omits the larger prime factor, that base has small order. Otherwise
the three bases share a small exponent.
-/

noncomputable section
namespace HBArtin

private lemma order_ne_full {p : ℕ} (h : ¬ hit p) (i : Fin 3) :
    orderOf (base i : ZMod p) ≠ p - 1 := by
  intro he
  apply h
  rcases base_mem i with hi | hi | hi
  · left
    simpa [hi] using he
  · right
    left
    simpa [hi] using he
  · right
    right
    simpa [hi] using he

/-- A prime divisor of the index of a proper order divides the odd part. -/
private lemma missing_factor {p : ℕ} (hp : p.Prime) (h4 : 4 ∣ p - 1)
    (hodd : p / 2 = (p - 1) / 2) {x : ZMod p} (hx : x ≠ 0)
    (hns : ¬ IsSquare x) (hne : orderOf x ≠ p - 1) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ∣ (p - 1) / 4 ∧ ℓ * orderOf x ∣ p - 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨j, hj⟩ := ZMod.orderOf_dvd_card_sub_one hx
  have hj1 : j ≠ 1 := by
    rintro rfl
    exact hne (by simpa using hj.symm)
  obtain ⟨ℓ, hℓ, hdiv⟩ := Nat.exists_prime_and_dvd hj1
  have hmul : ℓ * orderOf x ∣ p - 1 := by
    rw [hj, mul_comm]
    exact Nat.mul_dvd_mul_left _ hdiv
  have hℓp := dvd_trans (Nat.dvd_mul_right ℓ (orderOf x)) hmul
  have hℓ2 : ℓ ≠ 2 := by
    rintro rfl
    apply hns
    rw [ZMod.euler_criterion p hx, hodd, ← orderOf_dvd_iff_pow_eq_one]
    exact (Nat.dvd_div_iff_mul_dvd hℓp).mpr hmul
  refine ⟨ℓ, hℓ, ?_, hmul⟩
  have hfac : ℓ ∣ 4 * ((p - 1) / 4) := by rw [Nat.mul_div_cancel' h4]; exact hℓp
  refine (hℓ.dvd_mul.mp hfac).resolve_left ?_
  intro hd
  have hd2 := hℓ.dvd_of_dvd_pow (show ℓ ∣ 2 ^ 2 by simpa using hd)
  exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).mp hd2)

private lemma exponent_bound {X d r : ℕ} {a b : ℝ}
    (hX : 0 < X) (hle : r * d ≤ X) (hr : (X : ℝ) ^ a ≤ r) (hab : a + b = 1) :
    (d : ℝ) ≤ (X : ℝ) ^ b := by
  have hX' : 0 < (X : ℝ) := by exact_mod_cast hX
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hX' a)
  calc (X : ℝ) ^ a * d ≤ r * (d : ℝ) := mul_le_mul_of_nonneg_right hr (by positivity)
    _ ≤ (X : ℝ) := by exact_mod_cast hle
    _ = (X : ℝ) ^ a * (X : ℝ) ^ b := by rw [← Real.rpow_add hX', hab, Real.rpow_one]

theorem orders {X p : ℕ} {δ : ℝ} (hp : candidate X δ p) (hle : p ≤ X) (hhit : ¬ hit p) :
    smallOne X δ p ∨ smallThree X δ p := by
  obtain ⟨hp, hp5, hres, q, hq, hqsize, hsplit⟩ := hp
  have hX : 0 < X := by omega
  have hp1 : 0 < p - 1 := by omega
  have h4 : 4 ∣ p - 1 := by omega
  have hodd : p / 2 = (p - 1) / 2 := by omega
  have hqdiv : q ∣ (p - 1) / 4 := by
    rcases hsplit with h | ⟨r, _, _, h⟩
    · rw [h]
    · rw [h]; exact Nat.dvd_mul_right _ _
  have hqp : q ∣ p - 1 := dvd_trans hqdiv (Nat.div_dvd_of_dvd h4)
  have hqpos := Nat.div_pos (Nat.le_of_dvd hp1 hqp) hq.pos
  by_cases hsmall : smallOne X δ p
  · exact Or.inl hsmall
  right
  refine ⟨(p - 1) / q, hqpos, ?_, ?_⟩
  · apply exponent_bound hX _ hqsize (by ring)
    rw [Nat.mul_div_cancel' hqp]
    omega
  intro i
  obtain ⟨ℓ, hℓ, hd, hm⟩ := missing_factor hp h4 hodd (base_ne_zero hp5 i)
    (nonsquare hp hp5 hres i) (order_ne_full hhit i)
  have heq : ℓ = q := by
    apply (Nat.prime_dvd_prime_iff_eq hℓ hq).mp
    rcases hsplit with h | ⟨r, hr, hrsize, h⟩
    · rwa [h] at hd
    rw [h] at hd
    rcases hℓ.dvd_mul.mp hd with hq' | hr'
    · exact hq'
    have he := (Nat.prime_dvd_prime_iff_eq hℓ hr).mp hr'
    rw [he] at hm
    exfalso
    exact hsmall ⟨i, exponent_bound hX ((Nat.le_of_dvd hp1 hm).trans (by omega))
      hrsize (by ring)⟩
  rw [heq] at hm
  exact orderOf_dvd_iff_pow_eq_one.mp ((Nat.dvd_div_iff_mul_dvd hqp).mpr hm)

end HBArtin
