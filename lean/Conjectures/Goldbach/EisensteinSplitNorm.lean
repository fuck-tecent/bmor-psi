import Mathlib

theorem Conjectures.Goldbach.EisensteinSplitNorm : (by
    classical
    exact ∀ p : ℕ, p.Prime → p % 3 = 1 →
      ∃ z : QuadraticAlgebra ℤ (-1) 1, QuadraticAlgebra.norm z = (p : ℤ)) := by
  intro p hp hp3
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h3dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
  have hu3 : u ^ 3 = 1 := by
    rw [← hu]
    exact pow_orderOf_eq_one u
  have hu1 : u ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hu
    omega
  let x : ZMod p := (u : ZMod p)
  have hx3 : x ^ 3 = 1 := by
    change ((u : ZMod p)) ^ 3 = 1
    rw [← Units.val_pow_eq_pow_val, hu3, Units.val_one]
  have hx1 : x ≠ 1 := by
    intro h
    apply hu1
    exact Units.ext h
  have hxpoly : x ^ 2 + x + 1 = 0 := by
    have hmul : (x - 1) * (x ^ 2 + x + 1) = 0 := by
      calc
        (x - 1) * (x ^ 2 + x + 1) = x ^ 3 - 1 := by ring
        _ = 1 - 1 := by rw [hx3]
        _ = 0 := sub_self 1
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd (sub_eq_zero.mp h) hx1
    · exact h
  let c : ℤ := (x.val : ℤ)
  have hc_cast : (c : ZMod p) = x := by
    change ((x.val : ℤ) : ZMod p) = x
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  let s : ℕ := Nat.sqrt p
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (s + 1) × Fin (s + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  let f : Fin (s + 1) × Fin (s + 1) → ZMod p :=
    fun q => (q.1.val : ZMod p) + (c : ZMod p) * (q.2.val : ZMod p)
  obtain ⟨q₁, q₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let a : ℤ := (q₁.1.val : ℤ) - (q₂.1.val : ℤ)
  let b : ℤ := (q₁.2.val : ℤ) - (q₂.2.val : ℤ)
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    have ha0 : a = 0 := by
      by_contra ha
      exact h (Or.inl ha)
    have hb0 : b = 0 := by
      by_contra hb
      exact h (Or.inr hb)
    apply hne
    ext <;> omega
  have hq11 : (q₁.1.val : ℤ) ≤ (s : ℤ) := by
    have := q₁.1.isLt
    omega
  have hq21 : (q₂.1.val : ℤ) ≤ (s : ℤ) := by
    have := q₂.1.isLt
    omega
  have hq12 : (q₁.2.val : ℤ) ≤ (s : ℤ) := by
    have := q₁.2.isLt
    omega
  have hq22 : (q₂.2.val : ℤ) ≤ (s : ℤ) := by
    have := q₂.2.isLt
    omega
  have ha_sq : a ^ 2 ≤ (s : ℤ) ^ 2 := by
    have h1 : -(s : ℤ) ≤ a := by omega
    have h2 : a ≤ (s : ℤ) := by omega
    nlinarith
  have hb_sq : b ^ 2 ≤ (s : ℤ) ^ 2 := by
    have h1 : -(s : ℤ) ≤ b := by omega
    have h2 : b ≤ (s : ℤ) := by omega
    nlinarith
  have hmod : ((a + c * b : ℤ) : ZMod p) = 0 := by
    have hsub : f q₁ - f q₂ = 0 := sub_eq_zero.mpr hfeq
    have hcast : ((a + c * b : ℤ) : ZMod p) = f q₁ - f q₂ := by
      simp only [a, b, f, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
      ring
    rw [hcast, hsub]
  have hform_mod : ((a ^ 2 - a * b + b ^ 2 : ℤ) : ZMod p) = 0 := by
    have ha_eq : (a : ZMod p) = -((c : ZMod p) * (b : ZMod p)) := by
      have h1 : (a : ZMod p) + (c : ZMod p) * (b : ZMod p) = 0 := by
        simpa [Int.cast_add, Int.cast_mul] using hmod
      exact eq_neg_of_add_eq_zero_left h1
    simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow]
    rw [ha_eq, hc_cast]
    calc
      (-(x * (b : ZMod p))) ^ 2 - -(x * (b : ZMod p)) * (b : ZMod p) + (b : ZMod p) ^ 2 =
          (b : ZMod p) ^ 2 * (x ^ 2 + x + 1) := by ring
      _ = (b : ZMod p) ^ 2 * 0 := by rw [hxpoly]
      _ = 0 := mul_zero _
  have hdvd : (p : ℤ) ∣ a ^ 2 - a * b + b ^ 2 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hform_mod
  obtain ⟨k, hk⟩ := hdvd
  have hpos : 0 < a ^ 2 - a * b + b ^ 2 := by
    rcases hab_ne with ha0 | hb0
    · nlinarith [sq_pos_of_ne_zero ha0, sq_nonneg (a - 2 * b)]
    · nlinarith [sq_pos_of_ne_zero hb0, sq_nonneg (2 * a - b)]
  have hs_lt : (s : ℤ) ^ 2 < (p : ℤ) := by
    have hle : s * s ≤ p := Nat.sqrt_le p
    have hne_sq : s * s ≠ p := by
      intro heq
      have hsdvd : s ∣ p := ⟨s, heq.symm⟩
      rcases hp.eq_one_or_self_of_dvd s hsdvd with hs1 | hsp
      · rw [hs1] at heq
        have := hp.two_le
        omega
      · rw [hsp] at heq
        have := hp.two_le
        nlinarith
    have hlt_nat : s * s < p := lt_of_le_of_ne hle hne_sq
    exact_mod_cast (by simpa [sq] using hlt_nat : s ^ 2 < p)
  have hlt3p : a ^ 2 - a * b + b ^ 2 < 3 * (p : ℤ) := by
    nlinarith [sq_nonneg (a + b)]
  have hp_pos : (0 : ℤ) < (p : ℤ) := by
    have := hp.pos
    omega
  have hk_pos : 0 < k := by nlinarith
  have hk_lt3 : k < 3 := by nlinarith
  have hk_ne2 : k ≠ 2 := by
    intro hk2
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have h2p : (2 * (p : ℤ)) % 4 = 2 := by omega
    have hform2 : (a ^ 2 - a * b + b ^ 2) % 4 = 2 := by
      rw [hk, hk2]
      omega
    have hqa : a = 2 * (a / 2) + a % 2 := by omega
    have hqb : b = 2 * (b / 2) + b % 2 := by omega
    have hra : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hrb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases hra with ha0 | ha1 <;> rcases hrb with hb0 | hb1
    · have h4 : a ^ 2 - a * b + b ^ 2 =
          4 * ((a / 2) ^ 2 - (a / 2) * (b / 2) + (b / 2) ^ 2) := by
        calc
          a ^ 2 - a * b + b ^ 2 =
              (2 * (a / 2) + a % 2) ^ 2 - (2 * (a / 2) + a % 2) * (2 * (b / 2) + b % 2) +
                (2 * (b / 2) + b % 2) ^ 2 := by rw [← hqa, ← hqb]
          _ = 4 * ((a / 2) ^ 2 - (a / 2) * (b / 2) + (b / 2) ^ 2) := by
            rw [ha0, hb0]; ring
      omega
    · have hodd : a ^ 2 - a * b + b ^ 2 =
          2 * (2 * (a / 2) ^ 2 - (a / 2) * (2 * (b / 2) + 1) + 2 * (b / 2) ^ 2 + 2 * (b / 2)) + 1 := by
        calc
          a ^ 2 - a * b + b ^ 2 =
              (2 * (a / 2) + a % 2) ^ 2 - (2 * (a / 2) + a % 2) * (2 * (b / 2) + b % 2) +
                (2 * (b / 2) + b % 2) ^ 2 := by rw [← hqa, ← hqb]
          _ = 2 * (2 * (a / 2) ^ 2 - (a / 2) * (2 * (b / 2) + 1) + 2 * (b / 2) ^ 2 + 2 * (b / 2)) + 1 := by
            rw [ha0, hb1]; ring
      omega
    · have hodd : a ^ 2 - a * b + b ^ 2 =
          2 * (2 * (a / 2) ^ 2 + 2 * (a / 2) - (2 * (a / 2) + 1) * (b / 2) + 2 * (b / 2) ^ 2) + 1 := by
        calc
          a ^ 2 - a * b + b ^ 2 =
              (2 * (a / 2) + a % 2) ^ 2 - (2 * (a / 2) + a % 2) * (2 * (b / 2) + b % 2) +
                (2 * (b / 2) + b % 2) ^ 2 := by rw [← hqa, ← hqb]
          _ = 2 * (2 * (a / 2) ^ 2 + 2 * (a / 2) - (2 * (a / 2) + 1) * (b / 2) + 2 * (b / 2) ^ 2) + 1 := by
            rw [ha1, hb0]; ring
      omega
    · have hodd : a ^ 2 - a * b + b ^ 2 =
          2 * (2 * (a / 2) ^ 2 + 2 * (a / 2) - 2 * (a / 2) * (b / 2) - (a / 2) - (b / 2) +
            2 * (b / 2) ^ 2 + 2 * (b / 2)) + 1 := by
        calc
          a ^ 2 - a * b + b ^ 2 =
              (2 * (a / 2) + a % 2) ^ 2 - (2 * (a / 2) + a % 2) * (2 * (b / 2) + b % 2) +
                (2 * (b / 2) + b % 2) ^ 2 := by rw [← hqa, ← hqb]
          _ = 2 * (2 * (a / 2) ^ 2 + 2 * (a / 2) - 2 * (a / 2) * (b / 2) - (a / 2) - (b / 2) +
              2 * (b / 2) ^ 2 + 2 * (b / 2)) + 1 := by
            rw [ha1, hb1]; ring
      omega
  have hk1 : k = 1 := by omega
  refine ⟨⟨a, -b⟩, ?_⟩
  simp [QuadraticAlgebra.norm]
  rw [hk1, mul_one] at hk
  rw [← hk]
  ring
