import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open PowerSeries

private theorem term_le_product (p q : PowerSeries ℕ) (i j : ℕ) :
    coeff i p * coeff j q ≤ coeff (i+j) (p*q) := by
  rw [coeff_mul]
  exact Finset.single_le_sum (f := fun x : ℕ × ℕ => coeff x.1 p * coeff x.2 q)
    (fun _ _ => Nat.zero_le _) (a := (i,j)) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

private theorem nonunit_of_term {p : PowerSeries ℕ} (i : ℕ) (hi : i ≠ 0)
    (hp : coeff i p ≠ 0) : ¬ IsUnit p := by
  intro hu
  obtain ⟨q,hq⟩ := hu.exists_right_inv
  have h0 := congrArg constantCoeff hq
  rw [map_mul, map_one] at h0
  have he := Nat.eq_one_of_mul_eq_one_left h0
  have hb := term_le_product p q i 0
  rw [hq, Nat.add_zero, coeff_one, ite_eq_right hi, coeff_zero_eq_constantCoeff_apply,
    he, mul_one] at hb
  exact hp (Nat.eq_zero_of_le_zero hb)

private theorem linear_factor (a : ℕ) (p q : PowerSeries ℕ)
    (h : C a + X = p * q) (h1 : coeff 1 p * constantCoeff q = 1) : IsUnit q := by
  have hp := Nat.eq_one_of_mul_eq_one_right h1
  have hq := Nat.eq_one_of_mul_eq_one_left h1
  suffices q = 1 by rw [this]; exact isUnit_one
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0
  · simpa [hn] using hq
  have hb := term_le_product p q 1 n
  rw [← h, hp, one_mul, map_add, coeff_C, coeff_X, ite_eq_right (by omega),
    ite_eq_right (by omega)] at hb
  rw [coeff_one, ite_eq_right hn]
  omega


theorem Conjectures.Goldbach.AgfPseriesNatLinearUniversalIrreducibility : (by
  classical
  exact
    (∀ a : ℕ, Irreducible ((PowerSeries.C a : PowerSeries ℕ) + PowerSeries.X)) ∧
    (¬ Irreducible ((PowerSeries.C 6 : PowerSeries ℤ) + PowerSeries.X))) := by
  constructor
  · intro a
    constructor
    · apply nonunit_of_term 1 (by decide)
      simp [coeff_X]
    · intro p q h
      have hs := congrArg (coeff 1) h
      rw [map_add, coeff_C, coeff_X, coeff_one_mul] at hs
      simp only [one_ne_zero, ↓reduceIte, zero_add] at hs
      rcases show coeff 1 p * constantCoeff q = 1 ∨
          coeff 1 q * constantCoeff p = 1 by omega with hp | hq
      · exact Or.inr (linear_factor a p q h hp)
      · exact Or.inl (linear_factor a q p (h.trans (mul_comm _ _)) hq)
  · intro hirr
    let c : PowerSeries ℤ := PowerSeries.map (Nat.castRingHom ℤ) catalanSeries
    have hc : c ^ 2 * X + 1 = c := by
      have h := congrArg (PowerSeries.map (Nat.castRingHom ℤ)) catalanSeries_sq_mul_X_add_one
      simpa only [map_add, map_mul, map_pow, map_one, map_X] using h
    have he : (C 6 : PowerSeries ℤ) + X = (2 + X*c) * (3 - X*c) := by
      rw [show (C 6 : PowerSeries ℤ) = 6 by norm_num]
      calc
        _ = 6 + X * (c ^ 2 * X + 1) - (X*c)^2 := by ring
        _ = _ := by rw [hc]; ring
    rcases hirr.isUnit_or_isUnit he with hu | hu
    · have h := isUnit_constantCoeff _ hu
      norm_num [Int.isUnit_iff, map_ofNat] at h
    · have h := isUnit_constantCoeff _ hu
      norm_num [Int.isUnit_iff, map_ofNat] at h
