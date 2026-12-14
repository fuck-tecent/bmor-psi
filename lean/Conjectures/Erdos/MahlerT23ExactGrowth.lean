import Mathlib

open Polynomial

private noncomputable def mahlerProduct (length : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range length, (1 - X ^ (2 ^ j)) ^ 3

private theorem coeff_mul_high_factor (p : Polynomial ℤ) {n d : ℕ} (h : n < d)
    (m : ℕ) : (p * (1 - X ^ d) ^ m).coeff n = p.coeff n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow',
      ite_eq_right (Nat.not_le_of_lt h), sub_zero, ih]

private theorem mahlerProduct_coeff_stable {l m n : ℕ} (hlm : l ≤ m) (hn : n < 2 ^ l) :
    (mahlerProduct m).coeff n = (mahlerProduct l).coeff n := by
  induction m, hlm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hn' : n < 2 ^ m := hn.trans_le (Nat.pow_le_pow_right (by decide) hm)
    calc
      (mahlerProduct (m + 1)).coeff n =
          (mahlerProduct m * (1 - X ^ (2 ^ m)) ^ 3).coeff n := by
        simp only [mahlerProduct, Finset.prod_range_succ]
      _ = (mahlerProduct m).coeff n := coeff_mul_high_factor _ hn' 3
      _ = (mahlerProduct l).coeff n := ih

private theorem mahlerProduct_expand (l : ℕ) :
    mahlerProduct (l + 1) = (1 - X) ^ 3 * expand ℤ 2 (mahlerProduct l) := by
  unfold mahlerProduct
  rw [Finset.prod_range_succ', map_prod]
  simp only [pow_zero, pow_one, map_pow, map_sub, map_one, expand_X, ← pow_mul,
    pow_succ' (2 : ℕ)]
  exact mul_comm _ _

private theorem mahlerProduct_coeff_step (l n : ℕ) :
    (mahlerProduct (l + 1)).coeff (2 * (n + 1) + 1) =
      -3 * (mahlerProduct l).coeff (n + 1) - (mahlerProduct l).coeff n ∧
    (mahlerProduct (l + 1)).coeff (2 * (n + 1)) =
      (mahlerProduct l).coeff (n + 1) + 3 * (mahlerProduct l).coeff n := by
  let p := mahlerProduct l
  have split : mahlerProduct (l + 1) =
      expand ℤ 2 ((1 + 3 * X) * p) - X * expand ℤ 2 ((3 + X) * p) := by
    rw [mahlerProduct_expand]
    change (1 - X) ^ 3 * expand ℤ 2 p = _
    simp only [map_mul, map_add, map_one, map_ofNat, expand_X]
    ring
  have coeff_odd (q : Polynomial ℤ) (m : ℕ) : (expand ℤ 2 q).coeff (2 * m + 1) = 0 := by
    rw [coeff_expand (by decide : 0 < (2 : ℕ)), ite_eq_right (by omega)]
  have coeff_even (q : Polynomial ℤ) (m : ℕ) : (expand ℤ 2 q).coeff (2 * m) = q.coeff m :=
    coeff_expand_mul' (by decide) q m
  have coeff_shifted_even (q : Polynomial ℤ) (m : ℕ) :
      (X * expand ℤ 2 q).coeff (2 * (m + 1)) = 0 := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, coeff_X_mul, coeff_odd]
  constructor
  · rw [split, coeff_sub, coeff_odd, coeff_X_mul, coeff_even, add_mul, coeff_add,
      coeff_ofNat_mul, coeff_X_mul]
    change 0 - (3 * p.coeff (n + 1) + p.coeff n) = -3 * p.coeff (n + 1) - p.coeff n
    ring
  · rw [split, coeff_sub, coeff_shifted_even, coeff_even, add_mul, one_mul, mul_assoc,
      coeff_add, coeff_ofNat_mul, coeff_X_mul, sub_zero]

theorem Conjectures.Erdos.MahlerT23ExactGrowth : (let mahlerCoeff (k m n : ℕ) : ℤ := (Finset.prod (Finset.range (n + 1)) (fun j => ((1 : Polynomial ℤ) - Polynomial.X ^ (k ^ j)) ^ m)).coeff n; ∀ r : ℕ, mahlerCoeff 2 3 (2 ^ (2 * r + 1) - 1) = -3 * (8 : ℤ) ^ r ∧ mahlerCoeff 2 3 (2 ^ (2 * r + 2) - 1) = (8 : ℤ) ^ (r + 1)) := by
  let a (l : ℕ) := (mahlerProduct (l + 1)).coeff (2 ^ (l + 1) - 1)
  let b (l : ℕ) := (mahlerProduct (l + 1)).coeff (2 ^ (l + 1) - 2)
  have step (l : ℕ) : a (l + 1) = -3 * a l - b l ∧ b (l + 1) = a l + 3 * b l := by
    have hpos : 0 < (2 : ℕ) ^ l := pow_pos (by decide) l
    have hpow : 2 ≤ (2 : ℕ) ^ (l + 1) := by
      rw [pow_succ]
      omega
    have hprev : 2 ^ (l + 1) - 2 + 1 = 2 ^ (l + 1) - 1 := by omega
    have hodd : 2 ^ (l + 1 + 1) - 1 = 2 * (2 ^ (l + 1) - 2 + 1) + 1 := by
      rw [pow_succ (2 : ℕ) (l + 1)]
      omega
    have heven : 2 ^ (l + 1 + 1) - 2 = 2 * (2 ^ (l + 1) - 2 + 1) := by
      rw [pow_succ (2 : ℕ) (l + 1)]
      omega
    simpa only [a, b, hodd, heven, ← hprev] using
      mahlerProduct_coeff_step (l + 1) (2 ^ (l + 1) - 2)
  have base : a 0 = -3 ∧ b 0 = 1 := by
    change (mahlerProduct 1).coeff 1 = -3 ∧ (mahlerProduct 1).coeff 0 = 1
    have hfirst : mahlerProduct 1 = (1 - X) ^ 3 := by simp [mahlerProduct]
    have hcube : ((1 - X) ^ 3 : Polynomial ℤ) = 1 - 3 * X + 3 * X ^ 2 - X ^ 3 := by ring
    rw [hfirst, hcube]
    norm_num [coeff_one, coeff_X_pow]
  have values (r : ℕ) : a (2 * r) = -3 * (8 : ℤ) ^ r ∧ b (2 * r) = 8 ^ r := by
    induction r with
    | zero => simpa using base
    | succ r ih =>
      have h₁ := step (2 * r)
      have h₂ := step (2 * r + 1)
      rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega]
      constructor
      · rw [h₂.1, h₁.1, h₁.2, ih.1, ih.2, pow_succ]
        ring
      · rw [h₂.2, h₁.1, h₁.2, ih.1, ih.2, pow_succ]
        ring
  have coeff_at_power (l : ℕ) : (mahlerProduct (2 ^ l - 1 + 1)).coeff (2 ^ l - 1) =
      (mahlerProduct l).coeff (2 ^ l - 1) := by
    have hpow := l.lt_two_pow_self
    exact mahlerProduct_coeff_stable (by omega) (by omega)
  dsimp only
  intro r
  change (mahlerProduct (2 ^ (2 * r + 1) - 1 + 1)).coeff (2 ^ (2 * r + 1) - 1) =
      -3 * (8 : ℤ) ^ r ∧
    (mahlerProduct (2 ^ (2 * r + 2) - 1 + 1)).coeff (2 ^ (2 * r + 2) - 1) = 8 ^ (r + 1)
  simp only [coeff_at_power]
  change a (2 * r) = _ ∧ a (2 * r + 1) = _
  refine ⟨(values r).1, ?_⟩
  rw [(step (2 * r)).1, (values r).1, (values r).2, pow_succ]
  ring
