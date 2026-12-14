import Mathlib.Tactic

section
namespace Fermat57

def H5 (x y : ℚ) : ℚ := x ^ 4 - x ^ 3 * y + x ^ 2 * y ^ 2 - x * y ^ 3 + y ^ 4

theorem h5_id (x y : ℚ) : 5 * (x ^ 2 + y ^ 2) ^ 2 = 4 * H5 x y + (x + y) ^ 4 := by
  unfold H5
  ring


theorem unramified_map {x y a b : ℚ} (ha : a ≠ 0)
    (hs : x + y = a ^ 7) (hh : H5 x y = b ^ 7) :
    (5 * (x ^ 2 + y ^ 2) / a ^ 14) ^ 2 = 20 * (b / a ^ 4) ^ 7 + 5 := by
  have h := h5_id x y
  rw [hs, hh] at h
  field_simp [ha]
  linear_combination 5 * h


theorem ramified_map {x y a b : ℚ} (ha : a ≠ 0)
    (hs : 5 * (x + y) = a ^ 7) (hh : H5 x y = 5 * b ^ 7) :
    ((5 : ℚ) ^ 7 * (x ^ 2 + y ^ 2) / a ^ 14) ^ 2 =
      4 * (25 * b / a ^ 4) ^ 7 + (5 : ℚ) ^ 9 := by
  have hs' : x + y = a ^ 7 / 5 := (eq_div_iff (by norm_num)).2 (by linear_combination hs)
  have h := h5_id x y
  rw [hs', hh] at h
  field_simp [ha]
  linear_combination (5 : ℚ) ^ 13 * h


theorem unramified_one_impossible {x y a b : ℚ} (ha : a ≠ 0) (hxy : x * y ≠ 0)
    (hs : x + y = a ^ 7) (hh : H5 x y = b ^ 7) :
    b / a ^ 4 ≠ 1 := by
  intro hb
  have hb' : b = a ^ 4 := by
    simpa using (div_eq_iff (pow_ne_zero 4 ha)).1 hb
  have hi := h5_id x y
  rw [hh, hb', hs] at hi
  have he : (x ^ 2 + y ^ 2) ^ 2 = ((x + y) ^ 2) ^ 2 := by
    rw [hs]
    linear_combination hi / 5
  have hnonneg : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have heq : x ^ 2 + y ^ 2 = (x + y) ^ 2 :=
    (sq_eq_sq_iff_eq_or_eq_neg.mp he).elim id (fun h => by nlinarith [sq_nonneg (x + y)])
  exact hxy (by nlinarith [heq])

end Fermat57
end

section
namespace Fermat57

abbrev C7Affine : Prop :=
  ∀ u v : ℚ, v ^ 2 = 20 * u ^ 7 + 5 → u = 1

abbrev D7AffineEmpty : Prop :=
  ∀ u v : ℚ, v ^ 2 ≠ 4 * u ^ 7 + 5 ^ 9


theorem unramified_end (hC : C7Affine) {x y a b : ℚ}
    (ha : a ≠ 0) (hxy : x * y ≠ 0) (hs : x + y = a ^ 7)
    (hh : H5 x y = b ^ 7) : False := by
  exact unramified_one_impossible ha hxy hs hh (hC _ _ (unramified_map ha hs hh))


theorem ramified_end (hD : D7AffineEmpty) {x y a b : ℚ}
    (ha : a ≠ 0) (hs : 5 * (x + y) = a ^ 7)
    (hh : H5 x y = 5 * b ^ 7) : False := by
  exact hD _ _ (ramified_map ha hs hh)

end Fermat57


namespace Fermat57





theorem from_explicit_inputs (hC : C7Affine) (hD : D7AffineEmpty)
    (split : ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
      x ^ 5 + y ^ 5 = z ^ 7 →
      (∃ a b : ℤ, x + y = a ^ 7 ∧ H5 (x : ℚ) (y : ℚ) = (b : ℚ) ^ 7) ∨
      (∃ a b : ℤ, 5 * (x + y) = a ^ 7 ∧ H5 (x : ℚ) (y : ℚ) = 5 * (b : ℚ) ^ 7)) :
    ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 →
      x * y * z ≠ 0 → x ^ 5 + y ^ 5 ≠ z ^ 7 := by
  intro x y z hg hn he
  have hxy : x * y ≠ 0 := left_ne_zero_of_mul hn
  have hz : z ≠ 0 := right_ne_zero_of_mul hn
  have hs : x + y ≠ 0 := by
    intro hh
    have h0 : x = -y := by omega
    have h1 : z ^ 7 = 0 := by
      rw [h0, neg_pow] at he
      norm_num at he
      linarith
    exact (pow_ne_zero 7 hz) h1
  have hp : (x : ℚ) * (y : ℚ) ≠ 0 := by exact_mod_cast hxy
  rcases split x y z hg he with ⟨a,b,ha,hb⟩ | ⟨a,b,ha,hb⟩
  · have ha0 : a ≠ 0 := by
      intro ht
      rw [ht] at ha
      norm_num at ha
      exact hs ha
    exact unramified_end hC (a := (a : ℚ)) (b := (b : ℚ)) (by exact_mod_cast ha0) hp (by exact_mod_cast ha) hb
  · have ha0 : a ≠ 0 := by
      intro ht
      rw [ht] at ha
      norm_num at ha
      exact hs ha
    exact ramified_end hD (a := (a : ℚ)) (b := (b : ℚ)) (by exact_mod_cast ha0) (by exact_mod_cast ha) hb

end Fermat57
end
