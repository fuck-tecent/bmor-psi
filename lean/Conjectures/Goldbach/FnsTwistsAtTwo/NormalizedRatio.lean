import Conjectures.Goldbach.FnsTwistsAtTwo.InertiaSquare

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- Balance the two powers of the uniformizer used in the square defect certificates. -/
def normalizedRatio (x y π : K) (a b : ℕ) : K :=
  (x * π ^ (b - a)) / (y * π ^ (a - b))

theorem normalized_terms_valuation (v : Valuation K Γ₀) {π x y : K} {a b : ℕ}
    (hx : v x = v π ^ a) (hy : v y = v π ^ b) :
    v (x * π ^ (b - a)) = v π ^ max a b ∧
      v (y * π ^ (a - b)) = v π ^ max a b := by
  constructor <;> rw [map_mul, map_pow]
  · rw [hx, ← pow_add, show a + (b - a) = max a b by omega]
  · rw [hy, ← pow_add, show b + (a - b) = max a b by omega]

theorem normalized_ratio_sub_square (v : Valuation K Γ₀) {π x y z : K} {a b : ℕ}
    (hπ : π ≠ 0) (hy : v y = v π ^ b) :
    v (normalizedRatio x y π a b - z ^ 2) =
      v (x * π ^ (b - a) - z ^ 2 * (y * π ^ (a - b))) / v π ^ max a b := by
  have hy₀ : y ≠ 0 := (map_ne_zero v).mp (hy.symm ▸ pow_ne_zero _ ((map_ne_zero v).mpr hπ))
  unfold normalizedRatio
  rw [div_sub' (mul_ne_zero hy₀ (pow_ne_zero _ hπ)), v.map_div,
    (normalized_terms_valuation v (x := π ^ a) (by rw [map_pow]) hy).2]
  rw [mul_comm (y * π ^ (a - b)) (z ^ 2)]

theorem normalized_ratio_eq_mul_square {π x y : K} {a b : ℕ} (ha : Even a) (hb : Even b)
    (hπ : π ≠ 0) : normalizedRatio x y π a b = (x / y) * (π ^ (b / 2) / π ^ (a / 2)) ^ 2 := by
  have ha' : 2 * (a / 2) = a := by obtain ⟨k, hk⟩ := ha; omega
  have hb' : 2 * (b / 2) = b := by obtain ⟨k, hk⟩ := hb; omega
  have hpow : π ^ (b - a) * π ^ a = π ^ (a - b) * π ^ b := by
    rw [← pow_add, ← pow_add, show b - a + a = a - b + b by omega]
  unfold normalizedRatio
  rw [div_pow, ← pow_mul, ← pow_mul, mul_comm (b / 2) 2, mul_comm (a / 2) 2, ha', hb']
  by_cases hy : y = 0
  · simp [hy]
  · field_simp
    linear_combination x * hpow

/-- A sufficiently small defect of a normalized ratio makes its square roots fixed
by any residue-trivial automorphism fixing the certificate data. -/
theorem fixes_sqrt_of_normalized_ratio {k : Type*} [Field k] [Algebra k K] [CharZero K]
    [IsAlgClosed K] (v : Valuation K Γ₀) (h2 : v 2 < 1) (g : K ≃ₐ[k] K)
    (hg : ∀ z, v z ≤ 1 → v (g z - z) < 1) {π x y z : K} {a b : ℕ}
    (hπ₀ : π ≠ 0) (hπ : g π = π) (hx : g x = x) (hy : g y = y) (hz : g z = z)
    (ha : Even a) (hb : Even b) (ha' : v x = v π ^ a) (hb' : v y = v π ^ b)
    (hdef : v (normalizedRatio x y π a b - z ^ 2) ≤ v (2 : K) ^ 2)
    {r : K} (hr : r ^ 2 = x / y) : g r = r := by
  have hπval : 0 < v π := zero_lt_iff.mpr ((map_ne_zero v).mpr hπ₀)
  have hunit : v (normalizedRatio x y π a b) = 1 := by
    obtain ⟨hA, hB⟩ := normalized_terms_valuation v ha' hb'
    rw [normalizedRatio, v.map_div, hA, hB, div_self (pow_ne_zero _ hπval.ne')]
  have hdef' : v (normalizedRatio x y π a b - z ^ 2) < 1 :=
    hdef.trans_lt (by simpa only [one_pow] using pow_lt_pow_left₀ h2 zero_le (by decide : 2 ≠ 0))
  have hunitz : v z = 1 := by
    have hclose : v (z ^ 2 - normalizedRatio x y π a b) < v (normalizedRatio x y π a b) := by
      rw [← neg_sub (normalizedRatio x y π a b) (z ^ 2), v.map_neg, hunit]
      exact hdef'
    have h := v.map_eq_of_sub_lt hclose
    rw [hunit, map_pow] at h
    exact (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp h
  let c := π ^ (b / 2) / π ^ (a / 2)
  have hc : c ≠ 0 := div_ne_zero (pow_ne_zero _ hπ₀) (pow_ne_zero _ hπ₀)
  have hgc : g c = c := by simp only [c, map_div₀, map_pow, hπ]
  have hr' : (r * c) ^ 2 = normalizedRatio x y π a b := by
    rw [mul_pow, hr, normalized_ratio_eq_mul_square ha hb hπ₀]
  have hsqfix : g ((r * c) ^ 2) = (r * c) ^ 2 := by
    rw [hr']
    simp only [normalizedRatio, map_div₀, map_mul, map_pow, hx, hy, hπ]
  have hdef'' : v ((r * c) ^ 2 - z ^ 2) ≤ v (2 : K) ^ 2 := by rw [hr']; exact hdef
  have hrr := fixes_sqrt_of_near_square v h2 g hg hunitz hz hsqfix hdef''
  rw [map_mul, hgc] at hrr
  exact mul_right_cancel₀ hc hrr

end Conjectures.Goldbach.FnsTwistsAtTwoAux
