import Mathlib


-- 差值恒等式参考 fchvvjchvccj-cmyk 的 E3-delta 第 4 节。
-- https://github.com/fchvvjchvccj-cmyk/prime-certificates-bit-complexity/blob/main/docs/E3-delta.md
namespace TripleGapProof

lemma gcd_pair (q m : ℕ) (hq : 1 < q) (hm : 1 ≤ m) :
    Nat.gcd (q - 1) (q * m - 1) * Nat.gcd (q + 1) (q * m + 1) ∣
      2 * (m - 1) := by
  let a := Nat.gcd (q - 1) (q * m - 1)
  let b := Nat.gcd (q + 1) (q * m + 1)
  have he : q * m - 1 = m * (q - 1) + (m - 1) := by
    have hqm : 1 ≤ q * m := by nlinarith
    have hq1 := Nat.sub_add_cancel (show 1 ≤ q by omega)
    have hm1 := Nat.sub_add_cancel hm
    have hqm1 := Nat.sub_add_cancel hqm
    nlinarith
  have ha : a ∣ m - 1 := by
    have h1 : a ∣ m * (q - 1) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
    have h2 : a ∣ q * m - 1 := Nat.gcd_dvd_right _ _
    rw [he] at h2
    exact (Nat.dvd_add_iff_right h1).mpr h2
  have hb : b ∣ m - 1 := by
    have h1 : b ∣ m * (q + 1) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
    have h2 : b ∣ q * m + 1 := Nat.gcd_dvd_right _ _
    have he2 : m * (q + 1) = q * m + 1 + (m - 1) := by
      have hm1 := Nat.sub_add_cancel hm
      nlinarith
    rw [he2] at h1
    exact (Nat.dvd_add_iff_right h2).mpr h1
  have hg : Nat.gcd a b ∣ 2 := by
    have h1 : Nat.gcd a b ∣ q - 1 := (Nat.gcd_dvd_left a b).trans (Nat.gcd_dvd_left _ _)
    have h2 : Nat.gcd a b ∣ q + 1 := (Nat.gcd_dvd_right a b).trans (Nat.gcd_dvd_left _ _)
    have he3 : q + 1 = q - 1 + 2 := by omega
    rw [he3] at h2
    exact (Nat.dvd_add_iff_right h1).mpr h2
  rw [← Nat.gcd_mul_lcm]
  exact Nat.mul_dvd_mul hg (Nat.lcm_dvd ha hb)

lemma gcd_square (q n : ℕ) (hq : 1 ≤ q) :
    Nat.gcd (q - 1) (n - 1) * Nat.gcd (q + 1) (n + 1) ∣ q ^ 2 - 1 := by
  have hh : (q - 1) * (q + 1) = q ^ 2 - 1 := by
    have hq1 := Nat.sub_add_cancel hq
    have hqq := Nat.sub_add_cancel (one_le_pow₀ hq (n := 2))
    nlinarith
  rw [← hh]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)

lemma delta_bound_int (x y z : ℤ) (hx : 1 < x) (hxy : x < y) (hyz : y < z) :
    let D := (y * z - 1) * (x * z - 1) * (x * y - 1) -
      (x ^ 2 - 1) * (y ^ 2 - 1) * (z ^ 2 - 1)
    0 < D ∧ D < y ^ 2 * (z - x) ^ 2 := by
  dsimp only
  have hx2 : 0 < x ^ 2 - 1 := by nlinarith
  have hy2 : 0 < y ^ 2 - 1 := by nlinarith
  have hz2 : 0 < z ^ 2 - 1 := by nlinarith
  have hg : 0 < (z - x) ^ 2 := sq_pos_of_pos (by omega)
  have hp := mul_pos hg hy2
  have h1 := mul_nonneg (sq_nonneg (x - y)) hz2.le
  have h2 := mul_nonneg (sq_nonneg (y - z)) hx2.le
  have hd : 2 * ((y * z - 1) * (x * z - 1) * (x * y - 1) -
      (x ^ 2 - 1) * (y ^ 2 - 1) * (z ^ 2 - 1)) =
      (x - y) ^ 2 * (z ^ 2 - 1) + (y - z) ^ 2 * (x ^ 2 - 1) +
        (z - x) ^ 2 * (y ^ 2 - 1) := by ring
  constructor
  · nlinarith
  · have hprod : 0 < x * z * (y - x) * (z - y) :=
      mul_pos (mul_pos (mul_pos (by omega) (by omega)) (sub_pos.mpr hxy)) (sub_pos.mpr hyz)
    have he : 2 * ((y * z - 1) * (x * z - 1) * (x * y - 1) -
        (x ^ 2 - 1) * (y ^ 2 - 1) * (z ^ 2 - 1)) =
        2 * y ^ 2 * (z - x) ^ 2 - 2 * x * z * (y - x) * (z - y) -
          ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by ring
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]

lemma delta_bound_nat (x y z : ℕ) (hx : 1 < x) (hxy : x < y) (hyz : y < z) :
    let T := (y * z - 1) * (x * z - 1) * (x * y - 1)
    let B := (x ^ 2 - 1) * (y ^ 2 - 1) * (z ^ 2 - 1)
    B < T ∧ T - B < y ^ 2 * (z - x) ^ 2 := by
  let T := (y * z - 1) * (x * z - 1) * (x * y - 1)
  let B := (x ^ 2 - 1) * (y ^ 2 - 1) * (z ^ 2 - 1)
  have hYZ : 1 ≤ y * z := by nlinarith
  have hXZ : 1 ≤ x * z := by nlinarith
  have hXY : 1 ≤ x * y := by nlinarith
  have hX2 : 1 ≤ x ^ 2 := by nlinarith
  have hY2 : 1 ≤ y ^ 2 := by nlinarith
  have hZ2 : 1 ≤ z ^ 2 := by nlinarith
  have hT : (T : ℤ) = ((y : ℤ) * z - 1) * ((x : ℤ) * z - 1) * ((x : ℤ) * y - 1) := by
    dsimp [T]
    simp only [Nat.cast_mul, Nat.cast_sub hYZ, Nat.cast_sub hXZ, Nat.cast_sub hXY, Nat.cast_one]
  have hB : (B : ℤ) = ((x : ℤ) ^ 2 - 1) * ((y : ℤ) ^ 2 - 1) * ((z : ℤ) ^ 2 - 1) := by
    dsimp [B]
    simp only [Nat.cast_sub hX2, Nat.cast_sub hY2, Nat.cast_sub hZ2,
      Nat.cast_one, Nat.cast_pow]
  have hh := delta_bound_int (x : ℤ) y z (by exact_mod_cast hx)
    (by exact_mod_cast hxy) (by exact_mod_cast hyz)
  dsimp only at hh
  rw [← hT, ← hB] at hh
  have hBT : B < T := by
    have hi : (B : ℤ) < T := by linarith [hh.1]
    exact_mod_cast hi
  have hD : ((T - B : ℕ) : ℤ) = (T : ℤ) - B := Nat.cast_sub hBT.le
  have hgap : ((z - x : ℕ) : ℤ) = (z : ℤ) - x := Nat.cast_sub (by omega)
  have hR : ((y ^ 2 * (z - x) ^ 2 : ℕ) : ℤ) = (y : ℤ) ^ 2 * ((z : ℤ) - x) ^ 2 := by
    push_cast
    rw [hgap]
  rw [← hD, ← hR] at hh
  exact ⟨hBT, by exact_mod_cast hh.2⟩

lemma triple (x y z : ℕ) (hx : 1 < x) (hxy : x < y) (hyz : y < z) :
    let n := x * y * z
    let A := fun q : ℕ => Nat.gcd (q - 1) (n - 1) * Nat.gcd (q + 1) (n + 1)
    A x * A y * A z < 8 * y ^ 2 * (z - x) ^ 2 := by
  let n := x * y * z
  let A := fun q : ℕ => Nat.gcd (q - 1) (n - 1) * Nat.gcd (q + 1) (n + 1)
  let P := A x * A y * A z
  let T := (y * z - 1) * (x * z - 1) * (x * y - 1)
  let B := (x ^ 2 - 1) * (y ^ 2 - 1) * (z ^ 2 - 1)
  change P < _
  have hnX : n = x * (y * z) := by dsimp [n]; ring
  have hnY : n = y * (x * z) := by dsimp [n]; ring
  have hnZ : n = z * (x * y) := by dsimp [n]; ring
  have dx : A x ∣ 2 * (y * z - 1) := by
    dsimp only [A]
    rw [hnX]
    exact gcd_pair x (y * z) hx (by nlinarith)
  have dy : A y ∣ 2 * (x * z - 1) := by
    dsimp only [A]
    rw [hnY]
    exact gcd_pair y (x * z) (by omega) (by nlinarith)
  have dz : A z ∣ 2 * (x * y - 1) := by
    dsimp only [A]
    rw [hnZ]
    exact gcd_pair z (x * y) (by omega) (by nlinarith)
  have dT : P ∣ 8 * T := by
    convert Nat.mul_dvd_mul (Nat.mul_dvd_mul dx dy) dz using 1; dsimp [P, T]; ring
  have dB : P ∣ B := Nat.mul_dvd_mul
    (Nat.mul_dvd_mul (gcd_square x n (by omega)) (gcd_square y n (by omega)))
      (gcd_square z n (by omega))
  have d8B : P ∣ 8 * B := dB.trans (Nat.dvd_mul_left B 8)
  have dD : P ∣ 8 * (T - B) := by
    have hh := Nat.dvd_sub dT d8B
    rwa [← Nat.mul_sub_left_distrib] at hh
  have hbound := delta_bound_nat x y z hx hxy hyz
  change B < T ∧ T - B < _ at hbound
  have hDpos : 0 < 8 * (T - B) := by omega
  calc
    P ≤ 8 * (T - B) := Nat.le_of_dvd hDpos dD
    _ < 8 * y ^ 2 * (z - x) ^ 2 := by nlinarith [hbound.2]

end TripleGapProof

theorem Conjectures.PrimeCertificates.TripleGap : (by
  classical
  exact
    ∀ (x y z : ℕ), 1 < x → x < y → y < z → Odd x → Odd y → Odd z →
      let n := x * y * z
      let A := fun q : ℕ => Nat.gcd (q - 1) (n - 1) * Nat.gcd (q + 1) (n + 1)
      A x * A y * A z < 8 * y ^ 2 * (z - x) ^ 2) := by
  intro x y z hx hxy hyz _ _ _
  exact TripleGapProof.triple x y z hx hxy hyz

