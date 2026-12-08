import Conjectures.Goldbach.HurwitzGoldbach.Core

open scoped BigOperators

namespace HurwitzTrack1

open MeasureTheory Set Filter
open scoped BigOperators Interval

private def h1_dotZ (x y : Quaternion ℤ) : ℤ :=
  x.re * y.re + x.imI * y.imI + x.imJ * y.imJ + x.imK * y.imK

private def h1_normZ (x : Quaternion ℤ) : ℤ :=
  x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2

private def h1_addZ (x y : Quaternion ℤ) : Quaternion ℤ :=
  ⟨x.re + y.re, x.imI + y.imI, x.imJ + y.imJ, x.imK + y.imK⟩

private def h1_smulZ (k : ℤ) (x : Quaternion ℤ) : Quaternion ℤ :=
  ⟨k * x.re, k * x.imI, k * x.imJ, k * x.imK⟩

private def h1_halfQ (H : Quaternion ℤ) : Quaternion ℚ :=
  ⟨(H.re : ℚ) / 2, (H.imI : ℚ) / 2, (H.imJ : ℚ) / 2, (H.imK : ℚ) / 2⟩

private def h1_ratQ (w : Quaternion ℤ) : Quaternion ℚ :=
  ⟨w.re, w.imI, w.imJ, w.imK⟩

private def h1_dotQ (p q : Quaternion ℚ) : ℚ :=
  p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK

private def h1_isHurwitz (p : Quaternion ℚ) : Prop :=
  (∃ a b c d : ℤ, p = ⟨a, b, c, d⟩) ∨
    (∃ a b c d : ℤ, p = ⟨(a : ℚ) + 1/2, (b : ℚ) + 1/2, (c : ℚ) + 1/2, (d : ℚ) + 1/2⟩)

private def h1_sameParity (H : Quaternion ℤ) : Prop :=
  (2 : ℤ) ∣ (H.imI - H.re) ∧ (2 : ℤ) ∣ (H.imJ - H.re) ∧ (2 : ℤ) ∣ (H.imK - H.re)

private def h1_mod8Four (H : Quaternion ℤ) : Prop :=
  (8 : ℤ) ∣ (h1_normZ H - 4)

private def h1_dir1 (v : Quaternion ℤ) : Quaternion ℤ := ⟨-v.imI, v.re, v.imK, -v.imJ⟩
private def h1_dir2 (v : Quaternion ℤ) : Quaternion ℤ := ⟨-v.imJ, -v.imK, v.re, v.imI⟩
private def h1_dir3 (v : Quaternion ℤ) : Quaternion ℤ := ⟨-v.imK, v.imJ, -v.imI, v.re⟩

private theorem h1_normSq_reflect_eq_of_bisector (p w : Quaternion ℚ)
    (h : 2 * h1_dotQ p w = w.normSq) : (w - p).normSq = p.normSq := by
  simp only [Quaternion.normSq_def', h1_dotQ] at h
  simp only [Quaternion.normSq_def', Quaternion.re_sub, Quaternion.imI_sub,
    Quaternion.imJ_sub, Quaternion.imK_sub]
  linear_combination -h

private theorem h1_isHurwitz_reflect (w : Quaternion ℤ) (p : Quaternion ℚ) (hp : h1_isHurwitz p) :
    h1_isHurwitz (h1_ratQ w - p) := by
  rcases hp with ⟨a, b, c, d, rfl⟩ | ⟨a, b, c, d, rfl⟩
  · left
    refine ⟨w.re - a, w.imI - b, w.imJ - c, w.imK - d, ?_⟩
    ext <;> simp [h1_ratQ]
  · right
    refine ⟨w.re - a - 1, w.imI - b - 1, w.imJ - c - 1, w.imK - d - 1, ?_⟩
    ext <;> simp [h1_ratQ] <;> ring

private theorem h1_isHurwitz_halfQ (H : Quaternion ℤ) (hpar : h1_sameParity H) :
    h1_isHurwitz (h1_halfQ H) := by
  rcases hpar with ⟨⟨b', hb'⟩, ⟨c', hc'⟩, ⟨d', hd'⟩⟩
  rcases Int.even_or_odd H.re with ⟨a, ha⟩ | ⟨a, ha⟩
  · left
    have h0 : H.re = 2 * a := by omega
    have h1 : H.imI = 2 * (a + b') := by omega
    have h2 : H.imJ = 2 * (a + c') := by omega
    have h3 : H.imK = 2 * (a + d') := by omega
    refine ⟨a, a + b', a + c', a + d', ?_⟩
    ext <;> simp [h1_halfQ, h0, h1, h2, h3]
  · right
    have h0 : H.re = 2 * a + 1 := by omega
    have h1 : H.imI = 2 * (a + b') + 1 := by omega
    have h2 : H.imJ = 2 * (a + c') + 1 := by omega
    have h3 : H.imK = 2 * (a + d') + 1 := by omega
    refine ⟨a, a + b', a + c', a + d', ?_⟩
    ext <;> simp [h1_halfQ, h0, h1, h2, h3] <;> ring

private theorem h1_sameParity_shift4 (H z : Quaternion ℤ) (h : h1_sameParity H) :
    h1_sameParity (h1_addZ H (h1_smulZ 4 z)) := by
  rcases h with ⟨⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩
  refine ⟨⟨b + 2 * (z.imI - z.re), ?_⟩, ⟨c + 2 * (z.imJ - z.re), ?_⟩, ⟨d + 2 * (z.imK - z.re), ?_⟩⟩ <;>
    dsimp [h1_addZ, h1_smulZ] <;> omega

private theorem h1_mod8Four_shift4 (H z : Quaternion ℤ) (h : h1_mod8Four H) :
    h1_mod8Four (h1_addZ H (h1_smulZ 4 z)) := by
  rcases h with ⟨k, hk⟩
  refine ⟨k + h1_dotZ H z + 2 * h1_normZ z, ?_⟩
  have hid : h1_normZ (h1_addZ H (h1_smulZ 4 z)) - 4 =
      (h1_normZ H - 4) + 8 * (h1_dotZ H z + 2 * h1_normZ z) := by
    dsimp [h1_normZ, h1_addZ, h1_smulZ, h1_dotZ]; ring
  rw [hid, hk]; ring

private theorem h1_odd_sq_sub_one_dvd8 (x : ℤ) (hx : Odd x) : (8 : ℤ) ∣ (x ^ 2 - 1) := by
  rcases hx with ⟨k, rfl⟩
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨m * (2 * m + 1), ?_⟩; ring
  · refine ⟨(2 * m + 1) * (m + 1), ?_⟩; ring

private theorem h1_sq_sub_self_even (x : ℤ) : (2 : ℤ) ∣ (x ^ 2 - x) := by
  rcases Int.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · refine ⟨2 * m ^ 2 - m, ?_⟩; ring
  · refine ⟨2 * m ^ 2 + m, ?_⟩; ring

private theorem h1_exists_base_H0 (v s : Quaternion ℤ) (g D : ℕ)
    (hD : (D : ℤ) = h1_normZ v) (hs : h1_dotZ s v = 1) :
    ∃ H0 : Quaternion ℤ,
      h1_sameParity H0 ∧ h1_mod8Four H0 ∧ h1_dotZ H0 v = (g : ℤ) * (D : ℤ) := by
  have hDsum : (2 : ℤ) ∣ ((D : ℤ) - (v.re + v.imI + v.imJ + v.imK)) := by
    rcases h1_sq_sub_self_even v.re with ⟨k0, hk0⟩
    rcases h1_sq_sub_self_even v.imI with ⟨k1, hk1⟩
    rcases h1_sq_sub_self_even v.imJ with ⟨k2, hk2⟩
    rcases h1_sq_sub_self_even v.imK with ⟨k3, hk3⟩
    refine ⟨k0 + k1 + k2 + k3, ?_⟩
    rw [hD]; dsimp [h1_normZ]; omega
  rcases Int.even_or_odd ((g : ℤ) * (D : ℤ) - (v.re + v.imI + v.imJ + v.imK)) with
    ⟨k, hk⟩ | ⟨k, hk⟩
  · let H0 : Quaternion ℤ :=
      ⟨1 + 2 * k * s.re, 1 + 2 * k * s.imI, 1 + 2 * k * s.imJ, 1 + 2 * k * s.imK⟩
    refine ⟨H0, ?_, ?_, ?_⟩
    · refine ⟨⟨k * (s.imI - s.re), ?_⟩, ⟨k * (s.imJ - s.re), ?_⟩, ⟨k * (s.imK - s.re), ?_⟩⟩ <;>
        dsimp [H0] <;> ring
    · rcases h1_odd_sq_sub_one_dvd8 H0.re ⟨k * s.re, by dsimp [H0]; ring⟩ with ⟨a0, ha0⟩
      rcases h1_odd_sq_sub_one_dvd8 H0.imI ⟨k * s.imI, by dsimp [H0]; ring⟩ with ⟨a1, ha1⟩
      rcases h1_odd_sq_sub_one_dvd8 H0.imJ ⟨k * s.imJ, by dsimp [H0]; ring⟩ with ⟨a2, ha2⟩
      rcases h1_odd_sq_sub_one_dvd8 H0.imK ⟨k * s.imK, by dsimp [H0]; ring⟩ with ⟨a3, ha3⟩
      refine ⟨a0 + a1 + a2 + a3, ?_⟩
      dsimp [h1_normZ]; omega
    · have hdot : h1_dotZ H0 v = (v.re + v.imI + v.imJ + v.imK) + 2 * k * h1_dotZ s v := by
        dsimp [H0, h1_dotZ]; ring
      rw [hdot, hs]; omega
  · rcases hDsum with ⟨mD, hmD⟩
    have hg_even : Even (g : ℤ) := by
      rcases Int.even_or_odd (g : ℤ) with hg | ⟨g', hg'⟩
      · exact hg
      · exfalso
        have : (g : ℤ) * (D : ℤ) - (v.re + v.imI + v.imJ + v.imK) =
            2 * (g' * (D : ℤ) + mD) := by
          rw [hg']; linear_combination hmD
        omega
    rcases hg_even with ⟨g', hg'⟩
    have hsum_odd : Odd (v.re + v.imI + v.imJ + v.imK) := by
      refine ⟨g' * (D : ℤ) - k - 1, ?_⟩
      rw [hg'] at hk
      linear_combination -hk
    have hex_r : ∃ r : Quaternion ℤ, Odd (h1_normZ r) ∧ Even (g' * (D : ℤ) - h1_dotZ r v) := by
      by_contra hno
      push Not at hno
      have ho0 : Odd (g' * (D : ℤ) - v.re) :=
        Int.not_even_iff_odd.mp (by simpa [h1_normZ, h1_dotZ] using hno ⟨1, 0, 0, 0⟩)
      have ho1 : Odd (g' * (D : ℤ) - v.imI) :=
        Int.not_even_iff_odd.mp (by simpa [h1_normZ, h1_dotZ] using hno ⟨0, 1, 0, 0⟩)
      have ho2 : Odd (g' * (D : ℤ) - v.imJ) :=
        Int.not_even_iff_odd.mp (by simpa [h1_normZ, h1_dotZ] using hno ⟨0, 0, 1, 0⟩)
      have ho3 : Odd (g' * (D : ℤ) - v.imK) :=
        Int.not_even_iff_odd.mp (by simpa [h1_normZ, h1_dotZ] using hno ⟨0, 0, 0, 1⟩)
      rcases ho0 with ⟨u0, hu0⟩
      rcases ho1 with ⟨u1, hu1⟩
      rcases ho2 with ⟨u2, hu2⟩
      rcases ho3 with ⟨u3, hu3⟩
      rcases hsum_odd with ⟨us, hus⟩
      omega
    rcases hex_r with ⟨r, ⟨ur, hur⟩, ⟨m, hm⟩⟩
    let p0 : Quaternion ℤ := h1_addZ r (h1_smulZ (2 * m) s)
    let H0 : Quaternion ℤ := h1_smulZ 2 p0
    refine ⟨H0, ?_, ?_, ?_⟩
    · refine ⟨⟨p0.imI - p0.re, ?_⟩, ⟨p0.imJ - p0.re, ?_⟩, ⟨p0.imK - p0.re, ?_⟩⟩ <;>
        dsimp [H0, h1_smulZ] <;> ring
    · refine ⟨ur + 2 * m * h1_dotZ r s + 2 * m ^ 2 * h1_normZ s, ?_⟩
      have hnorm : h1_normZ H0 - 4 =
          4 * (h1_normZ r - 1) + 16 * m * h1_dotZ r s + 16 * m ^ 2 * h1_normZ s := by
        dsimp [H0, p0, h1_normZ, h1_addZ, h1_smulZ, h1_dotZ]; ring
      rw [hnorm, hur]; ring
    · have hdot : h1_dotZ H0 v = 2 * (h1_dotZ r v + 2 * m * h1_dotZ s v) := by
        dsimp [H0, p0, h1_dotZ, h1_addZ, h1_smulZ]; ring
      rw [hdot, hs, hg']
      linear_combination -2 * hm

private theorem h1_odd_prime_not_dvd_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ¬ ((p : ℤ) ∣ 2) := by
  intro hd
  have hnat : p ∣ 2 := Int.ofNat_dvd.mp hd
  rcases (Nat.dvd_prime Nat.prime_two).mp hnat with rfl | rfl
  · exact hp.ne_one rfl
  · exact hp2 rfl

private theorem h1_odd_prime_dvd_of_dvd_two_pow_mul {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (k : ℕ) {a : ℤ} (hd : (p : ℤ) ∣ (2 : ℤ) ^ k * a) : (p : ℤ) ∣ a := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  rcases hpZ.dvd_or_dvd hd with hpow | ha
  · exfalso
    exact h1_odd_prime_not_dvd_two hp hp2 (hpZ.dvd_of_dvd_pow hpow)
  · exact ha

private theorem h1_exists_local_shift (H0 v : Quaternion ℤ) (n0 n1 n2 n3 : ℕ)
    (hv : v = ⟨(n0 : ℤ), (n1 : ℤ), (n2 : ℤ), (n3 : ℤ)⟩)
    (hgcd : Nat.gcd (Nat.gcd n0 n1) (Nat.gcd n2 n3) = 1)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ zp : Quaternion ℤ,
      h1_dotZ zp v = 0 ∧ ¬ ((p : ℤ) ∣ h1_normZ (h1_addZ H0 (h1_smulZ 4 zp))) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let d01 : Quaternion ℤ := ⟨v.imI, -v.re, 0, 0⟩
  let d02 : Quaternion ℤ := ⟨v.imJ, 0, -v.re, 0⟩
  let d03 : Quaternion ℤ := ⟨v.imK, 0, 0, -v.re⟩
  let d12 : Quaternion ℤ := ⟨0, v.imJ, -v.imI, 0⟩
  let d13 : Quaternion ℤ := ⟨0, v.imK, 0, -v.imI⟩
  have hex_d : ∃ d : Quaternion ℤ, h1_dotZ d v = 0 ∧ ¬ ((p : ℤ) ∣ h1_normZ d) := by
    by_contra hno
    push Not at hno
    have hd01 : (p : ℤ) ∣ h1_normZ d01 := hno d01 (by dsimp [d01, h1_dotZ]; ring)
    have hd02 : (p : ℤ) ∣ h1_normZ d02 := hno d02 (by dsimp [d02, h1_dotZ]; ring)
    have hd03 : (p : ℤ) ∣ h1_normZ d03 := hno d03 (by dsimp [d03, h1_dotZ]; ring)
    have hd12 : (p : ℤ) ∣ h1_normZ d12 := hno d12 (by dsimp [d12, h1_dotZ]; ring)
    have hd13 : (p : ℤ) ∣ h1_normZ d13 := hno d13 (by dsimp [d13, h1_dotZ]; ring)
    have hv0 : p ∣ n0 := by
      have hcomb : (2 : ℤ) ^ 1 * v.re ^ 2 = h1_normZ d01 + h1_normZ d02 - h1_normZ d12 := by
        dsimp [d01, d02, d12, h1_normZ]; ring
      have hsq : (p : ℤ) ∣ v.re ^ 2 :=
        h1_odd_prime_dvd_of_dvd_two_pow_mul hp hp2 1
          (hcomb.symm ▸ dvd_sub (dvd_add hd01 hd02) hd12)
      have hre : (p : ℤ) ∣ (n0 : ℤ) := by
        have := hpZ.dvd_of_dvd_pow hsq
        simpa [hv] using this
      exact Int.ofNat_dvd.mp hre
    have hv1 : p ∣ n1 := by
      have hcomb : (2 : ℤ) ^ 1 * v.imI ^ 2 = h1_normZ d01 + h1_normZ d12 - h1_normZ d02 := by
        dsimp [d01, d02, d12, h1_normZ]; ring
      have hsq : (p : ℤ) ∣ v.imI ^ 2 :=
        h1_odd_prime_dvd_of_dvd_two_pow_mul hp hp2 1
          (hcomb.symm ▸ dvd_sub (dvd_add hd01 hd12) hd02)
      have him : (p : ℤ) ∣ (n1 : ℤ) := by
        have := hpZ.dvd_of_dvd_pow hsq
        simpa [hv] using this
      exact Int.ofNat_dvd.mp him
    have hv2 : p ∣ n2 := by
      have hcomb : (2 : ℤ) ^ 1 * v.imJ ^ 2 = h1_normZ d02 + h1_normZ d12 - h1_normZ d01 := by
        dsimp [d01, d02, d12, h1_normZ]; ring
      have hsq : (p : ℤ) ∣ v.imJ ^ 2 :=
        h1_odd_prime_dvd_of_dvd_two_pow_mul hp hp2 1
          (hcomb.symm ▸ dvd_sub (dvd_add hd02 hd12) hd01)
      have him : (p : ℤ) ∣ (n2 : ℤ) := by
        have := hpZ.dvd_of_dvd_pow hsq
        simpa [hv] using this
      exact Int.ofNat_dvd.mp him
    have hv3 : p ∣ n3 := by
      have hcomb : (2 : ℤ) ^ 1 * v.imK ^ 2 = h1_normZ d03 + h1_normZ d13 - h1_normZ d01 := by
        dsimp [d01, d03, d13, h1_normZ]; ring
      have hsq : (p : ℤ) ∣ v.imK ^ 2 :=
        h1_odd_prime_dvd_of_dvd_two_pow_mul hp hp2 1
          (hcomb.symm ▸ dvd_sub (dvd_add hd03 hd13) hd01)
      have him : (p : ℤ) ∣ (n3 : ℤ) := by
        have := hpZ.dvd_of_dvd_pow hsq
        simpa [hv] using this
      exact Int.ofNat_dvd.mp him
    have h1 : p ∣ 1 := by
      rw [← hgcd]
      exact Nat.dvd_gcd (Nat.dvd_gcd hv0 hv1) (Nat.dvd_gcd hv2 hv3)
    exact hp.not_dvd_one h1
  rcases hex_d with ⟨d, hddot, hdndvd⟩
  by_contra hno
  push Not at hno
  have hz0 : (p : ℤ) ∣ h1_normZ (h1_addZ H0 (h1_smulZ 4 ⟨0, 0, 0, 0⟩)) :=
    hno ⟨0, 0, 0, 0⟩ (by dsimp [h1_dotZ]; ring)
  have hzd : (p : ℤ) ∣ h1_normZ (h1_addZ H0 (h1_smulZ 4 d)) :=
    hno d hddot
  have hzm : (p : ℤ) ∣ h1_normZ (h1_addZ H0 (h1_smulZ 4 (h1_smulZ (-1) d))) :=
    hno (h1_smulZ (-1) d) (by
      have : h1_dotZ (h1_smulZ (-1) d) v = -h1_dotZ d v := by dsimp [h1_dotZ, h1_smulZ]; ring
      rw [this, hddot, neg_zero])
  have hcomb : (2 : ℤ) ^ 5 * h1_normZ d =
      h1_normZ (h1_addZ H0 (h1_smulZ 4 d)) +
      h1_normZ (h1_addZ H0 (h1_smulZ 4 (h1_smulZ (-1) d))) -
      2 * h1_normZ (h1_addZ H0 (h1_smulZ 4 ⟨0, 0, 0, 0⟩)) := by
    dsimp [h1_normZ, h1_addZ, h1_smulZ]; ring
  have hdvd32 : (p : ℤ) ∣ (2 : ℤ) ^ 5 * h1_normZ d := by
    rw [hcomb]
    exact dvd_sub (dvd_add hzd hzm) (dvd_mul_of_dvd_right hz0 2)
  exact hdndvd (h1_odd_prime_dvd_of_dvd_two_pow_mul hp hp2 5 hdvd32)

theorem exists_quadParams_and_witness (w : Quaternion ℤ)
    (hre : 0 < w.re) (hi : 0 < w.imI) (hj : 0 < w.imJ) (hk : 0 < w.imK) :
    ∃ P : HurwitzCore.QuadParams,
      (∃ x₁ x₂ x₃ : ℤ, 0 < P.FInt x₁ x₂ x₃ ∧ (P.FInt x₁ x₂ x₃).natAbs.Prime) →
      ∃ (p q : Quaternion ℚ) (m n : ℕ),
        ((∃ a b c d : ℤ, p = ⟨a, b, c, d⟩) ∨
          (∃ a b c d : ℤ, p = ⟨(a : ℚ) + 1/2, (b : ℚ) + 1/2, (c : ℚ) + 1/2, (d : ℚ) + 1/2⟩)) ∧
        ((∃ a b c d : ℤ, q = ⟨a, b, c, d⟩) ∨
          (∃ a b c d : ℤ, q = ⟨(a : ℚ) + 1/2, (b : ℚ) + 1/2, (c : ℚ) + 1/2, (d : ℚ) + 1/2⟩)) ∧
        p.normSq = (m : ℚ) ∧ q.normSq = (n : ℚ) ∧ m.Prime ∧ n.Prime ∧
        ((w.re : ℚ) = p.re + q.re) ∧ ((w.imI : ℚ) = p.imI + q.imI) ∧
        ((w.imJ : ℚ) = p.imJ + q.imJ) ∧ ((w.imK : ℚ) = p.imK + q.imK) := by
  classical
  let w0 : ℕ := w.re.natAbs
  let w1 : ℕ := w.imI.natAbs
  let w2 : ℕ := w.imJ.natAbs
  let w3 : ℕ := w.imK.natAbs
  have hw0 : (w0 : ℤ) = w.re := Int.natAbs_of_nonneg hre.le
  have hw1 : (w1 : ℤ) = w.imI := Int.natAbs_of_nonneg hi.le
  have hw2 : (w2 : ℤ) = w.imJ := Int.natAbs_of_nonneg hj.le
  have hw3 : (w3 : ℤ) = w.imK := Int.natAbs_of_nonneg hk.le
  have hw0_pos : 0 < w0 := by omega
  let g : ℕ := Nat.gcd (Nat.gcd w0 w1) (Nat.gcd w2 w3)
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h0 => by
    have h0' : Nat.gcd w0 w1 = 0 := (Nat.gcd_eq_zero_iff.mp h0).1
    have : w0 = 0 := (Nat.gcd_eq_zero_iff.mp h0').1
    omega
  let n0 : ℕ := w0 / g
  let n1 : ℕ := w1 / g
  let n2 : ℕ := w2 / g
  let n3 : ℕ := w3 / g
  have hgn0 : g * n0 = w0 := Nat.mul_div_cancel' ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _))
  have hgn1 : g * n1 = w1 := Nat.mul_div_cancel' ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _))
  have hgn2 : g * n2 = w2 := Nat.mul_div_cancel' ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _))
  have hgn3 : g * n3 = w3 := Nat.mul_div_cancel' ((Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _))
  have hn0_pos : 0 < n0 := by
    rcases Nat.eq_zero_or_pos n0 with hz | hp
    · rw [hz, mul_zero] at hgn0; omega
    · exact hp
  have hgcd : Nat.gcd (Nat.gcd n0 n1) (Nat.gcd n2 n3) = 1 := by
    apply Nat.mul_left_cancel hg_pos
    calc g * Nat.gcd (Nat.gcd n0 n1) (Nat.gcd n2 n3)
        = Nat.gcd (g * Nat.gcd n0 n1) (g * Nat.gcd n2 n3) := (Nat.gcd_mul_left _ _ _).symm
      _ = Nat.gcd (Nat.gcd (g * n0) (g * n1)) (Nat.gcd (g * n2) (g * n3)) := by
            rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left]
      _ = g * 1 := by rw [hgn0, hgn1, hgn2, hgn3, mul_one]
  let v : Quaternion ℤ := ⟨(n0 : ℤ), (n1 : ℤ), (n2 : ℤ), (n3 : ℤ)⟩
  let D : ℕ := n0 ^ 2 + n1 ^ 2 + n2 ^ 2 + n3 ^ 2
  have hD_pos : 0 < D := by
    have : 0 < n0 ^ 2 := pow_pos hn0_pos 2
    omega
  have hD_norm : (D : ℤ) = h1_normZ v := by
    simp [D, v, h1_normZ]
  let g01 : ℕ := Nat.gcd n0 n1
  let g23 : ℕ := Nat.gcd n2 n3
  let s : Quaternion ℤ :=
    ⟨Nat.gcdA n0 n1 * Nat.gcdA g01 g23,
     Nat.gcdB n0 n1 * Nat.gcdA g01 g23,
     Nat.gcdA n2 n3 * Nat.gcdB g01 g23,
     Nat.gcdB n2 n3 * Nat.gcdB g01 g23⟩
  have hs : h1_dotZ s v = 1 := by
    have hab01 : (g01 : ℤ) = (n0 : ℤ) * Nat.gcdA n0 n1 + (n1 : ℤ) * Nat.gcdB n0 n1 :=
      Nat.gcd_eq_gcd_ab n0 n1
    have hab23 : (g23 : ℤ) = (n2 : ℤ) * Nat.gcdA n2 n3 + (n3 : ℤ) * Nat.gcdB n2 n3 :=
      Nat.gcd_eq_gcd_ab n2 n3
    have hab : ((Nat.gcd g01 g23 : ℕ) : ℤ) =
        (g01 : ℤ) * Nat.gcdA g01 g23 + (g23 : ℤ) * Nat.gcdB g01 g23 :=
      Nat.gcd_eq_gcd_ab g01 g23
    have h1 : (1 : ℤ) = (g01 : ℤ) * Nat.gcdA g01 g23 + (g23 : ℤ) * Nat.gcdB g01 g23 := by
      simpa [g01, g23, hgcd] using hab
    dsimp [s, v, h1_dotZ]
    linear_combination -h1 - Nat.gcdA g01 g23 * hab01 - Nat.gcdB g01 g23 * hab23
  rcases h1_exists_base_H0 v s g D hD_norm hs with ⟨H0, hpar0, hmod0, hdot0⟩
  let S : Finset ℕ := D.primeFactors.filter (fun p => p ≠ 2)
  let zfn : ℕ → Quaternion ℤ := fun p =>
    if hp : p.Prime ∧ p ≠ 2 then
      Classical.choose (h1_exists_local_shift H0 v n0 n1 n2 n3 rfl hgcd hp.1 hp.2)
    else ⟨0, 0, 0, 0⟩
  have hzfn_spec : ∀ p ∈ S,
      h1_dotZ (zfn p) v = 0 ∧ ¬ ((p : ℤ) ∣ h1_normZ (h1_addZ H0 (h1_smulZ 4 (zfn p)))) := by
    intro p hpS
    have hp_pair : p.Prime ∧ p ≠ 2 := by
      have hmem := Finset.mem_filter.mp hpS
      exact ⟨Nat.prime_of_mem_primeFactors hmem.1, hmem.2⟩
    have hspec := Classical.choose_spec
      (h1_exists_local_shift H0 v n0 n1 n2 n3 rfl hgcd hp_pair.1 hp_pair.2)
    simpa [zfn, hp_pair] using hspec
  let M : ℕ → ℕ := fun p => ∏ q ∈ S.erase p, q
  let u : ℕ → ℤ := fun p => (M p : ℤ) * Nat.gcdA (M p) p
  let z : Quaternion ℤ :=
    ⟨∑ p ∈ S, u p * (zfn p).re,
     ∑ p ∈ S, u p * (zfn p).imI,
     ∑ p ∈ S, u p * (zfn p).imJ,
     ∑ p ∈ S, u p * (zfn p).imK⟩
  have hz_dot : h1_dotZ z v = 0 := by
    have hlin : h1_dotZ z v = ∑ p ∈ S, u p * h1_dotZ (zfn p) v := by
      dsimp [z, h1_dotZ]
      simp only [Finset.sum_mul, mul_assoc, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      ring
    rw [hlin]
    exact Finset.sum_eq_zero fun p hpS => by rw [(hzfn_spec p hpS).1, mul_zero]
  let H : Quaternion ℤ := h1_addZ H0 (h1_smulZ 4 z)
  have hparH : h1_sameParity H := h1_sameParity_shift4 H0 z hpar0
  have hmodH : h1_mod8Four H := h1_mod8Four_shift4 H0 z hmod0
  have hdotH : h1_dotZ H v = (g : ℤ) * (D : ℤ) := by
    have : h1_dotZ H v = h1_dotZ H0 v + 4 * h1_dotZ z v := by
      dsimp [H, h1_dotZ, h1_addZ, h1_smulZ]; ring
    rw [this, hdot0, hz_dot, mul_zero, add_zero]
  rcases hmodH with ⟨kc, hkc⟩
  let c : ℤ := 2 * kc + 1
  have hH_norm : h1_normZ H = 4 * c := by dsimp [c]; omega
  have hc_pos : 0 < c := by
    have hnn : 0 ≤ h1_normZ H := by
      dsimp [h1_normZ]
      positivity
    omega
  have hc_not_even : ¬ ((2 : ℤ) ∣ c) := by
    rintro ⟨m, hm⟩; dsimp [c] at hm; omega
  have hcop : ∀ p : ℕ, p.Prime → p ∣ 4 * D → ¬ ((p : ℤ) ∣ c) := by
    intro p hp hdvd hpc
    by_cases hp2 : p = 2
    · subst hp2; exact hc_not_even hpc
    · have hpD : p ∣ D := by
        have h4 : p ∣ 2 ^ 2 * D := by simpa using hdvd
        rcases hp.prime.dvd_or_dvd h4 with h2 | hD'
        · exfalso
          have : p ∣ 2 := hp.prime.dvd_of_dvd_pow h2
          rcases (Nat.dvd_prime Nat.prime_two).mp this with rfl | rfl
          · exact hp.ne_one rfl
          · exact hp2 rfl
        · exact hD'
      have hpS : p ∈ S :=
        Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpD, hD_pos.ne'⟩, hp2⟩
      have hcopMp : Nat.Coprime (M p) p := by
        apply Nat.Coprime.prod_left
        intro q hq
        have hq_mem : q ∈ S := Finset.mem_of_mem_erase hq
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq_mem).1
        have hne : q ≠ p := Finset.ne_of_mem_erase hq
        exact (Nat.coprime_primes hq_prime hp).mpr hne
      have hu_self : (p : ℤ) ∣ (u p - 1) := by
        have hab := Nat.gcd_eq_gcd_ab (M p) p
        rw [hcopMp.gcd_eq_one] at hab
        refine ⟨-Nat.gcdB (M p) p, ?_⟩
        dsimp [u]
        linear_combination -hab
      have hu_other : ∀ q ∈ S.erase p, (p : ℤ) ∣ u q := by
        intro q hq
        have hqS : q ∈ S := Finset.mem_of_mem_erase hq
        have hqp : p ≠ q := (Finset.ne_of_mem_erase hq).symm
        have hp_in : p ∈ S.erase q := Finset.mem_erase.mpr ⟨hqp, hpS⟩
        have hdM : p ∣ M q := Finset.dvd_prod_of_mem _ hp_in
        exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hdM) _
      have coord_dvd : ∀ f : Quaternion ℤ → ℤ,
          (p : ℤ) ∣ ((∑ q ∈ S, u q * f (zfn q)) - f (zfn p)) := by
        intro f
        rw [← Finset.add_sum_erase S (fun q => u q * f (zfn q)) hpS]
        have hrew : u p * f (zfn p) + (∑ q ∈ S.erase p, u q * f (zfn q)) - f (zfn p) =
            (u p - 1) * f (zfn p) + ∑ q ∈ S.erase p, u q * f (zfn q) := by ring
        rw [hrew]
        refine dvd_add (dvd_mul_of_dvd_left hu_self _) ?_
        exact Finset.dvd_sum fun q hq => dvd_mul_of_dvd_left (hu_other q hq) _
      let Hp : Quaternion ℤ := h1_addZ H0 (h1_smulZ 4 (zfn p))
      have sq_diff : ∀ a b : ℤ, (p : ℤ) ∣ (a - b) → (p : ℤ) ∣ (a ^ 2 - b ^ 2) := by
        intro a b h
        have : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
        rw [this]; exact dvd_mul_of_dvd_left h _
      have hd0 : (p : ℤ) ∣ (H.re ^ 2 - Hp.re ^ 2) :=
        sq_diff _ _ (by
          have : H.re - Hp.re = 4 * ((∑ q ∈ S, u q * (zfn q).re) - (zfn p).re) := by
            dsimp [H, Hp, z, h1_addZ, h1_smulZ]; ring
          rw [this]; exact dvd_mul_of_dvd_right (coord_dvd (fun q => q.re)) 4)
      have hd1 : (p : ℤ) ∣ (H.imI ^ 2 - Hp.imI ^ 2) :=
        sq_diff _ _ (by
          have : H.imI - Hp.imI = 4 * ((∑ q ∈ S, u q * (zfn q).imI) - (zfn p).imI) := by
            dsimp [H, Hp, z, h1_addZ, h1_smulZ]; ring
          rw [this]; exact dvd_mul_of_dvd_right (coord_dvd (fun q => q.imI)) 4)
      have hd2 : (p : ℤ) ∣ (H.imJ ^ 2 - Hp.imJ ^ 2) :=
        sq_diff _ _ (by
          have : H.imJ - Hp.imJ = 4 * ((∑ q ∈ S, u q * (zfn q).imJ) - (zfn p).imJ) := by
            dsimp [H, Hp, z, h1_addZ, h1_smulZ]; ring
          rw [this]; exact dvd_mul_of_dvd_right (coord_dvd (fun q => q.imJ)) 4)
      have hd3 : (p : ℤ) ∣ (H.imK ^ 2 - Hp.imK ^ 2) :=
        sq_diff _ _ (by
          have : H.imK - Hp.imK = 4 * ((∑ q ∈ S, u q * (zfn q).imK) - (zfn p).imK) := by
            dsimp [H, Hp, z, h1_addZ, h1_smulZ]; ring
          rw [this]; exact dvd_mul_of_dvd_right (coord_dvd (fun q => q.imK)) 4)
      have hdiff_norm : (p : ℤ) ∣ (h1_normZ H - h1_normZ Hp) := by
        have : h1_normZ H - h1_normZ Hp =
            (H.re ^ 2 - Hp.re ^ 2) + (H.imI ^ 2 - Hp.imI ^ 2) +
            (H.imJ ^ 2 - Hp.imJ ^ 2) + (H.imK ^ 2 - Hp.imK ^ 2) := by
          dsimp [h1_normZ]; ring
        rw [this]
        exact dvd_add (dvd_add (dvd_add hd0 hd1) hd2) hd3
      have hdvdH : (p : ℤ) ∣ h1_normZ H := by
        rw [hH_norm]; exact dvd_mul_of_dvd_right hpc 4
      have hdvdHp : (p : ℤ) ∣ h1_normZ Hp := by
        have := dvd_sub hdvdH hdiff_norm
        simpa using this
      exact (hzfn_spec p hpS).2 hdvdHp
  let u1 : Quaternion ℤ := h1_dir1 v
  let u2 : Quaternion ℤ := h1_dir2 v
  let u3 : Quaternion ℤ := h1_dir3 v
  let P : HurwitzCore.QuadParams :=
    { D := D
      hD := hD_pos
      b₁ := 2 * h1_dotZ H u1
      b₂ := 2 * h1_dotZ H u2
      b₃ := 2 * h1_dotZ H u3
      c := c
      hc := hc_pos
      hcop := hcop
      hb_even := ⟨⟨h1_dotZ H u1, rfl⟩, ⟨h1_dotZ H u2, rfl⟩, ⟨h1_dotZ H u3, rfl⟩⟩ }
  refine ⟨P, ?_⟩
  rintro ⟨x₁, x₂, x₃, hFpos, hFprime⟩
  let shift : Quaternion ℤ :=
    h1_addZ (h1_addZ (h1_smulZ x₁ u1) (h1_smulZ x₂ u2)) (h1_smulZ x₃ u3)
  let Hx : Quaternion ℤ := h1_addZ H (h1_smulZ 4 shift)
  let pQ : Quaternion ℚ := h1_halfQ Hx
  let qQ : Quaternion ℚ := h1_ratQ w - pQ
  let m : ℕ := (P.FInt x₁ x₂ x₃).natAbs
  have hmZ : (m : ℤ) = P.FInt x₁ x₂ x₃ := Int.natAbs_of_nonneg hFpos.le
  have hp_hur : h1_isHurwitz pQ := h1_isHurwitz_halfQ Hx (h1_sameParity_shift4 H shift hparH)
  have hq_hur : h1_isHurwitz qQ := h1_isHurwitz_reflect w pQ hp_hur
  have hHx_norm : h1_normZ Hx = 4 * P.FInt x₁ x₂ x₃ := by
    have horth :
        h1_dotZ u1 u2 = 0 ∧ h1_dotZ u1 u3 = 0 ∧ h1_dotZ u2 u3 = 0 ∧
        h1_normZ u1 = (D : ℤ) ∧ h1_normZ u2 = (D : ℤ) ∧ h1_normZ u3 = (D : ℤ) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (try rw [hD_norm]) <;> dsimp [u1, u2, u3, h1_dir1, h1_dir2, h1_dir3, h1_dotZ, h1_normZ] <;>
        ring
    rcases horth with ⟨ho12, ho13, ho23, hn1, hn2, hn3⟩
    have hexp : h1_normZ Hx =
        h1_normZ H + 8 * (x₁ * h1_dotZ H u1 + x₂ * h1_dotZ H u2 + x₃ * h1_dotZ H u3) +
        16 * (x₁ ^ 2 * h1_normZ u1 + x₂ ^ 2 * h1_normZ u2 + x₃ ^ 2 * h1_normZ u3) +
        32 * (x₁ * x₂ * h1_dotZ u1 u2 + x₁ * x₃ * h1_dotZ u1 u3 + x₂ * x₃ * h1_dotZ u2 u3) := by
      dsimp [Hx, shift, h1_normZ, h1_addZ, h1_smulZ, h1_dotZ]; ring
    rw [hexp, hH_norm, ho12, ho13, ho23, hn1, hn2, hn3]
    dsimp [P, HurwitzCore.QuadParams.FInt, HurwitzCore.QuadParams.fInt, HurwitzCore.QuadParams.A]
    ring
  have hp_norm : pQ.normSq = (m : ℚ) := by
    have h4 : 4 * pQ.normSq = ((h1_normZ Hx : ℤ) : ℚ) := by
      simp only [pQ, h1_halfQ, Quaternion.normSq_def', h1_normZ]
      push_cast; ring
    have h4' : 4 * pQ.normSq = 4 * (m : ℚ) := by
      rw [h4, hHx_norm, ← hmZ]; push_cast; ring
    linarith
  have hw_eq : w = h1_smulZ (g : ℤ) v := by
    ext
    · dsimp [v, h1_smulZ]; rw [← hw0, ← hgn0]; push_cast; ring
    · dsimp [v, h1_smulZ]; rw [← hw1, ← hgn1]; push_cast; ring
    · dsimp [v, h1_smulZ]; rw [← hw2, ← hgn2]; push_cast; ring
    · dsimp [v, h1_smulZ]; rw [← hw3, ← hgn3]; push_cast; ring
  have hbis : 2 * h1_dotQ pQ (h1_ratQ w) = (h1_ratQ w).normSq := by
    have hu_orth : h1_dotZ u1 v = 0 ∧ h1_dotZ u2 v = 0 ∧ h1_dotZ u3 v = 0 := by
      refine ⟨?_, ?_, ?_⟩ <;> dsimp [u1, u2, u3, h1_dir1, h1_dir2, h1_dir3, h1_dotZ] <;> ring
    have hHx_dot : h1_dotZ Hx v = (g : ℤ) * (D : ℤ) := by
      have : h1_dotZ Hx v = h1_dotZ H v +
          4 * (x₁ * h1_dotZ u1 v + x₂ * h1_dotZ u2 v + x₃ * h1_dotZ u3 v) := by
        dsimp [Hx, shift, h1_dotZ, h1_addZ, h1_smulZ]; ring
      rw [this, hdotH, hu_orth.1, hu_orth.2.1, hu_orth.2.2]; ring
    have hLHS : 2 * h1_dotQ pQ (h1_ratQ w) = ((g : ℤ) : ℚ) * ((h1_dotZ Hx v : ℤ) : ℚ) := by
      rw [hw_eq]
      simp only [pQ, h1_halfQ, h1_ratQ, h1_smulZ, h1_dotQ, h1_dotZ]
      push_cast; ring
    have hRHS : (h1_ratQ w).normSq = ((g : ℤ) : ℚ) ^ 2 * ((D : ℤ) : ℚ) := by
      rw [hw_eq, hD_norm]
      simp only [h1_ratQ, h1_smulZ, Quaternion.normSq_def', h1_normZ]
      push_cast; ring
    rw [hLHS, hHx_dot, hRHS]; push_cast; ring
  have hq_norm : qQ.normSq = (m : ℚ) :=
    (h1_normSq_reflect_eq_of_bisector pQ (h1_ratQ w) hbis).trans hp_norm
  refine ⟨pQ, qQ, m, m, hp_hur, hq_hur, hp_norm, hq_norm, hFprime, hFprime, ?_, ?_, ?_, ?_⟩ <;>
    simp [qQ, h1_ratQ]

private theorem h1_e_add (s t : ℝ) :
    HurwitzCore.e (s + t) = HurwitzCore.e s * HurwitzCore.e t := by
  unfold HurwitzCore.e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem h1_cont_e_mul (k : ℝ) : Continuous (fun α : ℝ => HurwitzCore.e (k * α)) := by
  unfold HurwitzCore.e
  exact Complex.continuous_exp.comp
    ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))))

private theorem h1_integral_e_int_ne_zero (a : ℝ) (m : ℤ) (hm : m ≠ 0) :
    (∫ α in a..(a + 1), HurwitzCore.e ((m : ℝ) * α)) = 0 := by
  let ω : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
  have hω : ω ≠ 0 := by
    dsimp [ω]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Int.cast_ne_zero.mpr hm
  have hderiv : ∀ α ∈ uIcc a (a + 1),
      HasDerivAt (fun x : ℝ => Complex.exp (ω * (x : ℂ)) / ω)
        (HurwitzCore.e ((m : ℝ) * α)) α := by
    intro α _
    have h1 : HasDerivAt (fun x : ℝ => ω * (x : ℂ)) (ω * 1) α :=
      ((hasDerivAt_id α).ofReal_comp).const_mul ω
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (ω * (x : ℂ)) / ω)
        (Complex.exp (ω * (α : ℂ)) * (ω * 1) / ω) α :=
      (h1.cexp).div_const ω
    have heq : Complex.exp (ω * (α : ℂ)) * (ω * 1) / ω = HurwitzCore.e ((m : ℝ) * α) := by
      rw [mul_one, mul_div_cancel_right₀ _ hω]
      unfold HurwitzCore.e
      congr 1
      push_cast
      ring
    rwa [heq] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((h1_cont_e_mul (m : ℝ)).intervalIntegrable a (a + 1))]
  have hper : Complex.exp (ω * ((a + 1 : ℝ) : ℂ)) = Complex.exp (ω * (a : ℂ)) := by
    have hsplit : ω * ((a + 1 : ℝ) : ℂ) =
        ω * (a : ℂ) + (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      dsimp [ω]; push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hper, sub_self]

private theorem h1_cont_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : ℝ => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem prime_value_of_rcount_pos (P : HurwitzCore.QuadParams) :
    ∀ᶠ T : ℕ in Filter.atTop,
      0 < (P.Rcount T).re →
      ∃ x₁ x₂ x₃ : ℤ, 0 < P.FInt x₁ x₂ x₃ ∧ (P.FInt x₁ x₂ x₃).natAbs.Prime := by
  refine Filter.Eventually.of_forall fun T hpos => ?_
  by_contra hno
  let I : Finset ℤ := Finset.Ioc (T : ℤ) (2 * (T : ℤ))
  let Pr : Finset ℕ := (Finset.Iic (P.U T)).filter Nat.Prime
  let a : ℝ := -2 * HurwitzCore.Δ T
  have hb : 1 - 2 * HurwitzCore.Δ T = a + 1 := by dsimp [a]; ring
  have hexp : ∀ α : ℝ, P.integrand T α =
      ∑ p ∈ Pr, ∑ x₃ ∈ I, ∑ x₂ ∈ I, ∑ x₁ ∈ I,
        (Real.log (p : ℝ) : ℂ) *
          HurwitzCore.e (((P.FInt x₁ x₂ x₃ - (p : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    unfold HurwitzCore.QuadParams.integrand HurwitzCore.QuadParams.S HurwitzCore.QuadParams.Psum
    change HurwitzCore.e ((P.c : ℝ) * α) *
        (∑ t ∈ I, HurwitzCore.e (α * (P.fInt P.b₁ t : ℝ))) *
        (∑ t ∈ I, HurwitzCore.e (α * (P.fInt P.b₂ t : ℝ))) *
        (∑ t ∈ I, HurwitzCore.e (α * (P.fInt P.b₃ t : ℝ))) *
        (∑ p ∈ Pr, (Real.log (p : ℝ) : ℂ) * HurwitzCore.e (-(p : ℝ) * α)) = _
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr (M := ℂ) rfl fun p _ => ?_
    refine Finset.sum_congr (M := ℂ) rfl fun x₃ _ => ?_
    refine Finset.sum_congr (M := ℂ) rfl fun x₂ _ => ?_
    refine Finset.sum_congr (M := ℂ) rfl fun x₁ _ => ?_
    have he : HurwitzCore.e ((P.c : ℝ) * α) *
        HurwitzCore.e (α * (P.fInt P.b₁ x₁ : ℝ)) *
        HurwitzCore.e (α * (P.fInt P.b₂ x₂ : ℝ)) *
        HurwitzCore.e (α * (P.fInt P.b₃ x₃ : ℝ)) *
        ((Real.log (p : ℝ) : ℂ) * HurwitzCore.e (-(p : ℝ) * α)) =
        (Real.log (p : ℝ) : ℂ) * (HurwitzCore.e ((P.c : ℝ) * α) *
          HurwitzCore.e (α * (P.fInt P.b₁ x₁ : ℝ)) *
          HurwitzCore.e (α * (P.fInt P.b₂ x₂ : ℝ)) *
          HurwitzCore.e (α * (P.fInt P.b₃ x₃ : ℝ)) *
          HurwitzCore.e (-(p : ℝ) * α)) := by ring
    rw [he, ← h1_e_add, ← h1_e_add, ← h1_e_add, ← h1_e_add]
    congr 2
    unfold HurwitzCore.QuadParams.FInt
    push_cast
    ring
  have hterm_cont : ∀ (x₁ x₂ x₃ : ℤ) (p : ℕ),
      Continuous (fun α : ℝ => (Real.log (p : ℝ) : ℂ) *
        HurwitzCore.e (((P.FInt x₁ x₂ x₃ - (p : ℤ) : ℤ) : ℝ) * α)) := by
    intro x₁ x₂ x₃ p
    exact continuous_const.mul
      (h1_cont_e_mul ((P.FInt x₁ x₂ x₃ - (p : ℤ) : ℤ) : ℝ))
  have hterm_zero : ∀ x₁ ∈ I, ∀ x₂ ∈ I, ∀ x₃ ∈ I, ∀ p ∈ Pr,
      (∫ α in a..(a + 1), (Real.log (p : ℝ) : ℂ) *
        HurwitzCore.e (((P.FInt x₁ x₂ x₃ - (p : ℤ) : ℤ) : ℝ) * α)) = 0 := by
    intro x₁ _ x₂ _ x₃ _ p hpPr
    have hp : p.Prime := (Finset.mem_filter.mp hpPr).2
    have hne : P.FInt x₁ x₂ x₃ - (p : ℤ) ≠ 0 := by
      intro hsub
      have heq : P.FInt x₁ x₂ x₃ = (p : ℤ) := sub_eq_zero.mp hsub
      apply hno
      refine ⟨x₁, x₂, x₃, ?_, ?_⟩
      · rw [heq]; exact_mod_cast hp.pos
      · rw [heq, Int.natAbs_natCast]; exact hp
    rw [intervalIntegral.integral_const_mul, h1_integral_e_int_ne_zero a _ hne, mul_zero]
  have hRzero : P.Rcount T = 0 := by
    unfold HurwitzCore.QuadParams.Rcount
    change (∫ α in a..(1 - 2 * HurwitzCore.Δ T), P.integrand T α) = 0
    rw [hb]
    simp_rw [hexp]
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun p hp => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_eq_zero fun x₃ hx₃ => ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_eq_zero fun x₂ hx₂ => ?_
          rw [intervalIntegral.integral_finsetSum]
          · exact Finset.sum_eq_zero fun x₁ hx₁ => hterm_zero x₁ hx₁ x₂ hx₂ x₃ hx₃ p hp
          · intro x₁ _; exact (hterm_cont x₁ x₂ x₃ p).intervalIntegrable a (a + 1)
        · intro x₂ _
          exact (h1_cont_sum I _ fun x₁ _ => hterm_cont x₁ x₂ x₃ p).intervalIntegrable a (a + 1)
      · intro x₃ _
        exact (h1_cont_sum I _ fun x₂ _ =>
          h1_cont_sum I _ fun x₁ _ => hterm_cont x₁ x₂ x₃ p).intervalIntegrable a (a + 1)
    · intro p _
      exact (h1_cont_sum I _ fun x₃ _ =>
        h1_cont_sum I _ fun x₂ _ =>
          h1_cont_sum I _ fun x₁ _ => hterm_cont x₁ x₂ x₃ p).intervalIntegrable a (a + 1)
  rw [hRzero, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

private theorem h1_one_sub_two_div_pi_le_integral_sinc {v : ℝ} (hv : Real.pi / 2 ≤ v) :
    1 - 2 / Real.pi ≤ ∫ x in (0 : ℝ)..v, Real.sinc x := by
  let a : ℝ := Real.pi / 2
  have ha : 0 < a := half_pos Real.pi_pos
  have hav : a ≤ v := hv
  have hfirst : 1 ≤ ∫ x in (0 : ℝ)..a, Real.sinc x := by
    have h := intervalIntegral.integral_mono_on (μ := volume) ha.le
      (intervalIntegrable_const (c := 2 / Real.pi))
      (Real.continuous_sinc.intervalIntegrable 0 a)
      (fun x hx => by
        by_cases hz : x = 0
        · subst x
          simpa only [Real.sinc_zero] using
            (div_le_iff₀ Real.pi_pos).2 (by linarith [Real.pi_gt_three] : (2 : ℝ) ≤ 1 * Real.pi)
        · rw [Real.sinc_of_ne_zero hz]
          exact (le_div_iff₀ (lt_of_le_of_ne hx.1 (Ne.symm hz))).2
            (Real.mul_le_sin hx.1 hx.2))
    rw [intervalIntegral.integral_const] at h
    simp only [sub_zero, smul_eq_mul, a] at h
    have hval : Real.pi / 2 * (2 / Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
    simpa only [hval] using h
  have hnonzero : ∀ x ∈ Icc a v, x ≠ 0 := fun _ hx => (ha.trans_le hx.1).ne'
  have hi : ContinuousOn (fun x : ℝ => x⁻¹) (Icc a v) :=
    continuousOn_id.inv₀ hnonzero
  have hip : ContinuousOn (fun x : ℝ => -(x ^ 2)⁻¹) (Icc a v) :=
    ((continuousOn_id.pow 2).inv₀ (fun x hx => pow_ne_zero _ (hnonzero x hx))).neg
  have he :
      (∫ x in a..v, x⁻¹ * Real.sin x) =
        v⁻¹ * (1 - Real.cos v) - a⁻¹ * (1 - Real.cos a) -
          ∫ x in a..v, (-(x ^ 2)⁻¹) * (1 - Real.cos x) := by
    apply intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    · simpa [uIcc_of_le hav] using hi
    · exact (continuous_const.sub Real.continuous_cos).continuousOn
    · intro x hx
      rw [min_eq_left hav, max_eq_right hav] at hx
      simpa [one_div] using (hasDerivAt_inv ((ha.trans hx.1).ne'))
    · intro x _
      simpa using (Real.hasDerivAt_cos x).const_sub (1 : ℝ)
    · exact (by simpa [uIcc_of_le hav] using hip :
          ContinuousOn (fun x : ℝ => -(x ^ 2)⁻¹) [[a, v]]).intervalIntegrable
    · exact Real.continuous_sin.intervalIntegrable a v
  have hnonpos : (∫ x in a..v, (-(x ^ 2)⁻¹) * (1 - Real.cos x)) ≤ 0 := by
    have hn : 0 ≤ ∫ x in a..v, -((-(x ^ 2)⁻¹) * (1 - Real.cos x)) :=
      intervalIntegral.integral_nonneg hav fun x _ =>
        neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg x))) (sub_nonneg.mpr (Real.cos_le_one x)))
    rw [intervalIntegral.integral_neg] at hn
    linarith
  have hsecond : -(2 / Real.pi) ≤ ∫ x in a..v, Real.sinc x := by
    have hv' : 0 ≤ v := ha.le.trans hav
    have hv0 : 0 ≤ v⁻¹ * (1 - Real.cos v) :=
      mul_nonneg (inv_nonneg.mpr hv') (sub_nonneg.mpr (Real.cos_le_one v))
    have hcos : Real.cos a = 0 := Real.cos_pi_div_two
    have hinv : a⁻¹ = 2 / Real.pi := by dsimp [a]; field_simp [Real.pi_ne_zero]
    rw [hcos, hinv, sub_zero, mul_one] at he
    have hc : (∫ x in a..v, Real.sinc x) = ∫ x in a..v, x⁻¹ * Real.sin x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hav] at hx
      rw [Real.sinc_of_ne_zero (hnonzero x hx), div_eq_mul_inv, mul_comm]
    rw [hc, he]
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (Real.continuous_sinc.intervalIntegrable 0 a) (Real.continuous_sinc.intervalIntegrable a v)]
  linarith

private theorem h1_swap_of_cont (F : ℝ → ℝ → ℂ) {a b c d : ℝ}
    (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2)) :
    (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y :=
  MeasureTheory.intervalIntegral_intervalIntegral_swap (F := F)
    ((hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

private theorem h1_cont_paramC (f : ℝ → ℝ → ℂ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (a₀ b₀ : ℝ) :
    Continuous (fun x : ℝ => ∫ t in a₀..b₀, f x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf a₀ b₀

private theorem h1_cont_paramR (f : ℝ → ℝ → ℝ)
    (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (a₀ b₀ : ℝ) :
    Continuous (fun x : ℝ => ∫ t in a₀..b₀, f x t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := f) hf a₀ b₀

private theorem h1_cont_I {u v : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (fun β : ℝ => ∫ x in u..v, HurwitzCore.e (β * g x)) := by
  refine h1_cont_paramC (fun β x => HurwitzCore.e (β * g x)) ?_ u v
  unfold HurwitzCore.e
  exact Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_fst.mul (hg.comp continuous_snd))))

private theorem h1_pull_and_swap {δ u v : ℝ} {A B : ℝ → ℂ} {g : ℝ → ℝ}
    (hA : Continuous A) (hB : Continuous B) (hg : Continuous g) :
    (∫ β in (-δ)..δ, A β * (∫ x in u..v, HurwitzCore.e (β * g x)) * B β) =
      ∫ x in u..v, ∫ β in (-δ)..δ, (A β * HurwitzCore.e (β * g x)) * B β := by
  have hp : ∀ β : ℝ, A β * (∫ x in u..v, HurwitzCore.e (β * g x)) * B β =
      ∫ x in u..v, (A β * HurwitzCore.e (β * g x)) * B β := fun β => by
    rw [← intervalIntegral.integral_const_mul (A β), ← intervalIntegral.integral_mul_const (B β)]
  simp_rw [hp]
  refine h1_swap_of_cont (fun β x => (A β * HurwitzCore.e (β * g x)) * B β) ?_
  have he : Continuous (fun p : ℝ × ℝ => HurwitzCore.e (p.1 * g p.2)) := by
    unfold HurwitzCore.e
    exact Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_fst.mul (hg.comp continuous_snd))))
  exact ((hA.comp continuous_fst).mul he).mul (hB.comp continuous_fst)

private theorem h1_box_bounds (P : HurwitzCore.QuadParams) (T : ℕ)
    (hT2 : 2 ≤ T)
    (hTB : P.c.natAbs + P.b₁.natAbs + P.b₂.natAbs + P.b₃.natAbs + 1 ≤ T)
    {x₁ x₂ x₃ : ℝ}
    (hx₁ : x₁ ∈ Icc (T : ℝ) (2 * (T : ℝ)))
    (hx₂ : x₂ ∈ Icc (T : ℝ) (2 * (T : ℝ)))
    (hx₃ : x₃ ∈ Icc (T : ℝ) (2 * (T : ℝ))) :
    (T : ℝ) ^ 2 ≤ (P.c : ℝ) + P.f P.b₁ x₁ + P.f P.b₂ x₂ + P.f P.b₃ x₃ ∧
      (T : ℝ) ^ 2 ≤ ((P.U T : ℕ) : ℝ) -
        ((P.c : ℝ) + P.f P.b₁ x₁ + P.f P.b₂ x₂ + P.f P.b₃ x₃) := by
  let a : ℝ := (T : ℝ)
  have ha_ge1 : (1 : ℝ) ≤ a := by
    dsimp [a]; exact_mod_cast (Nat.one_le_of_lt (lt_of_lt_of_le one_lt_two hT2))
  have ha_nn : (0 : ℝ) ≤ a := by linarith
  have ha_le_a2 : a ≤ a ^ 2 := by nlinarith [ha_ge1]
  have h1_le_a2 : (1 : ℝ) ≤ a ^ 2 := by nlinarith [ha_ge1]
  have hA_ge4 : (4 : ℝ) ≤ (P.A : ℝ) := by
    have : 4 ≤ P.A := by unfold HurwitzCore.QuadParams.A; have := P.hD; omega
    exact_mod_cast this
  have hA_nn : (0 : ℝ) ≤ (P.A : ℝ) := by linarith
  have hAx_bnd : ∀ x : ℝ, x ∈ Icc a (2 * a) →
      4 * a ^ 2 ≤ (P.A : ℝ) * x ^ 2 ∧ (P.A : ℝ) * x ^ 2 ≤ 4 * (P.A : ℝ) * a ^ 2 := by
    intro x hx
    have hsq1 : a ^ 2 ≤ x ^ 2 := by nlinarith [hx.1, ha_nn]
    have hsq2 : x ^ 2 ≤ 4 * a ^ 2 := by nlinarith [hx.1, hx.2, ha_nn]
    constructor
    · exact (mul_le_mul_of_nonneg_right hA_ge4 (sq_nonneg a)).trans
        (mul_le_mul_of_nonneg_left hsq1 hA_nn)
    · have := mul_le_mul_of_nonneg_left hsq2 hA_nn
      linarith
  have hz_bnd : ∀ z : ℤ, -((z.natAbs : ℕ) : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) ≤ ((z.natAbs : ℕ) : ℝ) := by
    intro z
    rcases le_total 0 z with hz | hz
    · have h1 : ((z.natAbs : ℕ) : ℤ) = z := Int.natAbs_of_nonneg hz
      have h2 : (0 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      have h3 : ((z.natAbs : ℕ) : ℝ) = (z : ℝ) := by
        simpa only [Int.cast_natCast] using congrArg (Int.cast : ℤ → ℝ) h1
      rw [h3]; constructor <;> linarith
    · have h1 : (((-z).natAbs : ℕ) : ℤ) = -z := Int.natAbs_of_nonneg (neg_nonneg.mpr hz)
      rw [Int.natAbs_neg] at h1
      have h2 : (z : ℝ) ≤ 0 := by exact_mod_cast hz
      have h3 : ((z.natAbs : ℕ) : ℝ) = -(z : ℝ) := by
        simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast : ℤ → ℝ) h1
      rw [h3]; constructor <;> linarith
  have hbx_bnd : ∀ (bz : ℤ) (x : ℝ), x ∈ Icc a (2 * a) →
      -2 * ((bz.natAbs : ℕ) : ℝ) * a ≤ (bz : ℝ) * x ∧
        (bz : ℝ) * x ≤ 2 * ((bz.natAbs : ℕ) : ℝ) * a ^ 2 := by
    intro bz x hx
    have hx_nn : 0 ≤ x := ha_nn.trans hx.1
    have hnn : (0 : ℝ) ≤ ((bz.natAbs : ℕ) : ℝ) := Nat.cast_nonneg _
    have hneg := (hz_bnd bz).1
    have hpos := (hz_bnd bz).2
    constructor
    · have h1 : (-((bz.natAbs : ℕ) : ℝ)) * (2 * a) ≤ (-((bz.natAbs : ℕ) : ℝ)) * x :=
        mul_le_mul_of_nonpos_left hx.2 (by linarith)
      have h2 : (-((bz.natAbs : ℕ) : ℝ)) * x ≤ (bz : ℝ) * x :=
        mul_le_mul_of_nonneg_right hneg hx_nn
      linarith
    · have h1 : (bz : ℝ) * x ≤ ((bz.natAbs : ℕ) : ℝ) * x :=
        mul_le_mul_of_nonneg_right hpos hx_nn
      have h2 : ((bz.natAbs : ℕ) : ℝ) * x ≤ ((bz.natAbs : ℕ) : ℝ) * (2 * a) :=
        mul_le_mul_of_nonneg_left hx.2 hnn
      have h3 : ((bz.natAbs : ℕ) : ℝ) * a ≤ ((bz.natAbs : ℕ) : ℝ) * a ^ 2 :=
        mul_le_mul_of_nonneg_left ha_le_a2 hnn
      linarith
  have hAx1 := hAx_bnd x₁ hx₁
  have hAx2 := hAx_bnd x₂ hx₂
  have hAx3 := hAx_bnd x₃ hx₃
  have h1b := hbx_bnd P.b₁ x₁ hx₁
  have h2b := hbx_bnd P.b₂ x₂ hx₂
  have h3b := hbx_bnd P.b₃ x₃ hx₃
  have hc_posR : (0 : ℝ) < (P.c : ℝ) := by exact_mod_cast P.hc
  have hc_up : (P.c : ℝ) ≤ (P.c.natAbs : ℝ) * a ^ 2 := by
    have h1 := (hz_bnd P.c).2
    have h2 := mul_le_mul_of_nonneg_left h1_le_a2 (Nat.cast_nonneg P.c.natAbs)
    linarith
  let Bnat : ℕ := P.c.natAbs + P.b₁.natAbs + P.b₂.natAbs + P.b₃.natAbs
  have hB_def : (Bnat : ℝ) =
      (P.c.natAbs : ℝ) + (P.b₁.natAbs : ℝ) + (P.b₂.natAbs : ℝ) + (P.b₃.natAbs : ℝ) := by
    dsimp [Bnat]; push_cast; rfl
  have hBa_le : (Bnat : ℝ) * a ≤ a ^ 2 := by
    have hB_le : (Bnat : ℝ) ≤ a := by
      dsimp [a, Bnat]
      have : P.c.natAbs + P.b₁.natAbs + P.b₂.natAbs + P.b₃.natAbs ≤ T := by omega
      exact_mod_cast this
    have := mul_le_mul_of_nonneg_right hB_le ha_nn
    simpa [pow_two] using this
  have hA_a2 : 4 * a ^ 2 ≤ (P.A : ℝ) * a ^ 2 :=
    mul_le_mul_of_nonneg_right hA_ge4 (sq_nonneg a)
  have hB_a2_nn : 0 ≤ (Bnat : ℝ) * a ^ 2 :=
    mul_nonneg (Nat.cast_nonneg Bnat) (sq_nonneg a)
  have hU_eq : ((P.U T : ℕ) : ℝ) =
      30 * (P.A : ℝ) * a ^ 2 + 10 * a ^ 2 + 10 * ((Bnat : ℝ) * a ^ 2) := by
    dsimp [a, Bnat, HurwitzCore.QuadParams.U, HurwitzCore.QuadParams.V]
    push_cast; ring
  have hBa2_split : (Bnat : ℝ) * a ^ 2 =
      (P.c.natAbs : ℝ) * a ^ 2 + (P.b₁.natAbs : ℝ) * a ^ 2 +
      (P.b₂.natAbs : ℝ) * a ^ 2 + (P.b₃.natAbs : ℝ) * a ^ 2 := by
    rw [hB_def]; ring
  have hBa_split : (Bnat : ℝ) * a =
      (P.c.natAbs : ℝ) * a + (P.b₁.natAbs : ℝ) * a +
      (P.b₂.natAbs : ℝ) * a + (P.b₃.natAbs : ℝ) * a := by
    rw [hB_def]; ring
  have hca_nn : 0 ≤ (P.c.natAbs : ℝ) * a := mul_nonneg (Nat.cast_nonneg _) ha_nn
  unfold HurwitzCore.QuadParams.f
  change a ^ 2 ≤ _ ∧ a ^ 2 ≤ _
  constructor
  · linarith [hAx1.1, hAx2.1, hAx3.1, h1b.1, h2b.1, h3b.1, hc_posR, hBa_le, hBa_split, hca_nn]
  · rw [hU_eq]
    linarith [hAx1.2, hAx2.2, hAx3.2, h1b.2, h2b.2, h3b.2, hc_up, hA_a2, hB_a2_nn, hBa2_split]

private theorem h1_integral_e_symm_sinc (δ y : ℝ) (hδ : 0 < δ) :
    (∫ β in (-δ)..δ, HurwitzCore.e (β * y)) =
      ((2 * δ * Real.sinc (2 * Real.pi * δ * y) : ℝ) : ℂ) := by
  by_cases hy : y = 0
  · subst hy
    have he0 : ∀ β : ℝ, HurwitzCore.e (β * 0) = 1 := fun β => by
      unfold HurwitzCore.e; simp
    simp_rw [he0, mul_zero, Real.sinc_zero, mul_one]
    rw [intervalIntegral.integral_const]
    simp [Complex.real_smul]
    ring
  · let ω : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (y : ℂ)
    have hω : ω ≠ 0 := by
      dsimp [ω]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Complex.ofReal_ne_zero.mpr hy
    have hcont : Continuous (fun β : ℝ => HurwitzCore.e (β * y)) := by
      simpa [mul_comm] using h1_cont_e_mul y
    have hderiv : ∀ β ∈ uIcc (-δ) δ,
        HasDerivAt (fun x : ℝ => Complex.exp (ω * (x : ℂ)) / ω)
          (HurwitzCore.e (β * y)) β := by
      intro β _
      have h1 : HasDerivAt (fun x : ℝ => ω * (x : ℂ)) (ω * 1) β :=
        ((hasDerivAt_id β).ofReal_comp).const_mul ω
      have h2 := (h1.cexp).div_const ω
      have heq : Complex.exp (ω * (β : ℂ)) * (ω * 1) / ω = HurwitzCore.e (β * y) := by
        rw [mul_one, mul_div_cancel_right₀ _ hω]
        unfold HurwitzCore.e; congr 1; push_cast; ring
      rwa [heq] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable (-δ) δ)]
    let u : ℝ := 2 * Real.pi * δ * y
    have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hδ.ne') hy
    have hexp_pos : Complex.exp (ω * (δ : ℂ)) = Complex.exp ((u : ℂ) * Complex.I) := by
      dsimp [ω, u]; congr 1; push_cast; ring
    have hexp_neg : Complex.exp (ω * ((-δ : ℝ) : ℂ)) = Complex.exp ((-(u : ℝ) : ℂ) * Complex.I) := by
      dsimp [ω, u]; congr 1; push_cast; ring
    rw [hexp_pos, hexp_neg, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.cos_neg, Complex.sin_neg]
    have hdiff : (Complex.cos (u : ℂ) + Complex.sin (u : ℂ) * Complex.I -
        (Complex.cos (u : ℂ) + -Complex.sin (u : ℂ) * Complex.I)) / ω =
        (2 * Complex.I) * ((Real.sin u : ℝ) : ℂ) / ((2 * Complex.I) * ((Real.pi * y : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_sin]
      dsimp [ω]
      push_cast
      ring
    rw [← sub_div, hdiff, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    rw [← Complex.ofReal_div, Real.sinc_of_ne_zero hu]
    congr 1
    dsimp [u]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hδ0 : δ ≠ 0 := hδ.ne'
    field_simp [hpi, hδ0, hy]

private theorem h1_kernel_lower {δ U Φ : ℝ} (hδ : 0 < δ)
    (hv1 : Real.pi / 2 ≤ 2 * Real.pi * δ * Φ)
    (hv2 : Real.pi / 2 ≤ 2 * Real.pi * δ * (U - Φ)) :
    (1 / 5 : ℝ) ≤ ∫ t in (0 : ℝ)..U, 2 * δ * Real.sinc (2 * Real.pi * δ * (Φ - t)) := by
  let c : ℝ := 2 * Real.pi * δ
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hrew : (∫ t in (0 : ℝ)..U, 2 * δ * Real.sinc (2 * Real.pi * δ * (Φ - t))) =
      2 * δ * ∫ t in (0 : ℝ)..U, Real.sinc (c * Φ - c * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp [c]; ring_nf
  rw [hrew, intervalIntegral.integral_comp_sub_mul Real.sinc hc_ne (c * Φ)]
  simp only [mul_zero, sub_zero, smul_eq_mul]
  let v1 : ℝ := c * Φ
  let v2 : ℝ := c * (U - Φ)
  have hlim : c * Φ - c * U = -v2 := by dsimp [v2]; ring
  rw [hlim]
  have hsplit : (∫ u in (-v2)..v1, Real.sinc u) =
      (∫ u in (-v2)..(0 : ℝ), Real.sinc u) + ∫ u in (0 : ℝ)..v1, Real.sinc u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable (-v2) 0)
      (Real.continuous_sinc.intervalIntegrable 0 v1)).symm
  have hneg : (∫ u in (-v2)..(0 : ℝ), Real.sinc u) = ∫ u in (0 : ℝ)..v2, Real.sinc u := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := v2) Real.sinc
    simp only [Real.sinc_neg, neg_zero] at hcomp
    exact hcomp.symm
  rw [hsplit, hneg]
  have hb1 : 1 - 2 / Real.pi ≤ ∫ u in (0 : ℝ)..v1, Real.sinc u :=
    h1_one_sub_two_div_pi_le_integral_sinc hv1
  have hb2 : 1 - 2 / Real.pi ≤ ∫ u in (0 : ℝ)..v2, Real.sinc u :=
    h1_one_sub_two_div_pi_le_integral_sinc hv2
  have hcoef : 2 * δ * (c⁻¹ * ((∫ u in (0 : ℝ)..v2, Real.sinc u) + ∫ u in (0 : ℝ)..v1, Real.sinc u)) =
      Real.pi⁻¹ * ((∫ u in (0 : ℝ)..v2, Real.sinc u) + ∫ u in (0 : ℝ)..v1, Real.sinc u) := by
    dsimp [c]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hδ0 : δ ≠ 0 := hδ.ne'
    field_simp [hpi, hδ0]
  rw [hcoef]
  have hsum_le : Real.pi⁻¹ * (2 * (1 - 2 / Real.pi)) ≤
      Real.pi⁻¹ * ((∫ u in (0 : ℝ)..v2, Real.sinc u) + ∫ u in (0 : ℝ)..v1, Real.sinc u) := by
    refine mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr Real.pi_pos.le)
  have hnum : (1 / 5 : ℝ) ≤ Real.pi⁻¹ * (2 * (1 - 2 / Real.pi)) := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hpi_sq : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi_pos
    have heq : Real.pi⁻¹ * (2 * (1 - 2 / Real.pi)) = (2 * Real.pi - 4) / Real.pi ^ 2 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [heq, le_div_iff₀ hpi_sq]
    nlinarith [Real.pi_gt_three, Real.pi_lt_four]
  exact hnum.trans hsum_le

private theorem h1_exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
    have := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hprod : Real.exp (-1 / 2) * Real.exp (1 / 2) = 1 := by
      rw [← Real.exp_add]; norm_num
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    nlinarith
  have hexp1 : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 ≤ Real.exp (1 / 2) := (Real.exp_pos _).le
  rw [hexp1]
  nlinarith

private noncomputable def h1_K (δ U y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..U, 2 * δ * Real.sinc (2 * Real.pi * δ * (y - t))

private theorem h1_cont_K (δ U : ℝ) : Continuous (h1_K δ U) := by
  unfold h1_K
  refine h1_cont_paramR (fun y t => 2 * δ * Real.sinc (2 * Real.pi * δ * (y - t))) ?_ 0 U
  exact continuous_const.mul (Real.continuous_sinc.comp
    (continuous_const.mul (continuous_fst.sub continuous_snd)))

private noncomputable def h1_Φ (P : HurwitzCore.QuadParams) (x₁ x₂ x₃ : ℝ) : ℝ :=
  (P.c : ℝ) + P.f P.b₁ x₁ + P.f P.b₂ x₂ + P.f P.b₃ x₃

private theorem h1_archMain_eq (P : HurwitzCore.QuadParams) (T : ℕ)
    (hδ_pos : 0 < HurwitzCore.Δ T) :
    P.archMain T =
      ((∫ x₁ in (T : ℝ)..(2 * (T : ℝ)),
          ∫ x₂ in (T : ℝ)..(2 * (T : ℝ)),
            ∫ x₃ in (T : ℝ)..(2 * (T : ℝ)),
              h1_K (HurwitzCore.Δ T) ((P.U T : ℕ) : ℝ) (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ) := by
  let δ : ℝ := HurwitzCore.Δ T
  let a : ℝ := (T : ℝ)
  let b : ℝ := 2 * (T : ℝ)
  let U : ℝ := ((P.U T : ℕ) : ℝ)
  have hf1_cont : Continuous (P.f P.b₁) := by unfold HurwitzCore.QuadParams.f; fun_prop
  have hf2_cont : Continuous (P.f P.b₂) := by unfold HurwitzCore.QuadParams.f; fun_prop
  have hf3_cont : Continuous (P.f P.b₃) := by unfold HurwitzCore.QuadParams.f; fun_prop
  have hneg_cont : Continuous (fun t : ℝ => -t) := continuous_neg
  have hI2_cont : Continuous (fun β : ℝ => P.Iint P.b₂ T β) := h1_cont_I hf2_cont
  have hI3_cont : Continuous (fun β : ℝ => P.Iint P.b₃ T β) := h1_cont_I hf3_cont
  have hJ_eq : ∀ β : ℝ, P.Jint T β = ∫ t in (0 : ℝ)..U, HurwitzCore.e (β * (-t)) := fun β => by
    unfold HurwitzCore.QuadParams.Jint
    dsimp [U]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring_nf
  have hJ_cont : Continuous (fun β : ℝ => P.Jint T β) := by
    simp_rw [hJ_eq]; exact h1_cont_I hneg_cont
  have hc_e : Continuous (fun β : ℝ => HurwitzCore.e ((P.c : ℝ) * β)) := h1_cont_e_mul (P.c : ℝ)
  have hce : ∀ (k : ℝ), Continuous (fun β : ℝ => HurwitzCore.e (β * k)) := fun k => by
    simpa [mul_comm] using h1_cont_e_mul k
  unfold HurwitzCore.QuadParams.archMain
  change (∫ β in (-δ)..δ,
      HurwitzCore.e ((P.c : ℝ) * β) * P.Iint P.b₁ T β *
        P.Iint P.b₂ T β * P.Iint P.b₃ T β * P.Jint T β) =
      ((∫ x₁ in a..b, ∫ x₂ in a..b, ∫ x₃ in a..b, h1_K δ U (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ)
  have hassoc1 : ∀ β : ℝ,
      HurwitzCore.e ((P.c : ℝ) * β) * P.Iint P.b₁ T β *
        P.Iint P.b₂ T β * P.Iint P.b₃ T β * P.Jint T β =
      HurwitzCore.e ((P.c : ℝ) * β) * (∫ x₁ in a..b, HurwitzCore.e (β * P.f P.b₁ x₁)) *
        (P.Iint P.b₂ T β * P.Iint P.b₃ T β * P.Jint T β) := fun β => by
    unfold HurwitzCore.QuadParams.Iint; dsimp [a, b]; ring
  simp_rw [hassoc1]
  have hB1 : Continuous (fun β : ℝ => P.Iint P.b₂ T β * P.Iint P.b₃ T β * P.Jint T β) :=
    (hI2_cont.mul hI3_cont).mul hJ_cont
  rw [h1_pull_and_swap (A := fun β => HurwitzCore.e ((P.c : ℝ) * β))
      (B := fun β => P.Iint P.b₂ T β * P.Iint P.b₃ T β * P.Jint T β) hc_e hB1 hf1_cont]
  have hstep1 : (∫ x₁ in a..b, ∫ β in (-δ)..δ,
      (HurwitzCore.e ((P.c : ℝ) * β) * HurwitzCore.e (β * P.f P.b₁ x₁)) *
        (P.Iint P.b₂ T β * P.Iint P.b₃ T β * P.Jint T β)) =
      ∫ x₁ in a..b, ((∫ x₂ in a..b, ∫ x₃ in a..b, h1_K δ U (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr fun x₁ _ => ?_
    let A1 : ℝ → ℂ := fun β => HurwitzCore.e ((P.c : ℝ) * β) * HurwitzCore.e (β * P.f P.b₁ x₁)
    have hA1 : Continuous A1 := hc_e.mul (hce (P.f P.b₁ x₁))
    have hassoc2 : ∀ β : ℝ,
        (HurwitzCore.e ((P.c : ℝ) * β) * HurwitzCore.e (β * P.f P.b₁ x₁)) *
          (P.Iint P.b₂ T β * P.Iint P.b₃ T β * P.Jint T β) =
        A1 β * (∫ x₂ in a..b, HurwitzCore.e (β * P.f P.b₂ x₂)) *
          (P.Iint P.b₃ T β * P.Jint T β) := fun β => by
      dsimp [A1, a, b]; unfold HurwitzCore.QuadParams.Iint; ring
    simp_rw [hassoc2]
    have hB2 : Continuous (fun β : ℝ => P.Iint P.b₃ T β * P.Jint T β) := hI3_cont.mul hJ_cont
    rw [h1_pull_and_swap (A := A1) (B := fun β => P.Iint P.b₃ T β * P.Jint T β) hA1 hB2 hf2_cont]
    have hstep2 : (∫ x₂ in a..b, ∫ β in (-δ)..δ,
        (A1 β * HurwitzCore.e (β * P.f P.b₂ x₂)) * (P.Iint P.b₃ T β * P.Jint T β)) =
        ∫ x₂ in a..b, ((∫ x₃ in a..b, h1_K δ U (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ) := by
      refine intervalIntegral.integral_congr fun x₂ _ => ?_
      let A2 : ℝ → ℂ := fun β => A1 β * HurwitzCore.e (β * P.f P.b₂ x₂)
      have hA2 : Continuous A2 := hA1.mul (hce (P.f P.b₂ x₂))
      have hassoc3 : ∀ β : ℝ,
          (A1 β * HurwitzCore.e (β * P.f P.b₂ x₂)) * (P.Iint P.b₃ T β * P.Jint T β) =
          A2 β * (∫ x₃ in a..b, HurwitzCore.e (β * P.f P.b₃ x₃)) * P.Jint T β := fun β => by
        dsimp [A2, a, b]; unfold HurwitzCore.QuadParams.Iint; ring
      simp_rw [hassoc3]
      rw [h1_pull_and_swap (A := A2) (B := fun β => P.Jint T β) hA2 hJ_cont hf3_cont]
      have hstep3 : (∫ x₃ in a..b, ∫ β in (-δ)..δ,
          (A2 β * HurwitzCore.e (β * P.f P.b₃ x₃)) * P.Jint T β) =
          ∫ x₃ in a..b, ((h1_K δ U (h1_Φ P x₁ x₂ x₃) : ℝ) : ℂ) := by
        refine intervalIntegral.integral_congr fun x₃ _ => ?_
        let A3 : ℝ → ℂ := fun β => A2 β * HurwitzCore.e (β * P.f P.b₃ x₃)
        have hA3 : Continuous A3 := hA2.mul (hce (P.f P.b₃ x₃))
        have hassoc4 : ∀ β : ℝ,
            (A2 β * HurwitzCore.e (β * P.f P.b₃ x₃)) * P.Jint T β =
            A3 β * (∫ t in (0 : ℝ)..U, HurwitzCore.e (β * (-t))) * (1 : ℂ) := fun β => by
          rw [hJ_eq β]; dsimp [A3]; ring
        simp_rw [hassoc4]
        rw [h1_pull_and_swap (A := A3) (B := fun _ => (1 : ℂ)) hA3 continuous_const hneg_cont]
        have hinner : ∀ t : ℝ,
            (∫ β in (-δ)..δ, (A3 β * HurwitzCore.e (β * (-t))) * (1 : ℂ)) =
              ((2 * δ * Real.sinc (2 * Real.pi * δ * (h1_Φ P x₁ x₂ x₃ - t)) : ℝ) : ℂ) := by
          intro t
          have heq : ∀ β : ℝ, (A3 β * HurwitzCore.e (β * (-t))) * (1 : ℂ) =
              HurwitzCore.e (β * (h1_Φ P x₁ x₂ x₃ - t)) := fun β => by
            dsimp [A3, A2, A1, h1_Φ]
            rw [mul_one, ← h1_e_add, ← h1_e_add, ← h1_e_add, ← h1_e_add]
            congr 1; ring
          simp_rw [heq]
          exact h1_integral_e_symm_sinc δ (h1_Φ P x₁ x₂ x₃ - t) hδ_pos
        simp_rw [hinner]
        exact intervalIntegral.integral_ofReal
      rw [hstep3, intervalIntegral.integral_ofReal]
    rw [hstep2, intervalIntegral.integral_ofReal]
  rw [hstep1, intervalIntegral.integral_ofReal]

private noncomputable def h1_G1 (a b : ℝ) (g : ℝ → ℝ) (P : HurwitzCore.QuadParams) (u : ℝ) : ℝ :=
  ∫ x₃ in a..b, g (u + P.f P.b₃ x₃)

private noncomputable def h1_G2 (a b : ℝ) (g : ℝ → ℝ) (P : HurwitzCore.QuadParams) (v : ℝ) : ℝ :=
  ∫ x₂ in a..b, h1_G1 a b g P (v + P.f P.b₂ x₂)

private theorem h1_triple_lower {a b c : ℝ} (hab : a ≤ b)
    {g : ℝ → ℝ} (hg : Continuous g) (P : HurwitzCore.QuadParams)
    (hlow : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, ∀ x₃ ∈ Icc a b,
      c ≤ g (h1_Φ P x₁ x₂ x₃)) :
    c * (b - a) ^ 3 ≤
      ∫ x₁ in a..b, ∫ x₂ in a..b, ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃) := by
  have hf1 : Continuous (P.f P.b₁) := by unfold HurwitzCore.QuadParams.f; fun_prop
  have hf2 : Continuous (P.f P.b₂) := by unfold HurwitzCore.QuadParams.f; fun_prop
  have hf3 : Continuous (P.f P.b₃) := by unfold HurwitzCore.QuadParams.f; fun_prop
  have hG1 : Continuous (h1_G1 a b g P) := by
    unfold h1_G1
    exact h1_cont_paramR (fun u x₃ => g (u + P.f P.b₃ x₃))
      (hg.comp (continuous_fst.add (hf3.comp continuous_snd))) a b
  have hG2 : Continuous (h1_G2 a b g P) := by
    unfold h1_G2
    exact h1_cont_paramR (fun v x₂ => h1_G1 a b g P (v + P.f P.b₂ x₂))
      (hG1.comp (continuous_fst.add (hf2.comp continuous_snd))) a b
  have hc1 : Continuous (fun x₁ : ℝ => ∫ x₂ in a..b, ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃)) := by
    have heq : (fun x₁ : ℝ => ∫ x₂ in a..b, ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃)) =
        fun x₁ : ℝ => h1_G2 a b g P ((P.c : ℝ) + P.f P.b₁ x₁) := by
      ext x₁; rfl
    rw [heq]
    exact hG2.comp (continuous_const.add hf1)
  have hlow3 : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b,
      c * (b - a) ≤ ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃) := by
    intro x₁ hx₁ x₂ hx₂
    have hcont : Continuous (fun x₃ : ℝ => g (h1_Φ P x₁ x₂ x₃)) := by
      unfold h1_Φ
      exact hg.comp (continuous_const.add hf3)
    have hm := intervalIntegral.integral_mono_on (μ := volume) hab
      (intervalIntegrable_const (c := c))
      (hcont.intervalIntegrable a b)
      (fun x₃ hx₃ => hlow x₁ hx₁ x₂ hx₂ x₃ hx₃)
    rw [intervalIntegral.integral_const] at hm
    simp only [smul_eq_mul] at hm
    linarith
  have hlow2 : ∀ x₁ ∈ Icc a b,
      c * (b - a) ^ 2 ≤ ∫ x₂ in a..b, ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃) := by
    intro x₁ hx₁
    have hcont : Continuous (fun x₂ : ℝ => ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃)) := by
      have heq : (fun x₂ : ℝ => ∫ x₃ in a..b, g (h1_Φ P x₁ x₂ x₃)) =
          fun x₂ : ℝ => h1_G1 a b g P ((P.c : ℝ) + P.f P.b₁ x₁ + P.f P.b₂ x₂) := by
        ext x₂; rfl
      rw [heq]
      exact hG1.comp (continuous_const.add hf2)
    have hm := intervalIntegral.integral_mono_on (μ := volume) hab
      (intervalIntegrable_const (c := c * (b - a)))
      (hcont.intervalIntegrable a b)
      (fun x₂ hx₂ => hlow3 x₁ hx₁ x₂ hx₂)
    rw [intervalIntegral.integral_const] at hm
    simp only [smul_eq_mul] at hm
    nlinarith
  have hm1 := intervalIntegral.integral_mono_on (μ := volume) hab
    (intervalIntegrable_const (c := c * (b - a) ^ 2))
    (hc1.intervalIntegrable a b)
    (fun x₁ hx₁ => hlow2 x₁ hx₁)
  rw [intervalIntegral.integral_const] at hm1
  simp only [smul_eq_mul] at hm1
  nlinarith

theorem archMain_real_and_lower (P : HurwitzCore.QuadParams) :
    ∀ᶠ T : ℕ in Filter.atTop,
      (P.archMain T).im = 0 ∧ (1 / 5 : ℝ) * (T : ℝ) ^ 3 ≤ (P.archMain T).re := by
  let Bnat : ℕ := P.c.natAbs + P.b₁.natAbs + P.b₂.natAbs + P.b₃.natAbs
  let T0 : ℕ := max 2 (Bnat + 1)
  refine Filter.eventually_atTop.mpr ⟨T0, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left 2 (Bnat + 1)).trans hT
  have hTB : Bnat + 1 ≤ T := (le_max_right 2 (Bnat + 1)).trans hT
  have hTR_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (zero_lt_two.trans_le hT2)
  have hL_ge1 : 1 ≤ HurwitzCore.L T := by
    unfold HurwitzCore.L
    have h4 : Real.exp 1 ≤ 2 * (T : ℝ) := by
      have h2T : (4 : ℝ) ≤ 2 * (T : ℝ) := by
        have : (2 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT2
        linarith
      exact h1_exp_one_le_four.trans h2T
    have := Real.log_le_log (Real.exp_pos 1) h4
    rwa [Real.log_exp] at this
  have hL20_ge1 : 1 ≤ (HurwitzCore.L T) ^ 20 := one_le_pow₀ hL_ge1
  let δ : ℝ := HurwitzCore.Δ T
  have hδ_pos : 0 < δ := by
    dsimp [δ, HurwitzCore.Δ]
    exact div_pos (lt_of_lt_of_le zero_lt_one hL20_ge1) (sq_pos_of_pos hTR_pos)
  let a : ℝ := (T : ℝ)
  let b : ℝ := 2 * (T : ℝ)
  have hab : a ≤ b := by dsimp [a, b]; linarith
  let U : ℝ := ((P.U T : ℕ) : ℝ)
  rw [h1_archMain_eq P T hδ_pos]
  refine ⟨Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re]
  have hK_low : ∀ x₁ ∈ Icc a b, ∀ x₂ ∈ Icc a b, ∀ x₃ ∈ Icc a b,
      (1 / 5 : ℝ) ≤ h1_K δ U (h1_Φ P x₁ x₂ x₃) := by
    intro x₁ hx₁ x₂ hx₂ x₃ hx₃
    have hbnd := h1_box_bounds P T hT2 hTB hx₁ hx₂ hx₃
    have hΦ_ge : a ^ 2 ≤ h1_Φ P x₁ x₂ x₃ := hbnd.1
    have hU_sub_ge : a ^ 2 ≤ U - h1_Φ P x₁ x₂ x₃ := hbnd.2
    have hδa2 : 1 ≤ δ * a ^ 2 := by
      dsimp [δ, a, HurwitzCore.Δ]
      rw [div_mul_cancel₀ _ (sq_pos_of_pos hTR_pos).ne']
      exact hL20_ge1
    have hv1 : Real.pi / 2 ≤ 2 * Real.pi * δ * h1_Φ P x₁ x₂ x₃ := by
      have h1 : δ * a ^ 2 ≤ δ * h1_Φ P x₁ x₂ x₃ := mul_le_mul_of_nonneg_left hΦ_ge hδ_pos.le
      nlinarith [Real.pi_pos, hδa2, h1]
    have hv2 : Real.pi / 2 ≤ 2 * Real.pi * δ * (U - h1_Φ P x₁ x₂ x₃) := by
      have h1 : δ * a ^ 2 ≤ δ * (U - h1_Φ P x₁ x₂ x₃) := mul_le_mul_of_nonneg_left hU_sub_ge hδ_pos.le
      nlinarith [Real.pi_pos, hδa2, h1]
    exact h1_kernel_lower hδ_pos hv1 hv2
  have htri := h1_triple_lower hab (h1_cont_K δ U) P hK_low
  have hba : b - a = (T : ℝ) := by dsimp [a, b]; ring
  rw [hba] at htri
  exact htri

end HurwitzTrack1
