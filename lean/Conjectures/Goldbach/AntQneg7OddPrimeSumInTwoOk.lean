import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

private def phi1 : QuadraticAlgebra ℤ (-2) 1 →+* ZMod 2 where
  toFun z := (z.re : ZMod 2)
  map_one' := by change ((1 : ℤ) : ZMod 2) = 1; simp
  map_mul' a b := by
    rw [QuadraticAlgebra.re_mul]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  map_zero' := by change ((0 : ℤ) : ZMod 2) = 0; simp
  map_add' a b := by
    rw [QuadraticAlgebra.re_add]
    simp

private def phi2 : QuadraticAlgebra ℤ (-2) 1 →+* ZMod 2 where
  toFun z := ((z.re + z.im : ℤ) : ZMod 2)
  map_one' := by change ((1 + 0 : ℤ) : ZMod 2) = 1; simp
  map_mul' a b := by
    rw [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    have hEq : a.re * b.re + -2 * a.im * b.im + (a.re * b.im + a.im * b.re + 1 * a.im * b.im) =
        (a.re + a.im) * (b.re + b.im) + 2 * -(a.im * b.im) := by ring
    rw [hEq]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]
  map_zero' := by change ((0 + 0 : ℤ) : ZMod 2) = 0; simp
  map_add' a b := by
    rw [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
    push_cast
    ring

private lemma dvd_pi1_of_phi1_eq_zero {z : QuadraticAlgebra ℤ (-2) 1} (hz : phi1 z = 0) :
    (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ z := by
  have hdvd2 : (2 : ℤ) ∣ z.re := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re 2).mp hz
  rcases hdvd2 with ⟨k, hk⟩
  refine ⟨⟨z.im + k, -k⟩, ?_⟩
  ext
  · rw [QuadraticAlgebra.re_mul]; simp; linarith
  · rw [QuadraticAlgebra.im_mul]; simp

private lemma dvd_pi2_of_phi2_eq_zero {z : QuadraticAlgebra ℤ (-2) 1} (hz : phi2 z = 0) :
    (⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ z := by
  have hdvd2 : (2 : ℤ) ∣ z.re + z.im := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re + z.im) 2).mp hz
  rcases hdvd2 with ⟨k, hk⟩
  refine ⟨⟨-z.im, k⟩, ?_⟩
  ext
  · rw [QuadraticAlgebra.re_mul]; simp; linarith
  · rw [QuadraticAlgebra.im_mul]; simp

private lemma not_dvd_prime_of_norm_two {p π : QuadraticAlgebra ℤ (-2) 1}
    (hp : Prime p) (hnorm : 2 < QuadraticAlgebra.norm p)
    (hπ : QuadraticAlgebra.norm π = 2) (hdvd : π ∣ p) : False := by
  rcases hdvd with ⟨w, hw⟩
  have hpdvd : p ∣ π * w := ⟨1, by rw [mul_one, hw]⟩
  rcases hp.dvd_or_dvd hpdvd with ⟨t, ht⟩ | ⟨t, ht⟩
  · have hn : QuadraticAlgebra.norm π = QuadraticAlgebra.norm p * QuadraticAlgebra.norm t := by
      rw [ht, map_mul]
    rw [hπ] at hn
    have hcases : QuadraticAlgebra.norm t ≤ -1 ∨ QuadraticAlgebra.norm t = 0 ∨
        QuadraticAlgebra.norm t ≥ 1 := by omega
    rcases hcases with h1 | h1 | h1 <;> nlinarith
  · have hn := congrArg QuadraticAlgebra.norm hw
    rw [ht, map_mul, map_mul, hπ] at hn
    have hmul : 2 * QuadraticAlgebra.norm t = 1 := by nlinarith
    omega

private lemma norm_gt_two_mod_two {p : QuadraticAlgebra ℤ (-2) 1}
    (hp : Prime p) (hnorm : 2 < QuadraticAlgebra.norm p) :
    p.re % 2 = 1 ∧ p.im % 2 = 0 := by
  have hphi1 : phi1 p ≠ 0 := by
    intro h0
    exact not_dvd_prime_of_norm_two hp hnorm
      (by rw [QuadraticAlgebra.norm_def]; norm_num) (dvd_pi1_of_phi1_eq_zero h0)
  have hphi2 : phi2 p ≠ 0 := by
    intro h0
    exact not_dvd_prime_of_norm_two hp hnorm
      (by rw [QuadraticAlgebra.norm_def]; norm_num) (dvd_pi2_of_phi2_eq_zero h0)
  have hre : p.re % 2 = 1 := by
    have hndvd : ¬ ((2 : ℤ) ∣ p.re) := fun h =>
      hphi1 ((ZMod.intCast_zmod_eq_zero_iff_dvd p.re 2).mpr h)
    omega
  have hsum : (p.re + p.im) % 2 = 1 := by
    have hndvd : ¬ ((2 : ℤ) ∣ p.re + p.im) := fun h =>
      hphi2 ((ZMod.intCast_zmod_eq_zero_iff_dvd (p.re + p.im) 2).mpr h)
    omega
  exact ⟨hre, by omega⟩

theorem Conjectures.Goldbach.AntQneg7OddPrimeSumInTwoOk : (by
  classical
  exact ∀ p q : QuadraticAlgebra ℤ (-2) 1,
    Prime p → Prime q →
    2 < QuadraticAlgebra.norm p → 2 < QuadraticAlgebra.norm q →
    (p + q).re % 2 = 0 ∧ (p + q).im % 2 = 0) := by
  intro p q hp hq hnp hnq
  obtain ⟨hpre, hpim⟩ := norm_gt_two_mod_two hp hnp
  obtain ⟨hqre, hqim⟩ := norm_gt_two_mod_two hq hnq
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
  omega
