import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

private def phiQ7_1 : QuadraticAlgebra ℤ (-2) 1 →+* ZMod 2 where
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

private def phiQ7_2 : QuadraticAlgebra ℤ (-2) 1 →+* ZMod 2 where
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

private lemma zmod2_mul_eq_zero {x y : ZMod 2} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  revert x y h
  decide

private lemma dvd_pi1_iff (z : QuadraticAlgebra ℤ (-2) 1) :
    (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ z ↔ phiQ7_1 z = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [map_mul]
    have h : phiQ7_1 ⟨0, 1⟩ = 0 := by simp [phiQ7_1]
    rw [h, zero_mul]
  · intro hz
    have hdvd2 : (2 : ℤ) ∣ z.re := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re 2).mp hz
    rcases hdvd2 with ⟨k, hk⟩
    refine ⟨⟨z.im + k, -k⟩, ?_⟩
    ext
    · rw [QuadraticAlgebra.re_mul]; simp; linarith
    · rw [QuadraticAlgebra.im_mul]; simp

private lemma dvd_pi2_iff (z : QuadraticAlgebra ℤ (-2) 1) :
    (⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ z ↔ phiQ7_2 z = 0 := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [map_mul]
    have h : phiQ7_2 ⟨1, -1⟩ = 0 := by
      change ((1 + (-1) : ℤ) : ZMod 2) = 0
      simp
    rw [h, zero_mul]
  · intro hz
    have hdvd2 : (2 : ℤ) ∣ z.re + z.im := (ZMod.intCast_zmod_eq_zero_iff_dvd (z.re + z.im) 2).mp hz
    rcases hdvd2 with ⟨k, hk⟩
    refine ⟨⟨-z.im, k⟩, ?_⟩
    ext
    · rw [QuadraticAlgebra.re_mul]; simp; linarith
    · rw [QuadraticAlgebra.im_mul]; simp

private lemma norm_pi1 : QuadraticAlgebra.norm (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) = 2 := by
  rw [QuadraticAlgebra.norm_def]; norm_num

private lemma norm_pi2 : QuadraticAlgebra.norm (⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) = 2 := by
  rw [QuadraticAlgebra.norm_def]; norm_num

private lemma prime_pi1 : Prime (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) := by
  refine ⟨by intro h; have := congrArg QuadraticAlgebra.im h; simp at this, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hmul : (u : QuadraticAlgebra ℤ (-2) 1) * ((u⁻¹ : (QuadraticAlgebra ℤ (-2) 1)ˣ) : QuadraticAlgebra ℤ (-2) 1) = 1 :=
      Units.mul_inv u
    have hnorm := congrArg QuadraticAlgebra.norm hmul
    rw [map_mul, map_one, hu, norm_pi1] at hnorm
    omega
  · intro a b hab
    rw [dvd_pi1_iff] at hab
    rw [dvd_pi1_iff, dvd_pi1_iff]
    rw [map_mul] at hab
    exact zmod2_mul_eq_zero hab

private lemma prime_pi2 : Prime (⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) := by
  refine ⟨by intro h; have := congrArg QuadraticAlgebra.re h; simp at this, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hmul : (u : QuadraticAlgebra ℤ (-2) 1) * ((u⁻¹ : (QuadraticAlgebra ℤ (-2) 1)ˣ) : QuadraticAlgebra ℤ (-2) 1) = 1 :=
      Units.mul_inv u
    have hnorm := congrArg QuadraticAlgebra.norm hmul
    rw [map_mul, map_one, hu, norm_pi2] at hnorm
    omega
  · intro a b hab
    rw [dvd_pi2_iff] at hab
    rw [dvd_pi2_iff, dvd_pi2_iff]
    rw [map_mul] at hab
    exact zmod2_mul_eq_zero hab

theorem Conjectures.Goldbach.AntQneg7TwoSplitsTwoNonassocPrimes : (by
  classical
  exact ((⟨2, 0⟩ : QuadraticAlgebra ℤ (-2) 1) = ⟨0, 1⟩ * ⟨1, -1⟩) ∧
    Prime (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ∧
    Prime (⟨1, -1⟩ : QuadraticAlgebra ℤ (-2) 1) ∧
    ¬ Associated (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ⟨1, -1⟩ ∧
    (∀ z : QuadraticAlgebra ℤ (-2) 1,
      QuadraticAlgebra.norm z = 2 ↔
        (z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩ ∨ z = ⟨1, -1⟩ ∨ z = ⟨-1, 1⟩))) := by
  refine ⟨?_, prime_pi1, prime_pi2, ?_, ?_⟩
  · ext
    · rw [QuadraticAlgebra.re_mul]; norm_num
    · rw [QuadraticAlgebra.im_mul]; norm_num
  · intro hassoc
    have hdvd : (⟨0, 1⟩ : QuadraticAlgebra ℤ (-2) 1) ∣ ⟨1, -1⟩ := hassoc.dvd
    rw [dvd_pi1_iff] at hdvd
    have h1 : phiQ7_1 ⟨1, -1⟩ = 1 := by
      change ((1 : ℤ) : ZMod 2) = 1
      simp
    rw [h1] at hdvd
    exact one_ne_zero hdvd
  · intro z
    constructor
    · intro hz
      have hnorm : z.re * z.re + z.re * z.im + 2 * (z.im * z.im) = 2 := by
        rw [QuadraticAlgebra.norm_def] at hz
        linarith
      have hsq : (2 * z.re + z.im) ^ 2 + 7 * z.im ^ 2 = 8 := by nlinarith
      have him_cases : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by
        by_contra h
        have : z.im ≥ 2 ∨ z.im ≤ -2 := by omega
        rcases this with h1 | h1 <;> nlinarith
      rcases him_cases with h | h | h
      · have hre_cases : z.re = 0 ∨ z.re = 1 := by
          by_contra hr
          have : z.re ≥ 2 ∨ z.re ≤ -1 := by omega
          rcases this with h1 | h1 <;> nlinarith
        rcases hre_cases with hr | hr
        · right; left; ext <;> simp [h, hr]
        · right; right; left; ext <;> simp [h, hr]
      · exfalso
        have hre2 : z.re * z.re = 2 := by nlinarith
        have : z.re = -1 ∨ z.re = 0 ∨ z.re = 1 ∨ z.re ≥ 2 ∨ z.re ≤ -2 := by omega
        rcases this with h1 | h1 | h1 | h1 | h1 <;> nlinarith
      · have hre_cases : z.re = 0 ∨ z.re = -1 := by
          by_contra hr
          have : z.re ≥ 1 ∨ z.re ≤ -2 := by omega
          rcases this with h1 | h1 <;> nlinarith
        rcases hre_cases with hr | hr
        · left; ext <;> simp [h, hr]
        · right; right; right; ext <;> simp [h, hr]
    · rintro (rfl | rfl | rfl | rfl) <;> rw [QuadraticAlgebra.norm_def] <;> norm_num
