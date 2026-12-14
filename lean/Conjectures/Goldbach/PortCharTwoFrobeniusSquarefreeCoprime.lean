import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.Ring

-- Independent proof of the Char2Chowla.Part1.frobenius_split_squarefree_iff_isCoprime task
-- (CappuChira/fq-char2-full-chowla-collapse, 14025b6, MIT license).

theorem Conjectures.Goldbach.PortCharTwoFrobeniusSquarefreeCoprime : (by
  classical
  exact
    ∀ (K : Type*) [Field K] [CharP K 2] [Finite K] (F₀ F₁ : Polynomial K),
      Squarefree (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) ↔ IsCoprime F₀ F₁) := by
  classical
  intro K _ _ _ F₀ F₁
  have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hderiv : Polynomial.derivative (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) = F₁ ^ 2 := by
    rw [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_mul,
      Polynomial.derivative_X, Polynomial.derivative_pow]
    simp only [Nat.cast_ofNat, h2K, Polynomial.C_0, zero_mul, one_mul, mul_zero, zero_add, add_zero]
  constructor
  · intro hsq
    let g := EuclideanDomain.gcd F₀ F₁
    have hg0 : g ∣ F₀ := EuclideanDomain.gcd_dvd_left F₀ F₁
    have hg1 : g ∣ F₁ := EuclideanDomain.gcd_dvd_right F₀ F₁
    have hgg0 : g * g ∣ F₀ ^ 2 := by
      rw [pow_two]
      exact mul_dvd_mul hg0 hg0
    have hgg1 : g * g ∣ Polynomial.X * F₁ ^ 2 := by
      rw [pow_two]
      exact dvd_mul_of_dvd_right (mul_dvd_mul hg1 hg1) Polynomial.X
    have hgunit : IsUnit g := hsq g (dvd_add hgg0 hgg1)
    rcases hgunit.exists_left_inv with ⟨c, hc⟩
    refine ⟨c * EuclideanDomain.gcdA F₀ F₁, c * EuclideanDomain.gcdB F₀ F₁, ?_⟩
    have hbez : g = F₀ * EuclideanDomain.gcdA F₀ F₁ + F₁ * EuclideanDomain.gcdB F₀ F₁ :=
      EuclideanDomain.gcd_eq_gcd_ab F₀ F₁
    calc
      c * EuclideanDomain.gcdA F₀ F₁ * F₀ + c * EuclideanDomain.gcdB F₀ F₁ * F₁
        = c * (F₀ * EuclideanDomain.gcdA F₀ F₁ + F₁ * EuclideanDomain.gcdB F₀ F₁) := by ring
      _ = c * g := by rw [← hbez]
      _ = 1 := hc
  · intro hcop G hGG
    have hPne : F₀ ^ 2 + Polynomial.X * F₁ ^ 2 ≠ 0 := by
      intro hP0
      have hF1sq : F₁ ^ 2 = 0 := by
        rw [← hderiv, hP0, Polynomial.derivative_zero]
      have hF1 : F₁ = 0 := mul_self_eq_zero.mp (by rwa [← pow_two])
      have hF0sq : F₀ ^ 2 = 0 := by
        simpa [hF1] using hP0
      have hF0 : F₀ = 0 := mul_self_eq_zero.mp (by rwa [← pow_two])
      rcases hcop with ⟨a, b, hab⟩
      rw [hF0, hF1, mul_zero, mul_zero, add_zero] at hab
      exact zero_ne_one hab
    have hGne : G ≠ 0 := by
      intro hG0
      rw [hG0, mul_zero] at hGG
      exact hPne (zero_dvd_iff.mp hGG)
    by_contra hGnu
    rcases WfDvdMonoid.exists_irreducible_factor hGnu hGne with ⟨q, hq_irr, hqG⟩
    have hq : Prime q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hq_irr
    have hGdP : G ∣ Polynomial.derivative (F₀ ^ 2 + Polynomial.X * F₁ ^ 2) := by
      rcases hGG with ⟨H, hH⟩
      refine ⟨Polynomial.derivative G * H + Polynomial.derivative (G * H), ?_⟩
      have hH' : F₀ ^ 2 + Polynomial.X * F₁ ^ 2 = G * (G * H) := by
        rw [hH, mul_assoc]
      rw [hH', Polynomial.derivative_mul]
      ring
    rw [hderiv] at hGdP
    have hqF1 : q ∣ F₁ := hq.dvd_of_dvd_pow (dvd_trans hqG hGdP)
    have hqqF1 : q * q ∣ Polynomial.X * F₁ ^ 2 := by
      rw [pow_two]
      exact dvd_mul_of_dvd_right (mul_dvd_mul hqF1 hqF1) Polynomial.X
    have hqqP : q * q ∣ F₀ ^ 2 + Polynomial.X * F₁ ^ 2 :=
      dvd_trans (mul_dvd_mul hqG hqG) hGG
    have hqqF0 : q * q ∣ F₀ ^ 2 := (dvd_add_left hqqF1).mp hqqP
    have hqF0 : q ∣ F₀ := hq.dvd_of_dvd_pow (dvd_trans (dvd_mul_left q q) hqqF0)
    rcases hcop with ⟨a, b, hab⟩
    have hq1 : q ∣ 1 := by
      rw [← hab]
      exact dvd_add (dvd_mul_of_dvd_right hqF0 a) (dvd_mul_of_dvd_right hqF1 b)
    exact hq.not_isUnit (isUnit_of_dvd_one hq1)
