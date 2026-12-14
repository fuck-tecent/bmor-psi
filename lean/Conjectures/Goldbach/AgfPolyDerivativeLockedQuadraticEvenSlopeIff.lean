import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Group.Irreducible.Defs
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.RingDivision

open Polynomial

private noncomputable def quad (a b c : ℤ) : Polynomial ℤ := C a * X ^ 2 + C b * X + C c

private theorem quad_split (f : Polynomial ℤ) (hf : f.natDegree ≤ 2) (a b c : ℤ) :
    quad a b c + quad (f.coeff 2 - a) (f.coeff 1 - b) (f.coeff 0 - c) = f := by
  conv_rhs => rw [f.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
  simp only [quad, map_sub, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

private theorem choose_coeffs (A B D : ℤ) (hb : Even B) :
    ∃ a b c : ℤ, a ≠ 0 ∧ A - a ≠ 0 ∧ IsCoprime (2 * a) b ∧
      IsCoprime (2 * (A - a)) (B - b) ∧ b ^ 2 < 4 * a * c ∧
      (B - b) ^ 2 < 4 * (A - a) * (D - c) := by
  obtain ⟨k, hk⟩ := hb
  let b := B - 1
  have hb1 : B - b = 1 := by dsimp [b]; omega
  let M := b ^ 2 + D ^ 2 + 2
  have hM : b ^ 2 < 4 * M := by dsimp [M]; nlinarith [sq_nonneg b, sq_nonneg D]
  by_cases hA : A ≤ 0
  · refine ⟨1, b, M, by decide, by omega, ⟨k, -1, ?_⟩, ?_, ?_, ?_⟩
    · dsimp [b]; omega
    · rw [hb1]; exact isCoprime_one_right
    · simpa only [mul_one] using hM
    · rw [hb1]
      have hD : 1 ≤ M - D := by dsimp [M]; nlinarith [sq_nonneg b, sq_nonneg (D - 1)]
      nlinarith [mul_nonneg (show 0 ≤ -A by omega) (show 0 ≤ M - D by omega)]
  · refine ⟨-1, b, -M, by decide, by omega, ⟨-k, -1, ?_⟩, ?_, ?_, ?_⟩
    · dsimp [b]; omega
    · rw [hb1]; exact isCoprime_one_right
    · linarith
    · rw [hb1]
      have hD : 1 ≤ D + M := by dsimp [M]; nlinarith [sq_nonneg b, sq_nonneg (D + 1)]
      nlinarith [mul_nonneg (show 0 ≤ A by omega) (show 0 ≤ D + M by omega)]

open Polynomial in
private theorem slope_odd (p : Polynomial ℤ) (hd : p.natDegree = 2)
    (hi : Irreducible (derivative p)) : Odd (p.coeff 1) := by
  apply Int.not_even_iff_odd.mp
  intro he
  have hdeg : (derivative p).natDegree = 1 := by
    rw [natDegree_derivative, hd]
  have hdvd : C (2 : ℤ) ∣ derivative p := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro i
    by_cases hi0 : i = 0
    · subst i
      simpa only [coeff_derivative, Nat.cast_zero, zero_add, mul_one] using he.two_dvd
    by_cases hi1 : i = 1
    · subst i
      rw [coeff_derivative, Nat.cast_one, one_add_one_eq_two]
      exact dvd_mul_left _ _
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact dvd_zero _
  obtain ⟨q, hq⟩ := hdvd
  rcases hi.isUnit_or_isUnit hq with hc | hu
  · have hc' := Int.isUnit_iff.mp (isUnit_C.mp hc)
    omega
  · have hle : (derivative p).natDegree ≤ (C (2 : ℤ)).natDegree + q.natDegree := by
      rw [hq]
      exact natDegree_mul_le
    rw [natDegree_C, natDegree_eq_zero_of_isUnit hu] at hle
    omega

private theorem slope_even (f : Polynomial ℤ)
    (hs : ∃ g h : Polynomial ℤ, g.natDegree = 2 ∧ h.natDegree = 2 ∧
      Irreducible g ∧ Irreducible h ∧ Irreducible (Polynomial.derivative g) ∧
      Irreducible (Polynomial.derivative h) ∧ g + h = f) : Even (f.coeff 1) := by
  obtain ⟨g, h, dg, dh, _, _, ig, ih, rfl⟩ := hs
  rw [Polynomial.coeff_add]
  exact (slope_odd g dg ig).add_odd (slope_odd h dh ih)

private theorem quad_deriv (a b c : ℤ) (ha : a ≠ 0) (hab : IsCoprime (2 * a) b) :
    (quad a b c).natDegree = 2 ∧ Irreducible (derivative (quad a b c)) := by
  refine ⟨natDegree_quadratic ha, ?_⟩
  rw [quad, derivative_add, derivative_add, derivative_C_mul_X_sq, derivative_C_mul_X,
    derivative_C, add_zero, mul_comm a (2 : ℤ)]
  exact irreducible_C_mul_X_add_C (mul_ne_zero (by decide) ha) hab.isRelPrime

private theorem quad_irred (a b c : ℤ) (ha : a ≠ 0) (hab : IsCoprime a b)
    (hd : b ^ 2 < 4 * a * c) : Irreducible (quad a b c) := by
  have hdeg : (quad a b c).natDegree = 2 := natDegree_quadratic ha
  have hlead : (quad a b c).coeff 2 = a := by
    rw [← hdeg, coeff_natDegree]
    exact leadingCoeff_quadratic ha
  have hlin : (quad a b c).coeff 1 = b := by
    simp only [quad, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
    simp
  have hconst : (quad a b c).coeff 0 = c := by simp [quad]
  have hc (p : Polynomial ℤ) (hp : p ∣ quad a b c) (hdp : p.natDegree = 0) : IsUnit p := by
    rw [eq_C_of_natDegree_eq_zero hdp] at hp ⊢
    have hdv := (C_dvd_iff_dvd_coeff _ _).mp hp
    exact (hab.isUnit_of_dvd' (hlead ▸ hdv 2) (hlin ▸ hdv 1)).map C
  constructor
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    omega
  intro p q he
  by_cases hp : p.natDegree = 0
  · exact Or.inl (hc p ⟨q, he⟩ hp)
  by_cases hq : q.natDegree = 0
  · exact Or.inr (hc q ⟨p, he.trans (mul_comm _ _)⟩ hq)
  have hp' : p ≠ 0 := fun h => hp (by rw [h, natDegree_zero])
  have hq' : q ≠ 0 := fun h => hq (by rw [h, natDegree_zero])
  rw [he, natDegree_mul hp' hq'] at hdeg
  have hpd : p.natDegree = 1 := by omega
  have hqd : q.natDegree = 1 := by omega
  rw [he] at hlead hlin hconst
  have hA : p.coeff 1 * q.coeff 1 = a := by
    have hl := coeff_mul_degree_add_degree p q
    simp only [leadingCoeff, hpd, hqd] at hl
    exact hl.symm.trans hlead
  have hB : p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 = b := by
    have ht : Finset.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := by decide
    simpa [coeff_mul, ht] using hlin
  have hC : p.coeff 0 * q.coeff 0 = c := by simpa using hconst
  rw [← hA, ← hB, ← hC] at hd
  exfalso
  linarith only [hd, sq_nonneg (p.coeff 0 * q.coeff 1 - p.coeff 1 * q.coeff 0)]

theorem Conjectures.Goldbach.AgfPolyDerivativeLockedQuadraticEvenSlopeIff : (by
  classical
  exact ∀ f : Polynomial ℤ, f.natDegree ≤ 2 →
    (Even (f.coeff 1) ↔
      ∃ g h : Polynomial ℤ,
        g.natDegree = 2 ∧ h.natDegree = 2 ∧
        Irreducible g ∧ Irreducible h ∧
        Irreducible (Polynomial.derivative g) ∧ Irreducible (Polynomial.derivative h) ∧
        g + h = f)) := by
  intro f hf
  refine ⟨?_, slope_even f⟩
  intro he
  obtain ⟨a, b, c, ha, ha', hab, hab', hd, hd'⟩ :=
    choose_coeffs (f.coeff 2) (f.coeff 1) (f.coeff 0) he
  obtain ⟨hg, hdg⟩ := quad_deriv a b c ha hab
  obtain ⟨hh, hdh⟩ := quad_deriv _ _ (f.coeff 0 - c) ha' hab'
  exact ⟨_, _, hg, hh, quad_irred _ _ _ ha hab.of_mul_left_right hd,
    quad_irred _ _ _ ha' hab'.of_mul_left_right hd', hdg, hdh, quad_split f hf a b c⟩
