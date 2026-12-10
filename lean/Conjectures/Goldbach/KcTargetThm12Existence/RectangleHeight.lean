import Mathlib

-- From RectangleHeight.
section

namespace KcShortRectangle

open Polynomial

/-- The harmless polynomial factor loss in the estimate used in Appendix C.5. -/
theorem integer_factor_coeff_bound {P A : ℤ[X]} (hP : P ≠ 0) (hdiv : A ∣ P)
    {d : ℕ} (hd : P.natDegree ≤ d) {H : ℝ}
    (hcoeff : ∀ n, |(P.coeff n : ℝ)| ≤ H) (n : ℕ) :
    |(A.coeff n : ℝ)| ≤ 2 ^ d * (Real.sqrt (d + 1) * H) := by
  obtain ⟨G, he⟩ := hdiv
  have hG : G ≠ 0 := by
    rintro rfl
    simp [he] at hP
  let f := Int.castRingHom ℂ
  have hinj : Function.Injective f := Int.cast_injective
  have hlead : 1 ≤ ‖(G.map f).leadingCoeff‖ := by
    rw [Polynomial.leadingCoeff_map_of_injective hinj]
    change 1 ≤ ‖(G.leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hG)
  have hGm := Polynomial.one_le_mahlerMeasure_of_one_le_norm_leadingCoeff hlead
  have hsup : (P.map f).supNorm ≤ H := by
    obtain ⟨i, hi⟩ := (P.map f).exists_eq_supNorm
    rw [hi, Polynomial.coeff_map]
    exact (Complex.norm_intCast _).trans_le (hcoeff i)
  have hdP : (P.map f).natDegree ≤ d := Polynomial.natDegree_map_le.trans hd
  have hmeasure : (P.map f).mahlerMeasure ≤ Real.sqrt (d + 1) * H :=
    (Polynomial.mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm _).trans
      (mul_le_mul (Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hdP))
        hsup (Polynomial.supNorm_nonneg _) (Real.sqrt_nonneg _))
  have hdA : (A.map f).natDegree ≤ d :=
    Polynomial.natDegree_map_le.trans
      ((Polynomial.natDegree_le_of_dvd ⟨G, he⟩ hP).trans hd)
  have hchoose : (((A.map f).natDegree.choose n : ℕ) : ℝ) ≤ 2 ^ d := by
    exact_mod_cast
      (Nat.choose_le_two_pow (A.map f).natDegree n).trans
        (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hdA)
  have h := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure
    n (A.map f) (G.map f) hGm
  rw [← Polynomial.map_mul, ← he, Polynomial.coeff_map] at h
  change ‖(A.coeff n : ℂ)‖ ≤ _ at h
  rw [Complex.norm_intCast] at h
  exact h.trans (mul_le_mul hchoose hmeasure (Polynomial.mahlerMeasure_nonneg _) (by positivity))

/-- Leibniz's formula bounds the absolute value of a determinant by the product of
uniform entry bounds, summed over the permutations. -/
theorem abs_det_le_factorial_mul_prod_column {J : Type*} [Fintype J] [DecidableEq J]
    (M : Matrix J J ℝ) (B : J → ℝ) (hM : ∀ i j, |M i j| ≤ B j) :
    |M.det| ≤ ((Fintype.card J).factorial : ℝ) * ∏ j : J, B j := by
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm J, Equiv.Perm.sign σ • ∏ j : J, M (σ j) j|
      ≤ ∑ σ : Equiv.Perm J, |Equiv.Perm.sign σ • ∏ j : J, M (σ j) j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm J, ∏ j : J, B j := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [Units.smul_def, zsmul_eq_mul, abs_mul]
        have hs : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
        rw [hs, one_mul, Finset.abs_prod]
        exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hM (σ j) j)
    _ = ((Fintype.card J).factorial : ℝ) * ∏ j : J, B j := by
        simp [Fintype.card_perm]

/-- A coefficient bound on two integer polynomials gives a bound on their resultant at
the actual polynomial degrees. The bound uses Leibniz's formula instead of Hadamard. -/
theorem abs_resultant_le_of_coeff_bounds (A B : ℤ[X]) (d : ℕ) {H : ℝ}
    (hH : 1 ≤ H) (hA : A.natDegree ≤ d) (hB : B.natDegree ≤ d)
    (hAc : ∀ i, |(A.coeff i : ℝ)| ≤ H) (hBc : ∀ i, |(B.coeff i : ℝ)| ≤ H) :
    |(A.resultant B : ℝ)| ≤ ((2 * d).factorial : ℝ) * H ^ (2 * d) := by
  let f := Int.castRingHom ℝ
  change |f (A.resultant B)| ≤ _
  rw [← Polynomial.resultant_map_map (φ := f)]
  change |((A.map f).sylvester (B.map f) A.natDegree B.natDegree).det| ≤ _
  have hentry (i j : Fin (A.natDegree + B.natDegree)) :
      |(A.map f).sylvester (B.map f) A.natDegree B.natDegree i j| ≤ H := by
    induction j using Fin.addCases with
    | left j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
      split
      · simpa [f] using hBc (↑i - ↑j)
      · simpa using (zero_le_one.trans hH)
    | right j =>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
      split
      · simpa [f] using hAc (↑i - ↑j)
      · simpa using (zero_le_one.trans hH)
  have hn : A.natDegree + B.natDegree ≤ 2 * d := by omega
  have hd := abs_det_le_factorial_mul_prod_column _ (fun _ => H) hentry
  simp only [Fintype.card_fin, Finset.prod_const, Finset.card_univ] at hd
  exact hd.trans (mul_le_mul (by exact_mod_cast Nat.factorial_le hn)
    (pow_le_pow_right₀ hH hn) (by positivity) (by positivity))

end KcShortRectangle

end

-- From RectangleNormalize.
section

namespace KcShortRectangle

open Polynomial
open scoped nonZeroDivisors

/-- Gauss's lemma transports relative primality of an integral pair to Bézout
coprimality of their rational images. -/
theorem isCoprime_rat_of_isRelPrime_int {A B : ℤ[X]} (hA : A ≠ 0) (hAB : IsRelPrime A B) :
    IsCoprime (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ)) := by
  apply IsRelPrime.isCoprime
  intro q hqa hqb
  have hq : q ≠ 0 := by
    rintro rfl
    exact hA (Polynomial.map_eq_zero_iff Int.cast_injective |>.mp (zero_dvd_iff.mp hqa))
  let P : ℤ[X] := IsLocalization.integerNormalization ℤ⁰ q
  obtain ⟨c, hc, he⟩ := IsLocalization.integerNormalization_spec ℤ⁰ q
  have hc' : (c : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hc)
  have hunit : IsUnit (C (c : ℚ)) := Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc')
  have hPd : P.primPart.map (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ) :=
    Polynomial.map_dvd _ (Polynomial.primPart_dvd _)
  change P.map (Int.castRingHom ℚ) = c • q at he
  rw [he, Algebra.smul_def, Polynomial.algebraMap_apply] at hPd
  have hPq := hunit.dvd_mul_left.mp hPd
  have hPA := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast
    P.primPart A (Polynomial.isPrimitive_primPart P)).mpr (hPq.trans hqa)
  have hPB := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast
    P.primPart B (Polynomial.isPrimitive_primPart P)).mpr (hPq.trans hqb)
  exact Polynomial.isUnit_or_eq_zero_of_isUnit_integerNormalization_primPart hq (hAB hPA hPB)

/-- Dividing by the integral gcd removes the common polynomial factor and all common
integer content at once. -/
theorem exists_relPrime_quotients {A B : ℤ[X]} (hA : A ≠ 0) :
    ∃ G A' B' : ℤ[X], G ≠ 0 ∧ A' ≠ 0 ∧ A = G * A' ∧ B = G * B' ∧
      IsRelPrime A' B' := by
  let G := gcd A B
  have hG : G ≠ 0 := fun he => hA ((gcd_eq_zero_iff _ _).mp he).1
  obtain ⟨A', hA'⟩ := gcd_dvd_left A B
  obtain ⟨B', hB'⟩ := gcd_dvd_right A B
  have hA₀ : A' ≠ 0 := fun he => hA (by simpa [he] using hA')
  refine ⟨G, A', B', hG, hA₀, hA', hB', ?_⟩
  intro F hFA hFB
  have hFGa : G * F ∣ A := hA' ▸ mul_dvd_mul_left G hFA
  have hFGb : G * F ∣ B := hB' ▸ mul_dvd_mul_left G hFB
  have hdd : G * F ∣ G * 1 := by
    simpa [G] using dvd_gcd hFGa hFGb
  exact isUnit_iff_dvd_one.mpr ((mul_dvd_mul_iff_left hG).mp hdd)

/-- A constant denominator and its relatively prime numerator cannot both vanish modulo
a prime. -/
theorem some_coeff_not_dvd_of_relPrime_constant (p : ℕ) (hp : p.Prime)
    (c : ℤ) (B : ℤ[X]) (hAB : IsRelPrime (C c) B) (hpc : (p : ℤ) ∣ c) :
    ∃ j, ¬ (p : ℤ) ∣ B.coeff j := by
  by_contra! hB
  have hx := hAB (map_dvd (C : ℤ →+* ℤ[X]) hpc)
    ((Polynomial.C_dvd_iff_dvd_coeff _ _).mpr hB)
  exact hp.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp (Polynomial.isUnit_C.mp hx))

end KcShortRectangle

end
