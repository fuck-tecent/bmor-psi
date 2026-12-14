import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk012

-- FaltActualBMajorant
section
open Polynomial Finset
namespace DotFaltAuxiliarySection
abbrev IntegralJetRing (d : ℕ) (c : ℤ) := QuadraticAlgebra ℤ[X] (X^d+C c) 0
noncomputable def actualJetSize (d : ℕ) (c : ℤ) (z : IntegralJetRing d c) : ℚ :=
  quadraticJetSize (X^d+C c) polynomialJetSize (1+|(c:ℚ)|) z
theorem actualJetSize_zero (d : ℕ) (c : ℤ) : actualJetSize d c 0 = 0 :=
  quadraticJetSize_zero _ _ _ polynomialJetSize_zero
theorem actualJetSize_add (d : ℕ) (c : ℤ) (x y : IntegralJetRing d c) :
    actualJetSize d c (x+y) ≤ actualJetSize d c x+actualJetSize d c y :=
  quadraticJetSize_add _ _ _ polynomialJetSize_add (by positivity) x y
theorem actualJetSize_pair (d : ℕ) (c : ℤ) (a b : ℤ[X]) :
    actualJetSize d c ⟨a,b⟩ =
      polynomialJetSize a + (1+|(c:ℚ)|)*polynomialJetSize b := rfl
noncomputable def actualX (d : ℕ) (c : ℤ) : IntegralJetRing d c := ⟨X,0⟩
noncomputable def actualY (d : ℕ) (c : ℤ) : IntegralJetRing d c := ⟨0,1⟩
noncomputable def actualB (d : ℕ) (c : ℤ) : (IntegralJetRing d c)[X] :=
  C (actualX d c) + monomial 1 (4*actualY d c ^ 2)
noncomputable def majorB (c : ℤ) : ℚ[X] :=
  C 1 + monomial 1 (4*(1+|(c:ℚ)|))
private theorem coefficientSize_four_radicand (d : ℕ) (c : ℤ) :
    actualJetSize d c (4*actualY d c ^ 2) ≤ 4*(1+|(c:ℚ)|) := by
  have he : 4*actualY d c ^ 2 = (⟨C 4*(X^d+C c),0⟩ : IntegralJetRing d c) := by
    change (⟨C 4,0⟩ : IntegralJetRing d c) * (⟨0,1⟩ : IntegralJetRing d c)^2 = _
    ext1 <;> simp only [pow_two, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      zero_mul, mul_zero, zero_add, add_zero, mul_one]
  rw [he, actualJetSize_pair, polynomialJetSize_zero, mul_zero, add_zero]
  have hrad : polynomialJetSize ((X : ℤ[X])^d+C c) ≤ 1+|(c:ℚ)| := by
    calc
      _ ≤ polynomialJetSize ((X : ℤ[X])^d) + polynomialJetSize (C c) :=
        polynomialJetSize_add _ _
      _ = _ := by rw [polynomialJetSize_X_pow, polynomialJetSize_C]
  calc
    _ ≤ polynomialJetSize (C 4) * polynomialJetSize ((X : ℤ[X])^d+C c) :=
      polynomialJetSize_mul _ _
    _ ≤ _ := by rw [polynomialJetSize_C]; norm_num; exact hrad
theorem actualB_majorized (d : ℕ) (c : ℤ) :
    JetMajorizes (actualJetSize d c) (actualB d c) (majorB c) := by
  intro k
  by_cases h0 : k = 0
  · subst k
    simp only [actualB, majorB, coeff_add, coeff_C_zero, coeff_monomial_apply,
      Nat.one_ne_zero, ite_false, add_zero, actualX, actualJetSize_pair,
      polynomialJetSize_zero, mul_zero]
    simpa using (polynomialJetSize_X_pow 1).le
  · by_cases h1 : k = 1
    · subst k
      simp only [actualB, majorB, coeff_add, coeff_C_of_ne_zero Nat.one_ne_zero,
        coeff_monomial_same, zero_add]
      exact coefficientSize_four_radicand d c
    · simp [actualB, majorB, coeff_one, coeff_C_of_ne_zero h0, h0, h1,
        actualJetSize_zero]
private theorem actualJet_add_major (d : ℕ) (c : ℤ)
    {P Q : (IntegralJetRing d c)[X]} {U V : ℚ[X]}
    (hP : JetMajorizes (actualJetSize d c) P U)
    (hQ : JetMajorizes (actualJetSize d c) Q V) :
    JetMajorizes (actualJetSize d c) (P+Q) (U+V) := by
  intro n
  rw [coeff_add,coeff_add]
  exact (actualJetSize_add d c _ _).trans (add_le_add (hP n) (hQ n))
private theorem actualJet_pow_major (d : ℕ) (c : ℤ)
    {P : (IntegralJetRing d c)[X]} {U : ℚ[X]}
    (hP : JetMajorizes (actualJetSize d c) P U) (n : ℕ) :
    JetMajorizes (actualJetSize d c) (P^n) (U^n) := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero]
    intro k
    by_cases hk : k=0
    · subst k
      have hz : actualJetSize d c (1 : IntegralJetRing d c) = 1 := by
        change actualJetSize d c ⟨C 1,0⟩ = 1
        rw [actualJetSize_pair, polynomialJetSize_C, polynomialJetSize_zero]
        simp
      simp [hz]
    · simp [coeff_one, hk, actualJetSize_zero]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact reduced_curve_jetMajorizes_mul d c ih hP
end DotFaltAuxiliarySection
end
