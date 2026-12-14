import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk013

-- FaltActualConditionalQ
section
open Polynomial Finset
namespace DotFaltAuxiliarySection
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
noncomputable def actualU (d : ℕ) (c : ℤ) : (IntegralJetRing d c)[X] :=
  X * secantSum d (actualB d c) (C (actualX d c))
noncomputable def majorU (d : ℕ) (c : ℤ) : ℚ[X] :=
  X * ∑ i ∈ range d, (majorB c)^i
noncomputable def actualCatalanQ (d : ℕ) (c : ℤ) (m : ℕ) : (IntegralJetRing d c)[X] :=
  1 + ∑ n ∈ range m,
    C ((2 * (-1)^n * (catalan n : ℤ) : ℤ) : IntegralJetRing d c) * actualU d c^(n+1)
noncomputable def majorCatalanQ (d : ℕ) (c : ℤ) (m : ℕ) : ℚ[X] :=
  1 + ∑ n ∈ range m, C (2*(catalan n : ℚ)) * majorU d c^(n+1)
private theorem actual_int_size (d : ℕ) (c a : ℤ) :
    actualJetSize d c (a : IntegralJetRing d c) = |(a : ℚ)| := by
  change actualJetSize d c ⟨C a,0⟩ = _
  rw [actualJetSize_pair, polynomialJetSize_C, polynomialJetSize_zero, mul_zero, add_zero]
private theorem actualC_major (d : ℕ) (c a : ℤ) (b : ℚ)
    (h : |(a:ℚ)| ≤ b) :
    JetMajorizes (actualJetSize d c) (C (a : IntegralJetRing d c)) (C b) := by
  intro k
  by_cases hk : k=0
  · subst k
    rw [coeff_C_zero, coeff_C_zero, actual_int_size]
    exact h
  · rw [coeff_C_of_ne_zero hk, coeff_C_of_ne_zero hk, actualJetSize_zero]
theorem actualCatalanQ_majorized (d : ℕ) (c : ℤ) (m : ℕ)
    (hU : JetMajorizes (actualJetSize d c) (actualU d c) (majorU d c)) :
    JetMajorizes (actualJetSize d c) (actualCatalanQ d c m) (majorCatalanQ d c m) := by
  unfold actualCatalanQ majorCatalanQ
  apply actualJet_add_major d c
  · have h := actualC_major d c 1 1 (by norm_num)
    simpa only [Int.cast_one, map_one] using h
  · generalize range m = s
    induction s using Finset.induction_on with
    | empty =>
      intro k
      simp only [sum_empty, coeff_zero]; exact (actualJetSize_zero d c).le
    | insert n s hn ih =>
      rw [sum_insert hn,sum_insert hn]
      apply actualJet_add_major d c _ ih
      have hC : JetMajorizes (actualJetSize d c)
          (C ((2 * (-1)^n * (catalan n : ℤ) : ℤ) : IntegralJetRing d c))
          (C (2*(catalan n : ℚ))) := by
        apply actualC_major
        simp [abs_mul, abs_pow]
      exact reduced_curve_jetMajorizes_mul d c hC (actualJet_pow_major d c hU (n+1))
theorem actualCatalanQ_size_of_radius (d : ℕ) (c : ℤ) (m k : ℕ)
    (hmajor : JetMajorizes (actualJetSize d c) (actualU d c) (majorU d c))
    (ρ : ℚ) (hρ : 0 < ρ) (hU : 0 ≤ (majorU d c).eval ρ)
    (hU' : (majorU d c).eval ρ ≤ 1/8) :
    actualJetSize d c ((actualCatalanQ d c m).coeff k) ≤ (3/2)*ρ⁻¹^k := by
  apply coefficient_height_from_majorant _
    (quadraticJetSize_nonneg _ _ _ polynomialJetSize_nonneg (by positivity))
    (actualCatalanQ_majorized d c m hmajor) ρ (3/2) hρ (by norm_num) _ k
  rw [majorCatalanQ, ← Polynomial.coe_evalRingHom, map_add, map_one, map_sum]
  simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow]
  simpa only [mul_sum, mul_assoc] using catalan_root_truncation_bound m
    ((majorU d c).eval ρ) hU hU'
end DotFaltAuxiliarySection
end

-- FaltFixedRadius
section
open Polynomial Finset
open scoped BigOperators
namespace DotFaltAuxiliarySection
noncomputable def fixedJetRadius (d : ℕ) (c : ℤ) : ℚ :=
  1/(16*(1+|(c:ℚ)|)*(d+1))
theorem fixedJetRadius_pos (d : ℕ) (c : ℤ) : 0 < fixedJetRadius d c := by
  unfold fixedJetRadius
  positivity
theorem inverse_bernoulli (r : ℚ) (hr : 0 ≤ r) (n : ℕ) :
    (1-(n:ℚ)*r)*(1+r)^n ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = ((1-(n:ℚ)*r)-((n:ℚ)+1)*r^2)*(1+r)^n := by
        rw [pow_succ]
        push_cast
        ring
      _ ≤ (1-(n:ℚ)*r)*(1+r)^n :=
        mul_le_mul_of_nonneg_right (by
          have h := mul_nonneg (show 0 ≤ (n:ℚ)+1 by positivity) (sq_nonneg r)
          linarith) (by positivity)
      _ ≤ 1 := ih
theorem actualB_eval_at_fixed_radius (d : ℕ) (c : ℤ) :
    (majorB c).eval (fixedJetRadius d c) = 1+1/(4*((d:ℚ)+1)) := by
  have hl : 1+|(c:ℚ)| ≠ 0 := by positivity
  simp [majorB, fixedJetRadius]
  field_simp
  ring
theorem actualB_pow_eval_le (d i : ℕ) (c : ℤ) (hi : i ≤ d) :
    ((majorB c).eval (fixedJetRadius d c))^i ≤ 4/3 := by
  rw [actualB_eval_at_fixed_radius]
  let r : ℚ := 1/(4*((d:ℚ)+1))
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hsmall : (i:ℚ)*r ≤ 1/4 := by
    dsimp [r]
    rw [mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < 4*((d:ℚ)+1))).2
    have hh : (i:ℚ) ≤ (d:ℚ) := by exact_mod_cast hi
    linarith
  have hp : 0 ≤ (1+r)^i := by positivity
  have h := (mul_le_mul_of_nonneg_right
    (show (3/4:ℚ) ≤ 1-(i:ℚ)*r by linarith) hp).trans (inverse_bernoulli r hr i)
  change (1+r)^i ≤ _
  linarith
theorem actualU_scalar_eval_bound (d : ℕ) (c : ℤ) :
    let u := fixedJetRadius d c * (∑ i ∈ range d, ((majorB c).eval (fixedJetRadius d c))^i)
    0 ≤ u ∧ u ≤ 1/12 := by
  have hpos := fixedJetRadius_pos d c
  have hB : 0 ≤ (majorB c).eval (fixedJetRadius d c) := by
    rw [actualB_eval_at_fixed_radius]
    positivity
  constructor
  · exact mul_nonneg hpos.le (sum_nonneg fun i _ => pow_nonneg hB i)
  · calc
      _ ≤ fixedJetRadius d c * ∑ _i ∈ range d, (4/3 : ℚ) := by
        apply mul_le_mul_of_nonneg_left _ hpos.le
        apply sum_le_sum
        intro i hi
        exact actualB_pow_eval_le d i c (mem_range.mp hi).le
      _ ≤ 1/12 := by
        simp only [sum_const, card_range, nsmul_eq_mul, fixedJetRadius]
        have hWeight : (1:ℚ) ≤ 1+|(c:ℚ)| := by linarith [abs_nonneg (c:ℚ)]
        have hd : (0:ℚ) ≤ d := by positivity
        have hh : (d:ℚ)+1 ≤ (1+|(c:ℚ)|)*((d:ℚ)+1) := by
          simpa using mul_le_mul_of_nonneg_right hWeight (by positivity : 0 ≤ (d:ℚ)+1)
        have hden : (0:ℚ) < 16*(1+|(c:ℚ)|)*((d:ℚ)+1) := by positivity
        rw [one_div_mul_eq_div]
        exact (div_le_iff₀ hden).2 (by nlinarith [hh])
theorem fixed_radius_catalan_bound (d m : ℕ) (c : ℤ) :
    let u := fixedJetRadius d c * (∑ i ∈ range d, ((majorB c).eval (fixedJetRadius d c))^i)
    1+2*(∑ i ∈ range m, (catalan i:ℚ)*u^(i+1)) ≤ 3/2 := by
  intro u
  obtain ⟨h₀,h₁⟩ := actualU_scalar_eval_bound d c
  exact catalan_root_truncation_bound m u h₀ (by linarith)
end DotFaltAuxiliarySection
end

-- FaltCatalanFixedRadiusBridge
section
open Polynomial Finset
open scoped BigOperators
namespace DotFaltAuxiliarySection
theorem actualCatalanQ_fixed_radius (d : ℕ) (c : ℤ) (m k : ℕ)
    (hmajor : JetMajorizes (actualJetSize d c) (actualU d c) (majorU d c)) :
    actualJetSize d c ((actualCatalanQ d c m).coeff k) ≤
      (3/2)*(fixedJetRadius d c)⁻¹^k := by
  have he : (majorU d c).eval (fixedJetRadius d c) =
      fixedJetRadius d c * ∑ i ∈ range d, ((majorB c).eval (fixedJetRadius d c))^i := by
    unfold majorU
    rw [eval_mul, eval_X]
    simp only [← Polynomial.coe_evalRingHom, map_sum, map_pow]
  obtain ⟨h₀,h₁⟩ := actualU_scalar_eval_bound d c
  apply actualCatalanQ_size_of_radius d c m k hmajor _ (fixedJetRadius_pos d c)
  · rw [he]
    exact h₀
  · rw [he]
    exact h₁.trans (by norm_num)
end DotFaltAuxiliarySection
end

-- FaltActualUBridge
section
namespace DotFaltAuxiliarySection
open Polynomial Finset
section Abstract
variable {R : Type*} [CommRing R]
variable (S : R → ℚ)
private theorem abstract_major_add
    (ha : ∀ x y, S (x+y) ≤ S x+S y)
    {A B : R[X]} {P Q : ℚ[X]}
    (hA : JetMajorizes S A P) (hB : JetMajorizes S B Q) :
    JetMajorizes S (A+B) (P+Q) := by
  intro n
  rw [coeff_add, coeff_add]
  exact (ha _ _).trans (add_le_add (hA n) (hB n))
private theorem abstract_major_sum (s : Finset ℕ)
    (S0 : S 0 = 0) (ha : ∀ x y, S (x+y) ≤ S x+S y)
    (A : ℕ → R[X]) (P : ℕ → ℚ[X])
    (h : ∀ i ∈ s, JetMajorizes S (A i) (P i)) :
    JetMajorizes S (∑ i ∈ s, A i) (∑ i ∈ s, P i) := by
  induction s using Finset.induction_on with
  | empty => intro n; simp [S0]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact abstract_major_add S ha (h i (mem_insert_self i s))
      (ih (fun j hj => h j (mem_insert_of_mem hj)))
private theorem abstract_major_pow
    (hMul : ∀ {A B : R[X]} {P Q : ℚ[X]}, JetMajorizes S A P →
      JetMajorizes S B Q → JetMajorizes S (A*B) (P*Q))
    (hOne : JetMajorizes S 1 1)
    {A : R[X]} {P : ℚ[X]} (hA : JetMajorizes S A P) (n : ℕ) :
    JetMajorizes S (A^n) (P^n) := by
  induction n with
  | zero => simpa only [pow_zero] using hOne
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact hMul ih hA
private theorem abstract_major_secant
    (S0 : S 0 = 0) (ha : ∀ x y, S (x+y) ≤ S x+S y)
    (hMul : ∀ {A B : R[X]} {P Q : ℚ[X]}, JetMajorizes S A P →
      JetMajorizes S B Q → JetMajorizes S (A*B) (P*Q))
    (hOne : JetMajorizes S 1 1)
    {A B L : R[X]} {P M : ℚ[X]} (hA : JetMajorizes S A P)
    (hB : JetMajorizes S B 1) (hL : JetMajorizes S L M) (d : ℕ) :
    JetMajorizes S (L*secantSum d A B) (M*∑ i ∈ range d, P^i) := by
  apply hMul hL
  unfold secantSum
  rw [geom_sum₂_comm B A d]
  apply abstract_major_sum S _ S0 ha
  intro i _
  have hh := hMul (abstract_major_pow S hMul hOne hA i)
    (abstract_major_pow S hMul hOne hB (d-1-i))
  simpa only [one_pow,mul_one] using hh
end Abstract
private theorem actual_safe_major_mul (d : ℕ) (c : ℤ)
    {A B : (IntegralJetRing d c)[X]} {P Q : ℚ[X]}
    (hA : JetMajorizes (actualJetSize d c) A P)
    (hB : JetMajorizes (actualJetSize d c) B Q) :
    JetMajorizes (actualJetSize d c) (A*B) (P*Q) :=
  reduced_curve_jetMajorizes_mul d c hA hB
private theorem actual_one_size (d : ℕ) (c : ℤ) :
    actualJetSize d c (1 : IntegralJetRing d c) = 1 := by
  change actualJetSize d c ⟨C 1,0⟩ = _
  rw [actualJetSize_pair, polynomialJetSize_C, polynomialJetSize_zero]
  simp
private theorem actual_one_major (d : ℕ) (c : ℤ) :
    JetMajorizes (actualJetSize d c) 1 1 := by
  intro k
  by_cases hk : k=0
  · subst k; simp [actual_one_size]
  · simp [coeff_one, hk, actualJetSize_zero]
private theorem actual_constX_major (d : ℕ) (c : ℤ) :
    JetMajorizes (actualJetSize d c) (C (actualX d c)) 1 := by
  intro k
  by_cases hk : k=0
  · subst k
    simp only [coeff_C_zero, coeff_one, ite_true, actualX, actualJetSize_pair,
      polynomialJetSize_zero,mul_zero,add_zero]
    simpa using (polynomialJetSize_X_pow 1).le
  · simp [coeff_C_of_ne_zero hk, coeff_one, hk,actualJetSize_zero]
private theorem actual_parameter_major (d : ℕ) (c : ℤ) :
    JetMajorizes (actualJetSize d c) X X := by
  intro k
  by_cases hk : k=1
  · subst k; simp [coeff_X, actual_one_size]
  · simp [coeff_X, Ne.symm hk, actualJetSize_zero]
theorem actualU_majorized_isolated (d : ℕ) (c : ℤ) :
    JetMajorizes (actualJetSize d c) (actualU d c) (majorU d c) := by
  unfold actualU majorU
  exact abstract_major_secant (actualJetSize d c) (actualJetSize_zero d c)
    (actualJetSize_add d c) (fun hA hB => actual_safe_major_mul d c hA hB)
    (actual_one_major d c) (actualB_majorized d c) (actual_constX_major d c)
    (actual_parameter_major d c) d
theorem actualCatalanQ_fixed_radius_unconditional (d : ℕ) (c : ℤ) (m k : ℕ) :
    actualJetSize d c ((actualCatalanQ d c m).coeff k) ≤
      (3/2)*(fixedJetRadius d c)⁻¹^k :=
  actualCatalanQ_fixed_radius d c m k (actualU_majorized_isolated d c)
theorem actualCatalanQ_sq_of_vanishing (d : ℕ) (c : ℤ) (m : ℕ) :
    (X : (IntegralJetRing d c)[X])^(m+1) ∣
      actualCatalanQ d c m ^ 2 - (1+4*actualU d c) := by
  have hu : (X : (IntegralJetRing d c)[X]) ∣ actualU d c :=
    dvd_mul_right _ _
  have hh := signedCatalanRoot_actual_substitution (actualU d c) (m+1) hu
  rw [signedCatalanRoot_trunc_comp_sum] at hh
  simpa only [actualCatalanQ, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_natCast] using hh
end DotFaltAuxiliarySection
end

-- FaltActualJetColumnHeight
section
namespace DotFaltAuxiliarySection
open Polynomial Finset
private theorem column_major_mul (d : ℕ) (c : ℤ)
    {A B : (IntegralJetRing d c)[X]} {P Q : ℚ[X]}
    (hA : JetMajorizes (actualJetSize d c) A P)
    (hB : JetMajorizes (actualJetSize d c) B Q) :
    JetMajorizes (actualJetSize d c) (A*B) (P*Q) :=
  reduced_curve_jetMajorizes_mul d c hA hB
private theorem column_const_major (d : ℕ) (c : ℤ) (z : IntegralJetRing d c)
    (a : ℚ) (h : actualJetSize d c z ≤ a) :
    JetMajorizes (actualJetSize d c) (C z) (C a) := by
  intro k
  by_cases hk : k = 0
  · subst k; simpa only [coeff_C_zero] using h
  · rw [coeff_C_of_ne_zero hk, coeff_C_of_ne_zero hk, actualJetSize_zero]
private theorem column_major_pow (d : ℕ) (c : ℤ)
    {A : (IntegralJetRing d c)[X]} {P : ℚ[X]}
    (hA : JetMajorizes (actualJetSize d c) A P) (n : ℕ) :
    JetMajorizes (actualJetSize d c) (A^n) (P^n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    have h : actualJetSize d c (1 : IntegralJetRing d c) ≤ 1 := by
      change actualJetSize d c ⟨C 1,0⟩ ≤ _
      rw [actualJetSize_pair, polynomialJetSize_C, polynomialJetSize_zero]
      simp
    simpa only [map_one] using column_const_major d c 1 1 h
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact column_major_mul d c ih hA
private theorem column_x_pow_size (d : ℕ) (c : ℤ) (i : ℕ) :
    actualJetSize d c (actualX d c^i) = 1 := by
  have h : actualX d c^i = (⟨X^i,0⟩ : IntegralJetRing d c) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ, ih]
      ext1 <;> simp only [actualX, pow_succ, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
  rw [h, actualJetSize_pair, polynomialJetSize_X_pow, polynomialJetSize_zero, mul_zero, add_zero]
private theorem column_y_size (d : ℕ) (c : ℤ) :
    actualJetSize d c (actualY d c) = 1+|(c:ℚ)| := by
  change actualJetSize d c ⟨0, C 1⟩ = _
  rw [actualJetSize_pair, polynomialJetSize_zero, polynomialJetSize_C]
  simp
private theorem column_neg_y_size (d : ℕ) (c : ℤ) :
    actualJetSize d c (-actualY d c) = 1+|(c:ℚ)| := by
  have h : -actualY d c = (⟨0, C (-1)⟩ : IntegralJetRing d c) := by
    ext1 <;> simp [actualY, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, map_neg]
  rw [h]
  rw [actualJetSize_pair, polynomialJetSize_zero, polynomialJetSize_C]
  simp
noncomputable def actualJetColumn (d : ℕ) (c : ℤ) (m i j e f : ℕ) :
    (IntegralJetRing d c)[X] :=
  C (actualX d c^i) * (C (actualY d c))^e *
    (actualB d c)^j * (C (-actualY d c) * actualCatalanQ d c m)^f
noncomputable def majorJetColumn (d : ℕ) (c : ℤ) (m j e f : ℕ) : ℚ[X] :=
  (C (1+|(c:ℚ)|))^e * (majorB c)^j *
    (C (1+|(c:ℚ)|) * majorCatalanQ d c m)^f
theorem actualJetColumn_majorized (d : ℕ) (c : ℤ) (m i j e f : ℕ) :
    JetMajorizes (actualJetSize d c) (actualJetColumn d c m i j e f)
      (majorJetColumn d c m j e f) := by
  have hX := column_const_major d c (actualX d c^i) 1 (column_x_pow_size d c i).le
  have hY := column_const_major d c (actualY d c) (1+|(c:ℚ)|) (column_y_size d c).le
  have hnY := column_const_major d c (-actualY d c) (1+|(c:ℚ)|) (column_neg_y_size d c).le
  have hQ := actualCatalanQ_majorized d c m (actualU_majorized_isolated d c)
  have h₁ := column_major_mul d c hX (column_major_pow d c hY e)
  have h₂ := column_major_mul d c h₁ (column_major_pow d c (actualB_majorized d c) j)
  have h₃ := column_major_mul d c h₂
    (column_major_pow d c (column_major_mul d c hnY hQ) f)
  simpa only [actualJetColumn, majorJetColumn, map_one, one_mul] using h₃
private theorem majorCatalanQ_eval_fixed (d : ℕ) (c : ℤ) (m : ℕ) :
    (majorCatalanQ d c m).eval (fixedJetRadius d c) ≤ 3/2 := by
  have he : (majorU d c).eval (fixedJetRadius d c) =
      fixedJetRadius d c * ∑ i ∈ range d, ((majorB c).eval (fixedJetRadius d c))^i := by
    unfold majorU
    rw [eval_mul, eval_X]
    simp only [← Polynomial.coe_evalRingHom, map_sum, map_pow]
  rw [majorCatalanQ, ← Polynomial.coe_evalRingHom, map_add, map_one, map_sum]
  simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow, he]
  simpa only [mul_sum, mul_assoc] using fixed_radius_catalan_bound d m c
theorem actualJetColumn_fixed_height (d : ℕ) (c : ℤ) (m i j e f k : ℕ) :
    actualJetSize d c ((actualJetColumn d c m i j e f).coeff k) ≤
      ((1+|(c:ℚ)|)^e * ((majorB c).eval (fixedJetRadius d c))^j *
        ((1+|(c:ℚ)|)*(3/2))^f) * (fixedJetRadius d c)⁻¹^k := by
  apply coefficient_height_from_majorant _
    (quadraticJetSize_nonneg _ _ _ polynomialJetSize_nonneg (by positivity))
    (actualJetColumn_majorized d c m i j e f) _ _ (fixedJetRadius_pos d c)
  · rw [actualB_eval_at_fixed_radius]; positivity
  · have hQ : 0 ≤ (majorCatalanQ d c m).eval (fixedJetRadius d c) := by
      rw [majorCatalanQ, ← Polynomial.coe_evalRingHom, map_add, map_one, map_sum]
      simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_pow]
      have hu : 0 ≤ (majorU d c).eval (fixedJetRadius d c) := by
        unfold majorU
        rw [eval_mul, eval_X]
        simp only [← Polynomial.coe_evalRingHom, map_sum, map_pow]
        have h := (actualU_scalar_eval_bound d c).1
        convert h using 1 <;> simp only [Polynomial.coe_evalRingHom]
      exact add_nonneg (by norm_num) (sum_nonneg fun n _ =>
        mul_nonneg (by positivity) (pow_nonneg hu _))
    have hB : 0 ≤ (majorB c).eval (fixedJetRadius d c) := by
      rw [actualB_eval_at_fixed_radius]; positivity
    simp only [majorJetColumn, eval_mul, eval_pow, eval_C]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (pow_nonneg hB _))
    apply pow_le_pow_left₀ (mul_nonneg (by positivity) hQ)
    exact mul_le_mul_of_nonneg_left (majorCatalanQ_eval_fixed d c m) (by positivity)
private theorem integer_coeff_le_polynomial_size (p : ℤ[X]) (r : ℕ) :
    |(p.coeff r : ℚ)| ≤ polynomialJetSize p := by
  have h := coefficient_le_fixed_radius_majorant (absCoeffMajorant p)
    (fun n => by simp) 1 (polynomialJetSize p) (by norm_num)
    (polynomialJetSize_nonneg p) (by rfl) r
  simpa using h
theorem actualJetColumn_matrix_entries_le_size (d : ℕ) (c : ℤ) (m i j e f k r : ℕ) :
    let z := (actualJetColumn d c m i j e f).coeff k
    |(z.re.coeff r : ℚ)| ≤ actualJetSize d c z ∧
      |(z.im.coeff r : ℚ)| ≤ actualJetSize d c z := by
  intro z
  change |(z.re.coeff r : ℚ)| ≤
    polynomialJetSize z.re + (1+|(c:ℚ)|)*polynomialJetSize z.im ∧
    |(z.im.coeff r : ℚ)| ≤
    polynomialJetSize z.re + (1+|(c:ℚ)|)*polynomialJetSize z.im
  have ha := polynomialJetSize_nonneg z.re
  have hb := polynomialJetSize_nonneg z.im
  have hW : (1:ℚ) ≤ 1+|(c:ℚ)| := by linarith [abs_nonneg (c : ℚ)]
  have hh := mul_le_mul_of_nonneg_right hW hb
  rw [one_mul] at hh
  exact ⟨(integer_coeff_le_polynomial_size z.re r).trans (by linarith),
    (integer_coeff_le_polynomial_size z.im r).trans (by linarith)⟩
end DotFaltAuxiliarySection
end

-- FaltActualIntegralJetBridge
section
namespace DotFaltActualInfinityJet
open DotFaltAuxiliarySection
open Polynomial
variable {F : Type*} [Field F] [CharZero F]
noncomputable def integralAffineEval (d : ℕ) (c : ℤ) (x y : F)
    (h : y^2 = x^d+(c:F)) : IntegralJetRing d c →+* F where
  toFun z := z.re.eval₂ (Int.castRingHom F) x +
    z.im.eval₂ (Int.castRingHom F) x * y
  map_zero' := by simp
  map_one' := by
    change (1 : ℤ[X]).eval₂ (Int.castRingHom F) x +
      (0 : ℤ[X]).eval₂ (Int.castRingHom F) x * y = 1
    simp
  map_add' z w := by
    simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Polynomial.eval₂_add]
    ring
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C, show Int.castRingHom F c = (c:F) from rfl,
      zero_mul, add_zero]
    linear_combination
      -(z.im.eval₂ (Int.castRingHom F) x * w.im.eval₂ (Int.castRingHom F) x) * h
@[simp] theorem integralAffineEval_X (d : ℕ) (c : ℤ) (x y : F)
    (h : y^2 = x^d+(c:F)) :
    integralAffineEval d c x y h (actualX d c) = x := by
  change (X : ℤ[X]).eval₂ (Int.castRingHom F) x + (0 : ℤ[X]).eval₂
    (Int.castRingHom F) x * y = x
  simp
@[simp] theorem integralAffineEval_Y (d : ℕ) (c : ℤ) (x y : F)
    (h : y^2 = x^d+(c:F)) :
    integralAffineEval d c x y h (actualY d c) = y := by
  change (0 : ℤ[X]).eval₂ (Int.castRingHom F) x + (1 : ℤ[X]).eval₂
    (Int.castRingHom F) x * y = y
  simp
theorem finiteAffineX_actual_eq (d : ℕ) (c : ℤ) :
    finiteAffineX (actualX d c) (actualY d c) = actualB d c := by
  rw [finiteAffineX, actualB, ← C_mul_X_pow_eq_monomial, pow_one]
theorem finiteAffineY_actual_eq (d m : ℕ) (c : ℤ) :
    finiteAffineY d m (actualX d c) (actualY d c) =
      C (-actualY d c)*actualCatalanQ d c m := by
  rw [finiteAffineY, signedCatalanRoot_trunc_comp_sum, actualCatalanQ,
    finiteAffineArgument, finiteAffineX_actual_eq, actualU]
  simp [Int.cast_mul, Int.cast_pow, neg_mul] <;> ring
theorem actual_integral_rows_imply_vanishing (d m : ℕ) (c : ℤ) (x y : F)
    (h : y^2 = x^d+(c:F))
    {I : Type*} (S : Finset I) (α : I → IntegralJetRing d c)
    (i j k l : I → ℕ)
    (hrows : ∀ n < m,
      (finiteAffineNumerator d m (actualX d c) (actualY d c) S α i j k l).coeff n = 0) :
    PowerSeries.X^m ∣
      (∑ s ∈ S, PowerSeries.C (integralAffineEval d c x y h (α s)) *
        (PowerSeries.C x)^(i s) * (PowerSeries.C y)^(j s) *
        (scaledAffineX x y)^(k s) * (scaledAffineY d x y)^(l s) : PowerSeries F) := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro n hn
  have he := finiteAffineNumerator_coeff_map (integralAffineEval d c x y h)
    d m n (actualX d c) (actualY d c) hn.le S α i j k l
  rw [hrows n hn, map_zero] at he
  simpa only [integralAffineEval_X, integralAffineEval_Y] using he.symm
end DotFaltActualInfinityJet
end

-- FaltActualIntegerJetMatrix
section
namespace DotFaltAuxiliarySection
open Polynomial Finset Matrix
open DotFaltActualInfinityJet
noncomputable def intToRatJet (d : ℕ) (c : ℤ) :
    IntegralJetRing d c →+* RationalJetRing d (c:ℚ) where
  toFun z := ⟨z.re.map (Int.castRingHom ℚ), z.im.map (Int.castRingHom ℚ)⟩
  map_one' := by
    ext1
    · change (1 : ℤ[X]).map (Int.castRingHom ℚ) = 1
      simp
    · change (0 : ℤ[X]).map (Int.castRingHom ℚ) = 0
      simp
  map_zero' := by ext1 <;> simp
  map_add' a b := by ext1 <;> simp
  map_mul' a b := by
    ext1 <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, Polynomial.map_mul]
private theorem intToRatJet_x (d : ℕ) (c : ℤ) :
    intToRatJet d c (actualX d c) = rationalJetX d (c:ℚ) := by
  ext1 <;> simp [intToRatJet, actualX, rationalJetX]
private theorem intToRatJet_y (d : ℕ) (c : ℤ) :
    intToRatJet d c (actualY d c) = rationalJetY d (c:ℚ) := by
  ext1 <;> simp [intToRatJet, actualY, rationalJetY]
private theorem actualJetColumn_eq_finite (d : ℕ) (c : ℤ) (m i j e f : ℕ) :
    actualJetColumn d c m i j e f =
      (C (actualX d c))^i * (C (actualY d c))^e *
        (finiteAffineX (actualX d c) (actualY d c))^j *
        (finiteAffineY d m (actualX d c) (actualY d c))^f := by
  simp only [actualJetColumn, ← finiteAffineX_actual_eq, ← finiteAffineY_actual_eq, map_pow]
theorem actualJetColumn_cast_eq_monomial {I : Type*} (d m : ℕ) (c : ℤ)
    (i e j f : I → ℕ) (s : I) :
    (actualJetColumn d c m (i s) (j s) (e s) (f s)).map (intToRatJet d c) =
      actualJetMonomial d m (c:ℚ) i e j f s := by
  rw [actualJetColumn_eq_finite, actualJetMonomial]
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    finiteAffineX_map, finiteAffineY_map, intToRatJet_x, intToRatJet_y]
variable {I : Type*} [Fintype I]
private theorem degree_sup_single_bound {T : Type*} [Fintype T]
    (p q : T → ℤ[X]) (t : T) :
    max (p t).natDegree (q t).natDegree ≤
      (univ : Finset T).sup (fun t => max (p t).natDegree (q t).natDegree) :=
  Finset.le_sup (f := fun j => max (p j).natDegree (q j).natDegree) (mem_univ t)
noncomputable def integerJetCutoff (d m : ℕ) (c : ℤ) (i e j f : I → ℕ) : ℕ :=
  (univ : Finset (Fin m × I)).sup fun p =>
    let z := (actualJetColumn d c m (i p.2) (j p.2) (e p.2) (f p.2)).coeff p.1
    max z.re.natDegree z.im.natDegree
abbrev IntegerJetRow (m N : ℕ) := Fin m × Bool × Fin (N+1)
noncomputable def integerJetEntry (d m : ℕ) (c : ℤ) (i e j f : I → ℕ)
    (k : ℕ) (odd : Bool) (r : ℕ) (s : I) : ℤ :=
  let z := (actualJetColumn d c m (i s) (j s) (e s) (f s)).coeff k
  if odd then z.im.coeff r else z.re.coeff r
noncomputable def actualIntegerJetMatrix (d m : ℕ) (c : ℤ) (i e j f : I → ℕ) :
    Matrix (IntegerJetRow m (integerJetCutoff d m c i e j f)) I ℤ :=
  fun row s => integerJetEntry d m c i e j f row.1 row.2.1 row.2.2 s
theorem integerJetEntry_zero_outside (d m : ℕ) (c : ℤ) (i e j f : I → ℕ)
    (k : Fin m) (odd : Bool) {r : ℕ}
    (hr : integerJetCutoff d m c i e j f < r) (s : I) :
    integerJetEntry d m c i e j f k odd r s = 0 := by
  let z := (actualJetColumn d c m (i s) (j s) (e s) (f s)).coeff k
  have hb : max z.re.natDegree z.im.natDegree ≤ integerJetCutoff d m c i e j f :=
    degree_sup_single_bound
      (fun p : Fin m × I =>
        ((actualJetColumn d c m (i p.2) (j p.2) (e p.2) (f p.2)).coeff p.1).re)
      (fun p : Fin m × I =>
        ((actualJetColumn d c m (i p.2) (j p.2) (e p.2) (f p.2)).coeff p.1).im)
      (k,s)
  have hd₀ : z.re.natDegree < r := (le_max_left _ _).trans_lt (hb.trans_lt hr)
  have hd₁ : z.im.natDegree < r := (le_max_right _ _).trans_lt (hb.trans_lt hr)
  have h₀ : z.re.coeff r = 0 := coeff_eq_zero_of_natDegree_lt hd₀
  have h₁ : z.im.coeff r = 0 := coeff_eq_zero_of_natDegree_lt hd₁
  change (if odd then z.im.coeff r else z.re.coeff r) = 0
  split <;> assumption
omit [Fintype I] in
theorem integerJetEntry_cast (d m : ℕ) (c : ℤ) (i e j f : I → ℕ)
    (k : ℕ) (odd : Bool) (r : ℕ) (s : I) :
    (integerJetEntry d m c i e j f k odd r s : ℚ) =
      let z := (actualJetMonomial d m (c:ℚ) i e j f s).coeff k
      if odd then z.im.coeff r else z.re.coeff r := by
  rw [← actualJetColumn_cast_eq_monomial, Polynomial.coeff_map]
  cases odd <;> simp [integerJetEntry, intToRatJet]
theorem actualIntegerJetMatrix_height (d m J : ℕ) (c : ℤ) (i e j f : I → ℕ)
    (hj : ∀ s, j s ≤ J) (he : ∀ s, e s ≤ 1) (hf : ∀ s, f s ≤ 1)
    (row : IntegerJetRow m (integerJetCutoff d m c i e j f)) (s : I) :
    |(actualIntegerJetMatrix d m c i e j f row s : ℚ)| ≤
      (1+|(c:ℚ)|) * ((majorB c).eval (fixedJetRadius d c))^J *
        ((1+|(c:ℚ)|)*(3/2)) * (fixedJetRadius d c)⁻¹^m := by
  have hentry := actualJetColumn_matrix_entries_le_size
    d c m (i s) (j s) (e s) (f s) row.1 row.2.2
  have hs : |(actualIntegerJetMatrix d m c i e j f row s : ℚ)| ≤
      actualJetSize d c ((actualJetColumn d c m (i s) (j s) (e s) (f s)).coeff row.1) := by
    cases h : row.2.1
    · simpa [actualIntegerJetMatrix, integerJetEntry, h] using hentry.1
    · simpa [actualIntegerJetMatrix, integerJetEntry, h] using hentry.2
  refine hs.trans ((actualJetColumn_fixed_height d c m (i s) (j s) (e s) (f s) row.1).trans ?_)
  have hW : (1:ℚ) ≤ 1+|(c:ℚ)| := by linarith [abs_nonneg (c:ℚ)]
  have hB : (1:ℚ) ≤ (majorB c).eval (fixedJetRadius d c) := by
    rw [actualB_eval_at_fixed_radius]
    have : (0:ℚ) ≤ 1/(4*((d:ℚ)+1)) := by positivity
    linarith
  have hY : (1:ℚ) ≤ (1+|(c:ℚ)|)*(3/2) := by linarith
  have hR : (1:ℚ) ≤ (fixedJetRadius d c)⁻¹ := by
    unfold fixedJetRadius
    rw [one_div, inv_inv]
    have hd : (1:ℚ) ≤ (d:ℚ)+1 := by linarith [show (0:ℚ) ≤ d by positivity]
    nlinarith [mul_nonneg (sub_nonneg.mpr hW) (sub_nonneg.mpr hd)]
  have hW' : (1+|(c:ℚ)|)^(e s) ≤ 1+|(c:ℚ)| := by
    simpa only [pow_one] using pow_le_pow_right₀ hW (he s)
  have hY' : ((1+|(c:ℚ)|)*(3/2))^(f s) ≤ (1+|(c:ℚ)|)*(3/2) := by
    simpa only [pow_one] using pow_le_pow_right₀ hY (hf s)
  exact mul_le_mul
    (mul_le_mul (mul_le_mul hW' (pow_le_pow_right₀ hB (hj s))
      (pow_nonneg (zero_le_one.trans hB) _) (zero_le_one.trans hW))
      hY' (pow_nonneg (zero_le_one.trans hY) _)
      (mul_nonneg (zero_le_one.trans hW) (pow_nonneg (zero_le_one.trans hB) _)))
    (pow_le_pow_right₀ hR row.1.isLt.le) (pow_nonneg (zero_le_one.trans hR) _)
    (mul_nonneg (mul_nonneg (zero_le_one.trans hW) (pow_nonneg (zero_le_one.trans hB) _))
      (zero_le_one.trans hY))
theorem integerJetEntry_sum_eq_row_coeff (d m : ℕ) (c : ℤ)
    (i e j f : I → ℕ) (k : ℕ) (odd : Bool) (r : ℕ) (w : I →₀ ℚ) :
    (∑ s ∈ w.support, w s * (integerJetEntry d m c i e j f k odd r s : ℚ)) =
      let z := actualJetRow d m (c:ℚ) i e j f k w
      if odd then z.2.coeff r else z.1.coeff r := by
  classical
  rw [show actualJetRow d m (c:ℚ) i e j f k w =
    ∑ s ∈ w.support, w s •
      (((actualJetMonomial d m (c:ℚ) i e j f s).coeff k).re,
       ((actualJetMonomial d m (c:ℚ) i e j f s).coeff k).im) by rfl]
  simp_rw [integerJetEntry_cast]
  cases odd <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · rw [show (∑ s ∈ w.support, w s •
        (((actualJetMonomial d m (c:ℚ) i e j f s).coeff k).re,
         ((actualJetMonomial d m (c:ℚ) i e j f s).coeff k).im)).1 =
        ∑ s ∈ w.support, w s • ((actualJetMonomial d m (c:ℚ) i e j f s).coeff k).re by
          exact map_sum (LinearMap.fst ℚ ℚ[X] ℚ[X]) _ _]
    simp [Polynomial.smul_eq_C_mul, coeff_C_mul]
  · rw [show (∑ s ∈ w.support, w s •
        (((actualJetMonomial d m (c:ℚ) i e j f s).coeff k).re,
         ((actualJetMonomial d m (c:ℚ) i e j f s).coeff k).im)).2 =
        ∑ s ∈ w.support, w s • ((actualJetMonomial d m (c:ℚ) i e j f s).coeff k).im by
          exact map_sum (LinearMap.snd ℚ ℚ[X] ℚ[X]) _ _]
    simp [Polynomial.smul_eq_C_mul, coeff_C_mul]
theorem actualIntegerJetMatrix_kernel_iff (d m : ℕ) (c : ℤ)
    (i e j f : I → ℕ) (w : I →₀ ℚ) :
    (∀ row : IntegerJetRow m (integerJetCutoff d m c i e j f),
      ∑ s ∈ w.support, w s * (actualIntegerJetMatrix d m c i e j f row s : ℚ) = 0) ↔
      w ∈ actualLowerKernels d m (c:ℚ) i e j f m := by
  classical
  rw [mem_actualLowerKernels_iff]
  constructor
  · intro h k hk
    apply Prod.ext
    · apply AddMonoidAlgebra.ext
      ext r
      have hh := integerJetEntry_sum_eq_row_coeff d m c i e j f k false r w
      simp only [Bool.false_eq_true, ite_false] at hh
      rw [← hh]
      by_cases hr : r ≤ integerJetCutoff d m c i e j f
      · exact h (⟨k,hk⟩,false,⟨r,Nat.lt_succ_of_le hr⟩)
      · exact sum_eq_zero fun s _ => by
          rw [integerJetEntry_zero_outside d m c i e j f ⟨k,hk⟩ false
            (Nat.lt_of_not_ge hr) s, Int.cast_zero, mul_zero]
    · apply AddMonoidAlgebra.ext
      ext r
      have hh := integerJetEntry_sum_eq_row_coeff d m c i e j f k true r w
      simp only [ite_true] at hh
      rw [← hh]
      by_cases hr : r ≤ integerJetCutoff d m c i e j f
      · exact h (⟨k,hk⟩,true,⟨r,Nat.lt_succ_of_le hr⟩)
      · exact sum_eq_zero fun s _ => by
          rw [integerJetEntry_zero_outside d m c i e j f ⟨k,hk⟩ true
            (Nat.lt_of_not_ge hr) s, Int.cast_zero, mul_zero]
  · intro h row
    change (∑ s ∈ w.support, w s *
      (integerJetEntry d m c i e j f row.1 row.2.1 row.2.2 s : ℚ)) = 0
    rw [integerJetEntry_sum_eq_row_coeff, h row.1 row.1.isLt]
    simp
end DotFaltAuxiliarySection
end

-- FaltSmallSectionMatrix
section
open Matrix
namespace DotFaltAuxiliarySection
theorem small_section_from_integer_matrix {rows cols V : Type*}
    [Fintype rows] [Fintype cols] [AddCommGroup V] [Module ℚ V]
    (A : Matrix rows cols ℤ) (B : (cols → ℚ) →ₗ[ℚ] V)
    (T : V →ₗ[ℚ] (rows → ℚ)) (hB : Function.Injective B)
    (hT : ∀ t : cols → ℤ, ∀ i : rows,
      T (B fun j => (t j : ℚ)) i = ((A *ᵥ t) i : ℚ))
    (hpositive : 0 < Fintype.card rows) (hwide : Fintype.card rows < Fintype.card cols) :
    letI : SeminormedAddCommGroup (Matrix rows cols ℤ) := Matrix.seminormedAddCommGroup
    ∃ (t : cols → ℤ) (sectionValue : V),
      sectionValue = B (fun j => (t j : ℚ)) ∧ sectionValue ≠ 0 ∧ T sectionValue = 0 ∧
        ‖t‖ ≤ (Fintype.card cols * max 1 ‖A‖) ^
          ((Fintype.card rows : ℝ) / (Fintype.card cols - Fintype.card rows)) := by
  letI : SeminormedAddCommGroup (Matrix rows cols ℤ) := Matrix.seminormedAddCommGroup
  obtain ⟨t, ht, hAt, hn⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A hwide hpositive
  let tQ : cols → ℚ := fun j => (t j : ℚ)
  have htQ : tQ ≠ 0 := by
    intro hz
    apply ht
    funext j
    have hj : (t j : ℚ) = 0 := congrFun hz j
    exact_mod_cast hj
  have hBt : B tQ ≠ 0 := by
    intro he
    apply htQ
    apply hB
    simpa using he
  refine ⟨t, B tQ, rfl, hBt, ?_, hn⟩
  funext i
  rw [hT t i, hAt]
  simp
end DotFaltAuxiliarySection
end

-- FaltSectionRowCompression
section
namespace DotFaltAuxiliarySection
open Matrix
open scoped Matrix.Norms.Elementwise
section
variable {rows cols : Type*} [Fintype rows] [Fintype cols]
private noncomputable def rowForm (A : Matrix rows cols ℤ) (i : rows) :
    (cols → ℚ) →ₗ[ℚ] ℚ :=
  (LinearMap.proj i).comp ((A.map (fun z : ℤ => (z : ℚ))).mulVecLin)
noncomputable def equationRank (A : Matrix rows cols ℤ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range (rowForm A)))
omit [Fintype rows] in
private theorem rowForm_integral (A : Matrix rows cols ℤ) (i : rows) (t : cols → ℤ) :
    rowForm A i (fun j => (t j : ℚ)) = ((A *ᵥ t) i : ℚ) := by
  simp [rowForm, Matrix.mulVec_apply_eq_sum]
theorem select_original_integer_rows (A : Matrix rows cols ℤ) :
    ∃ i : Fin (equationRank A) → rows,
      let B : Matrix (Fin (equationRank A)) cols ℤ := fun k j => A (i k) j
      ‖B‖ ≤ ‖A‖ ∧ ∀ t : cols → ℤ, B *ᵥ t = 0 ↔ A *ᵥ t = 0 := by
  classical
  obtain ⟨f,hf,hspan,_⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range (rowForm A))
  choose i hi using hf
  refine ⟨i, ?_⟩
  let B : Matrix (Fin (equationRank A)) cols ℤ := fun k j => A (i k) j
  constructor
  · apply (Matrix.norm_le_iff (norm_nonneg A)).2
    intro k j
    exact Matrix.norm_apply_le_norm A
  · intro t
    constructor
    · intro ht
      let t' : cols → ℚ := fun j => (t j : ℚ)
      have hf0 : ∀ k, f k t' = 0 := by
        intro k
        rw [← hi k, rowForm_integral]
        change ((B *ᵥ t) k : ℚ) = 0
        have hzero : (B *ᵥ t) k = 0 := congrFun ht k
        exact_mod_cast hzero
      have hmem (j : rows) : rowForm A j ∈ Submodule.span ℚ (Set.range f) := by
        rw [hspan]
        exact Submodule.subset_span ⟨j,rfl⟩
      funext j
      have hj : rowForm A j t' = 0 := by
        refine Submodule.span_induction (p := fun q _ => q t' = 0) ?_ ?_ ?_ ?_ (hmem j)
        · rintro q ⟨k,rfl⟩
          exact hf0 k
        · simp
        · intro q r _ _ hq hr
          simp [hq,hr]
        · intro u q _ hq
          simp [hq]
      rw [rowForm_integral] at hj
      exact_mod_cast hj
    · intro ht
      funext k
      change (A *ᵥ t) (i k) = 0
      simp [ht]
omit [Fintype rows] in
theorem equationRank_add_finrank_ker (A : Matrix rows cols ℤ) :
    equationRank A + Module.finrank ℚ
      (LinearMap.ker ((A.map (fun z : ℤ => (z : ℚ))).mulVecLin)) =
      Fintype.card cols := by
  let M := (A.map (fun z : ℤ => (z : ℚ))).mulVecLin
  let W := Submodule.span ℚ (Set.range (rowForm A))
  have heq : W.dualCoannihilator = LinearMap.ker M := by
    ext t
    rw [Submodule.mem_dualCoannihilator, LinearMap.mem_ker]
    constructor
    · intro h
      funext i
      exact h (rowForm A i) (Submodule.subset_span ⟨i,rfl⟩)
    · intro h q hq
      refine Submodule.span_induction (p := fun q _ => q t = 0) ?_ ?_ ?_ ?_ hq
      · rintro z ⟨i,rfl⟩
        exact congrFun h i
      · simp
      · intro u v _ _ hu hv
        simp [hu,hv]
      · intro a v _ hv
        simp [hv]
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq W
  rw [heq, Module.finrank_pi] at h
  simpa [equationRank, W, M] using h
theorem small_vector_from_equation_rank (A : Matrix rows cols ℤ)
    (hpos : 0 < equationRank A) (hwide : equationRank A < Fintype.card cols) :
    ∃ t : cols → ℤ, t ≠ 0 ∧ A *ᵥ t = 0 ∧
      ‖t‖ ≤ (Fintype.card cols * max 1 ‖A‖) ^
        ((equationRank A : ℝ) / (Fintype.card cols - equationRank A)) := by
  obtain ⟨i,h⟩ := select_original_integer_rows A
  let B : Matrix (Fin (equationRank A)) cols ℤ := fun k j => A (i k) j
  have hb : ‖B‖ ≤ ‖A‖ := h.1
  have hp : 0 < Fintype.card (Fin (equationRank A)) := by simpa using hpos
  have hw : Fintype.card (Fin (equationRank A)) < Fintype.card cols := by simpa using hwide
  obtain ⟨t,ht,hBt,hnt⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le B hw hp
  refine ⟨t,ht,(h.2 t).mp hBt,?_⟩
  simp only [Fintype.card_fin] at hnt
  refine hnt.trans (Real.rpow_le_rpow (by positivity) ?_ ?_)
  · gcongr
  · exact div_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hwide.le))
end
end DotFaltAuxiliarySection
end

-- FaltActualMatrixSiegel
section
namespace DotFaltAuxiliarySection
open DotFaltActualInfinityJet Matrix Finset
open scoped Matrix.Norms.Elementwise
variable {I : Type*} [Fintype I]
private theorem actualIntMatrix_apply_eq_supportSum (d m : ℕ) (c : ℤ)
    (i e j f : I → ℕ) (w : I →₀ ℚ)
    (row : IntegerJetRow m (integerJetCutoff d m c i e j f)) :
    ((actualIntegerJetMatrix d m c i e j f).map (fun z : ℤ => (z : ℚ))).mulVecLin
      (Finsupp.linearEquivFunOnFinite ℚ ℚ I w) row =
      ∑ s ∈ w.support, w s * (actualIntegerJetMatrix d m c i e j f row s : ℚ) := by
  classical
  change (∑ s, (actualIntegerJetMatrix d m c i e j f row s : ℚ) * w s) = _
  rw [← Finsupp.sum_fintype w
    (fun s q => (actualIntegerJetMatrix d m c i e j f row s : ℚ) * q)
    (fun _ => mul_zero _)]
  unfold Finsupp.sum
  exact sum_congr rfl fun _ _ => mul_comm _ _
theorem actualIntMatrix_ker_map_eq (d m : ℕ) (c : ℤ) (i e j f : I → ℕ) :
    (actualLowerKernels d m (c:ℚ) i e j f m).map
      (Finsupp.linearEquivFunOnFinite ℚ ℚ I).toLinearMap =
      LinearMap.ker ((actualIntegerJetMatrix d m c i e j f).map
        (fun z : ℤ => (z : ℚ))).mulVecLin := by
  ext z
  rw [Submodule.mem_map, LinearMap.mem_ker]
  constructor
  · rintro ⟨w, hw, rfl⟩
    funext row
    change ((actualIntegerJetMatrix d m c i e j f).map (fun z : ℤ => (z : ℚ))).mulVecLin
      (Finsupp.linearEquivFunOnFinite ℚ ℚ I w) row = 0
    rw [actualIntMatrix_apply_eq_supportSum]
    exact (actualIntegerJetMatrix_kernel_iff d m c i e j f w).mpr hw row
  · intro hz
    let w := (Finsupp.linearEquivFunOnFinite ℚ ℚ I).symm z
    have hw : (Finsupp.linearEquivFunOnFinite ℚ ℚ I) w = z :=
      (Finsupp.linearEquivFunOnFinite ℚ ℚ I).apply_symm_apply z
    refine ⟨w, (actualIntegerJetMatrix_kernel_iff d m c i e j f w).mp ?_, hw⟩
    intro row
    rw [← actualIntMatrix_apply_eq_supportSum, hw, hz]
    rfl
theorem actualIntMatrix_rank_add_lowerKernel (d m : ℕ) (c : ℤ) (i e j f : I → ℕ) :
    equationRank (actualIntegerJetMatrix d m c i e j f) +
      Module.finrank ℚ (actualLowerKernels d m (c:ℚ) i e j f m) =
      Fintype.card I := by
  have h := equationRank_add_finrank_ker (actualIntegerJetMatrix d m c i e j f)
  rw [← actualIntMatrix_ker_map_eq] at h
  have he := (Submodule.equivMapOfInjective
    (Finsupp.linearEquivFunOnFinite ℚ ℚ I).toLinearMap
    (Finsupp.linearEquivFunOnFinite ℚ ℚ I).injective
    (actualLowerKernels d m (c:ℚ) i e j f m)).finrank_eq
  exact (congrArg (equationRank (actualIntegerJetMatrix d m c i e j f)+ ·) he).trans h
private theorem rank_zero_unit_vector {rows : Type*} [Fintype rows]
    (M : Matrix rows I ℤ) (hzero : equationRank M = 0) (hI : 0 < Fintype.card I) :
    ∃ t : I → ℤ, t ≠ 0 ∧ M *ᵥ t = 0 ∧ ‖t‖ ≤ 1 := by
  classical
  haveI : Nonempty I := Fintype.card_pos_iff.mp hI
  let s : I := Classical.choice inferInstance
  let t : I → ℤ := Pi.single s 1
  obtain ⟨r, hr⟩ := select_original_integer_rows M
  have hB : (fun k j => M (r k) j : Matrix (Fin (equationRank M)) I ℤ) *ᵥ t = 0 := by
    funext k
    have hk := k.isLt
    omega
  refine ⟨t, ?_, (hr.2 t).mp hB, ?_⟩
  · intro h
    have hh := congrFun h s
    simp [t] at hh
  · change ‖(Pi.single s (1:ℤ) : I → ℤ)‖ ≤ 1
    rw [Pi.norm_single]
    simp
theorem actualIntMatrix_siegel_of_codimension (d m L : ℕ) (c : ℤ)
    (i e j f : I → ℕ)
    (hbudget : L < Fintype.card I)
    (hcodim : Fintype.card I ≤
      Module.finrank ℚ (actualLowerKernels d m (c:ℚ) i e j f m) + L) :
    let M := actualIntegerJetMatrix d m c i e j f
    equationRank M ≤ L ∧
      ∃ t : I → ℤ, t ≠ 0 ∧ M *ᵥ t = 0 ∧
        ‖t‖ ≤ (Fintype.card I * max 1 ‖M‖) ^
          ((equationRank M : ℝ) / (Fintype.card I - equationRank M)) := by
  intro M
  have ha := actualIntMatrix_rank_add_lowerKernel d m c i e j f
  change equationRank M + _ = _ at ha
  have hr : equationRank M ≤ L := by omega
  refine ⟨hr, ?_⟩
  by_cases hz : equationRank M = 0
  · obtain ⟨t, ht, hM, hn⟩ := rank_zero_unit_vector M hz (by omega)
    refine ⟨t, ht, hM, ?_⟩
    simpa [hz, Real.rpow_zero] using hn
  · exact small_vector_from_equation_rank M (by omega) (hr.trans_lt hbudget)
theorem actual_numerator_matrix_siegel (g A B m L : ℕ) (c : ℤ)
    (hA : 2*g ≤ A+1) (hB : 2*g ≤ B+1) (hbudget : L < (A+1-g)*(B+1-g))
    (hcodim : (A+1-g)*(B+1-g) ≤
      Module.finrank ℚ (actualLowerKernels (2*g+1) m (c:ℚ)
        (fun s : NumeratorColumn g A B => monoXPow s.1)
        (fun s => monoYPow s.1) (fun s => monoXPow s.2) (fun s => monoYPow s.2) m) + L) :
    let I := NumeratorColumn g A B
    let M := actualIntegerJetMatrix (2*g+1) m c
      (fun s : I => monoXPow s.1) (fun s => monoYPow s.1)
      (fun s => monoXPow s.2) (fun s => monoYPow s.2)
    equationRank M ≤ L ∧
      ∃ t : I → ℤ, t ≠ 0 ∧ M *ᵥ t = 0 ∧
        ‖t‖ ≤ ((((A+1-g)*(B+1-g) : ℕ) : ℝ) * max 1 ‖M‖) ^
          ((equationRank M : ℝ) / ((((A+1-g)*(B+1-g) : ℕ) : ℝ) - equationRank M)) := by
  simpa only [numerator_column_count g A B hA hB] using
    actualIntMatrix_siegel_of_codimension (2*g+1) m L c
      (fun s : NumeratorColumn g A B => monoXPow s.1) (fun s => monoYPow s.1)
      (fun s => monoXPow s.2) (fun s => monoYPow s.2)
      (by rw [numerator_column_count g A B hA hB]; exact hbudget)
      (by rw [numerator_column_count g A B hA hB]; exact hcodim)
end DotFaltAuxiliarySection
end

-- FaltActualSmallNumerator
section
open Matrix DotFaltActualInfinityJet
open scoped BigOperators
namespace DotFaltAuxiliarySection
open scoped Matrix.Norms.Elementwise
variable {I : Type*} [Fintype I]
theorem small_actual_integer_vector
    (g A B m : ℕ) (c : ℤ) (hc : c ≠ 0) (hg : 1 ≤ g)
    (hb : 2*g ≤ A+B+1) (i j r s : I → ℕ)
    (hA : ∀ t, 2*i t+(2*g+1)*j t ≤ A)
    (hB : ∀ t, 2*r t+(2*g+1)*s t ≤ B)
    (hbudget : (∑ k ∈ Finset.range m, (A+B+2*(g-1)*k+1-g)) < Fintype.card I) :
    let L := ∑ k ∈ Finset.range m, (A+B+2*(g-1)*k+1-g)
    let M := actualIntegerJetMatrix (2*g+1) m c i j r s
    equationRank M ≤ L ∧
    ∃ t : I → ℤ, t ≠ 0 ∧ M *ᵥ t = 0 ∧
      ‖t‖ ≤ (Fintype.card I * max 1 ‖M‖) ^
        ((equationRank M : ℝ) / (Fintype.card I - equationRank M)) :=
  actualIntMatrix_siegel_of_codimension (2*g+1) m _ c i j r s hbudget
    (actual_int_jet_rank g A B m c hc hg hb i j r s hA hB)
end DotFaltAuxiliarySection
end

-- FaltWeightedSmallNumerator
section
open Matrix DotFaltActualInfinityJet
open scoped BigOperators
namespace DotFaltAuxiliarySection
open scoped Matrix.Norms.Elementwise
def leftXPow {g A B : ℕ} (t : NumeratorColumn g A B) : ℕ := monoXPow t.1
def leftYPow {g A B : ℕ} (t : NumeratorColumn g A B) : ℕ := monoYPow t.1
def rightXPow {g A B : ℕ} (t : NumeratorColumn g A B) : ℕ := monoXPow t.2
def rightYPow {g A B : ℕ} (t : NumeratorColumn g A B) : ℕ := monoYPow t.2
noncomputable def weightedNumeratorMatrix (g A B m : ℕ) (c : ℤ) :=
  actualIntegerJetMatrix (I := NumeratorColumn g A B) (2*g+1) m c
    leftXPow leftYPow rightXPow rightYPow
theorem small_weighted_numerator_vector
    (g d₁ d₂ m : ℕ) (c : ℤ) (hc : c ≠ 0) (hg : 1 ≤ g)
    (hA : 2*g ≤ d₁+m+1) (hB : 2*g ≤ d₂+m+1)
    (hmargin : (0:ℤ) < ((d₁:ℤ)+1-(g:ℤ))*((d₂:ℤ)+1-(g:ℤ))-(g:ℤ)*(m:ℤ)^2) :
    let I := NumeratorColumn g (d₁+m) (d₂+m)
    let M := weightedNumeratorMatrix g (d₁+m) (d₂+m) m c
    ∃ t : I → ℤ, t ≠ 0 ∧ M *ᵥ t = 0 ∧
      ‖t‖ ≤ (Fintype.card I * max 1 ‖M‖) ^
        ((equationRank M : ℝ) / (Fintype.card I - equationRank M)) := by
  intro I M
  have hb : 2*g ≤ d₁+m+(d₂+m)+1 := by omega
  have h := small_actual_integer_vector (I := I) g (d₁+m) (d₂+m) m c hc hg hb
    leftXPow leftYPow rightXPow rightYPow (fun t => mono_weight t.1)
    (fun t => mono_weight t.2) (actual_jet_budget_lt_columns g d₁ d₂ m hg hA hB hmargin)
  exact h.2
end DotFaltAuxiliarySection
end

-- FaltChosenJetParameters
section
open Finset
open scoped BigOperators
namespace DotFaltAuxiliarySection
theorem actual_jet_gap_exact_real (g d₁ d₂ m : ℕ) (hg : 1 ≤ g)
    (hA : 2*g ≤ d₁+m+1) (hB : 2*g ≤ d₂+m+1) :
    (Fintype.card (NumeratorColumn g (d₁+m) (d₂+m)) : ℝ) -
      ((∑ k ∈ range m, (d₁+m+(d₂+m)+2*(g-1)*k+1-g) : ℕ) : ℝ) =
    ((d₁:ℝ)+1-g)*((d₂:ℝ)+1-g)-(g:ℝ)*(m:ℝ)^2 := by
  rw [numerator_column_count g (d₁+m) (d₂+m) hA hB]
  have hs (k : ℕ) :
      ((d₁+m+(d₂+m)+2*(g-1)*k+1-g : ℕ) : ℝ) =
        (d₁:ℝ)+(d₂:ℝ)+2*(m:ℝ)+1-g+(2*(g:ℝ)-2)*(k:ℝ) := by
    push_cast [Nat.cast_sub hg, Nat.cast_sub
      (show g ≤ d₁+m+(d₂+m)+2*(g-1)*k+1 by omega)]
    ring
  rw [Nat.cast_sum, sum_congr rfl (fun k _ => hs k)]
  push_cast [Nat.cast_sub (show g ≤ d₁+m+1 by omega), Nat.cast_sub (show g ≤ d₂+m+1 by omega)]
  have hsum (n : ℕ) :
      (∑ k ∈ range n, ((d₁:ℝ)+(d₂:ℝ)+2*(m:ℝ)+1-g+(2*(g:ℝ)-2)*(k:ℝ))) =
        (n:ℝ)*((d₁:ℝ)+(d₂:ℝ)+2*(m:ℝ)+1-g) +
          ((g:ℝ)-1)*(n:ℝ)*((n:ℝ)-1) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
  rw [hsum]
  ring
theorem actual_jet_quantitative_margin (g d₁ d₂ m : ℕ) (hg : 1 ≤ g)
    (hA : 2*g ≤ d₁+m+1) (hB : 2*g ≤ d₂+m+1) (δ : ℝ)
    (h : δ*(Fintype.card (NumeratorColumn g (d₁+m) (d₂+m)):ℝ) ≤
      ((d₁:ℝ)+1-g)*((d₂:ℝ)+1-g)-(g:ℝ)*(m:ℝ)^2) :
    ((∑ k ∈ range m, (d₁+m+(d₂+m)+2*(g-1)*k+1-g) : ℕ) : ℝ) ≤
      (1-δ)*(Fintype.card (NumeratorColumn g (d₁+m) (d₂+m)):ℝ) := by
  have hgap := actual_jet_gap_exact_real g d₁ d₂ m hg hA hB
  nlinarith
def chosenJetFirst (g u q n : ℕ) : ℕ := g*u^2*q*n+(g-1)
def chosenJetSecond (g v q n : ℕ) : ℕ := v^2*q*n+(g-1)
def chosenJetMultiplicity (u v t n : ℕ) : ℕ := t*u*v*n
noncomputable def chosenJetDelta (g u v q t : ℕ) : ℝ :=
  ((g:ℝ)*(u:ℝ)^2*(v:ℝ)^2*((q:ℝ)^2-(t:ℝ)^2)) /
    (((g:ℝ)*(u:ℝ)^2*q+(t:ℝ)*u*v)*((v:ℝ)^2*q+(t:ℝ)*u*v))
theorem chosenJetDelta_pos (g u v q t : ℕ) (hg : 0 < g)
    (hu : 0 < u) (hv : 0 < v) (ht : t < q) :
    0 < chosenJetDelta g u v q t := by
  have hqr : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have htr : (t:ℝ) < q := by exact_mod_cast ht
  have hf : 0 < (q:ℝ)+(t:ℝ) := by positivity
  have hp := mul_pos (sub_pos.mpr htr) hf
  have hsq : (t:ℝ)^2 < (q:ℝ)^2 := by nlinarith
  have hgr : (0:ℝ) < g := by exact_mod_cast hg
  have hur : (0:ℝ) < u := by exact_mod_cast hu
  have hvr : (0:ℝ) < v := by exact_mod_cast hv
  unfold chosenJetDelta
  exact div_pos (by positivity) (by positivity)
private theorem chosenJet_width (g u v q t n : ℕ) (hg : 1 ≤ g)
    (hu : 1 ≤ u) (hv : 1 ≤ v) (hq : 1 ≤ q) (hn : g ≤ n) :
    2*g ≤ chosenJetFirst g u q n + chosenJetMultiplicity u v t n + 1 ∧
    2*g ≤ chosenJetSecond g v q n + chosenJetMultiplicity u v t n + 1 := by
  have hg' : 0 < g := by omega
  have hu' : 0 < u := by omega
  have hv' : 0 < v := by omega
  have hq' : 0 < q := by omega
  have hgu : 0 < g*u^2*q := by positivity
  have hvq : 0 < v^2*q := by positivity
  have h₁ : n ≤ g*u^2*q*n := Nat.le_mul_of_pos_left n hgu
  have h₂ : n ≤ v^2*q*n := Nat.le_mul_of_pos_left n hvq
  unfold chosenJetFirst chosenJetSecond
  omega
theorem chosenJet_exact_relative_multiplicity (g u v q t n : ℕ) (hg : 1 ≤ g) :
    (g:ℝ)*(q:ℝ)^2*(chosenJetMultiplicity u v t n : ℝ)^2 =
      (t:ℝ)^2 * ((chosenJetFirst g u q n : ℝ)+1-g) *
        ((chosenJetSecond g v q n : ℝ)+1-g) := by
  unfold chosenJetFirst chosenJetSecond chosenJetMultiplicity
  push_cast [Nat.cast_sub hg]
  ring
theorem chosenJet_quantitative_margin (g u v q t n : ℕ)
    (hg : 1 ≤ g) (hu : 1 ≤ u) (hv : 1 ≤ v) (ht : t < q) (hn : g ≤ n) :
    let d₁ := chosenJetFirst g u q n
    let d₂ := chosenJetSecond g v q n
    let m := chosenJetMultiplicity u v t n
    let δ := chosenJetDelta g u v q t
    0 < δ ∧
      ((∑ k ∈ range m, (d₁+m+(d₂+m)+2*(g-1)*k+1-g) : ℕ) : ℝ) ≤
        (1-δ)*(Fintype.card (NumeratorColumn g (d₁+m) (d₂+m)):ℝ) := by
  intro d₁ d₂ m δ
  have hq : 1 ≤ q := by omega
  have hδ : 0 < δ := chosenJetDelta_pos g u v q t hg hu hv ht
  obtain ⟨hA,hB⟩ := chosenJet_width g u v q t n hg hu hv hq hn
  refine ⟨hδ, actual_jet_quantitative_margin g d₁ d₂ m hg hA hB δ ?_⟩
  rw [numerator_column_count g (d₁+m) (d₂+m) hA hB]
  have hA' : g ≤ d₁+m+1 := by omega
  have hB' : g ≤ d₂+m+1 := by omega
  let D : ℝ := ((g:ℝ)*(u:ℝ)^2*q+(t:ℝ)*u*v) * ((v:ℝ)^2*q+(t:ℝ)*u*v)
  have hD : 0 < D := by
    have hg' : (0:ℝ) < g := by exact_mod_cast hg
    have hu' : (0:ℝ) < u := by exact_mod_cast hu
    have hv' : (0:ℝ) < v := by exact_mod_cast hv
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    dsimp [D]
    positivity
  push_cast [Nat.cast_sub hA', Nat.cast_sub hB']
  dsimp [δ, d₁, d₂, m, chosenJetDelta, chosenJetFirst, chosenJetSecond,
    chosenJetMultiplicity]
  push_cast [Nat.cast_sub hg]
  change ((g:ℝ)*(u:ℝ)^2*(v:ℝ)^2*((q:ℝ)^2-(t:ℝ)^2))/D * _ ≤ _
  apply le_of_eq
  field_simp [hD.ne']
  dsimp [D]
  ring
theorem unbalanced_gap_lower
    (D E m d₁ g η δ : ℝ) (hD : 0 < D) (hm : 0 < m)
    (hDm : m ≤ D) (hEm : 0 ≤ E ∧ E ≤ m) (hd : D ≤ d₁)
    (hg : 1 ≤ g) (hη : 0 < η) (hδ : 0 < δ)
    (hgap : η*(D*E) ≤ D*E-g*m^2)
    (hroot : g*m^2 ≤ D*E)
    (hδeq : δ*((D+m)*(E+m)) = D*E-g*m^2) :
    (η/4)*m ≤ δ*d₁ := by
  have hz : (D+m)*(E+m) ≤ 4*D*m := by
    have h := mul_le_mul (show D+m ≤ 2*D by linarith)
      (show E+m ≤ 2*m by linarith) (by linarith [hEm.1]) (by positivity : 0 ≤ 2*D)
    nlinarith
  have h1 : η*(D*E) ≤ δ*(4*D*m) := by
    calc
      _ ≤ D*E-g*m^2 := hgap
      _ = δ*((D+m)*(E+m)) := hδeq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hz hδ.le
  have h2 : η*E ≤ 4*δ*m := by
    apply le_of_mul_le_mul_left _ hD
    nlinarith
  have h3 := mul_le_mul_of_nonneg_right h2 hD.le
  have h4 := mul_le_mul_of_nonneg_left hroot hη.le
  have h5 : (η*g)*m ≤ 4*δ*D := by
    apply le_of_mul_le_mul_right _ hm
    nlinarith
  have h6 := mul_le_mul_of_nonneg_right hg hη.le
  have h7 := mul_le_mul_of_nonneg_right h6 hm.le
  have h8 := mul_le_mul_of_nonneg_left hd hδ.le
  nlinarith
end DotFaltAuxiliarySection
end
