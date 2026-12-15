import Conjectures.Goldbach.FnsTwistsAtTwo.AdditiveCertificates
import Conjectures.Goldbach.FnsTwistsAtTwo.QuarticSeparation

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux.RadicalBase

open AdditiveCertificates QuarticSeparation
open scoped BigOperators

variable {K : Type*} [Field K]

private def piNumerator (z t : K) : K := t ^ 2 - (2 + 2 * z) * t + 2 * z

private def piDenominator (z t : K) : K := -t ^ 2 + (2 + 3 * z) * t + 1 - z

private theorem alpha_mul_denominator [CharZero K] {z i r t : K}
    (hz : z ^ 2 + z + 1 = 0) (hi : i ^ 2 = -1) (hr : r ^ 2 = z - 1)
    (ht : t * (i - 1) = r - z - z ^ 2 * (i - 1)) :
    (i - 1) * piDenominator z t = piNumerator z t := by
  let A := i - 1
  have hA : A ^ 2 + 2 * A + 2 = 0 := by dsimp [A]; linear_combination hi
  have hr' : z + (t + z ^ 2) * A = r := by dsimp [A]; linear_combination ht
  have hF : (z + (t + z ^ 2) * A) ^ 2 - (z - 1) = 0 := by rw [hr', hr, sub_self]
  have he : 2 * (A * piDenominator z t - piNumerator z t) = 0 := by
    dsimp [piDenominator, piNumerator]
    linear_combination hF - (t + z ^ 2) ^ 2 * hA -
      (-4 * A * t - 2 * A * z ^ 2 + 4 * A * z - 2 * A - 4 * t - 2 * z ^ 2 + 2 * z + 1) * hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by norm_num))

private theorem quartic_relation [CharZero K] {z i r t : K}
    (hz : z ^ 2 + z + 1 = 0) (hi : i ^ 2 = -1) (hr : r ^ 2 = z - 1)
    (ht : t * (i - 1) = r - z - z ^ 2 * (i - 1)) :
    t ^ 4 = 2 * z + (-8 * z - 8) * t + (8 - 4 * z) * t ^ 2 + (4 + 6 * z) * t ^ 3 := by
  have hm := alpha_mul_denominator hz hi hr ht
  let p := piNumerator z t
  let q := piDenominator z t
  have hn : p ^ 2 + 2 * p * q + 2 * q ^ 2 = 0 := by
    have hA : (i - 1) ^ 2 + 2 * (i - 1) + 2 = 0 := by linear_combination hi
    have h : (i - 1) * q = p := hm
    rw [← h]
    linear_combination q ^ 2 * hA
  dsimp [p, q, piNumerator, piDenominator] at hn
  linear_combination hn - 2 * (5 * t ^ 2 - 2 * t + 1) * hz

/-- The quartic generator `π` is built from two quadratic radicals. -/
structure Realization (K : Type*) [Field K] where
  basis : RadicalBasis K
  i : K
  r : K
  i_sq : i ^ 2 = -1
  r_sq : r ^ 2 = basis.z - 1
  pi_mul : basis.pi * (i - 1) = r - basis.z - basis.z ^ 2 * (i - 1)

private theorem exists_quadratic [IsAlgClosed K] (b c : K) : ∃ x : K, x ^ 2 + b * x + c = 0 := by
  let p : Polynomial K := Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c
  have hdeg : p.degree ≠ 0 := by
    have hdeg' : p.degree = 2 := by dsimp [p]; compute_degree <;> norm_num
    rw [hdeg']
    decide
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root p hdeg
  exact ⟨x, by simpa [p, Polynomial.IsRoot] using hx⟩

theorem exists_realization [CharZero K] [IsAlgClosed K] : Nonempty (Realization K) := by
  obtain ⟨z, hz⟩ := exists_quadratic (1 : K) 1
  have hz' : z ^ 2 + z + 1 = 0 := by simpa only [one_mul] using hz
  obtain ⟨theta, htheta⟩ := exists_quadratic (1 : K) z
  have ht : theta ^ 2 = -theta - z := by linear_combination htheta
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (n := 2) (by decide)
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (z - 1) (n := 2) (by decide)
  have hA : i - 1 ≠ 0 := by
    intro he
    rw [sub_eq_zero.mp he] at hi
    norm_num at hi
  let t := (r - z - z ^ 2 * (i - 1)) / (i - 1)
  have hmul : t * (i - 1) = r - z - z ^ 2 * (i - 1) := div_mul_cancel₀ _ hA
  exact ⟨⟨⟨z, theta, t, by linear_combination hz', ht, quartic_relation hz' hi hr hmul⟩,
    i, r, hi, hr, hmul⟩⟩

section Subfield

variable [CharZero K]

noncomputable def radicalField (B : RadicalBasis K) : IntermediateField ℚ K :=
  IntermediateField.adjoin ℚ {B.z, B.theta, B.pi}

theorem z_mem (B : RadicalBasis K) : B.z ∈ radicalField B :=
  IntermediateField.subset_adjoin ℚ _ (by simp)

theorem theta_mem (B : RadicalBasis K) : B.theta ∈ radicalField B :=
  IntermediateField.subset_adjoin ℚ _ (by simp)

theorem pi_mem (B : RadicalBasis K) : B.pi ∈ radicalField B :=
  IntermediateField.subset_adjoin ℚ _ (by simp)

theorem expression_mem (B : RadicalBasis K) (x : Expression) : x.eval B ∈ radicalField B := by
  let F := radicalField B
  have hz (c : ZetaCoeff) : c.eval B.z ∈ F := F.add_mem (F.intCast_mem _) (mul_mem (F.intCast_mem _) (z_mem B))
  have hc (c : Coeff) : c.eval B ∈ F := F.add_mem (hz c.lower) (mul_mem (hz c.upper) (theta_mem B))
  exact add_mem (add_mem (add_mem (hc _) (mul_mem (hc _) (pi_mem B)))
    (mul_mem (hc _) (pow_mem (pi_mem B) _))) (mul_mem (hc _) (pow_mem (pi_mem B) _))

private theorem piNumerator_mem (B : RadicalBasis K) : piNumerator B.z B.pi ∈ radicalField B := by
  have hz := z_mem B
  have ht := pi_mem B
  have h₂ : (2 : K) ∈ radicalField B := (radicalField B).natCast_mem 2
  exact add_mem (sub_mem (pow_mem ht _) (mul_mem (add_mem h₂ (mul_mem h₂ hz)) ht)) (mul_mem h₂ hz)

private theorem piDenominator_mem (B : RadicalBasis K) : piDenominator B.z B.pi ∈ radicalField B := by
  have hz := z_mem B
  have ht := pi_mem B
  have h₂ : (2 : K) ∈ radicalField B := (radicalField B).natCast_mem 2
  have h₃ : (3 : K) ∈ radicalField B := (radicalField B).natCast_mem 3
  exact sub_mem (add_mem (add_mem (neg_mem (pow_mem ht _)) (mul_mem (add_mem h₂ (mul_mem h₃ hz)) ht))
    (one_mem _)) hz

private theorem z_ne_zero (B : RadicalBasis K) : B.z ≠ 0 := by
  intro h
  have hz := B.z_sq
  rw [h] at hz
  norm_num at hz

private theorem z_ne_one (B : RadicalBasis K) : B.z ≠ 1 := by
  intro h
  have hz := B.z_sq
  rw [h] at hz
  norm_num at hz

theorem Realization.i_mem (R : Realization K) : R.i ∈ radicalField R.basis := by
  let B := R.basis
  have hz : B.z ^ 2 + B.z + 1 = 0 := by linear_combination B.z_sq
  have hm := alpha_mul_denominator hz R.i_sq R.r_sq R.pi_mul
  have hn : piDenominator B.z B.pi ≠ 0 := by
    intro hq
    have hp : piNumerator B.z B.pi = 0 := by rw [hq, mul_zero] at hm; exact hm.symm
    have he : B.z * (B.pi - B.z) = 0 := by
      dsimp [piNumerator, piDenominator] at hp hq
      linear_combination hp + hq - hz
    have hpz := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (z_ne_zero B))
    rw [hpz] at hq
    have he' : B.z ^ 2 = 0 := by dsimp [piDenominator] at hq; linear_combination hq - hz
    exact (pow_ne_zero _ (z_ne_zero B)) he'
  have hdiv : R.i - 1 = piNumerator B.z B.pi / piDenominator B.z B.pi :=
    (eq_div_iff hn).mpr hm
  have hp : R.i - 1 ∈ radicalField B := by
    rw [hdiv]
    exact div_mem (piNumerator_mem B) (piDenominator_mem B)
  simpa only [sub_add_cancel] using add_mem hp (one_mem (radicalField B))

theorem Realization.r_mem (R : Realization K) : R.r ∈ radicalField R.basis := by
  let B := R.basis
  have hr : R.r = B.z + (B.pi + B.z ^ 2) * (R.i - 1) := by linear_combination -R.pi_mul
  rw [hr]
  exact add_mem (z_mem B) (mul_mem (add_mem (pi_mem B) (pow_mem (z_mem B) _))
    (sub_mem R.i_mem (one_mem _)))

omit [CharZero K] in
private theorem Realization.sqrt_three_sq (R : Realization K) :
    (R.i * (2 * R.basis.z + 1)) ^ 2 = 3 := by
  rw [mul_pow, R.i_sq]
  linear_combination -4 * R.basis.z_sq

private theorem Realization.sqrt_three_mem (R : Realization K) :
    R.i * (2 * R.basis.z + 1) ∈ radicalField R.basis := by
  have h₂ : (2 : K) ∈ radicalField R.basis := (radicalField R.basis).natCast_mem 2
  exact mul_mem R.i_mem (add_mem (mul_mem h₂ (z_mem R.basis)) (one_mem _))

theorem Realization.root_mem_zero_one (R : Realization K) {x : K} (hx : quartic 0 1 x = 0) :
    x ∈ radicalField R.basis := by
  let z := R.basis.z
  let s := R.i * (2 * z + 1) / R.r
  have hs : s ^ 2 = z ^ 2 - 1 := by
    have hr : R.r ≠ 0 := by
      intro hh
      have hsq := R.r_sq
      rw [hh, zero_pow (by decide : 2 ≠ 0)] at hsq
      exact z_ne_one R.basis (sub_eq_zero.mp hsq.symm)
    dsimp [s]
    rw [div_pow, R.sqrt_three_sq]
    apply (div_eq_iff (pow_ne_zero 2 hr)).mpr
    rw [R.r_sq]
    have hz₃ : z ^ 3 = 1 := by linear_combination (z - 1) * R.basis.z_sq
    linear_combination -hz₃ + R.basis.z_sq
  let M : Resolvent (0 : K) 1 :=
    ⟨1, z, 0, R.r, s, by linear_combination R.basis.z_sq, by norm_num,
      by simpa [z, sub_eq_add_neg, add_comm] using R.r_sq,
      by simpa [sub_eq_add_neg, add_comm] using hs, by simp⟩
  have hs' : s ∈ radicalField R.basis := div_mem R.sqrt_three_mem R.r_mem
  obtain ⟨i, rfl⟩ := (M.quartic_zero_iff x).mp hx
  fin_cases i <;> simp [Resolvent.root, M] <;>
    first | exact add_mem R.r_mem hs' | exact sub_mem (neg_mem R.r_mem) hs' |
      exact sub_mem R.r_mem hs' | exact add_mem (neg_mem R.r_mem) hs'

theorem Realization.root_mem_neg_three_neg_one (R : Realization K) {x : K}
    (hx : quartic (-3) (-1) x = 0) : x ∈ radicalField R.basis := by
  let z := R.basis.z
  let s₀ := R.i * (2 * z + 1)
  let s₁ := R.i * R.r / z
  let s₂ := (-3 : K) / (s₀ * s₁)
  have h₀ : s₀ ^ 2 = 3 := R.sqrt_three_sq
  have hz₃ : z ^ 3 = 1 := by linear_combination (z - 1) * R.basis.z_sq
  have h₁ : s₁ ^ 2 = 1 + 2 * z := by
    dsimp [s₁]
    rw [div_pow, mul_pow, R.i_sq, R.r_sq]
    apply (div_eq_iff (pow_ne_zero _ (z_ne_zero R.basis))).mpr
    linear_combination -2 * hz₃ - R.basis.z_sq
  have hs₀ : s₀ ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at h₀
    norm_num at h₀
  have hs₁ : s₁ ≠ 0 := by
    intro h
    have hprod : (1 + 2 * z) * (1 + 2 * z ^ 2) = 3 := by
      linear_combination 4 * hz₃ + 2 * R.basis.z_sq
    rw [← h₁, h, zero_pow (by decide : 2 ≠ 0), zero_mul] at hprod
    norm_num at hprod
  have h₂ : s₂ ^ 2 = 1 + z ^ 2 * 2 := by
    dsimp [s₂]
    rw [div_pow, mul_pow, h₀, h₁]
    have hh : (3 : K) * (1 + 2 * z) ≠ 0 := by
      rw [← h₁]
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ hs₁)
    apply (div_eq_iff hh).mpr
    linear_combination -12 * hz₃ - 6 * R.basis.z_sq
  let M : Resolvent (-3 : K) (-1) :=
    ⟨2, z, s₀, s₁, s₂, by linear_combination R.basis.z_sq, by norm_num; exact h₀,
      by simpa [mul_comm] using h₁, by simpa using h₂, by
        dsimp [s₂]
        rw [← mul_div_assoc]
        exact mul_div_cancel_left₀ _ (mul_ne_zero hs₀ hs₁)⟩
  have h₀m : s₀ ∈ radicalField R.basis := R.sqrt_three_mem
  have h₁m : s₁ ∈ radicalField R.basis := div_mem (mul_mem R.i_mem R.r_mem) (z_mem R.basis)
  have h₂m : s₂ ∈ radicalField R.basis :=
    div_mem (neg_mem ((radicalField R.basis).natCast_mem 3)) (mul_mem h₀m h₁m)
  obtain ⟨i, rfl⟩ := (M.quartic_zero_iff x).mp hx
  fin_cases i <;> simp [Resolvent.root, M] <;>
    first | exact add_mem (add_mem h₀m h₁m) h₂m | exact sub_mem (sub_mem h₀m h₁m) h₂m |
      exact sub_mem (add_mem (neg_mem h₀m) h₁m) h₂m | exact add_mem (sub_mem (neg_mem h₀m) h₁m) h₂m

end Subfield

section IntegralExpressions

private def coefficient (a b c d : ℤ) : Coeff := ⟨⟨a, b⟩, ⟨c, d⟩⟩

private def combineCoeff (a b : ℤ) (x y : Coeff) : Coeff := coefficient
  (a * x.lower.rational + b * y.lower.rational) (a * x.lower.zeta + b * y.lower.zeta)
  (a * x.upper.rational + b * y.upper.rational) (a * x.upper.zeta + b * y.upper.zeta)

private def combine (a b : ℤ) (x y : Expression) : Expression :=
  ⟨combineCoeff a b x.coeff0 y.coeff0, combineCoeff a b x.coeff1 y.coeff1,
    combineCoeff a b x.coeff2 y.coeff2, combineCoeff a b x.coeff3 y.coeff3⟩

@[simp] private theorem eval_combineCoeff (B : RadicalBasis K) (a b : ℤ) (x y : Coeff) :
    (combineCoeff a b x y).eval B = (a : K) * x.eval B + (b : K) * y.eval B := by
  simp only [combineCoeff, coefficient, Coeff.eval, ZetaCoeff.eval, Int.cast_add, Int.cast_mul]
  ring

@[simp] private theorem eval_combine (B : RadicalBasis K) (a b : ℤ) (x y : Expression) :
    (combine a b x y).eval B = (a : K) * x.eval B + (b : K) * y.eval B := by
  simp only [combine, Expression.eval, eval_combineCoeff]
  ring

private def zetaCoeff (x : Coeff) : Coeff := coefficient
  (-x.lower.zeta) (x.lower.rational - x.lower.zeta)
  (-x.upper.zeta) (x.upper.rational - x.upper.zeta)

@[simp] private theorem eval_zetaCoeff (B : RadicalBasis K) (x : Coeff) :
    (zetaCoeff x).eval B = B.z * x.eval B := by
  simp only [zetaCoeff, coefficient, Coeff.eval, ZetaCoeff.eval, Int.cast_neg, Int.cast_sub]
  linear_combination -((x.lower.zeta : K) + (x.upper.zeta : K) * B.theta) * B.z_sq

private def thetaCoeff (x : Coeff) : Coeff := coefficient x.upper.zeta
  (x.upper.zeta - x.upper.rational) (x.lower.rational - x.upper.rational)
  (x.lower.zeta - x.upper.zeta)

@[simp] private theorem eval_thetaCoeff (B : RadicalBasis K) (x : Coeff) :
    (thetaCoeff x).eval B = B.theta * x.eval B := by
  simp only [thetaCoeff, coefficient, Coeff.eval, ZetaCoeff.eval, Int.cast_sub]
  linear_combination -((x.upper.rational : K) + (x.upper.zeta : K) * B.z) * B.theta_sq +
    (x.upper.zeta : K) * B.z_sq

private def timesZeta (x : Expression) : Expression :=
  ⟨zetaCoeff x.coeff0, zetaCoeff x.coeff1, zetaCoeff x.coeff2, zetaCoeff x.coeff3⟩

private def timesTheta (x : Expression) : Expression :=
  ⟨thetaCoeff x.coeff0, thetaCoeff x.coeff1, thetaCoeff x.coeff2, thetaCoeff x.coeff3⟩

private def timesPi (x : Expression) : Expression :=
  let c := x.coeff3
  let z := zetaCoeff c
  ⟨combineCoeff 2 0 z c, combineCoeff 1 (-8) x.coeff0 (combineCoeff 1 1 z c),
    combineCoeff 1 1 x.coeff1 (combineCoeff 8 (-4) c z),
    combineCoeff 1 1 x.coeff2 (combineCoeff 4 6 c z)⟩

@[simp] private theorem eval_timesZeta (B : RadicalBasis K) (x : Expression) :
    (timesZeta x).eval B = B.z * x.eval B := by
  simp only [timesZeta, Expression.eval, eval_zetaCoeff]
  ring

@[simp] private theorem eval_timesTheta (B : RadicalBasis K) (x : Expression) :
    (timesTheta x).eval B = B.theta * x.eval B := by
  simp only [timesTheta, Expression.eval, eval_thetaCoeff]
  ring

@[simp] private theorem eval_timesPi (B : RadicalBasis K) (x : Expression) :
    (timesPi x).eval B = B.pi * x.eval B := by
  simp only [timesPi, Expression.eval, eval_combineCoeff, eval_zetaCoeff,
    Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, one_mul, zero_mul, add_zero]
  linear_combination -(x.coeff3.eval B) * B.pi_four

private def integerExpression (a : ℤ) : Expression :=
  let z := coefficient 0 0 0 0
  ⟨coefficient a 0 0 0, z, z, z⟩

@[simp] private theorem eval_integerExpression (B : RadicalBasis K) (a : ℤ) :
    (integerExpression a).eval B = (a : K) := by
  simp [integerExpression, coefficient, Expression.eval, Coeff.eval, ZetaCoeff.eval]

variable [CharZero K]

private def expressions (B : RadicalBasis K) : Submodule ℚ K where
  carrier := {x | ∃ c : Expression, ∃ n : ℤ, n ≠ 0 ∧ x = c.eval B / (n : K)}
  zero_mem' := ⟨integerExpression 0, 1, by decide, by simp⟩; add_mem' := by
    rintro _ _ ⟨x, n, hn, rfl⟩ ⟨y, m, hm, rfl⟩
    refine ⟨combine m n x y, n * m, mul_ne_zero hn hm, ?_⟩
    rw [eval_combine, Int.cast_mul]
    have hn' : (n : K) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hm' : (m : K) ≠ 0 := Int.cast_ne_zero.mpr hm
    field_simp
  smul_mem' := by
    rintro q _ ⟨x, n, hn, rfl⟩
    refine ⟨combine q.num 0 x x, (q.den : ℤ) * n, mul_ne_zero (by exact_mod_cast q.den_ne_zero) hn, ?_⟩
    rw [Algebra.smul_def]
    change (q : K) * _ = _
    simp only [Rat.cast_def, Int.cast_mul, Int.cast_natCast,
      eval_combine, Int.cast_zero, zero_mul, add_zero]
    rw [div_mul_div_comm]

private def preservingExpressions (B : RadicalBasis K) : Subalgebra ℚ K where
  carrier := {x | ∀ y ∈ expressions B, x * y ∈ expressions B}
  zero_mem' := fun y _ => by rw [zero_mul]; exact (expressions B).zero_mem
  one_mem' := fun y hy => (by rwa [one_mul]); add_mem' := fun hx hy z hz => by rw [add_mul]; exact (expressions B).add_mem (hx z hz) (hy z hz)
  mul_mem' := fun hx hy z hz => by rw [mul_assoc]; exact hx _ (hy z hz)
  algebraMap_mem' := fun q y hy => by
    rw [← Algebra.smul_def]
    exact (expressions B).smul_mem q hy

private theorem algebra_adjoin_le_expressions (B : RadicalBasis K) :
    (Algebra.adjoin ℚ ({B.z, B.theta, B.pi} : Set K)).toSubmodule ≤ expressions B := by
  have hle : Algebra.adjoin ℚ ({B.z, B.theta, B.pi} : Set K) ≤ preservingExpressions B := by
    apply Algebra.adjoin_le
    intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl <;> rintro y ⟨c, n, hn, rfl⟩
    · exact ⟨timesZeta c, n, hn, by rw [eval_timesZeta, mul_div_assoc]⟩
    · exact ⟨timesTheta c, n, hn, by rw [eval_timesTheta, mul_div_assoc]⟩
    · exact ⟨timesPi c, n, hn, by rw [eval_timesPi, mul_div_assoc]⟩
  intro x hx
  change x ∈ Algebra.adjoin ℚ ({B.z, B.theta, B.pi} : Set K) at hx
  have hp : x ∈ preservingExpressions B := hle hx
  have h₁ : (1 : K) ∈ expressions B := ⟨integerExpression 1, 1, by decide, by simp⟩
  simpa only [mul_one] using hp 1 h₁

end IntegralExpressions

section ValueGroup

variable [CharZero K] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

private def numerators (c : Coeff) : Fin 4 → ℤ :=
  ![c.lower.rational, c.lower.zeta, c.upper.rational, c.upper.zeta]

private theorem coeff_dvd_iff (c : Coeff) (n : ℕ) :
    c.DvdAt n ↔ ∀ i : Fin 4, (2 : ℤ) ^ n ∣ numerators c i := by
  constructor
  · rintro ⟨h₀, h₁, h₂, h₃⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2, h 3⟩

private theorem coeff_eq_zero (c : Coeff) (h : ∀ i : Fin 4, numerators c i = 0) :
    c = coefficient 0 0 0 0 := by
  obtain ⟨⟨x, y⟩, ⟨z, w⟩⟩ := c
  have h₀ : x = 0 := h 0
  have h₁ : y = 0 := h 1
  have h₂ : z = 0 := h 2
  have h₃ : w = 0 := h 3
  simp [coefficient, h₀, h₁, h₂, h₃]

omit [CharZero K] in
private theorem exists_nonzero_numerator (B : RadicalBasis K) (c : Expression) (h : c.eval B ≠ 0) :
    ∃ i j : Fin 4, numerators (c.get i) j ≠ 0 := by
  by_contra! hn
  have h₀ : c.coeff0 = coefficient 0 0 0 0 := coeff_eq_zero _ (hn 0)
  have h₁ : c.coeff1 = coefficient 0 0 0 0 := coeff_eq_zero _ (hn 1)
  have h₂ : c.coeff2 = coefficient 0 0 0 0 := coeff_eq_zero _ (hn 2)
  have h₃ : c.coeff3 = coefficient 0 0 0 0 := coeff_eq_zero _ (hn 3)
  apply h
  simp [Expression.eval, h₀, h₁, h₂, h₃, coefficient, Coeff.eval, ZetaCoeff.eval]

omit [CharZero K] in
private theorem exists_exact_level (B : RadicalBasis K) (c : Expression) (h : c.eval B ≠ 0) :
    ∃ n : ℕ, c.ExactAt n := by
  obtain ⟨i, j, hij⟩ := exists_nonzero_numerator B c h
  have hex : ∃ n, ¬c.DvdAt n := by
    let e := padicValInt 2 (numerators (c.get i) j)
    refine ⟨4 * (e + 1) + i.val, ?_⟩
    intro hn
    have hd := (coeff_dvd_iff _ _).mp (hn i) j
    have hidx : (4 * (e + 1) + i.val + 3 - i.val) / 4 = e + 1 := by omega
    rw [hidx] at hd
    have hd' := (padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) (e + 1) _).mp hd
    exact (Nat.not_succ_le_self e) (hd'.resolve_left hij)
  let n := Nat.find hex
  have hn : ¬c.DvdAt n := Nat.find_spec hex
  have hn₀ : 0 < n := by
    by_contra! hn₀
    apply hn
    rw [le_antisymm hn₀ zero_le]
    intro k
    have hidx : (0 + 3 - k.val) / 4 = 0 := by omega
    rw [hidx, coeff_dvd_iff]
    intro l
    rw [pow_zero]
    exact one_dvd _
  let d := n - 1
  have hd : c.DvdAt d := by
    by_contra he
    exact Nat.find_min hex (show d < n by dsimp [d]; omega) he
  have hdn : d + 1 = n := by dsimp [d]; omega
  have hnext : ¬c.DvdAt (d + 1) := by rw [hdn]; exact hn
  obtain ⟨k, hk⟩ := not_forall.mp hnext
  let k₀ : Fin 4 := ⟨d % 4, Nat.mod_lt _ (by decide)⟩
  have hstable (j : Fin 4) (hj : j ≠ k₀) : (d + 4 - j.val) / 4 = (d + 3 - j.val) / 4 := by
    have hj' : j.val ≠ d % 4 := fun he => hj (Fin.ext he)
    omega
  have hkk₀ : k = k₀ := by
    by_contra hk₀
    apply hk
    rw [show d + 1 + 3 = d + 4 by omega, hstable k hk₀]
    exact hd k
  refine ⟨d, ?_⟩
  change (c.get k₀).DvdAt (d / 4) ∧ ¬(c.get k₀).DvdAt (d / 4 + 1) ∧ _
  have hlevel : (d + 3 - k₀.val) / 4 = d / 4 := by dsimp [k₀]; omega
  have hlevel' : (d + 1 + 3 - k₀.val) / 4 = d / 4 + 1 := by dsimp [k₀]; omega
  refine ⟨hlevel ▸ hd k₀, ?_, ?_⟩
  · subst k
    change ¬(c.get k₀).DvdAt ((d + 1 + 3 - k₀.val) / 4) at hk
    exact hlevel' ▸ hk
  · intro j hj
    rw [hstable j hj]
    exact hd j

private theorem valuation_int_le_one (v : Valuation K Γ₀) (n : ℤ) : v (n : K) ≤ 1 := by
  have h (n : ℕ) : v (n : K) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact v.map_add_le ih v.map_one.le
  cases n with
  | ofNat n =>
    change v ((n : ℤ) : K) ≤ 1
    simpa only [Int.cast_natCast] using h n
  | negSucc n => simpa only [Int.cast_negSucc, v.map_neg, Nat.cast_succ] using h (n + 1)

private theorem valuation_int_exact (v : Valuation K Γ₀) (h₂ : v (2 : K) < 1)
    {n : ℤ} (hn : n ≠ 0) : v (n : K) = v (2 : K) ^ padicValInt 2 n := by
  obtain ⟨m, hm⟩ := padicValInt_dvd (p := 2) n
  have hmod : ¬(2 : ℤ) ∣ m := by
    rintro ⟨r, hr⟩
    have hbad : (2 : ℤ) ^ (padicValInt 2 n + 1) ∣ n := by
      refine ⟨r, hm.trans ?_⟩
      rw [hr, pow_succ, mul_assoc]
      norm_num
    have hbad' := (padicValInt_dvd_iff_of_ne_one (by decide : (2 : ℕ) ≠ 1) _ _).mp hbad
    exact (Nat.not_succ_le_self _) (hbad'.resolve_left hn)
  obtain ⟨r, hr⟩ : ∃ r : ℤ, m = 1 + 2 * r := ⟨m / 2, by omega⟩
  have hmv : v (m : K) = 1 := by
    rw [hr, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat]
    apply v.map_one_add_of_lt
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left (valuation_int_le_one v r) zero_le).trans_lt
      (by rwa [mul_one])
  nth_rw 1 [hm]
  simp only [Int.cast_mul, Int.cast_pow, Nat.cast_ofNat, map_mul, map_pow, hmv, mul_one]
  norm_num

private theorem algebra_adjoin_value {B : RadicalBasis K} {v : Valuation K Γ₀} (hv : Values v B)
    {x : K} (hx : x ∈ Algebra.adjoin ℚ ({B.z, B.theta, B.pi} : Set K)) (hx₀ : x ≠ 0) :
    ∃ k : ℤ, v x = v B.pi ^ k := by
  have h := algebra_adjoin_le_expressions B hx
  obtain ⟨c, n, hn, he⟩ := h
  have hc : c.eval B ≠ 0 := by
    intro hz
    rw [he, hz, zero_div] at hx₀
    exact hx₀ rfl
  obtain ⟨d, hd⟩ := exists_exact_level B c hc
  have h₂ : v (2 : K) < 1 := hv.two.trans_lt
    (by simpa only [pow_zero] using
      pow_lt_pow_right_of_lt_one₀ hv.pi_pos hv.pi_lt_one (by decide : 0 < 4))
  have hnv : v (n : K) = v B.pi ^ (4 * padicValInt 2 n) := by
    rw [valuation_int_exact v h₂ hn, hv.two, ← pow_mul]
  refine ⟨(d : ℤ) - ((4 * padicValInt 2 n : ℕ) : ℤ), ?_⟩
  rw [he, v.map_div, hv.expression_eq hd, hnv, zpow_sub₀ hv.pi_pos.ne']
  simp only [zpow_natCast]

/-- The value group of the radical base field is generated by the value of `π`. -/
theorem radical_field_value {B : RadicalBasis K} {v : Valuation K Γ₀}
    (h₂ : v (2 : K) < 1) {x : K} (hx : x ∈ radicalField B) (hx₀ : x ≠ 0) :
    ∃ k : ℤ, v x = v B.pi ^ k := by
  have hv : Values v B := Values.of_two h₂
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  have hr' : r ≠ 0 := by intro h; rw [h, zero_div] at hx₀; exact hx₀ rfl
  have hs' : s ≠ 0 := by intro h; rw [h, div_zero] at hx₀; exact hx₀ rfl
  obtain ⟨m, hm⟩ := algebra_adjoin_value hv hr hr'
  obtain ⟨n, hn⟩ := algebra_adjoin_value hv hs hs'
  exact ⟨m - n, by rw [v.map_div, hm, hn, zpow_sub₀ hv.pi_pos.ne']⟩

end ValueGroup

end Conjectures.Goldbach.FnsTwistsAtTwoAux.RadicalBase
