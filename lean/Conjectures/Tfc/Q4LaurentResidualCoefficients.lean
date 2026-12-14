import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Topology.Algebra.Polynomial

noncomputable section
namespace Q4Laurent
open AddMonoidAlgebra Real
abbrev R := AddMonoidAlgebra ℚ ℤ
def rev : R ≃+* R := AddMonoidAlgebra.mapDomainRingEquiv ℚ (AddEquiv.neg ℤ)
def E (p : R) (t : ℝ) : ℝ := p.coeff.sum (fun j c => (c : ℝ) * cos ((j : ℝ) * t))

@[simp] theorem E_zero (t : ℝ) : E 0 t = 0 := by simp [E]
@[simp] theorem E_single (j : ℤ) (r : ℚ) (t : ℝ) :
    E (single j r) t = r * cos ((j : ℝ) * t) := by
  simp [E, coeff_single, Finsupp.sum_single_index]
theorem E_add (p q : R) (t : ℝ) : E (p + q) t = E p t + E q t := by
  simp only [E, coeff_add]
  apply Finsupp.sum_add_index' <;> intros <;> simp [add_mul]
theorem rev_coeff (p : R) (j : ℤ) : (rev p).coeff j = p.coeff (-j) := by
  simp [rev, coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]
@[simp] theorem rev_single (j : ℤ) (r : ℚ) : rev (single j r) = single (-j) r := by
  simp [rev]
theorem E_prod (p q : R) (t : ℝ) :
    E (p * q) t + E (p * rev q) t = 2 * E p t * E q t := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p r hp hr =>
    simp only [add_mul, E_add, mul_add]
    linarith
  | single j a =>
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p r hp hr =>
      simp only [map_add, mul_add, E_add]
      linarith
    | single i b =>
      simp only [rev_single, single_mul_single, E_single, Rat.cast_mul, Int.cast_add,
        Int.cast_neg, add_mul, neg_mul, cos_add, cos_neg, sin_neg]
      ring
theorem E_mul (p q : R) (h : rev q = q) (t : ℝ) : E (p*q) t = E p t * E q t := by
  have a := E_prod p q t
  rw [h] at a
  linarith
theorem E_pow (p : R) (h : rev p = p) (t : ℝ) (n : ℕ) : E (p ^ n) t = (E p t) ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    change E (single 0 1) t = 1
    simp
  | succ n ih => rw [pow_succ, E_mul _ _ h, ih, pow_succ]
theorem E_cont (p : R) : Continuous (E p) := by
  unfold E Finsupp.sum
  fun_prop

theorem int_cos (j : ℤ) : (∫ t in (0 : ℝ)..π, cos (j * t)) =
    if j = 0 then π else 0 := by
  by_cases hj : j = 0
  · simp [hj]
  have h : (j : ℝ) ≠ 0 := by exact_mod_cast hj
  rw [ite_eq_right hj]
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => sin (j * t) / j) (cos (j * x)) x := by
    convert (((hasDerivAt_id' x).const_mul (j : ℝ)).sin.div_const (j : ℝ)) using 1
    simp [h]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((by fun_prop : Continuous (fun t : ℝ => cos (j * t))).intervalIntegrable _ _)]
  simp [Real.sin_int_mul_pi]

theorem ortho (p : R) (n : ℤ) :
    (2 / π) * (∫ t in (0 : ℝ)..π, E p t * cos (n * t)) =
      (p.coeff n : ℝ) + (p.coeff (-n) : ℝ) := by
  have ic (a : R) : IntervalIntegrable (fun t => E a t * cos (n * t))
      MeasureTheory.volume 0 π :=
    ((E_cont a).mul (by fun_prop)).intervalIntegrable _ _
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q h g =>
    simp only [E_add, add_mul, intervalIntegral.integral_add (ic p) (ic q),
      mul_add, h, g, coeff_add, Finsupp.add_apply, Rat.cast_add]
    ring
  | single j a =>
    have eq (t : ℝ) : E (single j a) t * cos (n * t) =
        (a : ℝ) / 2 * (cos (((j - n : ℤ) : ℝ) * t) + cos (((j + n : ℤ) : ℝ) * t)) := by
      rw [E_single, Int.cast_add, Int.cast_sub, sub_mul, add_mul, cos_sub, cos_add]
      ring
    have ii (k : ℤ) : IntervalIntegrable (fun t : ℝ => cos (k * t)) MeasureTheory.volume 0 π :=
      (by fun_prop : Continuous (fun t : ℝ => cos (k * t))).intervalIntegrable _ _
    simp_rw [eq]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (ii _) (ii _),
      int_cos, int_cos]
    simp only [sub_eq_zero, add_eq_zero_iff_eq_neg, coeff_single_apply]
    split_ifs <;> push_cast <;> field_simp [Real.pi_ne_zero] <;> ring

theorem moment (p : R) (hp : rev p = p) (k : ℕ) :
    (2 / π) * (∫ t in (0 : ℝ)..π, E p t *
      (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (cos t) * sin t ^ 2) =
      ((p.coeff (k : ℤ) - p.coeff ((k : ℤ) + 2) : ℚ) : ℝ) := by
  have sy (n : ℤ) : p.coeff (-n) = p.coeff n := by rw [← rev_coeff, hp]
  have eq (t : ℝ) : E p t * (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (cos t) * sin t ^ 2 =
      (1 / 2 : ℝ) * (E p t * cos (((k : ℤ) : ℝ) * t) -
        E p t * cos ((((k : ℤ) + 2 : ℤ) : ℝ) * t)) := by
    rw [pow_two, ← mul_assoc, mul_assoc (E p t), Polynomial.Chebyshev.U_real_cos]
    push_cast
    rw [show (k : ℝ) * t = (k + 1 : ℝ) * t - t by ring,
        show (k + 2 : ℝ) * t = (k + 1 : ℝ) * t + t by ring, cos_add, cos_sub]
    ring
  have ii (n : ℤ) : IntervalIntegrable (fun t => E p t * cos (n * t))
      MeasureTheory.volume 0 π :=
    ((E_cont p).mul (by fun_prop)).intervalIntegrable _ _
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (ii _) (ii _),
    mul_left_comm, mul_sub, ortho, ortho, sy, sy, Rat.cast_sub]
  ring

end Q4Laurent
end

open Q4Laurent Real in
theorem Conjectures.Tfc.Q4LaurentResidualCoefficients : (by
  classical
  exact
    let eval : AddMonoidAlgebra ℚ ℤ → ℝ → ℝ :=
      fun p t => p.coeff.sum (fun j c => (c : ℝ)*Real.cos ((j : ℝ)*t))
    let v : AddMonoidAlgebra ℚ ℤ :=
      AddMonoidAlgebra.single (-1) (1/4) + AddMonoidAlgebra.single 0 (1/2) +
        AddMonoidAlgebra.single 1 (1/4)
    ∀ y : AddMonoidAlgebra ℚ ℤ, (∀ j, y.coeff (-j)=y.coeff j) →
      let W := y+v^4*y^5
      let N := 5*v*y^3
      (∀ θ, eval W θ = eval y θ + ((1+Real.cos θ)/2)^4*(eval y θ)^5 ∧
        eval N θ = 5*((1+Real.cos θ)/2)*(eval y θ)^3) ∧
      ∀ k : ℕ,
        let U := fun θ : ℝ => (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ)
        (2/Real.pi) * (∫ θ in (0:ℝ)..Real.pi,
          (eval N θ - ((k : ℝ)+1)*eval W θ) * U θ*(Real.sin θ)^2) =
          ((N.coeff (k : ℤ) - N.coeff ((k : ℤ)+2) : ℚ) : ℝ) -
          ((k : ℝ)+1)*((W.coeff (k : ℤ) - W.coeff ((k : ℤ)+2) : ℚ) : ℝ)) := by
  classical
  intro eval v y hy W N
  have ry : rev y = y := by
    ext j
    exact (rev_coeff y j).trans (hy j)
  have rv : rev v = v := by
    unfold v
    simp only [map_add, rev_single, neg_neg, neg_zero]
    abel
  have rw' : rev W = W := by simp only [W, map_add, map_mul, map_pow, ry, rv]
  have rn : rev N = N := by simp only [N, map_mul, map_pow, map_ofNat, ry, rv]
  have ev (t : ℝ) : E v t = (1 + cos t) / 2 := by
    unfold v
    rw [E_add, E_add]
    norm_num
    ring
  constructor
  · intro t
    change E W t = E y t + ((1 + cos t) / 2) ^ 4 * E y t ^ 5 ∧
      E N t = 5 * ((1 + cos t) / 2) * E y t ^ 3
    have e5 : E 5 t = 5 := by
      change E (AddMonoidAlgebra.single 0 5) t = 5
      rw [E_single]
      norm_num
    unfold W N
    rw [E_add, E_mul _ _ (by rw [map_pow, ry]), E_mul _ _ (by rw [map_pow, ry]),
      E_mul _ _ rv, E_pow _ ry, E_pow _ ry, E_pow _ rv, ev, e5]
    exact ⟨rfl, rfl⟩
  · intro k U
    have ii (p : R) : IntervalIntegrable (fun t => E p t * U t * sin t ^ 2)
        MeasureTheory.volume 0 π := by
      have uc : Continuous U := by
        exact (Polynomial.continuous _).comp Real.continuous_cos
      exact (((E_cont p).mul uc).mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
    change (2 / π) * (∫ t in (0 : ℝ)..π,
      (E N t - ((k : ℝ) + 1) * E W t) * U t * sin t ^ 2) = _
    have he (t : ℝ) : (E N t - ((k : ℝ) + 1) * E W t) * U t * sin t ^ 2 =
        E N t * U t * sin t ^ 2 - ((k : ℝ) + 1) * (E W t * U t * sin t ^ 2) := by ring
    simp_rw [he]
    rw [intervalIntegral.integral_sub (ii N) ((ii W).const_mul ((k : ℝ) + 1)),
      intervalIntegral.integral_const_mul, mul_sub, mul_left_comm (2 / π) ((k : ℝ) + 1)]
    exact congrArg₂ (· - ·) (moment N rn k) (congrArg (((k : ℝ) + 1) * ·) (moment W rw' k))
