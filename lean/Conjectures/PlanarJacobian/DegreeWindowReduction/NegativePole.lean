import Conjectures.PlanarJacobian.DegreeWindowReduction.AdjacentWeights

namespace DegreeWindow
open Polynomial
variable {k : Type*} [Field k] {x c : k} {f g z w : k[X]}
variable {d n e E : ℕ}

private theorem shift_derivative (x : k) (f : k[X]) (m : ℕ) :
    (X-C x) * derivative ((X-C x)^m*f) =
      (X-C x)^m * (C (m:k)*f + (X-C x)*f.derivative) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_mul, derivative_pow_succ, map_sub, derivative_X, derivative_C,
        pow_succ, Nat.cast_succ]
    ring

variable [CharZero k]

/-- When the right hand side vanishes to order at least the sum of the
    two orders on the left, their logarithmic residues cancel. -/
theorem residue_balance (hf : f ≠ 0) (hg : g ≠ 0) (hz : z ≠ 0)
    (ode : C (d:k)*f*g.derivative - C (n:k)*f.derivative*g = C c*z)
    (ord : f.rootMultiplicity x + g.rootMultiplicity x ≤ z.rootMultiplicity x) :
    d * g.rootMultiplicity x = n * f.rootMultiplicity x := by
  obtain ⟨F,hF,nF⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd f hf x
  obtain ⟨G,hG,nG⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd g hg x
  rw [dvd_iff_isRoot] at nF nG
  obtain ⟨Z,hZ⟩ := (le_rootMultiplicity_iff hz).mp ord
  have scaled : C (d:k)*f*((X-C x)*g.derivative) -
      C (n:k)*((X-C x)*f.derivative)*g = C c*(X-C x)*z := by
    linear_combination (X-C x)*ode
  generalize f.rootMultiplicity x = i at hF hZ ⊢
  generalize g.rootMultiplicity x = j at hG hZ ⊢
  rw [hF,hG,hZ,pow_add,shift_derivative,shift_derivative] at scaled
  have remnant : C (d:k)*F*(C (j:k)*G + (X-C x)*G.derivative) -
      C (n:k)*(C (i:k)*F + (X-C x)*F.derivative)*G = C c*(X-C x)*Z := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero i (X_sub_C_ne_zero x))
      (pow_ne_zero j (X_sub_C_ne_zero x)))
    linear_combination scaled
  have eval := congrArg (Polynomial.eval x) remnant
  simp only [eval_sub, eval_C, eval_mul, eval_add, eval_X, sub_self, zero_mul, mul_zero, add_zero] at eval
  have eq : (d:k)*j = (n:k)*i := by
    apply mul_right_cancel₀ (show F.eval x * G.eval x ≠ 0 from mul_ne_zero nF nG)
    linear_combination eval
  exact_mod_cast eq

theorem negative_pole [IsAlgClosed k]
    (hd : 0 < d) (hf : f ≠ 0) (hg : g ≠ 0) (hz : z ≠ 0)
    (he : n+d+E=e) (par : parallelRow d f e z)
    (ode : C (d:k)*f*g.derivative - C (n:k)*f.derivative*g = C c*z)
    (pole : ¬ z ∣ f*g) :
    ∃ x : k, f.IsRoot x ∧ d ∣ E * f.rootMultiplicity x := by
  classical
  rw [IsAlgClosed.dvd_iff_roots_le_roots hz (mul_ne_zero hf hg), Multiset.le_iff_count] at pole
  push Not at pole
  obtain ⟨x,hx⟩ := pole
  rw [count_roots, count_roots, rootMultiplicity_mul (mul_ne_zero hf hg)] at hx
  have bal := residue_balance hf hg hz ode hx.le
  have scale := par.multiplicity hd hf hz x
  have root : 0 < f.rootMultiplicity x := by
    by_contra! hn
    rw [show f.rootMultiplicity x = 0 by omega, Nat.mul_zero] at scale
    exact (Nat.mul_pos hd (show 0 < z.rootMultiplicity x by omega)).ne' scale
  refine ⟨x, (rootMultiplicity_pos hf).mp root, ?_⟩
  have dvd : d ∣ d*(g.rootMultiplicity x + f.rootMultiplicity x) +
      E * f.rootMultiplicity x := by
    refine ⟨z.rootMultiplicity x, ?_⟩
    rw [scale, ← he, Nat.add_mul, Nat.add_mul, Nat.mul_add, bal]
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr dvd

/-- Clearing the denominator without assuming its quotient is polynomial. -/
theorem negative_quotient (hz : z ≠ 0) (he : n+d+E=e) (par : parallelRow d f e z)
    (ode : C (d:k)*f*g.derivative - C (n:k)*f.derivative*g = C c*z)
    (hw : f*g = z*w) :
    C (d:k)*f*w.derivative + C (E:k)*f.derivative*w = C c*f := by
  subst e
  unfold parallelRow at par
  simp only [Nat.cast_add,map_add] at par
  have rat : C (d:k)*f*((f*g).derivative*z - (f*g)*z.derivative) +
      C (E:k)*f.derivative*(f*g)*z = C c*f*z^2 := by
    rw [derivative_mul]
    linear_combination (f*z)*ode - (f*g)*par
  rw [hw, derivative_mul] at rat
  apply mul_left_cancel₀ (pow_ne_zero 2 hz)
  linear_combination rat

end DegreeWindow
