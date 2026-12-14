import Conjectures.PlanarJacobian.DegreeWindowReduction.Descent9
import Conjectures.PlanarJacobian.DegreeWindowReduction.FacePower
import Mathlib.Algebra.Polynomial.Bivariate

/-! The top row of the (9,27) chart follows from the reduced defect.
Only its three coefficients adjacent to the right vertex are needed. -/
namespace DegreeWindow
open Polynomial Polynomial.Bivariate
noncomputable section
variable {k : Type*} [Field k]

theorem transposeCoeff9 (f : Polynomial (Polynomial k)) (i j : ℕ) :
    ((swap f).coeff i).coeff j = (f.coeff j).coeff i := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, coeff_add, hp, hq, coeff_add, coeff_add]
  | monomial n a =>
    rw [swap_monomial, coeff_mul_C, coeff_map, coeff_C_mul_X_pow, coeff_monomial_apply]
    split_ifs with h h' <;> simp_all

theorem transposeBound9 {f : Polynomial (Polynomial k)} {n : ℕ}
    (h : ∀ i, (f.coeff i).natDegree ≤ n) : (swap f).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  ext j
  rw [transposeCoeff9, coeff_zero]
  exact coeff_eq_zero_of_natDegree_lt ((h j).trans_lt hi)

theorem transverseBound9 {f : Polynomial (Polynomial k)} {n : ℕ}
    (h : f.natDegree ≤ n) (i : ℕ) : ((swap f).coeff i).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [transposeCoeff9, coeff_eq_zero_of_natDegree_lt (h.trans_lt hj), coeff_zero]

private theorem swapDeriv9 (f : Polynomial (Polynomial k)) :
    swap (dy9 f) = (swap f).derivative := by
  ext i j
  rw [transposeCoeff9, dyCoeff9, coeff_derivative, coeff_derivative,
    mul_add, mul_add, coeff_add, coeff_mul_natCast, mul_one, mul_one, transposeCoeff9]

private theorem swapJac9 (P W : Polynomial (Polynomial k)) :
    jac9 (swap P) (swap W) = -swap (jac9 P W) := by
  have h (f : Polynomial (Polynomial k)) : swap f.derivative = dy9 (swap f) := by
    apply swap.injective
    rw [swap_swap_apply, swapDeriv9, swap_swap_apply]
  rw [jac9, jac9, map_sub, map_mul, map_mul, h P, h W, swapDeriv9, swapDeriv9]
  ring

private theorem topEquationY9 (P W : Polynomial (Polynomial k)) (n : ℕ)
    (hp : P.natDegree ≤ 18) (hw : W.natDegree = n+1) (hn : 14 ≤ n)
    (hj : (jac9 P W).natDegree ≤ 27) :
    ((n+1 : ℕ) : k[X])*W.leadingCoeff*(P.coeff 18).derivative =
      18*W.leadingCoeff.derivative*P.coeff 18 := by
  have hl := coeff_mul_add_eq_of_natDegree_le
    ((natDegree_derivative_le P).trans (show P.natDegree-1 ≤ 17 by omega))
    ((dyDegree9 W).trans hw.le)
  have hr := coeff_mul_add_eq_of_natDegree_le ((dyDegree9 P).trans hp)
    ((natDegree_derivative_le W).trans (show W.natDegree-1 ≤ n by omega))
  have hh := coeff_eq_zero_of_natDegree_lt (hj.trans_lt (show 27 < 18+n by omega))
  rw [show 17+(n+1) = 18+n by omega] at hl
  rw [jac9, coeff_sub, hl, hr, dyCoeff9, dyCoeff9, coeff_derivative, coeff_derivative] at hh
  norm_num at hh
  rw [leadingCoeff, hw, Nat.cast_succ]
  linear_combination -hh

variable [CharZero k]

omit [CharZero k] in
private theorem topEuler9 (f : k[X]) :
    (X*f.derivative).natDegree ≤ f.natDegree ∧
    (X*f.derivative).coeff f.natDegree = f.leadingCoeff*(f.natDegree : k) := by
  have formula (i : ℕ) : (X*f.derivative).coeff i = f.coeff i*(i : k) := by
    cases i with
    | zero => simp
    | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr ?_, formula _⟩
  intro j hj
  rw [formula, coeff_eq_zero_of_natDegree_lt hj, zero_mul]

private theorem balance9 (A B : k[X]) (n : ℕ) (ha : A.natDegree = 6)
    (hb : B ≠ 0) (h : (n : k[X])*B*A.derivative = 18*B.derivative*A) :
    6*n = 18*B.natDegree := by
  have eq : (n : k[X])*(X*A.derivative*B) = 18*(A*(X*B.derivative)) := by
    linear_combination X*h
  have ea := topEuler9 A
  have eb := topEuler9 B
  have htop := congrArg (fun f : k[X] => f.coeff (A.natDegree+B.natDegree)) eq
  rw [coeff_natCast_mul, coeff_ofNat_mul, coeff_mul_add_eq_of_natDegree_le ea.1 le_rfl,
    coeff_mul_add_eq_of_natDegree_le le_rfl eb.1, ea.2, eb.2, coeff_natDegree, coeff_natDegree,
    ha] at htop
  have na : A ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [ha]; decide)
  have hcast : (6 : k)*n = 18*(B.natDegree : k) := by
    apply mul_right_cancel₀ (mul_ne_zero (leadingCoeff_ne_zero.mpr na) (leadingCoeff_ne_zero.mpr hb))
    norm_num at htop
    linear_combination htop
  exact_mod_cast hcast

private theorem solveTop9 [IsAlgClosed k] (A B : k[X])
    (ha : A.natDegree = 6) (hb : B.natDegree = 5)
    (h : 15*B*A.derivative = 18*B.derivative*A) :
    ∃ t : k, (X+C t)*A.derivative = 6*A := by
  have nb : B ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by rw [hb]; decide)
  have hdiv : B ∣ A := by
    apply face_denominator (h := 15) (D := 3) (c := 0) (by decide) nb
    norm_num [map_ofNat]
    exact sub_eq_zero.mpr h
  obtain ⟨L,hL⟩ := hdiv
  have nL : L ≠ 0 := by intro hz; simp [hL,hz] at ha
  have dL : L.natDegree = 1 := by
    rw [hL, natDegree_mul nb nL, hb] at ha
    omega
  have eq : L*A.derivative = 6*L.derivative*A := by
    apply mul_left_cancel₀ (by norm_num : (3 : k[X]) ≠ 0)
    rw [hL, derivative_mul] at h ⊢
    apply mul_left_cancel₀ nb
    linear_combination -L*h
  have lin : L = C (L.coeff 1)*X+C (L.coeff 0) := by
    have he := L.as_sum_range_C_mul_X_pow' (n := 2) (by omega)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one, add_comm] using he
  have h1 : L.coeff 1 ≠ 0 := by
    have ht := leadingCoeff_ne_zero.mpr nL
    rwa [leadingCoeff, dL] at ht
  let t := L.coeff 0 / L.coeff 1
  have hs : C (L.coeff 1)*(X+C t) = L := by
    rw [mul_add, ← map_mul, show L.coeff 1*t = L.coeff 0 from mul_div_cancel₀ _ h1]
    exact lin.symm
  refine ⟨t,?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr h1)
  have der : L.derivative = C (L.coeff 1) := by
    conv_lhs => rw [lin, map_add, derivative_C_mul_X, derivative_C, add_zero]
  rw [← mul_assoc, hs, eq, der]
  ring

private theorem adjacentTop9 (A : k[X]) (t : k) (ha : A.coeff 6 = 1)
    (h : (X+C t)*A.derivative = 6*A) :
    A.coeff 5 = 6*t ∧ A.coeff 4 = 15*t^2 ∧ A.coeff 3 = 20*t^3 := by
  have step (j : ℕ) :
      A.coeff (j+1)*(j+1 : k) + t*(A.coeff (j+2)*(j+2 : k)) = 6*A.coeff (j+1) := by
    have hh := congrArg (fun f : k[X] => f.coeff (j+1)) h
    rw [add_mul, coeff_add, coeff_X_mul, coeff_C_mul, coeff_derivative,
      coeff_derivative, coeff_ofNat_mul, Nat.cast_succ] at hh
    linear_combination hh
  have h5 := step 4
  have h4 := step 3
  have h3 := step 2
  norm_num [ha] at h5 h4 h3
  have e5 : A.coeff 5 = 6*t := by linear_combination -h5
  rw [e5] at h4
  have e4 : A.coeff 4 = 15*t^2 := by
    apply mul_left_cancel₀ (by norm_num : (2 : k) ≠ 0)
    linear_combination -h4
  rw [e4] at h3
  refine ⟨e5,e4,?_⟩
  apply mul_left_cancel₀ (by norm_num : (3 : k) ≠ 0)
  linear_combination -h3

theorem topProfile9 [IsAlgClosed k] (P W : Polynomial (Polynomial k))
    (hp : P.natDegree ≤ 6) (hpY : (swap P).natDegree ≤ 18)
    (h6 : (P.coeff 6).coeff 18 = 1)
    (hw : W.natDegree ≤ 5) (hW : (W.coeff 5).natDegree = 15)
    (hj : (swap (jac9 P W)).natDegree ≤ 27) :
    ∃ t : k, (P.coeff 5).coeff 18 = 6*t ∧ (P.coeff 4).coeff 18 = 15*t^2 ∧
      (P.coeff 3).coeff 18 = 20*t^3 := by
  let A := (swap P).coeff 18
  let B := (swap W).leadingCoeff
  have ha6 : A.coeff 6 = 1 := (transposeCoeff9 P 18 6).trans h6
  have ha : A.natDegree = 6 := le_antisymm (transverseBound9 hp 18)
    (le_natDegree_of_ne_zero (by rw [ha6]; exact one_ne_zero))
  have h15 : 15 ≤ (swap W).natDegree := by
    have hx := transverseBound9 (le_refl (swap W).natDegree) 5
    rwa [swap_swap_apply, hW] at hx
  have hb : B.natDegree ≤ 5 := transverseBound9 hw _
  have bn : B ≠ 0 := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show (swap W).natDegree ≠ 0 by omega)
  have hj' : (jac9 (swap P) (swap W)).natDegree ≤ 27 := by
    rwa [swapJac9, natDegree_neg]
  have eq := topEquationY9 _ _ n hpY hn (by omega) hj'
  have bal := balance9 A B (n+1) ha bn eq
  have hn15 : n+1 = 15 := by omega
  rw [hn15] at eq
  norm_num only [Nat.cast_ofNat] at eq
  obtain ⟨t, ht⟩ := solveTop9 A B ha (by omega) eq
  refine ⟨t,?_⟩
  simpa only [A, transposeCoeff9] using adjacentTop9 A t ha6 ht

end
end DegreeWindow
