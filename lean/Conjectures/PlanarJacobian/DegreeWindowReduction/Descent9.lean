import Conjectures.PlanarJacobian.DegreeWindowReduction.RightDefect

namespace DegreeWindow

open Polynomial
noncomputable section
variable {k : Type*} [Field k] [CharZero k]

private theorem vanishAtResonance9 (z : k[X]) (n : ℕ)
    (h : 3*face9 k*derivative z = (n : k[X])*derivative (face9 k)*z)
    (hzero : ∀ m : ℕ, 3*m = 8*n → z.coeff m = 0) : z = 0 := by
  have hh : 3*(X*derivative z) - 8*((n : k[X])*z) =
      X*(9*((n : k[X])*z) - 3*(X*derivative z)) := by
    apply mul_left_cancel₀ (pow_ne_zero 7 (X_ne_zero : (X : k[X]) ≠ 0))
    unfold face9 at h
    norm_num [derivative_mul, derivative_X_pow, map_ofNat] at h
    linear_combination h
  have euler (j : ℕ) : (X*derivative z).coeff j = z.coeff j*(j : k) := by
    cases j with
    | zero => simp
    | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
  have step (j : ℕ)
      (hj : (X*(9*((n : k[X])*z) - 3*(X*derivative z))).coeff j = 0) :
      z.coeff j = 0 := by
    by_cases he : 3*j = 8*n
    · exact hzero j he
    have hn : 3*(j : k) - 8*(n : k) ≠ 0 := by
      apply sub_ne_zero.mpr
      exact_mod_cast he
    rw [← hh, coeff_sub, coeff_ofNat_mul, coeff_ofNat_mul, coeff_natCast_mul, euler] at hj
    refine (mul_eq_zero.mp ?_).resolve_left hn
    linear_combination hj
  ext m
  rw [coeff_zero]
  induction m with
  | zero => exact step 0 (coeff_X_mul_zero _)
  | succ m ih =>
    apply step
    rw [coeff_X_mul, coeff_sub, coeff_ofNat_mul, coeff_ofNat_mul, coeff_natCast_mul, euler, ih]
    simp

omit [CharZero k] in
private theorem powerSolution9 (r : k[X]) (m : ℕ) (c : k) :
    3*r*derivative (C c*r^m) = ((3*m : ℕ) : k[X])*derivative r*(C c*r^m) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_mul, derivative_C, derivative_pow_succ, pow_succ]
    simp only [map_add, map_natCast, map_one, Nat.cast_mul, Nat.cast_succ, Nat.cast_ofNat]
    ring

theorem homogeneousPower9 (z : k[X]) (m : ℕ)
    (h : 3*face9 k*derivative z = ((3*m : ℕ) : k[X])*derivative (face9 k)*z) :
    ∃ c : k, z = C c*(face9 k)^m := by
  let c := z.coeff (8*m)
  refine ⟨c, sub_eq_zero.mp ?_⟩
  apply vanishAtResonance9 _ (3*m)
  · rw [map_sub]
    linear_combination h - powerSolution9 (face9 k) m c
  · intro j hj
    have ht : j = 8*m := by omega
    have hc : ((face9 k)^m).coeff (8*m) = 1 := by
      rw [face9, mul_pow, ← pow_mul, coeff_X_pow_mul', ite_eq_left le_rfl,
        Nat.sub_self, coeff_zero_eq_eval_zero]
      simp
    rw [ht, coeff_sub, coeff_C_mul, hc, mul_one]
    exact sub_self _

def jac9 (P Q : Polynomial (Polynomial k)) := P.derivative * dy9 Q - dy9 P * Q.derivative

omit [CharZero k] in
private theorem dyProduct9 (f g : Polynomial (Polynomial k)) :
    dy9 (f*g) = dy9 f*g + f*dy9 g := by
  ext n
  simp only [dyCoeff9, coeff_mul, coeff_add, map_sum, derivative_mul, Finset.sum_add_distrib]

omit [CharZero k] in
theorem jacProduct9 (P Q R : Polynomial (Polynomial k)) :
    jac9 P (Q*R) = jac9 P Q*R + Q*jac9 P R := by
  unfold jac9
  rw [dyProduct9, derivative_mul]
  ring

omit [CharZero k] in
theorem jacSub9 (P Q R : Polynomial (Polynomial k)) :
    jac9 P (Q-R) = jac9 P Q - jac9 P R := by
  have dy : dy9 (Q-R) = dy9 Q - dy9 R := by
    ext n
    rw [dyCoeff9, coeff_sub, coeff_sub, dyCoeff9, dyCoeff9, map_sub]
  unfold jac9
  rw [dy, map_sub]
  ring

omit [CharZero k] in
theorem jacSelf9 (P : Polynomial (Polynomial k)) : jac9 P P = 0 := by
  unfold jac9
  ring

omit [CharZero k] in
theorem jacScalar9 (P : Polynomial (Polynomial k)) (a : k) : jac9 P (C (C a)) = 0 := by
  have dy : dy9 (C (C a)) = 0 := by
    ext n
    rw [dyCoeff9, coeff_C, coeff_zero]
    split <;> simp
  rw [jac9, dy, derivative_C, mul_zero, mul_zero, sub_zero]

private theorem topEquation9 (P W : Polynomial (Polynomial k)) (n : ℕ)
    (hn : 5 ≤ n) (hp : P.natDegree ≤ 6) (h6 : P.coeff 6 = (face9 k)^2)
    (hw : W.natDegree ≤ n+1) (hj : (jac9 P W).natDegree ≤ 10) :
    3*face9 k*derivative (W.coeff (n+1)) =
      ((n+1 : ℕ) : k[X])*derivative (face9 k)*W.coeff (n+1) := by
  have hl : (P.derivative * dy9 W).coeff (5+(n+1)) =
      P.derivative.coeff 5 * (dy9 W).coeff (n+1) :=
    coeff_mul_add_eq_of_natDegree_le
      ((natDegree_derivative_le P).trans (by omega : P.natDegree-1 ≤ 5)) ((dyDegree9 W).trans hw)
  have hr : (dy9 P * W.derivative).coeff (6+n) =
      (dy9 P).coeff 6 * W.derivative.coeff n :=
    coeff_mul_add_eq_of_natDegree_le ((dyDegree9 P).trans hp)
      ((natDegree_derivative_le W).trans (by omega : W.natDegree-1 ≤ n))
  have h := coeff_eq_zero_of_natDegree_lt (hj.trans_lt (show 10 < 6+n by omega))
  rw [show 5+(n+1) = 6+n by omega] at hl
  rw [jac9, coeff_sub, hl, hr, dyCoeff9, dyCoeff9, coeff_derivative, coeff_derivative] at h
  norm_num [h6, derivative_sq, map_ofNat] at h
  have hz : face9 k ≠ 0 := by
    unfold face9
    exact mul_ne_zero (pow_ne_zero 8 X_ne_zero)
      (by simpa using X_sub_C_ne_zero (-1 : k))
  rw [Nat.cast_succ]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : k[X]) ≠ 0) hz)
  linear_combination h

omit [CharZero k] in
private theorem dropCoeff9 {W : Polynomial (Polynomial k)} {n : ℕ}
    (hw : W.natDegree ≤ n+1) (hc : W.coeff (n+1) = 0) : W.natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rcases (show n+1 ≤ j by omega).eq_or_lt with he | he
  · exact he ▸ hc
  · exact coeff_eq_zero_of_natDegree_lt (hw.trans_lt he)

private theorem skip9 {P W : Polynomial (Polynomial k)} {n : ℕ}
    (hn : 5 ≤ n) (hs : ∀ j : ℕ, 3*j ≠ 8*(n+1))
    (hp : P.natDegree ≤ 6) (h6 : P.coeff 6 = (face9 k)^2)
    (hw : W.natDegree ≤ n+1) (hj : (jac9 P W).natDegree ≤ 10) : W.natDegree ≤ n := by
  apply dropCoeff9 hw
  exact vanishAtResonance9 _ (n+1) (topEquation9 P W n hn hp h6 hw hj)
    (fun j he => (hs j he).elim)

theorem descendThree9 (P W G : Polynomial (Polynomial k)) (n : ℕ)
    (hn : 2 ≤ n) (hp : P.natDegree ≤ 6) (h6 : P.coeff 6 = (face9 k)^2)
    (hw : W.natDegree ≤ 3*n+2) (hj : (jac9 P W).natDegree ≤ 10)
    (hg : G.natDegree ≤ 3*n) (hlead : G.coeff (3*n) = (face9 k)^n)
    (hgJ : (jac9 P G).natDegree ≤ 10) :
    ∃ a : k, (W-C (C a)*G).natDegree ≤ 3*n-1 ∧
      (jac9 P (W-C (C a)*G)).natDegree ≤ 10 := by
  have h1 := skip9 (n := 3*n+1) (by omega) (by omega) hp h6 hw hj
  have h0 := skip9 (n := 3*n) (by omega) (by omega) hp h6 h1 hj
  have hv : 3*n-1+1 = 3*n := by omega
  have htop := topEquation9 P W (3*n-1) (by omega) hp h6 (by rwa [hv]) hj
  rw [hv] at htop
  obtain ⟨a,ha⟩ := homogeneousPower9 _ n htop
  refine ⟨a, ?_, ?_⟩
  · apply dropCoeff9
    · rw [hv]
      exact (natDegree_sub_le _ _).trans (max_le h0
        (natDegree_mul_le_of_le (natDegree_C _).le hg |>.trans (by simp)))
    · rw [hv, coeff_sub, coeff_C_mul, hlead, ha, sub_self]
  · rw [jacSub9, jacProduct9, jacScalar9, zero_mul, zero_add]
    exact (natDegree_sub_le _ _).trans (max_le hj
      (natDegree_mul_le_of_le (natDegree_C _).le hgJ))

omit [CharZero k] in
theorem jacCusp9 (P Q : Polynomial (Polynomial k)) :
    jac9 P (Q^2-P^3) = 2*Q*jac9 P Q := by
  rw [jacSub9, pow_succ P 2, pow_two, pow_two, jacProduct9, jacProduct9, jacProduct9,
    jacSelf9]
  ring

omit [CharZero k] in
private theorem startDefect9 (P Q : Polynomial (Polynomial k))
    (hp : P.natDegree ≤ 6) (hq : Q.natDegree ≤ 9)
    (hp6 : P.coeff 6 = (face9 k)^2) (hq9 : Q.coeff 9 = (face9 k)^3)
    (hj : (jac9 P Q).natDegree ≤ 1) :
    (Q^2-P^3).natDegree ≤ 17 ∧ (jac9 P (Q^2-P^3)).natDegree ≤ 10 := by
  have p2 : (P^2).coeff 12 = (face9 k)^4 := by
    rw [pow_two]
    exact (coeff_mul_add_eq_of_natDegree_le hp hp).trans (by rw [hp6]; ring)
  have q2 : (Q^2).coeff 18 = (face9 k)^6 := by
    rw [pow_two]
    exact (coeff_mul_add_eq_of_natDegree_le hq hq).trans (by rw [hq9]; ring)
  have p3 : (P^3).coeff 18 = (face9 k)^6 := by
    rw [pow_succ P 2]
    exact (coeff_mul_add_eq_of_natDegree_le (natDegree_pow_le_of_le 2 hp) hp).trans
      (by rw [show 2*6 = 12 by decide, p2, hp6]; ring)
  constructor
  · apply dropCoeff9 (n := 17)
    · exact natDegree_sub_le_of_le (natDegree_pow_le_of_le 2 hq) (natDegree_pow_le_of_le 3 hp)
    · change (Q^2-P^3).coeff 18 = 0
      rw [coeff_sub, q2, p3, sub_self]
  · rw [jacCusp9]
    exact natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_ofNat 2).le hq) hj

/-- All reductions are in the original polynomial ring. -/
theorem reduceDefect9 (P Q : Polynomial (Polynomial k))
    (hp : P.natDegree ≤ 6) (hq : Q.natDegree ≤ 9)
    (hp6 : P.coeff 6 = (face9 k)^2) (hq9 : Q.coeff 9 = (face9 k)^3)
    (hj : (jac9 P Q).natDegree ≤ 1) :
    ∃ a b c d : k,
      (Q^2-P^3-C (C a)*(P*Q)-C (C b)*P^2-C (C c)*Q-C (C d)*P).natDegree ≤ 5 := by
  obtain ⟨h0,j0⟩ := startDefect9 P Q hp hq hp6 hq9 hj
  have pq : (P*Q).coeff 15 = (face9 k)^5 :=
    (coeff_mul_add_eq_of_natDegree_le hp hq).trans (by rw [hp6,hq9]; ring)
  have jpq : (jac9 P (P*Q)).natDegree ≤ 10 := by
    rw [jacProduct9, jacSelf9, zero_mul, zero_add]
    exact (natDegree_mul_le_of_le hp hj).trans (by decide)
  have hpq := natDegree_mul_le_of_le hp hq
  have hpp := natDegree_pow_le_of_le 2 hp
  obtain ⟨a,h1,j1⟩ := descendThree9 P _ (P*Q) 5 (by decide) hp hp6 h0 j0
    hpq pq jpq
  have pp : (P^2).coeff 12 = (face9 k)^4 := by
    rw [pow_two]
    exact (coeff_mul_add_eq_of_natDegree_le hp hp).trans (by rw [hp6]; ring)
  obtain ⟨b,h2,j2⟩ := descendThree9 P _ (P^2) 4 (by decide) hp hp6 h1 j1
    hpp pp (by rw [pow_two, jacProduct9, jacSelf9]; simp)
  obtain ⟨c,h3,j3⟩ := descendThree9 P _ Q 3 (by decide) hp hp6 h2 j2
    hq hq9 (hj.trans (by decide))
  obtain ⟨d,h4,_⟩ := descendThree9 P _ P 2 (by decide) hp hp6 h3 j3
    hp hp6 (by rw [jacSelf9]; simp)
  exact ⟨a,b,c,d,h4⟩

end
end DegreeWindow
