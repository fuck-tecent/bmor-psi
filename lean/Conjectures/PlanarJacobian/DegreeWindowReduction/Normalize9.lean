import Conjectures.PlanarJacobian.DegreeWindowReduction.Raw9
import Conjectures.PlanarJacobian.DegreeWindowReduction.RootFace

namespace DegreeWindow
open Polynomial
noncomputable section
variable {k : Type*} [Field k] [CharZero k]

private theorem commutingRight9 (P Q : Polynomial (Polynomial k)) (mu : k)
    (hp : P.natDegree ≤ 6) (hq : Q.natDegree ≤ 9)
    (hj : jac9 P Q = C (C mu)*X) :
    2 * P.coeff 6 * (Q.coeff 9).derivative = 3 * (P.coeff 6).derivative * Q.coeff 9 := by
  have hleft : (P.derivative * dy9 Q).coeff 14 =
      P.derivative.coeff 5 * (dy9 Q).coeff 9 :=
    coeff_mul_add_eq_of_natDegree_le
      ((natDegree_derivative_le P).trans (by omega : P.natDegree - 1 ≤ 5))
      ((dyDegree9 Q).trans hq)
  have hright : (dy9 P * Q.derivative).coeff 14 =
      (dy9 P).coeff 6 * Q.derivative.coeff 8 :=
    coeff_mul_add_eq_of_natDegree_le ((dyDegree9 P).trans hp)
      ((natDegree_derivative_le Q).trans (by omega : Q.natDegree - 1 ≤ 8))
  have h := congrArg (fun f : Polynomial (Polynomial k) => f.coeff 14) hj
  rw [jac9, coeff_sub, hleft, hright, dyCoeff9, dyCoeff9, coeff_derivative,
    coeff_derivative, coeff_C_mul_X] at h
  norm_num at h
  apply mul_left_cancel₀ (by norm_num : (3 : k[X]) ≠ 0)
  linear_combination h

omit [CharZero k] in
private theorem binomialRight9 (f : k[X]) (u : k) (hu : u ≠ 0)
    (df : f.natDegree = 9) (v : X^16 ∣ C u * f^2) (h : (C u * f^2).coeff 16 ≠ 0) :
    ∃ b t : k, b ≠ 0 ∧ t ≠ 0 ∧ f.comp (C b*X) = C t * face9 k := by
  have nf : f ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have np := mul_ne_zero (C_ne_zero.mpr hu) (pow_ne_zero 2 nf)
  have ord : 16 ≤ (C u * f^2).rootMultiplicity 0 := by
    rw [le_rootMultiplicity_iff np, map_zero, sub_zero]
    exact v
  rw [rootMultiplicity_C_mul hu, pow_two, rootMultiplicity_mul (mul_ne_zero nf nf)] at ord
  have dv : X^8 ∣ f := by
    have he : 8 ≤ f.rootMultiplicity 0 := by omega
    rwa [le_rootMultiplicity_iff nf, map_zero, sub_zero] at he
  obtain ⟨L,hL⟩ := dv
  have nL : L ≠ 0 := by intro hz; simp [hL,hz] at nf
  have dL : L.natDegree = 1 := by
    rw [hL, natDegree_mul (pow_ne_zero 8 X_ne_zero) nL, natDegree_X_pow] at df
    omega
  have lin : L = C (L.coeff 1)*X+C (L.coeff 0) := by
    have he := L.as_sum_range_C_mul_X_pow' (n := 2) (by omega)
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
      pow_one, add_comm] using he
  have h₁ : L.coeff 1 ≠ 0 := by
    have ht := leadingCoeff_ne_zero.mpr nL
    rwa [leadingCoeff, dL] at ht
  have h₀ : L.coeff 0 ≠ 0 := by
    rw [hL, coeff_C_mul, mul_pow, ← pow_mul, show 8*2 = 16 by decide, coeff_X_pow_mul',
      ite_eq_left le_rfl, Nat.sub_self, pow_two, mul_coeff_zero] at h
    exact left_ne_zero_of_mul (right_ne_zero_of_mul h)
  let b := L.coeff 0 / L.coeff 1
  have hb : b ≠ 0 := div_ne_zero h₀ h₁
  have compL : L.comp (C b*X) = C (L.coeff 0)*(X+1) := by
    conv_lhs => rw [lin, add_comp, mul_comp, C_comp, X_comp, C_comp,
      ← mul_assoc, ← map_mul, show L.coeff 1*b = L.coeff 0 from mul_div_cancel₀ _ h₁]
    rw [mul_add, mul_one]
  refine ⟨b, b^8*L.coeff 0, hb, mul_ne_zero (pow_ne_zero 8 hb) h₀, ?_⟩
  rw [hL, mul_comp, pow_comp, X_comp, compL, face9, map_mul, map_pow]
  ring

omit [CharZero k] in
private theorem rescaleRight9 {f : k[X]} {u b t : k} (hu : u ≠ 0) (ht : t ≠ 0)
    (hf : f.comp (C b*X) = C t * face9 k) (n : ℕ) :
    C ((u*t^n)⁻¹) * (C u * f^n).comp (C b*X) = (face9 k)^n := by
  rw [mul_comp, C_comp, pow_comp, hf, mul_pow, ← mul_assoc (C u), ← map_pow, ← map_mul,
    ← mul_assoc, ← map_mul, inv_mul_cancel₀ (mul_ne_zero hu (pow_ne_zero n ht)), map_one,
    one_mul]

private def stretch9 (a b : k) (P : Polynomial (Polynomial k)) : Polynomial (Polynomial k) :=
  C (C a) * P.map (compRingHom (C b*X))

omit [CharZero k] in
private theorem stretchCoeff9 (a b : k) (P : Polynomial (Polynomial k)) (i : ℕ) :
    (stretch9 a b P).coeff i = C a * (P.coeff i).comp (C b*X) := by
  rw [stretch9, coeff_C_mul, coeff_map, coe_compRingHom_apply]

omit [CharZero k] in
private theorem stretchY9 (a : k) {b : k} (hb : b ≠ 0) (P : Polynomial (Polynomial k))
    {m : ℕ} (hpY : ∀ i, (P.coeff i).natDegree ≤ m) (i : ℕ) :
    ((stretch9 a b P).coeff i).natDegree ≤ m := by
  rw [stretchCoeff9]
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_comp, natDegree_C_mul_X _ hb, mul_one]
  exact hpY i

omit [CharZero k] in
private theorem stretchLow9 (a b : k) (P : Polynomial (Polynomial k)) {n i : ℕ}
    (hv : X^n ∣ P.coeff i) : X^n ∣ (stretch9 a b P).coeff i := by
  obtain ⟨g,hg⟩ := hv
  rw [stretchCoeff9, hg, mul_comp, pow_comp, X_comp, mul_pow]
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _

omit [CharZero k] in
private theorem stretchDy9 (a b : k) (P : Polynomial (Polynomial k)) :
    dy9 (stretch9 a b P) = C (C a) * (C (C b) * (dy9 P).map (compRingHom (C b*X))) := by
  apply Polynomial.ext
  intro i
  rw [dyCoeff9, stretchCoeff9, derivative_C_mul, derivative_comp, derivative_C_mul_X,
    coeff_C_mul, coeff_C_mul, coeff_map, dyCoeff9, coe_compRingHom_apply]

omit [CharZero k] in
private theorem stretchJac9 (a c b mu : k) (P Q : Polynomial (Polynomial k))
    (hj : jac9 P Q = C (C mu)*X) :
    jac9 (stretch9 a b P) (stretch9 c b Q) = C (C (a*c*b*mu))*X := by
  calc
    _ = C (C (a*c*b)) * (jac9 P Q).map (compRingHom (C b*X)) := by
      rw [jac9, stretchDy9, stretchDy9, jac9, stretch9, stretch9, derivative_C_mul,
        derivative_C_mul, derivative_map, derivative_map, Polynomial.map_sub,
        Polynomial.map_mul, Polynomial.map_mul]
      simp only [map_mul]
      ring
    _ = _ := by
      rw [hj, Polynomial.map_mul, map_C, map_X, coe_compRingHom_apply, C_comp]
      simp only [map_mul, mul_assoc]

/-- Exclusion in the chart with Jacobian μx, using only rectangle bounds,
three vertices and the lower supporting line of P. -/
theorem excludePolygon9 [IsAlgClosed k] (P Q : Polynomial (Polynomial k)) {mu : k} (hm : mu ≠ 0)
    (hp : P.natDegree ≤ 6) (hq : Q.natDegree ≤ 9)
    (hpY : ∀ i, (P.coeff i).natDegree ≤ 18) (hqY : ∀ i, (Q.coeff i).natDegree ≤ 27)
    (ptop : (P.coeff 6).coeff 18 ≠ 0) (qtop : (Q.coeff 9).coeff 27 ≠ 0)
    (pbot : (P.coeff 6).coeff 16 ≠ 0) (v₆ : X^16 ∣ P.coeff 6)
    (v₅ : X^13 ∣ P.coeff 5) (v₄ : X^10 ∣ P.coeff 4) (v₃ : X^7 ∣ P.coeff 3)
    (hj : jac9 P Q = C (C mu)*X) : False := by
  obtain ⟨f,u,df,hu,ep,eq,_⟩ := face_root_at 9 (by decide)
    (natDegree_eq_of_le_of_coeff_ne_zero (hpY 6) ptop)
    (natDegree_eq_of_le_of_coeff_ne_zero (hqY 9) qtop) (commutingRight9 P Q mu hp hq hj)
  rw [ep] at v₆ pbot
  obtain ⟨b,t,hb,ht,hf⟩ := binomialRight9 f u hu df v₆ pbot
  let a := (u*t^2)⁻¹
  let c := (u*t^3)⁻¹
  have ha : a ≠ 0 := inv_ne_zero (mul_ne_zero hu (pow_ne_zero 2 ht))
  have hc : c ≠ 0 := inv_ne_zero (mul_ne_zero hu (pow_ne_zero 3 ht))
  refine excludeRaw9 (stretch9 a b P) (stretch9 c b Q)
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hc) hb) hm) ?_ ?_ ?_ ?_
    (stretchY9 a hb P hpY) (stretchY9 c hb Q hqY) (stretchLow9 a b P v₅)
    (stretchLow9 a b P v₄) (stretchLow9 a b P v₃) (stretchJac9 a c b mu P Q hj)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hp)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hq)
  · rw [stretchCoeff9, ep]
    exact rescaleRight9 hu ht hf 2
  · rw [stretchCoeff9, eq]
    exact rescaleRight9 hu ht hf 3

end
end DegreeWindow
