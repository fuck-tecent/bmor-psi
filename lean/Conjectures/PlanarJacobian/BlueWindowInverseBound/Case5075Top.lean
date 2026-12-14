import Conjectures.PlanarJacobian.BlueWindowInverseBound.Case5075Helpers
import Conjectures.PlanarJacobian.BlueWindowInverseBound.LowerSlope

noncomputable section
namespace BlueWindowClass.C50

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra BlueWindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

section BranchB

theorem branchB_realize {F2 G2 : L k} {aP α β1 β2 c : k} {gQ : k[X]}
    (haP : aP ≠ 0) (hα : α ≠ 0) (hαβ1 : α ≠ β1) (hαβ2 : α ≠ β2) (hc : c ≠ 0)
    (hcapF2 : capped 1 (-4) 0 F2) (hcapG2 : capped 1 (-4) 0 G2)
    (hrowF2 : RowAt (-1) 5 F2 10 (C aP * X ^ 4 * ((X + C α) * (X + C (α - β1)) * (X + C (α - β2))) ^ 2))
    (hrowG2 : RowAt (-1) 5 G2 15 gQ) (hgQ_ord : gQ.rootMultiplicity 0 = 6)
    (hj2 : jac F2 G2 = single (0, 0) c) :
    ∃ (P0 Q0 : Polynomial (Polynomial k)) (c' : k),
      c' ≠ 0 ∧ jac9 P0 Q0 = monomial 2 (C c') ∧
      (∀ i : ℕ, 6 < i → P0.coeff i = 0) ∧ (∀ i : ℕ, 9 < i → Q0.coeff i = 0) ∧
      P0.coeff 6 = monomial 4 (1 : k) ∧ Q0.coeff 9 = monomial 6 (1 : k) ∧
      (∀ i j : ℕ, 10 < i + j → (P0.coeff i).coeff j = 0) ∧
      let u1 := α⁻¹; let u2 := (α - β1)⁻¹; let u3 := (α - β2)⁻¹
      (P0.coeff 5).coeff 5 = 2 * (u1 + u2 + u3) ∧
      (P0.coeff 4).coeff 6 = (u1 + u2 + u3) ^ 2 + 2 * (u1 * u2 + u2 * u3 + u3 * u1) ∧
      (P0.coeff 3).coeff 7 = 2 * (u1 + u2 + u3) * (u1 * u2 + u2 * u3 + u3 * u1) + 2 * (u1 * u2 * u3) := by
  have hαβ1_ne : α - β1 ≠ 0 := sub_ne_zero.mpr hαβ1
  have hαβ2_ne : α - β2 ≠ 0 := sub_ne_zero.mpr hαβ2
  set C3 : k[X] := (X + C α) * (X + C (α - β1)) * (X + C (α - β2))
  set gF : k[X] := C aP * X ^ 4 * C3 ^ 2
  have hC3_0 : C3.eval 0 ≠ 0 := by simp [C3, hα, hαβ1_ne, hαβ2_ne]
  have hgF_ord : gF.rootMultiplicity 0 = 4 := by
    have hC3sq : C3 ^ 2 ≠ 0 := pow_ne_zero 2 fun h => hC3_0 (by rw [h, eval_zero])
    rw [show gF = C aP * (X ^ 4 * C3 ^ 2) by dsimp [gF]; ring, rootMultiplicity_C_mul haP,
      rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 4 X_ne_zero) hC3sq),
      rootMultiplicity_eq_natTrailingDegree', natTrailingDegree_X_pow,
      rootMultiplicity_eq_zero (by simp [IsRoot, hC3_0]), add_zero]
  have hlowF2 := hrowF2.low_endpoint (i := 10) (by decide) hgF_ord (by decide)
  have hlowG2 := hrowG2.low_endpoint (i := 15) (by decide) hgQ_ord (by decide)
  obtain ⟨hcapF2_4, hcapG2_4⟩ :=
    coprime_lower_sweep (p := 2) (q := 3) (i0 := 5) (j0 := 2) (Rhi := 1) (Shi := 5) (Rlo := 1) (Slo := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun n h => by omega)
      (by simpa using hrowF2.cap) (by simpa using hrowG2.cap)
      (fun e he hw => hlowF2.2 e he (by simpa using hw))
      (fun e he hw => hlowG2.2 e he (by simpa using hw)) hlowF2.1 hlowG2.1 hc hj2
  obtain ⟨γ, a4, b4, ha4, hb4, hrowF3_4, hrowG3_4, _, _, _, _, hj3⟩ :=
    integer_slope_shift (p := 2) (q := 3) (i0 := 5) (j0 := 2) (n := 4) (Rhi := 1) (Shi := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simpa using hrowF2.cap) (by simpa using hrowG2.cap)
      hcapF2_4 hcapG2_4 hlowF2.1 hlowG2.1 hc hj2
  set F3 := shiftMap 4 γ F2; set G3 := shiftMap 4 γ G2
  have hrowF3_4' : RowAt (-1) 4 F3 6 (C a4 * X ^ 4) := by simpa using hrowF3_4
  have hrowG3_4' : RowAt (-1) 4 G3 9 (C b4 * X ^ 6) := by simpa using hrowG3_4
  have hrowF3_5 : RowAt (-1) 5 F3 10 gF :=
    shiftMap_preserves_neg_face (A := 1) (B := 5) (N := 4) (by decide) (by decide) hrowF2
  obtain ⟨P0, Q0, c', hc', hjac0, _, hP0_le, hQ0_le, hP0_6, hQ0_9, hP0_sum, hP0_top⟩ :=
    realize_scale_4 ha4 hb4 hc (shiftMap_preserves_capped_below (le_refl 4) γ hcapF2)
      (shiftMap_preserves_capped_below (le_refl 4) γ hcapG2) hrowF3_4' hrowG3_4' hrowF3_5 hj3
  set r1 : k := α; set r2 : k := α - β1; set r3 : k := α - β2
  set e1r : k := r1 + r2 + r3; set e2r : k := r1 * r2 + r2 * r3 + r3 * r1; set e3r : k := r1 * r2 * r3
  have he3r_ne : e3r ≠ 0 := mul_ne_zero (mul_ne_zero hα hαβ1_ne) hαβ2_ne
  have hgF_exp : gF = C (aP * e3r ^ 2) * X ^ 4 + C (aP * (2 * e3r * e2r)) * X ^ 5 +
      C (aP * (e2r ^ 2 + 2 * e3r * e1r)) * X ^ 6 + C (aP * (2 * e2r * e1r + 2 * e3r)) * X ^ 7 +
      C (aP * (e1r ^ 2 + 2 * e2r)) * X ^ 8 + C (aP * (2 * e1r)) * X ^ 9 + C aP * X ^ 10 := by
    dsimp [gF, C3, e1r, e2r, e3r, r1, r2, r3]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  have ha4_val : a4 = aP * e3r ^ 2 := by
    have h1 := hP0_top 6 (by decide)
    rw [hP0_6, show 10 - 6 = 4 by decide, coeff_monomial_same, hgF_exp] at h1
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero] at h1
    have h2 := congrArg (a4 * ·) h1; rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ ha4, one_mul] at h2
  have hu1 : r1⁻¹ + r2⁻¹ + r3⁻¹ = e2r / e3r := by dsimp [e2r, e3r]; field_simp [hα, hαβ1_ne, hαβ2_ne]; ring
  have hu2 : r1⁻¹ * r2⁻¹ + r2⁻¹ * r3⁻¹ + r3⁻¹ * r1⁻¹ = e1r / e3r := by dsimp [e1r, e3r]; field_simp [hα, hαβ1_ne, hαβ2_ne]; ring
  have hu3 : r1⁻¹ * r2⁻¹ * r3⁻¹ = 1 / e3r := by dsimp [e3r]; field_simp [hα, hαβ1_ne, hαβ2_ne]
  refine ⟨P0, Q0, c', hc', hjac0, hP0_le, hQ0_le, hP0_6, hQ0_9, hP0_sum, ?_, ?_, ?_⟩
  · have h1 := hP0_top 5 (by decide); rw [show 10 - 5 = 5 by decide, hgF_exp] at h1
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h1
    rw [h1, ha4_val, hu1]; field_simp [haP, he3r_ne]
  · have h1 := hP0_top 4 (by decide); rw [show 10 - 4 = 6 by decide, hgF_exp] at h1
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h1
    rw [h1, ha4_val, hu1, hu2]; field_simp [haP, he3r_ne]
  · have h1 := hP0_top 3 (by decide); rw [show 10 - 3 = 7 by decide, hgF_exp] at h1
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h1
    rw [h1, ha4_val, hu1, hu2, hu3]; field_simp [haP, he3r_ne]

theorem L1jac_antisymm (P Q : (L1 k)[X]) : L1jac P Q = -L1jac Q P := by simp only [L1jac]; ring
theorem L1jac_self (P : (L1 k)[X]) : L1jac P P = 0 := by simp only [L1jac]; ring
theorem L1jac_add_left (P1 P2 Q : (L1 k)[X]) : L1jac (P1 + P2) Q = L1jac P1 Q + L1jac P2 Q := by
  simp only [L1jac, derivative_add, map_add]; ring
theorem L1jac_add_right (P Q1 Q2 : (L1 k)[X]) : L1jac P (Q1 + Q2) = L1jac P Q1 + L1jac P Q2 := by
  simp only [L1jac, derivative_add, map_add]; ring
theorem L1jac_sub_right (P Q1 Q2 : (L1 k)[X]) : L1jac P (Q1 - Q2) = L1jac P Q1 - L1jac P Q2 := by
  simp only [L1jac, derivative_sub, map_sub]; ring
theorem L1jac_mul_right (P Q1 Q2 : (L1 k)[X]) : L1jac P (Q1 * Q2) = Q1 * L1jac P Q2 + Q2 * L1jac P Q1 := by
  simp only [L1jac, derivative_mul, dYP_mul]; ring
theorem L1jac_mul_left (P1 P2 Q : (L1 k)[X]) : L1jac (P1 * P2) Q = P1 * L1jac P2 Q + P2 * L1jac P1 Q := by
  simp only [L1jac, derivative_mul, dYP_mul]; ring
theorem L1jac_C_single0_left (r : k) (Q : (L1 k)[X]) : L1jac (C (single (0 : ℤ) r)) Q = 0 := by
  simp only [L1jac, derivative_C, dYP_C, dY_single_zero, map_zero, zero_mul, sub_self]
theorem L1jac_C_single0_right (P : (L1 k)[X]) (r : k) : L1jac P (C (single (0 : ℤ) r)) = 0 := by
  simp only [L1jac, derivative_C, dYP_C, dY_single_zero, map_zero, mul_zero, sub_self]

theorem L1jac_H2_E_two (H E D : (L1 k)[X]) :
    (2 : (L1 k)[X]) * L1jac (H ^ 2 + E) (H ^ 3 + C (single (0 : ℤ) ((3 : k) / 2)) * (E * H) + D) =
      (4 : (L1 k)[X]) * H * L1jac H D + (3 : (L1 k)[X]) * E * L1jac E H + (2 : (L1 k)[X]) * L1jac E D := by
  have h23 : (2 : (L1 k)[X]) * C (single (0 : ℤ) ((3 : k) / 2)) = (3 : (L1 k)[X]) := by
    rw [show (2 : (L1 k)[X]) = C (single 0 (2 : k)) by rw [← L1_nat 2, map_ofNat],
      show (3 : (L1 k)[X]) = C (single 0 (3 : k)) by rw [← L1_nat 3, map_ofNat],
      ← C_mul, L1_single_mul_single]; congr 1; congr 1 <;> norm_num
  have hH2 : L1jac (H ^ 2) (H ^ 3) = 0 := by
    rw [pow_two, pow_succ, pow_two, L1jac_mul_left, L1jac_mul_right, L1jac_mul_right, L1jac_self]; ring
  have hH2E : L1jac (H ^ 2) (C (single (0 : ℤ) ((3 : k) / 2)) * (E * H)) =
      (2 : (L1 k)[X]) * C (single (0 : ℤ) ((3 : k) / 2)) * H ^ 2 * L1jac H E := by
    rw [pow_two, L1jac_mul_left, L1jac_mul_right, L1jac_C_single0_right, L1jac_mul_right, L1jac_self]; ring
  have hEH3 : L1jac E (H ^ 3) = (3 : (L1 k)[X]) * H ^ 2 * L1jac E H := by
    rw [pow_succ, pow_two, L1jac_mul_right, L1jac_mul_right]; ring
  have hEEH : L1jac E (C (single (0 : ℤ) ((3 : k) / 2)) * (E * H)) =
      C (single (0 : ℤ) ((3 : k) / 2)) * E * L1jac E H := by
    rw [L1jac_mul_right, L1jac_C_single0_right, L1jac_mul_right, L1jac_self]; ring
  have hH2D : L1jac (H ^ 2) D = (2 : (L1 k)[X]) * H * L1jac H D := by rw [pow_two, L1jac_mul_left]; ring
  rw [L1jac_add_left, L1jac_add_right, L1jac_add_right, L1jac_add_right, L1jac_add_right,
    hH2, hH2E, hEH3, hEEH, hH2D, L1jac_antisymm H E]
  linear_combination (2 * H ^ 2 * (-L1jac E H) + E * L1jac E H) * h23

theorem poly_mul_top {P Q : (L1 k)[X]} {dp dq : ℕ} (hP : P.natDegree ≤ dp) (hQ : Q.natDegree ≤ dq) :
    (P * Q).coeff (dp + dq) = P.coeff dp * Q.coeff dq := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (dp, dq)]
  · intro x hx hne; have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h1 : dp < x.1
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
    · have h2 : dq < x.2 := by by_contra hle; exact hne (Prod.ext (by omega) (by omega))
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ h2), mul_zero]
  · intro hnot; exact (hnot (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

theorem branchB_top_D_coeff {a b e2 e1 e0 : L1 k} {D : (L1 k)[X]} {m : ℕ}
    (hm : 2 ≤ m) (hD_deg : D.natDegree ≤ m) :
    let H : (L1 k)[X] := C (single 2 (1 : k)) * X ^ 3 + C a * X + C b
    let E : (L1 k)[X] := C e2 * X ^ 2 + C e1 * X + C e0
    ((4 : (L1 k)[X]) * H * L1jac H D + (3 : (L1 k)[X]) * E * L1jac E H +
      (2 : (L1 k)[X]) * L1jac E D).coeff (m + 5) =
      single 3 (4 : k) * (single 1 (3 : k) * dY (D.coeff m) - single 0 ((2 * (m : ℤ) : ℤ) : k) * D.coeff m) := by
  intro H E
  have hHd_eq : H.derivative = C (single 2 (3 : k)) * X ^ 2 + C a := by
    dsimp only [H]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_pow, derivative_X,
      zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat]
    rw [L1_nat 3, ← mul_assoc, ← C_mul, L1_single_mul_single]; norm_num

  have hHy_eq : dYP H = C (single 1 (2 : k)) * X ^ 3 + C (dY a) * X + C (dY b) := by
    dsimp only [H]; simp only [map_add, dYP_mul, dYP_C, dYP_pow, dYP_X, mul_zero, add_zero, dY_single]
    rw [show (2 : ℤ) - 1 = 1 by decide, show ((2 : ℤ) : k) * 1 = 2 by norm_num]
  have hEd_eq : E.derivative = C ((2 : L1 k) * e2) * X + C e1 := by
    dsimp only [E]; simp only [derivative_add, derivative_mul, derivative_C, derivative_pow, derivative_X,
      zero_mul, zero_add, add_zero, mul_one, Nat.cast_ofNat, map_mul, map_ofNat]; ring
  have hEy_eq : dYP E = C (dY e2) * X ^ 2 + C (dY e1) * X + C (dY e0) := by
    dsimp only [E]; simp only [map_add, dYP_mul, dYP_C, dYP_pow, dYP_X, mul_zero, add_zero]
  have hH_deg : H.natDegree ≤ 3 := by dsimp only [H]; compute_degree!
  have hE_deg : E.natDegree ≤ 2 := by dsimp only [E]; compute_degree!
  have hHd_deg : H.derivative.natDegree ≤ 2 := by rw [hHd_eq]; compute_degree!
  have hHy_deg : (dYP H).natDegree ≤ 3 := by rw [hHy_eq]; compute_degree!
  have hEd_deg : E.derivative.natDegree ≤ 1 := by rw [hEd_eq]; compute_degree!
  have hEy_deg : (dYP E).natDegree ≤ 2 := by rw [hEy_eq]; compute_degree!
  have hDd_deg : D.derivative.natDegree ≤ m - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]; intro n hn; rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  have hDy_deg : (dYP D).natDegree ≤ m := by
    rw [natDegree_le_iff_coeff_eq_zero]; intro n hn; rw [dYP_coeff, coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
  have hterm2 : ((3 : (L1 k)[X]) * E * L1jac E H).coeff (m + 5) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    have h1 : (L1jac E H).natDegree ≤ 4 := by
      rw [L1jac]; exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
    have h2 : ((3 : (L1 k)[X]) * E).natDegree ≤ 2 := natDegree_mul_le.trans (by rw [natDegree_ofNat]; omega)
    exact lt_of_le_of_lt natDegree_mul_le (by omega)
  have hterm3 : ((2 : (L1 k)[X]) * L1jac E D).coeff (m + 5) = 0 := by
    apply coeff_eq_zero_of_natDegree_lt
    have h1 : (L1jac E D).natDegree ≤ m + 1 := by
      rw [L1jac]; exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
    exact lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_ofNat]; omega)
  rw [Polynomial.coeff_add, Polynomial.coeff_add, hterm2, hterm3, add_zero, add_zero]
  have hJHD_deg : (L1jac H D).natDegree ≤ m + 2 := by
    rw [L1jac]; exact (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (by omega)) (natDegree_mul_le.trans (by omega)))
  have h4H_deg : ((4 : (L1 k)[X]) * H).natDegree ≤ 3 := natDegree_mul_le.trans (by rw [natDegree_ofNat]; omega)
  have h1 := poly_mul_top h4H_deg hJHD_deg; rw [show 3 + (m + 2) = m + 5 by omega] at h1; rw [h1]
  have h4H3 : ((4 : (L1 k)[X]) * H).coeff 3 = single 2 (4 : k) := by
    rw [show (4 : (L1 k)[X]) = C (single 0 (4 : k)) by rw [← L1_nat 4, map_ofNat], coeff_C_mul]
    have hH3 : H.coeff 3 = single 2 (1 : k) := by dsimp only [H]; simp
    rw [hH3, L1_single_mul_single]; simp
  have hJHD_top : (L1jac H D).coeff (m + 2) =
      single 2 (3 : k) * dY (D.coeff m) - single 1 ((2 * (m : ℤ) : ℤ) : k) * D.coeff m := by
    rw [L1jac, Polynomial.coeff_sub]
    have ha1 := poly_mul_top hHd_deg hDy_deg; rw [show 2 + m = m + 2 by omega] at ha1
    have ha2 := poly_mul_top hHy_deg hDd_deg; rw [show 3 + (m - 1) = m + 2 by omega] at ha2
    rw [ha1, ha2, dYP_coeff, 
      show H.derivative.coeff 2 = single 2 (3 : k) by rw [hHd_eq]; simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, ↓reduceIte, Nat.reduceEqDiff, add_zero],
      show (dYP H).coeff 3 = single 1 (2 : k) by rw [hHy_eq]; simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, ↓reduceIte, Nat.reduceEqDiff, add_zero]]
    rw [coeff_derivative, show m - 1 + 1 = m by omega, ← Nat.cast_succ, show (m - 1).succ = m by omega]
    congr 1; rw [← L1_single_zero_nat m, mul_comm (D.coeff m), ← mul_assoc, L1_single_mul_single]
    congr 2 <;> push_cast <;> ring
  rw [h4H3, hJHD_top, mul_sub, mul_sub, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    L1_single_mul_single, L1_single_mul_single, L1_single_mul_single, L1_single_mul_single]
  congr 2 <;> congr 1 <;> ring

end BranchB
end BlueWindowClass.C50
