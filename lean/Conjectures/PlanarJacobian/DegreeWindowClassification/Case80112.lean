import Conjectures.PlanarJacobian.DegreeWindowClassification.Case80112Core
import Conjectures.PlanarJacobian.DegreeWindowClassification.Case80112Field
import Conjectures.PlanarJacobian.DegreeWindowClassification.LowerSlope

noncomputable section
namespace WindowClass.C80

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra WindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]


section Step2FiniteLaurent
omit [CharZero k] [IsAlgClosed k] in
private theorem L1_eq_two_singles {f : L1 k}
    (hlo : ∀ n : ℤ, n < -1 → f.coeff n = 0) (hhi : ∀ n : ℤ, 0 < n → f.coeff n = 0) :
    f = single 0 (f.coeff 0) + single (-1) (f.coeff (-1)) := by
  apply AddMonoidAlgebra.ext; ext n
  rw [L1_coeff_add, L1_coeff_single_eq, L1_coeff_single_eq]
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases hm1 : n = -1
    · subst hm1; simp
    · rw [ite_eq_right (Ne.symm h0), ite_eq_right (Ne.symm hm1), add_zero]
      by_cases hlt : n < -1
      · exact hlo n hlt
      · exact hhi n (by omega)

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_eq_three_singles {f : L1 k}
    (hlo : ∀ n : ℤ, n < -2 → f.coeff n = 0) (hhi : ∀ n : ℤ, 0 < n → f.coeff n = 0) :
    f = single 0 (f.coeff 0) + single (-1) (f.coeff (-1)) + single (-2) (f.coeff (-2)) := by
  apply AddMonoidAlgebra.ext; ext n
  rw [L1_coeff_add, L1_coeff_add, L1_coeff_single_eq, L1_coeff_single_eq, L1_coeff_single_eq]
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases hm1 : n = -1
    · subst hm1; simp
    · by_cases hm2 : n = -2
      · subst hm2; simp
      · rw [ite_eq_right (Ne.symm h0), ite_eq_right (Ne.symm hm1), ite_eq_right (Ne.symm hm2), add_zero, add_zero]
        by_cases hlt : n < -2
        · exact hlo n hlt
        · exact hhi n (by omega)

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_coeff_mul_two {f g : L1 k}
    (hlo : ∀ n : ℤ, n < -1 → f.coeff n = 0) (hhi : ∀ n : ℤ, 0 < n → f.coeff n = 0) (m : ℤ) :
    (f * g).coeff m = f.coeff 0 * g.coeff m + f.coeff (-1) * g.coeff (m + 1) := by
  conv_lhs => rw [L1_eq_two_singles hlo hhi]
  rw [add_mul, L1_coeff_add, L1_single_mul_coeff, L1_single_mul_coeff, sub_zero,
    show m - (-1 : ℤ) = m + 1 by ring]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_coeff_mul_three {f g : L1 k}
    (hlo : ∀ n : ℤ, n < -2 → f.coeff n = 0) (hhi : ∀ n : ℤ, 0 < n → f.coeff n = 0) (m : ℤ) :
    (f * g).coeff m = f.coeff 0 * g.coeff m + f.coeff (-1) * g.coeff (m + 1) +
      f.coeff (-2) * g.coeff (m + 2) := by
  conv_lhs => rw [L1_eq_three_singles hlo hhi]
  rw [add_mul, add_mul, L1_coeff_add, L1_coeff_add, L1_single_mul_coeff, L1_single_mul_coeff,
    L1_single_mul_coeff, sub_zero, show m - (-1 : ℤ) = m + 1 by ring,
    show m - (-2 : ℤ) = m + 2 by ring]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_coeff_dY_mul_two {f g : L1 k}
    (hlo : ∀ n : ℤ, n < -1 → f.coeff n = 0) (hhi : ∀ n : ℤ, 0 < n → f.coeff n = 0) (m : ℤ) :
    (dY f * g).coeff m = -(f.coeff (-1)) * g.coeff (m + 2) := by
  have hd : dY f = single (-2 : ℤ) (-(f.coeff (-1))) := by
    conv_lhs => rw [L1_eq_two_singles hlo hhi]
    rw [map_add, dY_single_zero, zero_add, dY_single]
    congr 1; push_cast; ring
  rw [hd, L1_single_mul_coeff, show m - (-2 : ℤ) = m + 2 by ring]

omit [CharZero k] [IsAlgClosed k] in
private theorem L1_coeff_dY_mul_three {f g : L1 k}
    (hlo : ∀ n : ℤ, n < -2 → f.coeff n = 0) (hhi : ∀ n : ℤ, 0 < n → f.coeff n = 0) (m : ℤ) :
    (dY f * g).coeff m = -(f.coeff (-1)) * g.coeff (m + 2) +
      (-2 * f.coeff (-2)) * g.coeff (m + 3) := by
  have hd : dY f = single (-2 : ℤ) (-(f.coeff (-1))) + single (-3 : ℤ) (-2 * f.coeff (-2)) := by
    conv_lhs => rw [L1_eq_three_singles hlo hhi]
    rw [map_add, map_add, dY_single_zero, zero_add, dY_single, dY_single]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  rw [hd, add_mul, L1_coeff_add, L1_single_mul_coeff, L1_single_mul_coeff,
    show m - (-2 : ℤ) = m + 2 by ring, show m - (-3 : ℤ) = m + 3 by ring]

set_option maxHeartbeats 5000000 in
/-- Extracts all 17 scalar equations of Step 2 from `(L1 k)[X]` and closes via `step2_field_contra`. -/
private theorem deg5_step2_contra {a3 a2 a1 a0 r6 r5 r4 r3 r2 r1 r0 h : L1 k}
    {c6 c4 c3 c2 c1 c0 c' : k}
    (hc' : c' ≠ 0)
    (hh_lo : ∀ n : ℤ, n < -3 → h.coeff n = 0)
    (hh_top : h.coeff 1 ≠ 0)
    (ha3_lo : ∀ n : ℤ, n < -1 → a3.coeff n = 0) (ha3_hi : ∀ n : ℤ, 0 < n → a3.coeff n = 0)
    (ha2_lo : ∀ n : ℤ, n < -1 → a2.coeff n = 0) (ha2_hi : ∀ n : ℤ, 0 < n → a2.coeff n = 0)
    (ha1_lo : ∀ n : ℤ, n < -2 → a1.coeff n = 0) (ha1_hi : ∀ n : ℤ, 0 < n → a1.coeff n = 0)
    (ha0_lo : ∀ n : ℤ, n < -2 → a0.coeff n = 0) (ha0_hi : ∀ n : ℤ, 0 < n → a0.coeff n = 0)
    (hsol : Deg5Sol a3 a2 a1 a0 r6 r5 r4 r3 r2 r1 r0 c6 c4 c3 c2 c1 c0)
    (hjac : L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
       C r2 * X ^ 2 + C r1 * X + C r0) =
      C (single (-6 : ℤ) c') * X - C (single (-3 : ℤ) c' * h))
    (hP0m2 : ((X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0).eval (single 3 1 * h)).coeff (-2) = 0)
    (hP0m1 : ((X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0).eval (single 3 1 * h)).coeff (-1) = 0) :
    False := by
  set b3 : k := a3.coeff 0; set d3 : k := a3.coeff (-1)
  set b2 : k := a2.coeff 0; set d2 : k := a2.coeff (-1)
  set b1 : k := a1.coeff 0; set d1 : k := a1.coeff (-1); set e1 : k := a1.coeff (-2)
  set b0 : k := a0.coeff 0; set d0 : k := a0.coeff (-1); set e0 : k := a0.coeff (-2)
  set hm3 : k := h.coeff (-3); set hm2 : k := h.coeff (-2); set α : k := h.coeff 1
  have ha33_lo : ∀ n : ℤ, n < -2 → (a3 * a3).coeff n = 0 := L1_mul_lower_bound ha3_lo ha3_lo
  have ha33_hi : ∀ n : ℤ, 0 < n → (a3 * a3).coeff n = 0 := fun n hn => (L1_mul_upper_bound ha3_hi ha3_hi).1 n (by omega)
  have ha23_lo : ∀ n : ℤ, n < -2 → (a2 * a3).coeff n = 0 := L1_mul_lower_bound ha2_lo ha3_lo
  have ha23_hi : ∀ n : ℤ, 0 < n → (a2 * a3).coeff n = 0 := fun n hn => (L1_mul_upper_bound ha2_hi ha3_hi).1 n (by omega)
  have ha13_lo : ∀ n : ℤ, n < -3 → (a1 * a3).coeff n = 0 := L1_mul_lower_bound ha1_lo ha3_lo
  have ha13_hi : ∀ n : ℤ, 0 < n → (a1 * a3).coeff n = 0 := fun n hn => (L1_mul_upper_bound ha1_hi ha3_hi).1 n (by omega)
  have ha22_lo : ∀ n : ℤ, n < -2 → (a2 * a2).coeff n = 0 := L1_mul_lower_bound ha2_lo ha2_lo
  have ha22_hi : ∀ n : ℤ, 0 < n → (a2 * a2).coeff n = 0 := fun n hn => (L1_mul_upper_bound ha2_hi ha2_hi).1 n (by omega)
  have ha333_lo : ∀ n : ℤ, n < -3 → (a3 * a3 * a3).coeff n = 0 := L1_mul_lower_bound ha33_lo ha3_lo
  have ha333_hi : ∀ n : ℤ, 0 < n → (a3 * a3 * a3).coeff n = 0 := fun n hn => (L1_mul_upper_bound ha33_hi ha3_hi).1 n (by omega)
  have ha03_lo : ∀ n : ℤ, n < -3 → (a0 * a3).coeff n = 0 := L1_mul_lower_bound ha0_lo ha3_lo
  have ha03_hi : ∀ n : ℤ, 0 < n → (a0 * a3).coeff n = 0 := fun n hn => (L1_mul_upper_bound ha0_hi ha3_hi).1 n (by omega)
  have ha12_lo : ∀ n : ℤ, n < -3 → (a1 * a2).coeff n = 0 := L1_mul_lower_bound ha1_lo ha2_lo
  have ha12_hi : ∀ n : ℤ, 0 < n → (a1 * a2).coeff n = 0 := fun n hn => (L1_mul_upper_bound ha1_hi ha2_hi).1 n (by omega)
  have ha233_lo : ∀ n : ℤ, n < -3 → (a2 * (a3 * a3)).coeff n = 0 := L1_mul_lower_bound ha2_lo ha33_lo
  have ha233_hi : ∀ n : ℤ, 0 < n → (a2 * (a3 * a3)).coeff n = 0 := fun n hn => (L1_mul_upper_bound ha2_hi ha33_hi).1 n (by omega)
  have hr4_lo : ∀ n : ℤ, n < -1 → r4.coeff n = 0 := fun n hn => by
    rw [hsol.hr4]; simp only [L1_coeff_add, L1_coeff_smul, L1_coeff_single_eq, ha2_lo n hn, ha3_lo n hn,
      ite_eq_right (by omega : (0 : ℤ) ≠ n)]; ring
  have hr4_hi : ∀ n : ℤ, 0 < n → r4.coeff n = 0 := fun n hn => by
    rw [hsol.hr4]; simp only [L1_coeff_add, L1_coeff_smul, L1_coeff_single_eq, ha2_hi n hn, ha3_hi n hn,
      ite_eq_right (by omega : (0 : ℤ) ≠ n)]; ring
  have hr3_lo : ∀ n : ℤ, n < -2 → r3.coeff n = 0 := fun n hn => by
    rw [hsol.hr3]; simp only [L1_coeff_add, L1_coeff_smul, L1_coeff_single_eq, ha1_lo n hn,
      ha2_lo n (by omega), ha33_lo n hn, ite_eq_right (by omega : (0 : ℤ) ≠ n)]; ring
  have hr3_hi : ∀ n : ℤ, 0 < n → r3.coeff n = 0 := fun n hn => by
    rw [hsol.hr3]; simp only [L1_coeff_add, L1_coeff_smul, L1_coeff_single_eq, ha1_hi n hn,
      ha2_hi n hn, ha33_hi n hn, ite_eq_right (by omega : (0 : ℤ) ≠ n)]; ring
  have hr2_lo : ∀ n : ℤ, n < -2 → r2.coeff n = 0 := fun n hn => by
    rw [hsol.hr2]; simp only [L1_coeff_add, L1_coeff_smul, L1_coeff_single_eq, ha0_lo n hn, ha1_lo n hn,
      ha23_lo n hn, ha33_lo n hn, ha3_lo n (by omega), ite_eq_right (by omega : (0 : ℤ) ≠ n)]; ring
  have hr2_hi : ∀ n : ℤ, 0 < n → r2.coeff n = 0 := fun n hn => by
    rw [hsol.hr2]; simp only [L1_coeff_add, L1_coeff_smul, L1_coeff_single_eq, ha0_hi n hn, ha1_hi n hn,
      ha23_hi n hn, ha33_hi n hn, ha3_hi n hn, ite_eq_right (by omega : (0 : ℤ) ≠ n)]; ring
  have hr1_lo : ∀ n : ℤ, n < -3 → r1.coeff n = 0 := fun n hn => by
    rw [hsol.hr1]; simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_single_eq,
      ha0_lo n (by omega), ha13_lo n hn, ha22_lo n (by omega), ha333_lo n hn, ha23_lo n (by omega),
      ha2_lo n (by omega), ha3_lo n (by omega), ite_eq_right (by omega : (0 : ℤ) ≠ n)]; ring
  have hr1_hi : ∀ n : ℤ, 0 < n → r1.coeff n = 0 := fun n hn => by
    rw [hsol.hr1]; simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_single_eq,
      ha0_hi n hn, ha13_hi n hn, ha22_hi n hn, ha333_hi n hn, ha23_hi n hn, ha2_hi n hn,
      ha3_hi n hn, ite_eq_right (by omega : (0 : ℤ) ≠ n)]; ring
  have hr0_lo : ∀ n : ℤ, n < -3 → r0.coeff n = 0 := fun n hn => by
    rw [hsol.hr0]; simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_single_eq,
      ha03_lo n hn, ha12_lo n hn, ha233_lo n hn, ha13_lo n hn, ha22_lo n (by omega),
      ha333_lo n hn, ha1_lo n (by omega), ha33_lo n (by omega), ha2_lo n (by omega),
      ha3_lo n (by omega), ite_eq_right (by omega : (0 : ℤ) ≠ n)]; ring
  have hr0_hi : ∀ n : ℤ, 0 < n → r0.coeff n = 0 := fun n hn => by
    rw [hsol.hr0]; simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_single_eq,
      ha03_hi n hn, ha12_hi n hn, ha233_hi n hn, ha13_hi n hn, ha22_hi n hn, ha333_hi n hn,
      ha1_hi n hn, ha33_hi n hn, ha2_hi n hn, ha3_hi n hn, ite_eq_right (by omega : (0 : ℤ) ≠ n)]; ring
  -- Explicit coefficients of r4..r0
  have c_r4_0 : r4.coeff 0 = 7 * b2 / 5 + 6 * b3 * c6 / 5 + c4 := by
    rw [hsol.hr4]; simp only [L1_coeff_add, L1_coeff_smul, L1_coeff_single_eq, ↓reduceIte]
    dsimp only [b2, b3]; ring
  have c_r4_m1 : r4.coeff (-1) = 6 * c6 * d3 / 5 + 7 * d2 / 5 := by
    rw [hsol.hr4]; simp only [L1_coeff_add, L1_coeff_smul, L1_coeff_single_eq,
      ite_eq_right (by decide : (0 : ℤ) ≠ -1)]
    dsimp only [d2, d3]; ring
  have c_r3_0 : r3.coeff 0 = 7 * b1 / 5 + 6 * b2 * c6 / 5 + 7 * b3 ^ 2 / 25 + c3 := by
    rw [hsol.hr3]; simp only [L1_coeff_add, L1_coeff_smul, L1_coeff_single_eq, ↓reduceIte,
      L1_coeff_mul_two ha3_lo ha3_hi, show (0 : ℤ) + 1 = 1 by decide, ha3_hi 1 (by decide)]
    dsimp only [b1, b2, b3]; ring
  have c_r3_m1 : r3.coeff (-1) = 14 * b3 * d3 / 25 + 6 * c6 * d2 / 5 + 7 * d1 / 5 := by
    rw [hsol.hr3]; simp only [L1_coeff_add, L1_coeff_smul, L1_coeff_single_eq,
      ite_eq_right (by decide : (0 : ℤ) ≠ -1), L1_coeff_mul_two ha3_lo ha3_hi,
      show (-1 : ℤ) + 1 = 0 by decide]
    dsimp only [b3, d3, d2, d1]; ring
  have c_r3_m2 : r3.coeff (-2) = 7 * d3 ^ 2 / 25 + 7 * e1 / 5 := by
    rw [hsol.hr3]; simp only [L1_coeff_add, L1_coeff_smul, L1_coeff_single_eq,
      ite_eq_right (by decide : (0 : ℤ) ≠ -2), ha2_lo (-2) (by decide),
      L1_coeff_mul_two ha3_lo ha3_hi, show (-2 : ℤ) + 1 = -1 by decide, ha3_lo (-2) (by decide)]
    dsimp only [d3, e1]; ring
  have c_r2_0 : r2.coeff 0 = 7 * b0 / 5 + 6 * b1 * c6 / 5 + 14 * b2 * b3 / 25 +
      3 * b3 ^ 2 * c6 / 25 + 4 * b3 * c4 / 5 + c2 := by
    rw [hsol.hr2]; simp only [L1_coeff_add, L1_coeff_smul, L1_coeff_single_eq, ↓reduceIte,
      L1_coeff_mul_two ha2_lo ha2_hi, L1_coeff_mul_two ha3_lo ha3_hi,
      show (0 : ℤ) + 1 = 1 by decide, ha3_hi 1 (by decide)]
    dsimp only [b0, b1, b2, b3]; ring
  have c_r2_m1 : r2.coeff (-1) = 14 * b2 * d3 / 25 + 6 * b3 * c6 * d3 / 25 + 14 * b3 * d2 / 25 +
      4 * c4 * d3 / 5 + 6 * c6 * d1 / 5 + 7 * d0 / 5 := by
    rw [hsol.hr2]; simp only [L1_coeff_add, L1_coeff_smul, L1_coeff_single_eq,
      ite_eq_right (by decide : (0 : ℤ) ≠ -1), L1_coeff_mul_two ha2_lo ha2_hi,
      L1_coeff_mul_two ha3_lo ha3_hi, show (-1 : ℤ) + 1 = 0 by decide]
    dsimp only [b2, b3, d3, d2, d1, d0]; ring
  have c_r2_m2 : r2.coeff (-2) = 3 * c6 * d3 ^ 2 / 25 + 6 * c6 * e1 / 5 +
      14 * d2 * d3 / 25 + 7 * e0 / 5 := by
    rw [hsol.hr2]; simp only [L1_coeff_add, L1_coeff_smul, L1_coeff_single_eq,
      ite_eq_right (by decide : (0 : ℤ) ≠ -2), L1_coeff_mul_two ha2_lo ha2_hi,
      L1_coeff_mul_two ha3_lo ha3_hi, show (-2 : ℤ) + 1 = -1 by decide, ha3_lo (-2) (by decide)]
    dsimp only [d3, d2, e1, e0]; ring
  have c_r1_0 : r1.coeff 0 = 6 * b0 * c6 / 5 + 14 * b1 * b3 / 25 + 7 * b2 ^ 2 / 25 +
      6 * b2 * b3 * c6 / 25 + 4 * b2 * c4 / 5 - 7 * b3 ^ 3 / 125 + 3 * b3 * c3 / 5 + c1 := by
    rw [hsol.hr1]; simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_single_eq, ↓reduceIte,
      L1_coeff_mul_three ha1_lo ha1_hi, L1_coeff_mul_two ha2_lo ha2_hi,
      L1_coeff_mul_three ha33_lo ha33_hi, L1_coeff_mul_two ha3_lo ha3_hi,
      show (0 : ℤ) + 1 = 1 by decide, show (0 : ℤ) + 2 = 2 by decide,
      ha3_hi 1 (by decide), ha3_hi 2 (by decide), ha2_hi 1 (by decide)]
    dsimp only [b0, b1, b2, b3]; ring
  have c_r1_m1 : r1.coeff (-1) = 14 * b1 * d3 / 25 + 6 * b2 * c6 * d3 / 25 + 14 * b2 * d2 / 25 -
      21 * b3 ^ 2 * d3 / 125 + 6 * b3 * c6 * d2 / 25 + 14 * b3 * d1 / 25 +
      3 * c3 * d3 / 5 + 4 * c4 * d2 / 5 + 6 * c6 * d0 / 5 := by
    rw [hsol.hr1]; simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_single_eq,
      ite_eq_right (by decide : (0 : ℤ) ≠ -1), L1_coeff_mul_three ha1_lo ha1_hi,
      L1_coeff_mul_two ha2_lo ha2_hi, L1_coeff_mul_three ha33_lo ha33_hi,
      L1_coeff_mul_two ha3_lo ha3_hi, show (-1 : ℤ) + 1 = 0 by decide,
      show (-1 : ℤ) + 2 = 1 by decide, show (0 : ℤ) + 1 = 1 by decide,
      ha3_hi 1 (by decide), ha3_lo (-2) (by decide)]
    dsimp only [b1, b2, b3, d3, d2, d1, d0]; ring
  have c_r1_m2 : r1.coeff (-2) = -21 * b3 * d3 ^ 2 / 125 + 14 * b3 * e1 / 25 +
      6 * c6 * d2 * d3 / 25 + 6 * c6 * e0 / 5 + 14 * d1 * d3 / 25 + 7 * d2 ^ 2 / 25 := by
    rw [hsol.hr1]; simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_single_eq,
      ite_eq_right (by decide : (0 : ℤ) ≠ -2), L1_coeff_mul_three ha1_lo ha1_hi,
      L1_coeff_mul_two ha2_lo ha2_hi, L1_coeff_mul_three ha33_lo ha33_hi,
      L1_coeff_mul_two ha3_lo ha3_hi, show (-2 : ℤ) + 1 = -1 by decide,
      show (-2 : ℤ) + 2 = 0 by decide, show (-1 : ℤ) + 1 = 0 by decide,
      show (0 : ℤ) + 1 = 1 by decide, ha3_hi 1 (by decide),
      ha3_lo (-2) (by decide), ha2_lo (-2) (by decide)]
    dsimp only [b3, d3, d2, d1, e1, e0]; ring
  have c_r1_m3 : r1.coeff (-3) = -7 * d3 ^ 3 / 125 + 14 * d3 * e1 / 25 := by
    rw [hsol.hr1]; simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_single_eq,
      ite_eq_right (by decide : (0 : ℤ) ≠ -3), L1_coeff_mul_three ha1_lo ha1_hi,
      L1_coeff_mul_two ha2_lo ha2_hi, L1_coeff_mul_three ha33_lo ha33_hi,
      L1_coeff_mul_two ha3_lo ha3_hi, show (-3 : ℤ) + 1 = -2 by decide,
      show (-3 : ℤ) + 2 = -1 by decide, show (-2 : ℤ) + 1 = -1 by decide,
      show (-1 : ℤ) + 1 = 0 by decide, ha0_lo (-3) (by decide), ha2_lo (-2) (by decide),
      ha2_lo (-3) (by decide), ha3_lo (-2) (by decide), ha3_lo (-3) (by decide)]
    dsimp only [d3, e1]; ring
  have c_r0_m1 : r0.coeff (-1) = 14 * b0 * d3 / 25 + 6 * b1 * c6 * d3 / 25 + 14 * b1 * d2 / 25 -
      42 * b2 * b3 * d3 / 125 + 6 * b2 * c6 * d2 / 25 + 14 * b2 * d1 / 25 -
      12 * b3 ^ 2 * c6 * d3 / 125 - 21 * b3 ^ 2 * d2 / 125 - 4 * b3 * c4 * d3 / 25 +
      6 * b3 * c6 * d1 / 25 + 14 * b3 * d0 / 25 + 2 * c2 * d3 / 5 + 3 * c3 * d2 / 5 + 4 * c4 * d1 / 5 := by
    rw [hsol.hr0]; simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_single_eq,
      ite_eq_right (by decide : (0 : ℤ) ≠ -1), L1_coeff_mul_three ha0_lo ha0_hi,
      L1_coeff_mul_three ha1_lo ha1_hi, L1_coeff_mul_two ha2_lo ha2_hi,
      L1_coeff_mul_three ha33_lo ha33_hi, L1_coeff_mul_two ha3_lo ha3_hi,
      show (-1 : ℤ) + 1 = 0 by decide, show (-1 : ℤ) + 2 = 1 by decide,
      show (0 : ℤ) + 1 = 1 by decide, ha3_hi 1 (by decide), ha2_hi 1 (by decide),
      ha3_lo (-2) (by decide)]
    dsimp only [b0, b1, b2, b3, d3, d2, d1, d0]; ring
  have c_r0_m2 : r0.coeff (-2) = -21 * b2 * d3 ^ 2 / 125 + 14 * b2 * e1 / 25 -
      12 * b3 * c6 * d3 ^ 2 / 125 + 6 * b3 * c6 * e1 / 25 - 42 * b3 * d2 * d3 / 125 +
      14 * b3 * e0 / 25 - 2 * c4 * d3 ^ 2 / 25 + 4 * c4 * e1 / 5 +
      6 * c6 * d1 * d3 / 25 + 3 * c6 * d2 ^ 2 / 25 + 14 * d0 * d3 / 25 + 14 * d1 * d2 / 25 := by
    rw [hsol.hr0]; simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_single_eq,
      ite_eq_right (by decide : (0 : ℤ) ≠ -2), L1_coeff_mul_three ha0_lo ha0_hi,
      L1_coeff_mul_three ha1_lo ha1_hi, L1_coeff_mul_two ha2_lo ha2_hi,
      L1_coeff_mul_three ha33_lo ha33_hi, L1_coeff_mul_two ha3_lo ha3_hi,
      show (-2 : ℤ) + 1 = -1 by decide, show (-2 : ℤ) + 2 = 0 by decide,
      show (-1 : ℤ) + 1 = 0 by decide, show (0 : ℤ) + 1 = 1 by decide,
      ha3_hi 1 (by decide), ha2_lo (-2) (by decide), ha3_lo (-2) (by decide)]
    dsimp only [b2, b3, d3, d2, d1, d0, e1, e0]; ring
  have c_r0_m3 : r0.coeff (-3) = -4 * c6 * d3 ^ 3 / 125 + 6 * c6 * d3 * e1 / 25 -
      21 * d2 * d3 ^ 2 / 125 + 14 * d2 * e1 / 25 + 14 * d3 * e0 / 25 := by
    rw [hsol.hr0]; simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_single_eq,
      ite_eq_right (by decide : (0 : ℤ) ≠ -3), L1_coeff_mul_three ha0_lo ha0_hi,
      L1_coeff_mul_three ha1_lo ha1_hi, L1_coeff_mul_two ha2_lo ha2_hi,
      L1_coeff_mul_three ha33_lo ha33_hi, L1_coeff_mul_two ha3_lo ha3_hi,
      show (-3 : ℤ) + 1 = -2 by decide, show (-3 : ℤ) + 2 = -1 by decide,
      show (-2 : ℤ) + 1 = -1 by decide, show (-1 : ℤ) + 1 = 0 by decide,
      ha1_lo (-3) (by decide), ha2_lo (-2) (by decide), ha2_lo (-3) (by decide),
      ha3_lo (-2) (by decide), ha3_lo (-3) (by decide)]
    dsimp only [d3, d2, e1, e0]; ring
  have hJexp := hjac.symm.trans (deg5_jac_expand a3 a2 a1 a0 r6 r5 r4 r3 r2 r1 r0)
  have hJ3_L : (3 : k) • (a3 * dY r1) + (2 : k) • (a2 * dY r2) + a1 * dY r3 -
      dY a3 * r1 - (2 : k) • (dY a2 * r2) - (3 : k) • (dY a1 * r3) - (4 : k) • (dY a0 * r4) = 0 := by
    have h := congrArg (fun F => F.coeff 3) hJexp
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add, sub_self] at h
    exact h.symm
  have hJ2_L : (3 : k) • (a3 * dY r0) + (2 : k) • (a2 * dY r1) + a1 * dY r2 -
      dY a2 * r1 - (2 : k) • (dY a1 * r2) - (3 : k) • (dY a0 * r3) = 0 := by
    have h := congrArg (fun F => F.coeff 2) hJexp
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add, sub_self] at h
    exact h.symm
  have hJ1_L : (2 : k) • (a2 * dY r0) + a1 * dY r1 - dY a1 * r1 - (2 : k) • (dY a0 * r2) =
      single (-6 : ℤ) c' := by
    have h := congrArg (fun F => F.coeff 1) hJexp
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add, sub_zero] at h
    exact h.symm
  have hJ0_L : a1 * dY r0 - dY a0 * r1 = -(single (-3 : ℤ) c' * h) := by
    have h := congrArg (fun F => F.coeff 0) hJexp
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add, zero_sub] at h
    exact h.symm
  have J3_at : ∀ m : ℤ,
      3 * (b3 * ((m + 1 : ℤ) * r1.coeff (m + 1)) + d3 * ((m + 2 : ℤ) * r1.coeff (m + 2))) +
      2 * (b2 * ((m + 1 : ℤ) * r2.coeff (m + 1)) + d2 * ((m + 2 : ℤ) * r2.coeff (m + 2))) +
      (b1 * ((m + 1 : ℤ) * r3.coeff (m + 1)) + d1 * ((m + 2 : ℤ) * r3.coeff (m + 2)) +
        e1 * ((m + 3 : ℤ) * r3.coeff (m + 3))) -
      (-d3 * r1.coeff (m + 2)) -
      2 * (-d2 * r2.coeff (m + 2)) -
      3 * (-d1 * r3.coeff (m + 2) + -2 * e1 * r3.coeff (m + 3)) -
      4 * (-d0 * r4.coeff (m + 2) + -2 * e0 * r4.coeff (m + 3)) = 0 := fun m => by
    have hm := congrArg (fun f : L1 k => f.coeff m) hJ3_L
    simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_zero_eq,
      L1_coeff_mul_two ha3_lo ha3_hi, L1_coeff_mul_two ha2_lo ha2_hi,
      L1_coeff_mul_three ha1_lo ha1_hi, L1_coeff_dY_mul_two ha3_lo ha3_hi,
      L1_coeff_dY_mul_two ha2_lo ha2_hi, L1_coeff_dY_mul_three ha1_lo ha1_hi,
      L1_coeff_dY_mul_three ha0_lo ha0_hi, dY_coeff] at hm
    rw [show m + 1 + 1 = m + 2 by ring, show m + 2 + 1 = m + 3 by ring] at hm
    dsimp only [b3, d3, b2, d2, b1, d1, e1, d0, e0]; exact hm
  have J2_at : ∀ m : ℤ,
      3 * (b3 * ((m + 1 : ℤ) * r0.coeff (m + 1)) + d3 * ((m + 2 : ℤ) * r0.coeff (m + 2))) +
      2 * (b2 * ((m + 1 : ℤ) * r1.coeff (m + 1)) + d2 * ((m + 2 : ℤ) * r1.coeff (m + 2))) +
      (b1 * ((m + 1 : ℤ) * r2.coeff (m + 1)) + d1 * ((m + 2 : ℤ) * r2.coeff (m + 2)) +
        e1 * ((m + 3 : ℤ) * r2.coeff (m + 3))) -
      (-d2 * r1.coeff (m + 2)) -
      2 * (-d1 * r2.coeff (m + 2) + -2 * e1 * r2.coeff (m + 3)) -
      3 * (-d0 * r3.coeff (m + 2) + -2 * e0 * r3.coeff (m + 3)) = 0 := fun m => by
    have hm := congrArg (fun f : L1 k => f.coeff m) hJ2_L
    simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_zero_eq,
      L1_coeff_mul_two ha3_lo ha3_hi, L1_coeff_mul_two ha2_lo ha2_hi,
      L1_coeff_mul_three ha1_lo ha1_hi, L1_coeff_dY_mul_two ha2_lo ha2_hi,
      L1_coeff_dY_mul_three ha1_lo ha1_hi, L1_coeff_dY_mul_three ha0_lo ha0_hi, dY_coeff] at hm
    rw [show m + 1 + 1 = m + 2 by ring, show m + 2 + 1 = m + 3 by ring] at hm
    dsimp only [b3, d3, b2, d2, b1, d1, e1, d0, e0]; exact hm
  have J1_at : ∀ m : ℤ,
      2 * (b2 * ((m + 1 : ℤ) * r0.coeff (m + 1)) + d2 * ((m + 2 : ℤ) * r0.coeff (m + 2))) +
      (b1 * ((m + 1 : ℤ) * r1.coeff (m + 1)) + d1 * ((m + 2 : ℤ) * r1.coeff (m + 2)) +
        e1 * ((m + 3 : ℤ) * r1.coeff (m + 3))) -
      (-d1 * r1.coeff (m + 2) + -2 * e1 * r1.coeff (m + 3)) -
      2 * (-d0 * r2.coeff (m + 2) + -2 * e0 * r2.coeff (m + 3)) =
      if (-6 : ℤ) = m then c' else 0 := fun m => by
    have hm := congrArg (fun f : L1 k => f.coeff m) hJ1_L
    simp only [L1_coeff_add, L1_coeff_sub, L1_coeff_smul, L1_coeff_single_eq,
      L1_coeff_mul_two ha2_lo ha2_hi, L1_coeff_mul_three ha1_lo ha1_hi,
      L1_coeff_dY_mul_three ha1_lo ha1_hi, L1_coeff_dY_mul_three ha0_lo ha0_hi, dY_coeff] at hm
    rw [show m + 1 + 1 = m + 2 by ring, show m + 2 + 1 = m + 3 by ring] at hm
    dsimp only [b2, d2, b1, d1, e1, d0, e0]; exact hm
  have J0_at : ∀ m : ℤ,
      (b1 * ((m + 1 : ℤ) * r0.coeff (m + 1)) + d1 * ((m + 2 : ℤ) * r0.coeff (m + 2)) +
        e1 * ((m + 3 : ℤ) * r0.coeff (m + 3))) -
      (-d0 * r1.coeff (m + 2) + -2 * e0 * r1.coeff (m + 3)) =
      -c' * h.coeff (m + 3) := fun m => by
    have hm := congrArg (fun f : L1 k => f.coeff m) hJ0_L
    simp only [L1_coeff_sub, L1_coeff_neg, L1_single_mul_coeff,
      L1_coeff_mul_three ha1_lo ha1_hi, L1_coeff_dY_mul_three ha0_lo ha0_hi, dY_coeff] at hm
    rw [show m + 1 + 1 = m + 2 by ring, show m + 2 + 1 = m + 3 by ring,
      show m - (-3 : ℤ) = m + 3 by ring] at hm
    have hrhs : -(c' * h.coeff (m + 3)) = -c' * h.coeff (m + 3) := by ring
    rw [hrhs] at hm
    dsimp only [b1, d1, e1, d0, e0]; exact hm
  set u : L1 k := single 3 1 * h
  have hu_lo : ∀ n : ℤ, n < 0 → u.coeff n = 0 := fun n hn => by
    dsimp only [u]; rw [L1_single_mul_coeff, hh_lo (n - 3) (by omega), mul_zero]
  have hu_0 : u.coeff 0 = hm3 := by
    dsimp only [u]; rw [L1_single_mul_coeff, one_mul]; rfl
  have hu_1 : u.coeff 1 = hm2 := by
    dsimp only [u]; rw [L1_single_mul_coeff, one_mul]; rfl
  have hu2_lo : ∀ n : ℤ, n < 0 → (u ^ 2).coeff n = 0 := by
    rw [sq]; exact L1_mul_lower_bound hu_lo hu_lo
  have hu3_lo : ∀ n : ℤ, n < 0 → (u ^ 3).coeff n = 0 := by
    rw [pow_succ]; exact L1_mul_lower_bound hu2_lo hu_lo
  have hu4_lo : ∀ n : ℤ, n < 0 → (u ^ 4).coeff n = 0 := by
    rw [pow_succ]; exact L1_mul_lower_bound hu3_lo hu_lo
  have hu5_lo : ∀ n : ℤ, n < 0 → (u ^ 5).coeff n = 0 := by
    rw [pow_succ]; exact L1_mul_lower_bound hu4_lo hu_lo
  have hu_pow_0 : ∀ p : ℕ, (u ^ p).coeff 0 = hm3 ^ p := by
    intro p; induction p with
    | zero =>
      rw [pow_zero, pow_zero]
      change (single (0 : ℤ) (1 : k) : L1 k).coeff 0 = 1
      simp
    | succ p ih =>
      rw [pow_succ, pow_succ, ← ih]
      have hup_lo : ∀ n : ℤ, n < 0 → (u ^ p).coeff n = 0 := by
        clear ih; induction p with
        | zero =>
          intro n hn
          change (single (0 : ℤ) (1 : k) : L1 k).coeff n = 0
          rw [L1_coeff_single_eq, ite_eq_right (by omega)]
        | succ q ihq => rw [pow_succ]; exact L1_mul_lower_bound ihq hu_lo
      rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum_eq_single (0 : ℤ)]
      · rw [Finsupp.sum_eq_single (0 : ℤ)]
        · simp [hu_0]
        · intro j _ hne; rw [ite_eq_right (by omega)]
        · intro _; simp
      · intro i hi hne
        rw [Finsupp.sum]
        apply Finset.sum_eq_zero; intro j hj
        have hi' : 0 ≤ i := by by_contra hlt; exact hi (hup_lo i (by omega))
        have hj' : 0 ≤ j := by by_contra hlt; exact Finsupp.mem_support_iff.mp hj (hu_lo j (by omega))
        rw [ite_eq_right (by omega)]
      · intro _; simp
  have heval_exp : (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0).eval u =
      u ^ 5 + a3 * u ^ 3 + a2 * u ^ 2 + a1 * u + a0 := by
    simp [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  have hP0m2' : e0 + e1 * hm3 = 0 := by
    rw [heval_exp] at hP0m2
    simp only [L1_coeff_add, hu5_lo (-2) (by decide), L1_coeff_mul_two ha3_lo ha3_hi,
      L1_coeff_mul_two ha2_lo ha2_hi, L1_coeff_mul_three ha1_lo ha1_hi,
      show (-2 : ℤ) + 1 = -1 by decide, show (-2 : ℤ) + 2 = 0 by decide,
      hu3_lo (-2) (by decide), hu3_lo (-1) (by decide), hu2_lo (-2) (by decide),
      hu2_lo (-1) (by decide), hu_lo (-2) (by decide), hu_lo (-1) (by decide), hu_0] at hP0m2
    dsimp only [e0, e1]; linear_combination hP0m2
  have hP0m1' : d0 + d1 * hm3 + d2 * hm3 ^ 2 + d3 * hm3 ^ 3 + e1 * hm2 = 0 := by
    rw [heval_exp] at hP0m1
    simp only [L1_coeff_add, hu5_lo (-1) (by decide), L1_coeff_mul_two ha3_lo ha3_hi,
      L1_coeff_mul_two ha2_lo ha2_hi, L1_coeff_mul_three ha1_lo ha1_hi,
      show (-1 : ℤ) + 1 = 0 by decide, show (-1 : ℤ) + 2 = 1 by decide,
      hu3_lo (-1) (by decide), hu2_lo (-1) (by decide), hu_lo (-1) (by decide),
      hu_pow_0 3, hu_pow_0 2, hu_0, hu_1] at hP0m1
    dsimp only [d0, d1, d2, d3, e1]; linear_combination hP0m1
  apply step2_field_contra (b3 := b3) (d3 := d3) (b2 := b2) (d2 := d2) (b1 := b1) (d1 := d1)
    (e1 := e1) (b0 := b0) (d0 := d0) (e0 := e0) (c6 := c6) (c4 := c4) (c3 := c3) (c2 := c2)
    (c1 := c1) (c' := c') (α := α) (hm3 := hm3) (hm2 := hm2)
    (q4_0 := r4.coeff 0) (q4_m1 := r4.coeff (-1))
    (q3_0 := r3.coeff 0) (q3_m1 := r3.coeff (-1)) (q3_m2 := r3.coeff (-2))
    (q2_0 := r2.coeff 0) (q2_m1 := r2.coeff (-1)) (q2_m2 := r2.coeff (-2))
    (q1_0 := r1.coeff 0) (q1_m1 := r1.coeff (-1)) (q1_m2 := r1.coeff (-2)) (q1_m3 := r1.coeff (-3))
    (q0_m1 := r0.coeff (-1)) (q0_m2 := r0.coeff (-2)) (q0_m3 := r0.coeff (-3))
    hc' hh_top c_r4_0 c_r4_m1 c_r3_0 c_r3_m1 c_r3_m2 c_r2_0 c_r2_m1 c_r2_m2
    c_r1_0 c_r1_m1 c_r1_m2 c_r1_m3 c_r0_m1 c_r0_m2 c_r0_m3
  · have h := J3_at (-5); norm_num at h
    rw [hr1_lo (-4) (by decide), hr2_lo (-4) (by decide), hr2_lo (-3) (by decide),
      hr3_lo (-4) (by decide), hr3_lo (-3) (by decide), hr4_lo (-3) (by decide),
      hr4_lo (-2) (by decide)] at h
    linear_combination h
  · have h := J3_at (-4); norm_num at h
    rw [hr2_lo (-3) (by decide), hr3_lo (-3) (by decide),
      hr4_lo (-2) (by decide)] at h
    linear_combination h
  · have h := J3_at (-3); norm_num at h; linear_combination h
  · have h := J3_at (-2); norm_num at h
    rw [hr3_hi 1 (by decide), hr4_hi 1 (by decide)] at h; linear_combination h
  · have h := J2_at (-5); norm_num at h
    rw [hr0_lo (-4) (by decide), hr1_lo (-4) (by decide), hr2_lo (-4) (by decide),
      hr2_lo (-3) (by decide), hr3_lo (-3) (by decide)] at h
    linear_combination h
  · have h := J2_at (-4); norm_num at h; rw [hr2_lo (-3) (by decide)] at h; linear_combination h
  · have h := J2_at (-3); norm_num at h; linear_combination h
  · have h := J2_at (-2); norm_num at h
    rw [hr2_hi 1 (by decide), hr3_hi 1 (by decide)] at h; linear_combination h
  · have h := J1_at (-6); norm_num at h
    rw [hr0_lo (-5) (by decide), hr0_lo (-4) (by decide), hr1_lo (-5) (by decide),
      hr1_lo (-4) (by decide), hr2_lo (-4) (by decide), hr2_lo (-3) (by decide)] at h
    linear_combination h
  · have h := J1_at (-5); norm_num at h
    rw [hr0_lo (-4) (by decide), hr1_lo (-4) (by decide), hr2_lo (-3) (by decide)] at h
    linear_combination h
  · have h := J1_at (-4); norm_num at h; linear_combination h
  · have h := J1_at (-3); norm_num at h; linear_combination h
  · have h := J0_at (-6); norm_num at h
    rw [hr0_lo (-5) (by decide), hr0_lo (-4) (by decide), hr1_lo (-4) (by decide)] at h
    linear_combination h
  · have h := J0_at (-5); norm_num at h
    rw [hr0_lo (-4) (by decide)] at h; linear_combination h
  · have h := J0_at (-2); norm_num at h
    rw [hr0_hi 1 (by decide), hr1_hi 1 (by decide)] at h; linear_combination h
  · exact hP0m2'
  · exact hP0m1'

/- Main L1 contradiction for `(5, 7)` polynomials after `realizeK 3` and rescaling. -/
set_option maxHeartbeats 5000000 in
private theorem deg57_L1_contra {p4 p3 p2 p1 p0 r6 r5 r4 r3 r2 r1 r0 : L1 k} {c' : k}
    (hc' : c' ≠ 0)
    (hp4_lo : ∀ n : ℤ, n < 12 → p4.coeff n = 0)
    (hp4_hi : ∀ n : ℤ, 16 < n → p4.coeff n = 0)
    (hp4_top : p4.coeff 16 ≠ 0)
    (hp3_lo : ∀ n : ℤ, n < 8 → p3.coeff n = 0)
    (hp2_lo : ∀ n : ℤ, n < 5 → p2.coeff n = 0)
    (hp1_lo : ∀ n : ℤ, n < 1 → p1.coeff n = 0)
    (hp0_lo : ∀ n : ℤ, n < 0 → p0.coeff n = 0)
    (hjac : L1jac
      (C (single 15 1) * X ^ 5 + C p4 * X ^ 4 + C p3 * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0)
      (C (single 21 1) * X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
       C r2 * X ^ 2 + C r1 * X + C r0) =
      C (single 0 c') * X) : False := by
  let h : L1 k := single (-15 : ℤ) ((1 : k) / 5) * p4
  have hp4_eq : p4 = single (15 : ℤ) (5 : k) * h := by
    dsimp only [h]
    rw [← mul_assoc, L1_single_mul_single]
    have h1 : (15 : ℤ) + -15 = 0 := by decide
    have h2 : (5 : k) * ((1 : k) / 5) = 1 := by norm_num
    rw [h1, h2]
    change p4 = (1 : L1 k) * p4
    rw [one_mul]
  have hh_lo : ∀ n : ℤ, n < -3 → h.coeff n = 0 := fun n hn => by
    dsimp only [h]; rw [L1_single_mul_coeff, hp4_lo (n - (-15)) (by omega), mul_zero]
  have hh_hi : ∀ n : ℤ, 1 < n → h.coeff n = 0 := fun n hn => by
    dsimp only [h]; rw [L1_single_mul_coeff, hp4_hi (n - (-15)) (by omega), mul_zero]
  have hh_top : h.coeff 1 ≠ 0 := by
    dsimp only [h]; rw [L1_single_mul_coeff, show (1 : ℤ) - (-15) = 16 by decide]
    exact mul_ne_zero (by norm_num) hp4_top
  set P_L : (L1 k)[X] :=
    C (single 15 1) * X ^ 5 + C p4 * X ^ 4 + C p3 * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0
  set Q_L : (L1 k)[X] :=
    C (single 21 1) * X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
    C r2 * X ^ 2 + C r1 * X + C r0
  set A : (L1 k)[X] := C (single (-3 : ℤ) (1 : k)) * X + C (-h)
  set P_Z : (L1 k)[X] := P_L.comp A
  set Q_Z : (L1 k)[X] := Q_L.comp A
  have hjacZ : L1jac P_Z Q_Z = C (single (-6 : ℤ) c') * X - C (single (-3 : ℤ) c' * h) := by
    dsimp only [P_Z, Q_Z, A]
    rw [L1jac_comp_linear, hjac]
    simp only [mul_comp, C_comp, X_comp, map_neg]
    have ht1 : C (single (-3 : ℤ) (1 : k)) * (C (single (0 : ℤ) c') * (C (single (-3 : ℤ) 1) * X)) =
        C (single (-6 : ℤ) c') * X := by
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, L1_single_mul_single, L1_single_mul_single]
      norm_num
    have ht2 : C (single (-3 : ℤ) (1 : k)) * (C (single (0 : ℤ) c') * -C h) =
        -C (single (-3 : ℤ) c' * h) := by
      rw [mul_neg _ (C h), mul_neg, ← mul_assoc, ← map_mul, ← map_mul, L1_single_mul_single]
      norm_num
    rw [mul_add, mul_add, ht1, ht2, sub_eq_add_neg]
  let a3 : L1 k := single (-9 : ℤ) 1 * p3 - single (6 : ℤ) 10 * (h ^ 2)
  let a2 : L1 k := single (-6 : ℤ) 1 * p2 - single (-6 : ℤ) 3 * (p3 * h) + single (9 : ℤ) 20 * (h ^ 3)
  let a1 : L1 k := single (-3 : ℤ) 1 * p1 - single (-3 : ℤ) 2 * (p2 * h) +
    single (-3 : ℤ) 3 * (p3 * (h ^ 2)) - single (12 : ℤ) 15 * (h ^ 4)
  let a0 : L1 k := p0 - p1 * h + p2 * (h ^ 2) - p3 * (h ^ 3) + single (15 : ℤ) 4 * (h ^ 5)
  have hPZ_eq : P_Z = X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0 := by
    have hs1 : (single (15 : ℤ) (1 : k) : L1 k) * single (-3 : ℤ) 1 ^ 5 = 1 := by
      rw [single_pow, nsmul_eq_mul, one_pow, L1_single_mul_single]; norm_num
    have hs2 : (single (15 : ℤ) (1 : k) : L1 k) * single (-3 : ℤ) 1 ^ 4 = single 3 1 := by
      rw [single_pow, nsmul_eq_mul, one_pow, L1_single_mul_single]; norm_num
    have hs3 : (single (15 : ℤ) (1 : k) : L1 k) * single (-3 : ℤ) 1 ^ 3 = single 6 1 := by
      rw [single_pow, nsmul_eq_mul, one_pow, L1_single_mul_single]; norm_num
    have hs4 : (single (15 : ℤ) (1 : k) : L1 k) * single (-3 : ℤ) 1 ^ 2 = single 9 1 := by
      rw [single_pow, nsmul_eq_mul, one_pow, L1_single_mul_single]; norm_num
    have hs5 : (single (15 : ℤ) (1 : k) : L1 k) * single (-3 : ℤ) 1 = single 12 1 := by
      rw [L1_single_mul_single]; norm_num
    have h_m9 : (single (-3 : ℤ) (1 : k) : L1 k) ^ 3 = single (-9) 1 := by
      rw [single_pow, nsmul_eq_mul, one_pow]; norm_num
    have h_m6 : (single (-3 : ℤ) (1 : k) : L1 k) ^ 2 = single (-6) 1 := by
      rw [single_pow, nsmul_eq_mul, one_pow]; norm_num
    have hnat_mul : ∀ (m : ℤ) (n : ℕ), (single m (n : k) : L1 k) = (n : L1 k) * single m 1 := fun m n => by
      rw [← L1_single_zero_nat n, L1_single_mul_single, zero_add, mul_one]
    have hC1 : C (single (15 : ℤ) (1 : k)) * C (single (-3 : ℤ) 1 ^ 5) = 1 := by
      rw [← map_mul, hs1, map_one]
    have hC2 : C (single (15 : ℤ) (1 : k)) * C (single (-3 : ℤ) 1 ^ 4) = C (single 3 1) := by
      rw [← map_mul, hs2]
    have hC3 : C (single (15 : ℤ) (1 : k)) * C (single (-3 : ℤ) 1 ^ 3) = C (single 6 1) := by
      rw [← map_mul, hs3]
    have hC4 : C (single (15 : ℤ) (1 : k)) * C (single (-3 : ℤ) 1 ^ 2) = C (single 9 1) := by
      rw [← map_mul, hs4]
    have hC5 : C (single (15 : ℤ) (1 : k)) * C (single (-3 : ℤ) 1) = C (single 12 1) := by
      rw [← map_mul, hs5]
    dsimp only [P_Z, P_L, A, a3, a2, a1, a0]
    rw [hp4_eq]
    simp only [add_comp, mul_comp, pow_comp, C_comp, X_comp]
    have hpow : ∀ (x y : (L1 k)[X]),
        (x + y) ^ 5 = x ^ 5 + 5 * x ^ 4 * y + 10 * x ^ 3 * y ^ 2 + 10 * x ^ 2 * y ^ 3 + 5 * x * y ^ 4 + y ^ 5 ∧
        (x + y) ^ 4 = x ^ 4 + 4 * x ^ 3 * y + 6 * x ^ 2 * y ^ 2 + 4 * x * y ^ 3 + y ^ 4 ∧
        (x + y) ^ 3 = x ^ 3 + 3 * x ^ 2 * y + 3 * x * y ^ 2 + y ^ 3 ∧
        (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := fun x y => ⟨by ring, by ring, by ring, by ring⟩
    obtain ⟨hp5, hp4, hp3, hp2⟩ := hpow (C (single (-3 : ℤ) (1 : k)) * X) (C (-h))
    rw [hp5, hp4, hp3, hp2]
    have h15_5 : (single (15 : ℤ) (5 : k) : L1 k) = 5 * single 15 1 := by simpa using hnat_mul 15 5
    have h6_10 : (single (6 : ℤ) (10 : k) : L1 k) = 10 * single 6 1 := by simpa using hnat_mul 6 10
    have h9_20 : (single (9 : ℤ) (20 : k) : L1 k) = 20 * single 9 1 := by simpa using hnat_mul 9 20
    have h12_15 : (single (12 : ℤ) (15 : k) : L1 k) = 15 * single 12 1 := by simpa using hnat_mul 12 15
    have h15_4 : (single (15 : ℤ) (4 : k) : L1 k) = 4 * single 15 1 := by simpa using hnat_mul 15 4
    have hm6_3 : (single (-6 : ℤ) (3 : k) : L1 k) = 3 * single (-6) 1 := by simpa using hnat_mul (-6) 3
    have hm3_2 : (single (-3 : ℤ) (2 : k) : L1 k) = 2 * single (-3) 1 := by simpa using hnat_mul (-3) 2
    have hm3_3 : (single (-3 : ℤ) (3 : k) : L1 k) = 3 * single (-3) 1 := by simpa using hnat_mul (-3) 3
    rw [h15_5, h6_10, h9_20, h12_15, h15_4, hm6_3, hm3_2, hm3_3]
    simp only [mul_pow, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    simp only [map_pow] at hC1 hC2 hC3 hC4 hC5
    have hm9 := congrArg C h_m9; have hm6 := congrArg C h_m6
    rw [map_pow] at hm9 hm6
    rw [← hm9, ← hm6]
    linear_combination
      (X ^ 5 - 5 * X ^ 4 * C h + 5 * X ^ 4 * C h) * hC1 - 10 * C h ^ 2 * X ^ 3 * hC3 + 20 * C h ^ 3 * X ^ 2 * hC4 - 15 * C h ^ 4 * X * hC5
  have hQZ_deg : Q_Z.natDegree ≤ 7 := by
    have hQ_deg : Q_L.natDegree ≤ 7 := by dsimp only [Q_L]; compute_degree!
    have hA_deg : A.natDegree ≤ 1 := by dsimp only [A]; compute_degree!
    exact le_trans natDegree_comp_le (by nlinarith)
  have hQZ_c7 : Q_Z.coeff 7 = 1 := by
    have hQ_sub : ((C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
        C r2 * X ^ 2 + C r1 * X + C r0).comp A).coeff 7 = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      have h1 : (C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
          C r2 * X ^ 2 + C r1 * X + C r0).natDegree ≤ 6 := by compute_degree!
      have hA_deg : A.natDegree ≤ 1 := by dsimp only [A]; compute_degree!
      exact lt_of_le_of_lt natDegree_comp_le (by nlinarith)
    have hlead : ((C (single (21 : ℤ) (1 : k)) * X ^ 7).comp A).coeff 7 = 1 := by
      rw [mul_comp, C_comp, pow_comp, X_comp]
      have hA7 : A ^ 7 = C (single (-3 : ℤ) (1 : k) ^ 7) * X ^ 7 +
          (A ^ 7 - C (single (-3 : ℤ) (1 : k) ^ 7) * X ^ 7) := by ring
      have hrem : (A ^ 7 - C (single (-3 : ℤ) (1 : k) ^ 7) * X ^ 7).natDegree ≤ 6 := by
        have hexp : A ^ 7 - C (single (-3 : ℤ) (1 : k) ^ 7) * X ^ 7 =
            7 * (C (single (-3 : ℤ) 1) * X) ^ 6 * C (-h) +
            21 * (C (single (-3 : ℤ) 1) * X) ^ 5 * C (-h) ^ 2 +
            35 * (C (single (-3 : ℤ) 1) * X) ^ 4 * C (-h) ^ 3 +
            35 * (C (single (-3 : ℤ) 1) * X) ^ 3 * C (-h) ^ 4 +
            21 * (C (single (-3 : ℤ) 1) * X) ^ 2 * C (-h) ^ 5 +
            7 * (C (single (-3 : ℤ) 1) * X) * C (-h) ^ 6 + C (-h) ^ 7 := by
          dsimp only [A]; rw [map_pow]; ring
        rw [hexp]; compute_degree!
      have hrem7 : (A ^ 7 - C (single (-3 : ℤ) (1 : k) ^ 7) * X ^ 7).coeff 7 = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hrem (by decide))
      rw [hA7, mul_add, Polynomial.coeff_add, coeff_C_mul (A ^ 7 - C (single (-3 : ℤ) (1 : k) ^ 7) * X ^ 7),
        hrem7,
        mul_zero, add_zero, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, if_pos rfl,
        single_pow, nsmul_eq_mul, one_pow, L1_single_mul_single]
      norm_num
    have hQsplit : Q_L = C (single 21 1) * X ^ 7 +
        (C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
         C r2 * X ^ 2 + C r1 * X + C r0) := by dsimp only [Q_L]; ring
    dsimp only [Q_Z]
    rw [hQsplit, add_comp, Polynomial.coeff_add, hlead, hQ_sub, add_zero]
  have hQZ_eq : Q_Z = X ^ 7 + C (Q_Z.coeff 6) * X ^ 6 + C (Q_Z.coeff 5) * X ^ 5 +
      C (Q_Z.coeff 4) * X ^ 4 + C (Q_Z.coeff 3) * X ^ 3 + C (Q_Z.coeff 2) * X ^ 2 +
      C (Q_Z.coeff 1) * X + C (Q_Z.coeff 0) := by
    ext i
    by_cases hi : i ≤ 7
    · interval_cases i <;> simp [hQZ_c7, coeff_X_pow, coeff_X]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q_Z.natDegree < i)]
      have hR : (X ^ 7 + C (Q_Z.coeff 6) * X ^ 6 + C (Q_Z.coeff 5) * X ^ 5 +
          C (Q_Z.coeff 4) * X ^ 4 + C (Q_Z.coeff 3) * X ^ 3 + C (Q_Z.coeff 2) * X ^ 2 +
          C (Q_Z.coeff 1) * X + C (Q_Z.coeff 0)).natDegree ≤ 7 := by compute_degree!
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
  rw [hPZ_eq, hQZ_eq] at hjacZ
  have hzero_coeff : ∀ j : ℕ, 4 ≤ j →
      (L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
        (X ^ 7 + C (Q_Z.coeff 6) * X ^ 6 + C (Q_Z.coeff 5) * X ^ 5 + C (Q_Z.coeff 4) * X ^ 4 +
         C (Q_Z.coeff 3) * X ^ 3 + C (Q_Z.coeff 2) * X ^ 2 + C (Q_Z.coeff 1) * X + C (Q_Z.coeff 0))).coeff j = 0 := by
    intro j hj
    rw [hjacZ, Polynomial.coeff_sub, coeff_C_mul_X, coeff_C,
      if_neg (by omega), if_neg (by omega), sub_self]
  obtain ⟨q6', q5', q4', q3', q2', q1', q0', c6, c4, c3, c2, c1, c0, hJeq', hsol⟩ :=
    deg5_solve_all (hzero_coeff 10 (by decide)) (hzero_coeff 9 (by decide))
      (hzero_coeff 8 (by decide)) (hzero_coeff 7 (by decide))
      (hzero_coeff 6 (by decide)) (hzero_coeff 5 (by decide)) (hzero_coeff 4 (by decide))
  have hjacZ' : L1jac (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0)
      (X ^ 7 + C q6' * X ^ 6 + C q5' * X ^ 5 + C q4' * X ^ 4 + C q3' * X ^ 3 +
       C q2' * X ^ 2 + C q1' * X + C q0') =
      C (single (-6 : ℤ) c') * X - C (single (-3 : ℤ) c' * h) :=
    hJeq'.trans hjacZ
  obtain ⟨ha3_hi, ha2_hi, ha1_hi, ha0_hi⟩ := deg5_no_positive_deg hh_hi hsol hjacZ'
  have hh2_lo : ∀ n : ℤ, n < -6 → (h ^ 2).coeff n = 0 := by rw [sq]; exact L1_mul_lower_bound hh_lo hh_lo
  have hh3_lo : ∀ n : ℤ, n < -9 → (h ^ 3).coeff n = 0 := by rw [pow_succ]; exact L1_mul_lower_bound hh2_lo hh_lo
  have hh4_lo : ∀ n : ℤ, n < -12 → (h ^ 4).coeff n = 0 := by rw [pow_succ]; exact L1_mul_lower_bound hh3_lo hh_lo
  have hh5_lo : ∀ n : ℤ, n < -15 → (h ^ 5).coeff n = 0 := by rw [pow_succ]; exact L1_mul_lower_bound hh4_lo hh_lo
  have ha3_lo : ∀ n : ℤ, n < -1 → a3.coeff n = 0 := fun n hn => by
    dsimp only [a3]
    rw [L1_coeff_sub, L1_single_mul_coeff, L1_single_mul_coeff,
      hp3_lo (n - (-9)) (by omega), hh2_lo (n - 6) (by omega)]; ring
  have ha2_lo : ∀ n : ℤ, n < -1 → a2.coeff n = 0 := fun n hn => by
    dsimp only [a2]
    have hp3h : ∀ m : ℤ, m < 5 → (p3 * h).coeff m = 0 := L1_mul_lower_bound hp3_lo hh_lo
    rw [L1_coeff_add, L1_coeff_sub, L1_single_mul_coeff, L1_single_mul_coeff, L1_single_mul_coeff,
      hp2_lo (n - (-6)) (by omega), hp3h (n - (-6)) (by omega), hh3_lo (n - 9) (by omega)]; ring
  have ha1_lo : ∀ n : ℤ, n < -2 → a1.coeff n = 0 := fun n hn => by
    dsimp only [a1]
    have hp2h : ∀ m : ℤ, m < 2 → (p2 * h).coeff m = 0 := L1_mul_lower_bound hp2_lo hh_lo
    have hp3h2 : ∀ m : ℤ, m < 2 → (p3 * (h ^ 2)).coeff m = 0 := L1_mul_lower_bound hp3_lo hh2_lo
    rw [L1_coeff_sub, L1_coeff_add, L1_coeff_sub, L1_single_mul_coeff, L1_single_mul_coeff,
      L1_single_mul_coeff, L1_single_mul_coeff,
      hp1_lo (n - (-3)) (by omega), hp2h (n - (-3)) (by omega), hp3h2 (n - (-3)) (by omega),
      hh4_lo (n - 12) (by omega)]; ring
  have ha0_lo : ∀ n : ℤ, n < -2 → a0.coeff n = 0 := fun n hn => by
    dsimp only [a0]
    have hp1h : ∀ m : ℤ, m < -2 → (p1 * h).coeff m = 0 := L1_mul_lower_bound hp1_lo hh_lo
    have hp2h2 : ∀ m : ℤ, m < -1 → (p2 * (h ^ 2)).coeff m = 0 := L1_mul_lower_bound hp2_lo hh2_lo
    have hp3h3 : ∀ m : ℤ, m < -1 → (p3 * (h ^ 3)).coeff m = 0 := L1_mul_lower_bound hp3_lo hh3_lo
    rw [L1_coeff_add, L1_coeff_sub, L1_coeff_add, L1_coeff_sub, L1_single_mul_coeff,
      hp0_lo n (by omega), hp1h n hn, hp2h2 n (by omega), hp3h3 n (by omega),
      hh5_lo (n - 15) (by omega)]; ring
  have heval_p0 : (X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0).eval (single 3 1 * h) = p0 := by
    rw [← hPZ_eq]
    dsimp only [P_Z]
    rw [eval_comp]
    have hA_eval : A.eval (single 3 1 * h) = 0 := by
      dsimp only [A]
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C, ← mul_assoc, L1_single_mul_single]
      have h0 : (-3 : ℤ) + 3 = 0 := by decide
      rw [h0, mul_one]; change (1 : L1 k) * h + -h = 0
      rw [one_mul, add_neg_cancel]
    rw [hA_eval]
    dsimp only [P_L]
    simp [eval_add, eval_mul, eval_pow, eval_C, eval_X]
  have hP0m2 : ((X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0).eval (single 3 1 * h)).coeff (-2) = 0 := by
    rw [heval_p0]; exact hp0_lo (-2) (by decide)
  have hP0m1 : ((X ^ 5 + C a3 * X ^ 3 + C a2 * X ^ 2 + C a1 * X + C a0).eval (single 3 1 * h)).coeff (-1) = 0 := by
    rw [heval_p0]; exact hp0_lo (-1) (by decide)
  exact deg5_step2_contra hc' hh_lo hh_top ha3_lo ha3_hi ha2_lo ha2_hi ha1_lo ha1_hi ha0_lo ha0_hi
    hsol hjacZ' hP0m2 hP0m1

end Step2FiniteLaurent

/-! ### Part 4: Geometry Reduction and Main Exclusion Theorem -/

section Case80112Main

omit [CharZero k] [IsAlgClosed k] in
private theorem poly_eq_C_mul_pow_of_rootMult_80 {R : k[X]} {α : k} {d : ℕ}
    (hR : R ≠ 0) (hdeg : R.natDegree = d) (hrm : R.rootMultiplicity α = d) :
    ∃ a : k, a ≠ 0 ∧ R = C a * (X - C α) ^ d := by
  obtain ⟨S, hS⟩ := pow_rootMultiplicity_dvd R α
  rw [hrm] at hS
  have hS_ne : S ≠ 0 := by intro h; apply hR; rw [hS, h, mul_zero]
  have hS_deg : S.natDegree = 0 := by
    have h1 := congrArg natDegree hS
    rw [hdeg, natDegree_mul (pow_ne_zero d (X_sub_C_ne_zero α)) hS_ne, natDegree_pow,
      natDegree_X_sub_C, mul_one] at h1
    omega
  have hS_C : S = C (S.coeff 0) := eq_C_of_natDegree_eq_zero hS_deg
  have ha_ne : S.coeff 0 ≠ 0 := by
    intro h; apply hS_ne; rw [hS_C, h, map_zero]
  refine ⟨S.coeff 0, ha_ne, ?_⟩
  rw [hS, mul_comm]
  conv_lhs => rw [hS_C]

omit [CharZero k] [IsAlgClosed k] in
private theorem rootMultiplicity_pow_80 (f : k[X]) (hf : f ≠ 0) (z : k) :
    ∀ n : ℕ, (f ^ n).rootMultiplicity z = n * f.rootMultiplicity z
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hf) hf),
      rootMultiplicity_pow_80 f hf z n, Nat.succ_mul]

/- Excludes the corner `(p, q) = (5, 7), (a, b) = (4, 12)` (`deg = (80, 112)`). -/
set_option maxHeartbeats 5000000 in
theorem exclude_4_12_57 {P Q : Plane k} (s0 : StandardPQ P Q 5 7 4 12) : False := by
  obtain ⟨P', Q', s, hcorner1, hQ_cap1, hQ_corner, hQ_supp⟩ := s0.diagonal_center
  obtain ⟨c, hc, hj⟩ := rotated_bracket (P := P') (Q := Q') s.jacobian
  obtain ⟨dx, dy, g, u, v, f, l, step, hg_root, _⟩ := s.record
  obtain ⟨hx, hy, hg⟩ := step_4_12_57 step
  change 4 - dx = 1 at hx; change 12 - dy = 0 at hy
  have hdy_le : dy ≤ 12 := l.bound
  have hdx : dx = 3 := by omega
  have hdy : dy = 12 := by omega
  subst hdx; subst hdy; subst hg
  obtain ⟨u_root, hu_ne, hu_rm⟩ := hg_root.resolve_left (by decide)
  have hrowP_emb : RowAt 4 (-1) (embed P') 20 (C u * f ^ 5) :=
    reweight (r := 4) (t := -1) (e := 20) (by decide) (by decide) (by simp [start]) (by simp [start]) l.face.left
  have hrowQ_emb : RowAt 4 (-1) (embed Q') 28 (C v * f ^ 7) :=
    reweight (r := 4) (t := -1) (e := 28) (by decide) (by decide) (by simp [start]) (by simp [start]) l.face.right
  obtain ⟨Rp, hRp_eq, hrowP_rot⟩ :=
    rotate_face_general (A := 1) (B := 4) (M := 5) (by decide) (by decide) (by decide) hrowP_emb
  obtain ⟨Rq, hRq_eq, hrowQ_rot⟩ :=
    rotate_face_general (A := 1) (B := 4) (M := 7) (by decide) (by decide) (by decide) hrowQ_emb
  let α : k := u_root ^ 4
  have hα_ne : α ≠ 0 := pow_ne_zero 4 hu_ne
  have hRp_ne : Rp ≠ 0 := by intro h; apply hrowP_emb.nz; rw [hRp_eq, h, zero_comp]
  have hRq_ne : Rq ≠ 0 := by intro h; apply hrowQ_emb.nz; rw [hRq_eq, h, zero_comp]
  have hf_deg : f.natDegree = 12 := l.face.degree
  have hRp_deg : Rp.natDegree = 15 := by
    have h1 := congrArg natDegree hRp_eq
    rw [natDegree_C_mul l.face.scaleP, natDegree_pow, hf_deg, natDegree_comp, natDegree_X_pow] at h1
    omega
  have hRq_deg : Rq.natDegree = 21 := by
    have h1 := congrArg natDegree hRq_eq
    rw [natDegree_C_mul l.face.scaleQ, natDegree_pow, hf_deg, natDegree_comp, natDegree_X_pow] at h1
    omega
  have hRp_rm : Rp.rootMultiplicity α = 15 := by
    have h1 : (C u * f ^ 5).rootMultiplicity u_root = 15 := by
      rw [rootMultiplicity_C_mul l.face.scaleP, rootMultiplicity_pow_80 f l.face.root u_root 5, hu_rm]
    rw [hRp_eq, pullback_order hRp_ne hu_ne (by decide : 0 < 4)] at h1
    exact h1
  have hRq_rm : Rq.rootMultiplicity α = 21 := by
    have h1 : (C v * f ^ 7).rootMultiplicity u_root = 21 := by
      rw [rootMultiplicity_C_mul l.face.scaleQ, rootMultiplicity_pow_80 f l.face.root u_root 7, hu_rm]
    rw [hRq_eq, pullback_order hRq_ne hu_ne (by decide : 0 < 4)] at h1
    exact h1
  obtain ⟨aP, haP_ne, hRp_form⟩ := poly_eq_C_mul_pow_of_rootMult_80 hRp_ne hRp_deg hRp_rm
  obtain ⟨aQ, haQ_ne, hRq_form⟩ := poly_eq_C_mul_pow_of_rootMult_80 hRq_ne hRq_deg hRq_rm
  have hmainP : RowAt (-1) 4 (rotated P') 20 (C aP * X ^ 5 * (X - C α) ^ 15) := by
    have h1 : X ^ 5 * Rp.comp (X ^ 1) = C aP * X ^ 5 * (X - C α) ^ 15 := by
      rw [pow_one, comp_X, hRp_form, ← mul_assoc, mul_comm (X ^ 5)]
    change RowAt (-1) 4 (rotated P') 20 _ at hrowP_rot
    rwa [h1] at hrowP_rot
  have hmainQ : RowAt (-1) 4 (rotated Q') 28 (C aQ * X ^ 7 * (X - C α) ^ 21) := by
    have h1 : X ^ 7 * Rq.comp (X ^ 1) = C aQ * X ^ 7 * (X - C α) ^ 21 := by
      rw [pow_one, comp_X, hRq_form, ← mul_assoc, mul_comm (X ^ 7)]
    change RowAt (-1) 4 (rotated Q') 28 _ at hrowQ_rot
    rwa [h1] at hrowQ_rot
  have hF_supp0 : ∀ e ∈ (rotated P').coeff.support, e.2 ≤ 5 * 4 := by
    intro e he
    rw [rotated_support] at he
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp he
    exact (s.left w hw).1
  have hgF_deg : (C aP * X ^ 5 * (X - C α) ^ 15).natDegree = 5 * 4 := by
    have h1 : C aP * X ^ 5 ≠ 0 := mul_ne_zero (C_ne_zero.mpr haP_ne) (pow_ne_zero 5 X_ne_zero)
    rw [natDegree_mul h1 (pow_ne_zero 15 (X_sub_C_ne_zero α)), natDegree_C_mul haP_ne,
      natDegree_X_pow, natDegree_pow, natDegree_X_sub_C]
  have hdiv_full : ∀ m : ℕ, 20 ∣ (4 - 1) * m → 5 ∣ m → 5 * 4 ∣ m := by
    intro m h20 _
    exact (by decide : Nat.Coprime 20 3).dvd_of_dvd_mul_left h20
  obtain ⟨β, hF1_cap3, hG1_cap3, hF1_row4, _, _, hjac1⟩ :=
    advance_to_three (p := 5) (q := 7) (a := 4) (A := 1) (B := 4) (d0 := 20)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hmainP hgF_deg (by decide) (by simp [IsRoot]) (by simp [IsRoot]) hα_ne.symm
      hdiv_full hcorner1 hF_supp0 hQ_cap1 hQ_corner hQ_supp hc hj
  let F1 : L k := shiftMap 2 β (rotated P')
  let G1 : L k := shiftMap 2 β (rotated Q')
  have hG1_row4 : RowAt (-1) 4 G1 28 (C aQ * X ^ 7 * (X - C α) ^ 21) :=
    shiftMap_preserves_neg_face (A := 1) (B := 4) (N := 2) (by decide) (by decide) hmainQ
  let F2 : L k := shiftMap 4 α F1
  let G2 : L k := shiftMap 4 α G1
  have hF2_cap3 : capped 1 (-3) 0 F2 := shiftMap_preserves_capped_below (K := 3) (N := 4) (by decide) α hF1_cap3
  have hG2_cap3 : capped 1 (-3) 0 G2 := shiftMap_preserves_capped_below (K := 3) (N := 4) (by decide) α hG1_cap3
  have hF2_row4 : RowAt (-1) 4 F2 20 (C aP * (X + C α) ^ 5 * X ^ 15) := by
    have h := shiftMap_self_row α hF1_row4
    have hcomp : (C aP * X ^ 5 * (X - C α) ^ 15).comp (X + C α) = C aP * (X + C α) ^ 5 * X ^ 15 := by
      simp only [mul_comp, C_comp, pow_comp, sub_comp, X_comp, add_sub_cancel_right]
    rwa [hcomp] at h
  have hG2_row4 : RowAt (-1) 4 G2 28 (C aQ * (X + C α) ^ 7 * X ^ 21) := by
    have h := shiftMap_self_row α hG1_row4
    have hcomp : (C aQ * X ^ 7 * (X - C α) ^ 21).comp (X + C α) = C aQ * (X + C α) ^ 7 * X ^ 21 := by
      simp only [mul_comp, C_comp, pow_comp, sub_comp, X_comp, add_sub_cancel_right]
    rwa [hcomp] at h
  have hjac2 : jac F2 G2 = single (0, 0) c := by
    dsimp only [F2, G2]; rw [shiftMap_jac, hjac1, shiftMap_constant]
  have hF2_corn : F2.coeff (((5 * 8 : ℕ) : ℤ), 5 * 3) ≠ 0 := by
    have hc15 := topRow_coeff (ρ := -1) (σ := 4) (d := ((20 : ℕ) : ℤ)) (by decide)
      (i := 40) (j := 15) (by simp [wt]) F2
    rw [hF2_row4.row] at hc15
    change F2.coeff (40, 15) ≠ 0
    rw [← hc15, mul_comm (C aP * (X + C α) ^ 5), coeff_X_pow_mul', if_pos (le_refl 15),
      Nat.sub_self, coeff_C_mul, coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_X, eval_C, zero_add]
    exact mul_ne_zero haP_ne (pow_ne_zero 5 hα_ne)
  have hG2_corn : G2.coeff (((7 * 8 : ℕ) : ℤ), 7 * 3) ≠ 0 := by
    have hc21 := topRow_coeff (ρ := -1) (σ := 4) (d := ((28 : ℕ) : ℤ)) (by decide)
      (i := 56) (j := 21) (by simp [wt]) G2
    rw [hG2_row4.row] at hc21
    change G2.coeff (56, 21) ≠ 0
    rw [← hc21, mul_comm (C aQ * (X + C α) ^ 7), coeff_X_pow_mul', if_pos (le_refl 21),
      Nat.sub_self, coeff_C_mul, coeff_zero_eq_eval_zero, eval_pow, eval_add, eval_X, eval_C, zero_add]
    exact mul_ne_zero haQ_ne (pow_ne_zero 7 hα_ne)
  have hF2_clear : ∀ e ∈ F2.coeff.support,
      wt (-1) 4 e = (5 : ℤ) * ((-1) * (8 : ℤ) + 4 * (3 : ℤ)) → 5 * 3 ≤ e.2 := by
    intro e he hwt
    have hnz := Finsupp.mem_support_iff.mp he
    have hc_eq := topRow_coeff (ρ := -1) (σ := 4) (d := ((20 : ℕ) : ℤ)) (by decide)
      (i := e.1) (j := e.2) (by simpa using hwt) F2
    rw [hF2_row4.row] at hc_eq
    have hne : (C aP * (X + C α) ^ 5 * X ^ 15).coeff e.2 ≠ 0 := hc_eq.symm ▸ hnz
    rw [mul_comm (C aP * (X + C α) ^ 5), coeff_X_pow_mul'] at hne
    by_contra hlt
    rw [ite_eq_right (by omega)] at hne
    exact hne rfl
  have hG2_clear : ∀ e ∈ G2.coeff.support,
      wt (-1) 4 e = (7 : ℤ) * ((-1) * (8 : ℤ) + 4 * (3 : ℤ)) → 7 * 3 ≤ e.2 := by
    intro e he hwt
    have hnz := Finsupp.mem_support_iff.mp he
    have hc_eq := topRow_coeff (ρ := -1) (σ := 4) (d := ((28 : ℕ) : ℤ)) (by decide)
      (i := e.1) (j := e.2) (by simpa using hwt) G2
    rw [hG2_row4.row] at hc_eq
    have hne : (C aQ * (X + C α) ^ 7 * X ^ 21).coeff e.2 ≠ 0 := hc_eq.symm ▸ hnz
    rw [mul_comm (C aQ * (X + C α) ^ 7), coeff_X_pow_mul'] at hne
    by_contra hlt
    rw [ite_eq_right (by omega)] at hne
    exact hne rfl
  have ⟨hF2_cap_m13, hG2_cap_m13⟩ :=
    coprime_lower_sweep (p := 5) (q := 7) (i0 := 8) (j0 := 3) (Rhi := 1) (Shi := 4) (Rlo := 1) (Slo := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun n => by omega)
      (by simpa using hF2_row4.cap) (by simpa using hG2_row4.cap)
      hF2_clear hG2_clear hF2_corn hG2_corn hc hjac2
  obtain ⟨γ, a3, b3, ha3_ne, hb3_ne, hF3_row3_raw, hG3_row3_raw, hF3_corn, hG3_corn,
      hF3_clear, hG3_clear, hjac3⟩ :=
    integer_slope_shift (p := 5) (q := 7) (i0 := 8) (j0 := 3) (n := 3) (Rhi := 1) (Shi := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (by simpa using hF2_row4.cap) (by simpa using hG2_row4.cap)
      hF2_cap_m13 hG2_cap_m13 hF2_corn hG2_corn hc hjac2
  let F3 : L k := shiftMap 3 γ F2
  let G3 : L k := shiftMap 3 γ G2
  have hF3_row3 : RowAt (-1) 3 F3 5 (C a3 * X ^ 15) := by simpa using hF3_row3_raw
  have hG3_row3 : RowAt (-1) 3 G3 7 (C b3 * X ^ 21) := by simpa using hG3_row3_raw
  have hF3_cap_below : capped 1 (-3) 0 F3 := shiftMap_preserves_capped_below (K := 3) (N := 3) (by decide) γ hF2_cap3
  have hG3_cap_below : capped 1 (-3) 0 G3 := shiftMap_preserves_capped_below (K := 3) (N := 3) (by decide) γ hG2_cap3
  have hF3_row4 : RowAt (-1) 4 F3 20 (C aP * (X + C α) ^ 5 * X ^ 15) :=
    shiftMap_preserves_neg_face (A := 1) (B := 4) (N := 3) (by decide) (by decide) hF2_row4
  have ⟨hF3_cap719, _⟩ :=
    coprime_lower_sweep (p := 5) (q := 7) (i0 := 8) (j0 := 3) (Rhi := 1) (Shi := 3) (Rlo := 7) (Slo := 19)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun n => by omega)
      (by simpa using hF3_row3.cap) (by simpa using hG3_row3.cap)
      hF3_clear hG3_clear hF3_corn hG3_corn hc hjac3
  obtain ⟨P0, hP0_ins, hP0_coeff⟩ := realizeK 3 F3 hF3_cap_below
  obtain ⟨Q0, hQ0_ins, hQ0_coeff⟩ := realizeK 3 G3 hG3_cap_below
  have hjac0 : jac9 P0 Q0 = monomial 1 (C (-c)) :=
    realizeK_jac (K := 3) (by decide) hP0_ins hQ0_ins hjac3
  have hP0_hi : ∀ i : ℕ, 5 < i → P0.coeff i = 0 := by
    intro i hi; ext j; rw [hP0_coeff, Polynomial.coeff_zero]; by_contra hne
    have hc5 := hF3_row3.cap _ (Finsupp.mem_support_iff.mpr hne); simp only [wt] at hc5; omega
  have hQ0_hi : ∀ i : ℕ, 7 < i → Q0.coeff i = 0 := by
    intro i hi; ext j; rw [hQ0_coeff, Polynomial.coeff_zero]; by_contra hne
    have hc7 := hG3_row3.cap _ (Finsupp.mem_support_iff.mpr hne); simp only [wt] at hc7; omega
  have hP0_c5 : P0.coeff 5 = C a3 * X ^ 15 := by
    ext j; rw [hP0_coeff]
    have ht := topRow_coeff (ρ := -1) (σ := 3) (d := ((5 : ℕ) : ℤ)) (by decide)
      (i := ((3 : ℕ) : ℤ) * (j : ℤ) - ((5 : ℕ) : ℤ)) (j := j) (by simp [wt]) F3
    rw [hF3_row3.row] at ht; exact ht.symm
  have hQ0_c7 : Q0.coeff 7 = C b3 * X ^ 21 := by
    ext j; rw [hQ0_coeff]
    have ht := topRow_coeff (ρ := -1) (σ := 3) (d := ((7 : ℕ) : ℤ)) (by decide)
      (i := ((3 : ℕ) : ℤ) * (j : ℤ) - ((7 : ℕ) : ℤ)) (j := j) (by simp [wt]) G3
    rw [hG3_row3.row] at ht; exact ht.symm
  have hP0_expand : P0 = C (C a3 * X ^ 15) * X ^ 5 + C (P0.coeff 4) * X ^ 4 +
      C (P0.coeff 3) * X ^ 3 + C (P0.coeff 2) * X ^ 2 + C (P0.coeff 1) * X + C (P0.coeff 0) := by
    apply Polynomial.ext; intro i
    by_cases hi : i ≤ 5
    · interval_cases i <;> simp only [Polynomial.coeff_add, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add, hP0_c5, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    · rw [hP0_hi i (by omega)]
      have hR : (C (C a3 * X ^ 15) * X ^ 5 + C (P0.coeff 4) * X ^ 4 +
          C (P0.coeff 3) * X ^ 3 + C (P0.coeff 2) * X ^ 2 +
          C (P0.coeff 1) * X + C (P0.coeff 0)).natDegree ≤ 5 := by compute_degree!
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR (by omega))]
  have hQ0_expand : Q0 = C (C b3 * X ^ 21) * X ^ 7 + C (Q0.coeff 6) * X ^ 6 +
      C (Q0.coeff 5) * X ^ 5 + C (Q0.coeff 4) * X ^ 4 + C (Q0.coeff 3) * X ^ 3 +
      C (Q0.coeff 2) * X ^ 2 + C (Q0.coeff 1) * X + C (Q0.coeff 0) := by
    apply Polynomial.ext; intro i
    by_cases hi : i ≤ 7
    · interval_cases i <;> simp only [Polynomial.coeff_add, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add, hQ0_c7, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    · rw [hQ0_hi i (by omega)]
      have hR : (C (C b3 * X ^ 21) * X ^ 7 + C (Q0.coeff 6) * X ^ 6 +
          C (Q0.coeff 5) * X ^ 5 + C (Q0.coeff 4) * X ^ 4 + C (Q0.coeff 3) * X ^ 3 +
          C (Q0.coeff 2) * X ^ 2 + C (Q0.coeff 1) * X + C (Q0.coeff 0)).natDegree ≤ 7 := by
        compute_degree!
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR (by omega))]
  let p4 : L1 k := single 0 a3⁻¹ * embedY (P0.coeff 4)
  let p3 : L1 k := single 0 a3⁻¹ * embedY (P0.coeff 3)
  let p2 : L1 k := single 0 a3⁻¹ * embedY (P0.coeff 2)
  let p1 : L1 k := single 0 a3⁻¹ * embedY (P0.coeff 1)
  let p0 : L1 k := single 0 a3⁻¹ * embedY (P0.coeff 0)
  let r6 : L1 k := single 0 b3⁻¹ * embedY (Q0.coeff 6)
  let r5 : L1 k := single 0 b3⁻¹ * embedY (Q0.coeff 5)
  let r4 : L1 k := single 0 b3⁻¹ * embedY (Q0.coeff 4)
  let r3 : L1 k := single 0 b3⁻¹ * embedY (Q0.coeff 3)
  let r2 : L1 k := single 0 b3⁻¹ * embedY (Q0.coeff 2)
  let r1 : L1 k := single 0 b3⁻¹ * embedY (Q0.coeff 1)
  let r0 : L1 k := single 0 b3⁻¹ * embedY (Q0.coeff 0)
  have hliftC : ∀ r : k[X], liftL1 (C r) = C (embedY r) := fun r => by simp [liftL1]
  have hliftX : liftL1 (X : Polynomial (Polynomial k)) = X := by simp [liftL1]
  have hP_lift : C (single 0 a3⁻¹) * liftL1 P0 =
      C (single 15 1) * X ^ 5 + C p4 * X ^ 4 + C p3 * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0 := by
    conv_lhs => rw [hP0_expand]
    simp only [map_add liftL1, map_mul liftL1, map_pow liftL1, hliftC, hliftX, mul_add]
    have hC15 : single 0 a3⁻¹ * embedY (C a3 * X ^ 15) = single 15 1 := by
      rw [show C a3 * (X : k[X]) ^ 15 = monomial 15 a3 by rw [C_mul_X_pow_eq_monomial],
        embedY_monomial, L1_single_mul_single, zero_add, inv_mul_cancel₀ ha3_ne]
      norm_num
    dsimp only [p4, p3, p2, p1, p0]
    simp only [← mul_assoc, ← map_mul, hC15]
  have hQ_lift : C (single 0 b3⁻¹) * liftL1 Q0 =
      C (single 21 1) * X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
      C r2 * X ^ 2 + C r1 * X + C r0 := by
    conv_lhs => rw [hQ0_expand]
    simp only [map_add liftL1, map_mul liftL1, map_pow liftL1, hliftC, hliftX, mul_add]
    have hC21 : single 0 b3⁻¹ * embedY (C b3 * X ^ 21) = single 21 1 := by
      rw [show C b3 * (X : k[X]) ^ 21 = monomial 21 b3 by rw [C_mul_X_pow_eq_monomial],
        embedY_monomial, L1_single_mul_single, zero_add, inv_mul_cancel₀ hb3_ne]
      norm_num
    dsimp only [r6, r5, r4, r3, r2, r1, r0]
    simp only [← mul_assoc, ← map_mul, hC21]
  let c' : k := -(a3⁻¹ * b3⁻¹ * c)
  have hc'_ne : c' ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (inv_ne_zero ha3_ne) (inv_ne_zero hb3_ne)) hc)
  have hjacL : L1jac
      (C (single 15 1) * X ^ 5 + C p4 * X ^ 4 + C p3 * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0)
      (C (single 21 1) * X ^ 7 + C r6 * X ^ 6 + C r5 * X ^ 5 + C r4 * X ^ 4 + C r3 * X ^ 3 +
       C r2 * X ^ 2 + C r1 * X + C r0) =
      C (single 0 c') * X := by
    rw [← hP_lift, ← hQ_lift]
    have hscale : L1jac (C (single 0 a3⁻¹) * liftL1 P0) (C (single 0 b3⁻¹) * liftL1 Q0) =
        C (single 0 a3⁻¹ * single 0 b3⁻¹) * L1jac (liftL1 P0) (liftL1 Q0) := by
      simp only [L1jac, derivative_mul, derivative_C, zero_mul, zero_add, dYP_mul, dYP_C,
        dY_single_zero, map_zero, zero_mul, zero_add, map_mul]
      ring
    rw [hscale, ← liftL1_jac, hjac0]
    have hm1 : liftL1 (monomial 1 (C (-c) : k[X])) = C (single 0 (-c)) * X := by
      rw [← C_mul_X_pow_eq_monomial, pow_one, map_mul, hliftC, hliftX]
      have hC0 : (C (-c) : k[X]) = monomial 0 (-c) := by rw [monomial_zero_left]
      rw [hC0, embedY_monomial]; norm_num
    rw [hm1, ← mul_assoc, ← map_mul, L1_single_mul_single, L1_single_mul_single]
    congr 2; dsimp only [c']; congr 1 <;> ring
  have hp4_lo : ∀ n : ℤ, n < 12 → p4.coeff n = 0 := by
    intro n hn; dsimp only [p4]; rw [L1_single_mul_coeff, sub_zero, embedY_coeff]
    split_ifs with h0
    · by_contra hne
      have hne' : (P0.coeff 4).coeff n.toNat ≠ 0 := fun hz => hne (by rw [hz, mul_zero])
      rw [hP0_coeff] at hne'
      have hc719 := hF3_cap719 _ (Finsupp.mem_support_iff.mpr hne'); simp only [wt] at hc719; omega
    · rw [mul_zero]
  have hp4_hi : ∀ n : ℤ, 16 < n → p4.coeff n = 0 := by
    intro n hn; dsimp only [p4]; rw [L1_single_mul_coeff, sub_zero, embedY_coeff, if_pos (by omega)]
    by_contra hne
    have hne' : (P0.coeff 4).coeff n.toNat ≠ 0 := fun hz => hne (by rw [hz, mul_zero])
    rw [hP0_coeff] at hne'
    have hc4 := hF3_row4.cap _ (Finsupp.mem_support_iff.mpr hne'); simp only [wt] at hc4; omega
  have hp4_top : p4.coeff 16 ≠ 0 := by
    dsimp only [p4]; rw [L1_single_mul_coeff, sub_zero, embedY_coeff, if_pos (by decide)]
    apply mul_ne_zero (inv_ne_zero ha3_ne)
    change (P0.coeff 4).coeff 16 ≠ 0
    rw [hP0_coeff]
    have ht := topRow_coeff (ρ := -1) (σ := 4) (d := ((20 : ℕ) : ℤ)) (by decide)
      (i := ((3 : ℕ) : ℤ) * ((16 : ℕ) : ℤ) - ((4 : ℕ) : ℤ)) (j := 16) (by simp [wt]) F3
    rw [hF3_row4.row] at ht
    rw [← ht, mul_comm (C aP * (X + C α) ^ 5), coeff_X_pow_mul', if_pos (by decide),
      show 16 - 15 = 1 by decide, coeff_C_mul]
    have hc1 : ((X + C α) ^ 5).coeff 1 = 5 * α ^ 4 := by
      have hexp : (X + C α) ^ 5 = C (α ^ 5) + C (5 * α ^ 4) * X + C (10 * α ^ 3) * X ^ 2 +
          C (10 * α ^ 2) * X ^ 3 + C (5 * α) * X ^ 4 + X ^ 5 := by
        simp only [map_mul, map_pow, map_ofNat]; ring
      rw [hexp]
      simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_X_pow,
        Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]
    rw [hc1]
    exact mul_ne_zero haP_ne (mul_ne_zero (by norm_num) (pow_ne_zero 4 hα_ne))
  have hp3_lo : ∀ n : ℤ, n < 8 → p3.coeff n = 0 := by
    intro n hn; dsimp only [p3]; rw [L1_single_mul_coeff, sub_zero, embedY_coeff]
    split_ifs with h0
    · by_contra hne
      have hne' : (P0.coeff 3).coeff n.toNat ≠ 0 := fun hz => hne (by rw [hz, mul_zero])
      rw [hP0_coeff] at hne'
      have hc719 := hF3_cap719 _ (Finsupp.mem_support_iff.mpr hne'); simp only [wt] at hc719; omega
    · rw [mul_zero]
  have hp2_lo : ∀ n : ℤ, n < 5 → p2.coeff n = 0 := by
    intro n hn; dsimp only [p2]; rw [L1_single_mul_coeff, sub_zero, embedY_coeff]
    split_ifs with h0
    · by_contra hne
      have hne' : (P0.coeff 2).coeff n.toNat ≠ 0 := fun hz => hne (by rw [hz, mul_zero])
      rw [hP0_coeff] at hne'
      have hc719 := hF3_cap719 _ (Finsupp.mem_support_iff.mpr hne'); simp only [wt] at hc719; omega
    · rw [mul_zero]
  have hp1_lo : ∀ n : ℤ, n < 1 → p1.coeff n = 0 := by
    intro n hn; dsimp only [p1]; rw [L1_single_mul_coeff, sub_zero, embedY_coeff]
    split_ifs with h0
    · by_contra hne
      have hne' : (P0.coeff 1).coeff n.toNat ≠ 0 := fun hz => hne (by rw [hz, mul_zero])
      rw [hP0_coeff] at hne'
      have hc719 := hF3_cap719 _ (Finsupp.mem_support_iff.mpr hne'); simp only [wt] at hc719; omega
    · rw [mul_zero]
  have hp0_lo : ∀ n : ℤ, n < 0 → p0.coeff n = 0 := by
    intro n hn; dsimp only [p0]
    rw [L1_single_mul_coeff, sub_zero, embedY_coeff, ite_eq_right (by omega), mul_zero]
  exact deg57_L1_contra hc'_ne hp4_lo hp4_hi hp4_top hp3_lo hp2_lo hp1_lo hp0_lo hjacL

end Case80112Main

end WindowClass.C80
