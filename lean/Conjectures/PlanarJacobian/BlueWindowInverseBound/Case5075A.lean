import Conjectures.PlanarJacobian.BlueWindowInverseBound.Case5075Helpers
import Conjectures.PlanarJacobian.BlueWindowInverseBound.LowerSlope

noncomputable section
namespace BlueWindowClass.C50

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra BlueWindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

section BranchA

theorem branchA_realize {F2 G2 : L k} {aP α β c : k} {gQ : k[X]}
    (haP : aP ≠ 0) (hα : α ≠ 0) (hαβ : α ≠ β) (hc : c ≠ 0)
    (hcapF2 : capped 1 (-4) 0 F2) (hcapG2 : capped 1 (-4) 0 G2)
    (hrowF2 : RowAt (-1) 5 F2 10 (C aP * X ^ 6 * (X + C α) ^ 2 * (X + C (α - β)) ^ 2))
    (hrowG2 : RowAt (-1) 5 G2 15 gQ) (hgQ_ord : gQ.rootMultiplicity 0 = 9)
    (hj2 : jac F2 G2 = single (0, 0) c) :
    ∃ (P0 Q0 : Polynomial (Polynomial k)) (c' : k),
      c' ≠ 0 ∧ jac9 P0 Q0 = monomial 2 (C c') ∧
      (∀ i : ℕ, 4 < i → P0.coeff i = 0) ∧ (∀ i : ℕ, 6 < i → Q0.coeff i = 0) ∧
      P0.coeff 4 = monomial 6 (1 : k) ∧ Q0.coeff 6 = monomial 9 (1 : k) ∧
      (∀ i j : ℕ, 10 < i + j → (P0.coeff i).coeff j = 0) ∧
      (∀ i j : ℕ, (j : ℤ) < 2 * (i : ℤ) - 2 → (P0.coeff i).coeff j = 0) ∧
      (P0.coeff 3).coeff 7 = 2 * (α⁻¹ + (α - β)⁻¹) ∧
      (P0.coeff 2).coeff 8 = α⁻¹ ^ 2 + 4 * α⁻¹ * (α - β)⁻¹ + (α - β)⁻¹ ^ 2 := by
  have hαβ_ne : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  set gF : k[X] := C aP * X ^ 6 * (X + C α) ^ 2 * (X + C (α - β)) ^ 2
  have hgF_ord : gF.rootMultiplicity 0 = 6 := by
    have h1 : (X + C α) ^ 2 * (X + C (α - β)) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 fun h => hα (by simpa using congrArg (Polynomial.eval 0) h))
        (pow_ne_zero 2 fun h => hαβ_ne (by simpa using congrArg (Polynomial.eval 0) h))
    rw [show gF = C aP * (X ^ 6 * ((X + C α) ^ 2 * (X + C (α - β)) ^ 2)) by dsimp [gF]; ring,
      rootMultiplicity_C_mul haP, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 6 X_ne_zero) h1),
      rootMultiplicity_eq_natTrailingDegree', natTrailingDegree_X_pow,
      rootMultiplicity_eq_zero (by simp [IsRoot, hα, hαβ_ne]), add_zero]
  have hlowF2 := hrowF2.low_endpoint (i := 20) (by decide) hgF_ord (by decide)
  have hlowG2 := hrowG2.low_endpoint (i := 30) (by decide) hgQ_ord (by decide)
  obtain ⟨hcapF2_4, hcapG2_4⟩ :=
    coprime_lower_sweep (p := 2) (q := 3) (i0 := 10) (j0 := 3) (Rhi := 1) (Shi := 5) (Rlo := 1) (Slo := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun n h => by omega)
      (by simpa using hrowF2.cap) (by simpa using hrowG2.cap)
      (fun e he hw => hlowF2.2 e he (by simpa using hw))
      (fun e he hw => hlowG2.2 e he (by simpa using hw)) hlowF2.1 hlowG2.1 hc hj2
  obtain ⟨γ, a4, b4, ha4, hb4, hrowF3_4, hrowG3_4, hF3corn, hG3corn, hF3clear, hG3clear, hj3⟩ :=
    integer_slope_shift (p := 2) (q := 3) (i0 := 10) (j0 := 3) (n := 4) (Rhi := 1) (Shi := 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by simpa using hrowF2.cap) (by simpa using hrowG2.cap)
      hcapF2_4 hcapG2_4 hlowF2.1 hlowG2.1 hc hj2
  set F3 := shiftMap 4 γ F2; set G3 := shiftMap 4 γ G2
  have hrowF3_4' : RowAt (-1) 4 F3 4 (C a4 * X ^ 6) := by simpa using hrowF3_4
  have hrowG3_4' : RowAt (-1) 4 G3 6 (C b4 * X ^ 9) := by simpa using hrowG3_4
  have hrowF3_5 : RowAt (-1) 5 F3 10 gF :=
    shiftMap_preserves_neg_face (A := 1) (B := 5) (N := 4) (by decide) (by decide) hrowF2
  obtain ⟨hcapF3_7, _⟩ :=
    coprime_lower_sweep (p := 2) (q := 3) (i0 := 10) (j0 := 3) (Rhi := 1) (Shi := 4) (Rlo := 2) (Slo := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (fun n h => by omega)
      (by simpa using hrowF3_4'.cap) (by simpa using hrowG3_4'.cap)
      (fun e he hw => hF3clear e he (by simpa using hw))
      (fun e he hw => hG3clear e he (by simpa using hw)) hF3corn hG3corn hc hj3
  obtain ⟨P0, Q0, c', hc', hjac0, hP0_c, hP0_le, hQ0_le, hP0_4, hQ0_6, hP0_sum, hP0_top⟩ :=
    realize_scale_4 ha4 hb4 hc (shiftMap_preserves_capped_below (le_refl 4) γ hcapF2)
      (shiftMap_preserves_capped_below (le_refl 4) γ hcapG2) hrowF3_4' hrowG3_4' hrowF3_5 hj3
  have hgF_exp : gF = C (aP * α ^ 2 * (α - β) ^ 2) * X ^ 6 +
      C (aP * (2 * α * (α - β) ^ 2 + 2 * α ^ 2 * (α - β))) * X ^ 7 +
      C (aP * ((α - β) ^ 2 + 4 * α * (α - β) + α ^ 2)) * X ^ 8 +
      C (aP * (2 * α + 2 * (α - β))) * X ^ 9 + C aP * X ^ 10 := by
    dsimp [gF]; simp only [map_add, map_mul, map_pow, map_ofNat]; ring
  have ha4_val : a4 = aP * α ^ 2 * (α - β) ^ 2 := by
    have h1 := hP0_top 4 (by decide)
    rw [hP0_4, show 10 - 4 = 6 by decide, coeff_monomial_same, hgF_exp] at h1
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero] at h1
    have h2 := congrArg (a4 * ·) h1
    rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ ha4, one_mul] at h2
  have hP0_3_7 : (P0.coeff 3).coeff 7 = 2 * (α⁻¹ + (α - β)⁻¹) := by
    have h1 := hP0_top 3 (by decide)
    rw [show 10 - 3 = 7 by decide, hgF_exp] at h1
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h1
    rw [h1, ha4_val]; field_simp [haP, hα, hαβ_ne]
  have hP0_2_8 : (P0.coeff 2).coeff 8 = α⁻¹ ^ 2 + 4 * α⁻¹ * (α - β)⁻¹ + (α - β)⁻¹ ^ 2 := by
    have h1 := hP0_top 2 (by decide)
    rw [show 10 - 2 = 8 by decide, hgF_exp] at h1
    simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add] at h1
    rw [h1, ha4_val]; field_simp [haP, hα, hαβ_ne]
  refine ⟨P0, Q0, c', hc', hjac0, hP0_le, hQ0_le, hP0_4, hQ0_6, hP0_sum, ?_, hP0_3_7, hP0_2_8⟩
  intro i j hlt; rw [hP0_c]
  suffices F3.coeff ((4 : ℤ) * j - i, j) = 0 by change a4⁻¹ * F3.coeff ((4 : ℤ) * j - i, j) = 0; rw [this, mul_zero]
  by_contra hne; have := hcapF3_7 _ (Finsupp.mem_support_iff.mpr hne); simp only [wt] at this; omega

theorem branchA_deg4_kill {A B T q5 q4 q3 q2 q1 q0 hd : L1 k} {c' : k}
    (hc' : c' ≠ 0) (hA10_ne : A.coeff 10 ≠ 0)
    (hA_ev : IsEvenL1 A) (hB_odd : IsOddL1 B) (hT_ev : IsEvenL1 T)
    (hq5_odd : IsOddL1 q5) (hq3_odd : IsOddL1 q3) (hq1_odd : IsOddL1 q1)
    (hB_ge : ∀ n : ℤ, n < -3 → B.coeff n = 0)
    (hT_ge : ∀ n : ℤ, n < -4 → T.coeff n = 0)
    (hhd_le : ∀ n : ℤ, 2 < n → hd.coeff n = 0)
    (hJ_Z : L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0) =
      C (single (-8) (2 * c')) * X ^ 2 +
      C (single (-5) (-4 * c') * hd) * X + C (single (-2) (2 * c') * (hd * hd))) : False := by
  have hJ_coeff : ∀ j : ℕ, 3 ≤ j → (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff j = 0 := by
    intro j hj; rw [hJ_Z]
    have : (C (single (-8) (2 * c')) * X ^ 2 + C (single (-5) (-4 * c') * hd) * X +
        C (single (-2) (2 * c') * (hd * hd))).natDegree ≤ 2 := by compute_degree!
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨c5, _, c3, c2, c1, _, hq5, _, hq3, _, hq1, _, hJ2, hJ1, _⟩ :=
    deg4_integrals (hJ_coeff 8 (by decide)) (hJ_coeff 7 (by decide)) (hJ_coeff 6 (by decide))
      (hJ_coeff 5 (by decide)) (hJ_coeff 4 (by decide)) (hJ_coeff 3 (by decide))
  have hc5 : c5 = 0 := by
    have h0 := hq5_odd 0 (by decide); rw [hq5, L1_coeff_single, ite_eq_left rfl] at h0; exact h0
  have hc3 : c3 = 0 := by
    have h0 := hq3_odd 0 (by decide)
    rw [hq3, hc5, mul_zero, zero_smul, add_zero, L1_coeff_add, L1_coeff_smul,
      hB_odd 0 (by decide), mul_zero, zero_add, L1_coeff_single, ite_eq_left rfl] at h0; exact h0
  have hc1 : c1 = 0 := by
    have h0 := hq1_odd 0 (by decide); rw [hq1, hc5, hc3] at h0
    simp only [mul_zero, zero_smul, add_zero, L1_coeff_add, L1_coeff_smul,
      (isEven_mul_odd hA_ev hB_odd) 0 (by decide), hB_odd 0 (by decide), zero_add, L1_coeff_single] at h0
    simpa using h0
  have hc2_lhs : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 2 =
      single (-8) (2 * c') := by
    rw [hJ_Z]; simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero]
  rw [hc2_lhs, hc5, hc3, hc1] at hJ2; simp only [mul_zero, zero_smul, add_zero] at hJ2
  have hdY_BT : dY (B * ((3 : k) • T + single 0 (2 * c2))) = single (-8) (-2 * c') := by
    rw [mul_add, mul_smul_comm, mul_comm B (single 0 (2 * c2)), ← L1_smul_eq_single_mul]
    have hneg := congrArg Neg.neg hJ2.symm; rw [neg_neg, L1_single_neg] at hneg
    simpa [neg_mul] using hneg
  obtain ⟨k0, hk0⟩ := dY_eq_single_neg (m := 7) (by decide) hdY_BT
  have hk0_zero : k0 = 0 := by
    have h0 := (isOdd_mul_even hB_odd (isEven_add (isEven_smul 3 hT_ev) (isEven_single 0 (2 * c2) (by decide)))) 0 (by decide)
    rw [hk0, L1_coeff_add, L1_coeff_single, L1_coeff_single, ite_eq_right (by decide), ite_eq_left rfl, zero_add] at h0
    exact h0
  rw [hk0_zero, AddMonoidAlgebra.single_zero, add_zero] at hk0
  have hprod_ne : -(-2 * c') / ((7 : ℕ) : k) ≠ 0 := by
    rw [show -(-2 * c') / ((7 : ℕ) : k) = 2 * c' / 7 by push_cast; ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) hc') (by norm_num)
  obtain ⟨n1, b0, n2, t0', hB_s, hT_s, hn12, hbt0⟩ := L1_mul_eq_single hprod_ne hk0
  have hb0_ne : b0 ≠ 0 := fun h => hprod_ne (by rw [← hbt0, h, zero_mul])
  have hn1_ge : -3 ≤ n1 := by
    by_contra hlt; have := hB_ge n1 (by omega); rw [hB_s, L1_coeff_single, ite_eq_left rfl] at this; exact hb0_ne this
  have hn2_ge : -4 ≤ n2 := by
    by_contra hlt
    have hT2_ge : ∀ n < -4, ((3 : k) • T + single 0 (2 * c2)).coeff n = 0 :=
      L1_supp_ge_add (L1_supp_ge_smul 3 hT_ge) fun n hn => by rw [L1_coeff_single, ite_eq_right (by omega)]
    have := hT2_ge n2 (by omega); rw [hT_s, L1_coeff_single, ite_eq_left rfl] at this
    exact hprod_ne (by rw [← hbt0, this, mul_zero])
  obtain ⟨rfl, rfl⟩ : n1 = -3 ∧ n2 = -4 := by omega
  have hT_form : T = single (-4) (t0' / 3) + single 0 (-(2 * c2) / 3) := by
    apply L1_ext; intro n
    have hc3n := congrArg (fun x : L1 k => x.coeff n) hT_s
    rw [L1_coeff_add, L1_coeff_smul, L1_coeff_single, L1_coeff_single] at hc3n
    rw [L1_coeff_add, L1_coeff_single, L1_coeff_single]
    have h3ne : (3 : k) ≠ 0 := by norm_num
    split_ifs at hc3n ⊢ with h1 h2
    · omega
    · field_simp [h3ne]; linear_combination hc3n
    · field_simp [h3ne]; linear_combination hc3n
    · rw [add_zero] at hc3n; rw [add_zero]; exact (mul_eq_zero.mp hc3n).resolve_left h3ne
  have hc1_lhs : (L1jac ((X ^ 2 + C A) ^ 2 + C B * X + C T)
      (X ^ 6 + C q5 * X ^ 5 + C q4 * X ^ 4 + C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0)).coeff 1 =
      single (-5) (-4 * c') * hd := by
    rw [hJ_Z]; simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C,
      Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add]
  rw [hc1_lhs, hc5, hc3, hc1] at hJ1; simp only [mul_zero, zero_smul, add_zero, sub_zero] at hJ1
  have h3eq := congrArg (fun x : L1 k => x.coeff 3) hJ1
  rw [L1_coeff_single_mul, hhd_le (3 - -5) (by decide), mul_zero,
    dY_coeff, show (3 : ℤ) + 1 = 4 by decide, L1_coeff_sub, L1_coeff_sub,
    L1_coeff_smul, L1_coeff_smul, L1_coeff_smul] at h3eq
  have hT_4 : T.coeff 4 = 0 := by rw [hT_form, L1_coeff_add, L1_coeff_single, L1_coeff_single]; simp
  have hT2_4 : (T * T).coeff 4 = 0 := by
    rw [hT_form]; simp only [add_mul, mul_add, L1_single_mul_single, L1_coeff_add, L1_coeff_single]; simp
  have hABB_4 : (A * B * B).coeff 4 = A.coeff 10 * (b0 * b0) := by
    rw [hB_s, mul_assoc, L1_single_mul_single, show (-3 : ℤ) + -3 = -6 by decide,
      L1_coeff_mul_single, show (4 : ℤ) - -6 = 10 by decide]
  rw [hT_4, hT2_4, hABB_4] at h3eq
  have hkill : (6 : k) * (b0 * b0) * A.coeff 10 = 0 := by push_cast at h3eq; linear_combination -h3eq
  exact mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hb0_ne hb0_ne)) hA10_ne hkill

omit [IsAlgClosed k] in
theorem branchA_PZ_form (p3 p2 p1 p0 : L1 k) :
    let hd := single (-12) ((1 : k) / 4) * p3
    let Llin : (L1 k)[X] := C (single (-3) (1 : k)) * X + C (-hd)
    let A : L1 k := single (-6) ((1 : k) / 2) * p2 - single (-18) ((3 : k) / 16) * (p3 * p3)
    let B : L1 k := single (-3) (1 : k) * p1 - single (-15) ((1 : k) / 2) * (p2 * p3) +
        single (-27) ((1 : k) / 8) * (p3 * p3 * p3)
    let T : L1 k := p0 - single (-12) ((1 : k) / 4) * (p1 * p3) +
        single (-24) ((1 : k) / 16) * (p2 * (p3 * p3)) -
        single (-36) ((3 : k) / 256) * (p3 * p3 * p3 * p3) - A * A
    C (single 12 (1 : k)) * Llin ^ 4 + C p3 * Llin ^ 3 + C p2 * Llin ^ 2 + C p1 * Llin + C p0 =
      (X ^ 2 + C A) ^ 2 + C B * X + C T := by
  intro hd Llin A B T
  have hs := L1_single_mul_single (k := k)
  have h4 : single 12 (1 : k) * single (-3) 1 ^ 4 = (1 : L1 k) := by rw [L1_single_pow, hs]; simp
  have h3 : -(4 : L1 k) * single 12 (1 : k) * single (-3) 1 ^ 3 * single (-12) ((1 : k) / 4) +
      single (-3) 1 ^ 3 = 0 := by
    rw [L1_nat 4, L1_single_pow, L1_single_neg, hs, hs, hs,
      show (0 : ℤ) + 12 + (3 : ℕ) * (-3 : ℤ) + -12 = (3 : ℕ) * (-3 : ℤ) by decide, ← single_add]
    rw [show -(4 : k) * 1 * 1 ^ 3 * ((1 : k) / 4) + 1 ^ 3 = 0 by ring, AddMonoidAlgebra.single_zero]
  have h2a : (6 : L1 k) * single 12 (1 : k) * single (-3) 1 ^ 2 * single (-12) ((1 : k) / 4) ^ 2 -
      (3 : L1 k) * single (-3) 1 ^ 2 * single (-12) ((1 : k) / 4) = single (-18) (-(3 : k) / 8) := by
    rw [L1_nat 6, L1_nat 3, L1_single_pow, L1_single_pow, hs, hs, hs, hs, hs, sub_eq_add_neg, L1_single_neg,
      show (0 : ℤ) + 12 + (2 : ℕ) * (-3 : ℤ) + (2 : ℕ) * (-12 : ℤ) = -18 by decide,
      show (0 : ℤ) + (2 : ℕ) * (-3 : ℤ) + -12 = -18 by decide, ← single_add]; congr 1; ring
  have h2b : single (-3) (1 : k) ^ 2 = (single (-6) 1 : L1 k) := by rw [L1_single_pow]; congr 1; norm_num
  have h1a : -(4 : L1 k) * single 12 (1 : k) * single (-3) 1 * single (-12) ((1 : k) / 4) ^ 3 +
      (3 : L1 k) * single (-3) 1 * single (-12) ((1 : k) / 4) ^ 2 = single (-27) ((1 : k) / 8) := by
    rw [L1_nat 4, L1_nat 3, L1_single_pow, L1_single_pow, L1_single_neg, hs, hs, hs, hs, hs,
      show (0 : ℤ) + 12 + -3 + (3 : ℕ) * (-12 : ℤ) = -27 by decide,
      show (0 : ℤ) + -3 + (2 : ℕ) * (-12 : ℤ) = -27 by decide, ← single_add]; congr 1; ring
  have h1b : -(2 : L1 k) * single (-3) (1 : k) * single (-12) ((1 : k) / 4) = single (-15) (-(1 : k) / 2) := by
    rw [L1_nat 2, L1_single_neg, hs, hs]; congr 1; ring
  have h0a : single 12 (1 : k) * single (-12) ((1 : k) / 4) ^ 4 -
      single (-12) ((1 : k) / 4) ^ 3 = single (-36) (-(3 : k) / 256) := by
    rw [L1_single_pow, L1_single_pow, hs, sub_eq_add_neg, L1_single_neg,
      show (12 : ℤ) + (4 : ℕ) * (-12 : ℤ) = -36 by decide,
      show ((3 : ℕ) : ℤ) * (-12 : ℤ) = -36 by decide, ← single_add]; congr 1; ring
  have h0b : single (-12) ((1 : k) / 4) ^ 2 = (single (-24) ((1 : k) / 16) : L1 k) := by
    rw [L1_single_pow]; congr 1; norm_num
  have h2A : (2 : L1 k) * A = single (-6) 1 * p2 + single (-18) (-(3 : k) / 8) * (p3 * p3) := by
    dsimp only [A]; rw [L1_nat 2, mul_sub, ← mul_assoc, ← mul_assoc, hs, hs, sub_eq_add_neg, ← neg_mul, L1_single_neg]
    congr 2 <;> congr 1 <;> norm_num
  have hB_rew : B = single (-3) 1 * p1 + single (-15) (-(1 : k) / 2) * (p2 * p3) +
      single (-27) ((1 : k) / 8) * (p3 * p3 * p3) := by
    dsimp only [B]; rw [sub_eq_add_neg, ← neg_mul, L1_single_neg]; congr 3; ring
  have hT_rew : A * A + T = p0 - single (-12) ((1 : k) / 4) * (p1 * p3) +
      single (-24) ((1 : k) / 16) * (p2 * (p3 * p3)) +
      single (-36) (-(3 : k) / 256) * (p3 * p3 * p3 * p3) := by
    dsimp only [T]
    linear_combination (p3 * p3 * p3 * p3) * (by rw [L1_single_neg]; congr 1; ring : -(single (-36) ((3 : k) / 256) : L1 k) = single (-36) (-(3 : k) / 256))
  have hRHS : (X ^ 2 + C A) ^ 2 + C B * X + C T =
      X ^ 4 + C ((2 : L1 k) * A) * X ^ 2 + C B * X + C (A * A + T) := by
    simp only [map_add, map_mul, map_ofNat]; ring
  rw [hRHS, h2A, hB_rew, hT_rew]; dsimp only [Llin, hd]
  have hLHS : C (single 12 (1 : k)) * (C (single (-3) 1) * X + C (-(single (-12) ((1 : k) / 4) * p3))) ^ 4 +
      C p3 * (C (single (-3) 1) * X + C (-(single (-12) ((1 : k) / 4) * p3))) ^ 3 +
      C p2 * (C (single (-3) 1) * X + C (-(single (-12) ((1 : k) / 4) * p3))) ^ 2 +
      C p1 * (C (single (-3) 1) * X + C (-(single (-12) ((1 : k) / 4) * p3))) + C p0 =
      C (single 12 (1 : k) * single (-3) 1 ^ 4) * X ^ 4 +
      C ((-(4 : L1 k) * single 12 (1 : k) * single (-3) 1 ^ 3 * single (-12) ((1 : k) / 4) +
          single (-3) 1 ^ 3) * p3) * X ^ 3 +
      C (single (-3) 1 ^ 2 * p2 +
          ((6 : L1 k) * single 12 (1 : k) * single (-3) 1 ^ 2 * single (-12) ((1 : k) / 4) ^ 2 -
          (3 : L1 k) * single (-3) 1 ^ 2 * single (-12) ((1 : k) / 4)) * (p3 * p3)) * X ^ 2 +
      C (single (-3) 1 * p1 +
          (-(2 : L1 k) * single (-3) 1 * single (-12) ((1 : k) / 4)) * (p2 * p3) +
          (-(4 : L1 k) * single 12 (1 : k) * single (-3) 1 * single (-12) ((1 : k) / 4) ^ 3 +
          (3 : L1 k) * single (-3) 1 * single (-12) ((1 : k) / 4) ^ 2) * (p3 * p3 * p3)) * X +
      C (p0 - single (-12) ((1 : k) / 4) * (p1 * p3) +
          single (-12) ((1 : k) / 4) ^ 2 * (p2 * (p3 * p3)) +
          (single 12 (1 : k) * single (-12) ((1 : k) / 4) ^ 4 -
          single (-12) ((1 : k) / 4) ^ 3) * (p3 * p3 * p3 * p3)) := by
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]; ring
  rw [hLHS, h4, h3, h2a, h2b, h1a, h1b, h0a, h0b]; simp

omit [CharZero k] [IsAlgClosed k] in
theorem branchA_QZ_info (q5 q4 q3 q2 q1 q0 hd : L1 k)
    (hq5 : IsEvenL1 q5) (hq4 : IsEvenL1 q4) (hq3 : IsEvenL1 q3)
    (hq2 : IsEvenL1 q2) (hq1 : IsEvenL1 q1) (hq0 : IsEvenL1 q0) (hhd : IsEvenL1 hd) :
    let Llin : (L1 k)[X] := C (single (-3) (1 : k)) * X + C (-hd)
    let Q_Z : (L1 k)[X] := C (single 18 (1 : k)) * Llin ^ 6 + C q5 * Llin ^ 5 +
        C q4 * Llin ^ 4 + C q3 * Llin ^ 3 + C q2 * Llin ^ 2 + C q1 * Llin + C q0
    Q_Z = X ^ 6 + C (Q_Z.coeff 5) * X ^ 5 + C (Q_Z.coeff 4) * X ^ 4 +
        C (Q_Z.coeff 3) * X ^ 3 + C (Q_Z.coeff 2) * X ^ 2 + C (Q_Z.coeff 1) * X + C (Q_Z.coeff 0) ∧
    IsOddL1 (Q_Z.coeff 5) ∧ IsOddL1 (Q_Z.coeff 3) ∧ IsOddL1 (Q_Z.coeff 1) := by
  intro Llin Q_Z
  have hpar : ∀ m j : ℕ, (Even j → IsEvenL1 ((Llin ^ m).coeff j)) ∧ (Odd j → IsOddL1 ((Llin ^ m).coeff j)) := by
    intro m; induction m with
    | zero =>
      intro j; rw [pow_zero, coeff_one]
      exact ⟨fun _ => by split_ifs with h; (exact isEven_single 0 1 (by decide)); exact isEven_zero,
             fun hj => by split_ifs with h; (exact absurd (h ▸ hj) (by decide)); exact isOdd_zero⟩
    | succ m ih =>
      intro j
      have hmul : (Llin ^ (m + 1)).coeff j =
          (if j = 0 then 0 else (Llin ^ m).coeff (j - 1) * single (-3) 1) + (Llin ^ m).coeff j * (-hd) := by
        rw [pow_succ, show Llin ^ m * Llin = Llin ^ m * X * C (single (-3) (1 : k)) + Llin ^ m * C (-hd) by dsimp [Llin]; ring,
          Polynomial.coeff_add, coeff_mul_C, coeff_mul_C]; congr 1; cases j <;> simp
      rw [hmul]
      exact ⟨fun hj => isEven_add (by split_ifs with hz; (exact isEven_zero); obtain ⟨r, hr⟩ := hj; exact isOdd_mul_odd ((ih (j - 1)).2 ⟨r - 1, by omega⟩) (isOdd_single (-3) 1 (by decide)))
          (isEven_mul_even ((ih j).1 hj) (isEven_neg hhd)),
        fun hj => isOdd_add (by split_ifs with hz; (exact isOdd_zero); obtain ⟨r, hr⟩ := hj; exact isEven_mul_odd ((ih (j - 1)).1 ⟨r, by omega⟩) (isOdd_single (-3) 1 (by decide)))
          (isOdd_mul_even ((ih j).2 hj) (isEven_neg hhd))⟩
  have hQ_odd : ∀ j : ℕ, Odd j → IsOddL1 (Q_Z.coeff j) := by
    intro j hj; dsimp only [Q_Z]
    rw [show C q0 = C q0 * Llin ^ 0 by simp, show C q1 * Llin = C q1 * Llin ^ 1 by rw [pow_one]]
    simp only [Polynomial.coeff_add, coeff_C_mul]
    exact isOdd_add (isOdd_add (isOdd_add (isOdd_add (isOdd_add (isOdd_add
      (isEven_mul_odd (isEven_single 18 1 (by decide)) ((hpar 6 j).2 hj))
      (isEven_mul_odd hq5 ((hpar 5 j).2 hj))) (isEven_mul_odd hq4 ((hpar 4 j).2 hj)))
      (isEven_mul_odd hq3 ((hpar 3 j).2 hj))) (isEven_mul_odd hq2 ((hpar 2 j).2 hj)))
      (isEven_mul_odd hq1 ((hpar 1 j).2 hj))) (isEven_mul_odd hq0 ((hpar 0 j).2 hj))
  have hdeg_le : Q_Z.natDegree ≤ 6 := by dsimp only [Q_Z, Llin]; compute_degree!
  have hc6 : Q_Z.coeff 6 = 1 := by
    have hlow : (C q5 * Llin ^ 5 + C q4 * Llin ^ 4 + C q3 * Llin ^ 3 + C q2 * Llin ^ 2 + C q1 * Llin + C q0).coeff 6 = 0 := by
      apply coeff_eq_zero_of_natDegree_lt; dsimp only [Llin]; compute_degree!
    rw [show Q_Z = C (single 18 (1 : k)) * Llin ^ 6 +
        (C q5 * Llin ^ 5 + C q4 * Llin ^ 4 + C q3 * Llin ^ 3 + C q2 * Llin ^ 2 + C q1 * Llin + C q0) by dsimp [Q_Z]; ring,
      Polynomial.coeff_add, hlow, add_zero, coeff_C_mul]
    have hLdeg : Llin.natDegree ≤ 1 := by dsimp only [Llin]; compute_degree!
    have hlead : ∀ m : ℕ, (Llin ^ m).natDegree ≤ m ∧ (Llin ^ m).coeff m = single (-3) (1 : k) ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        refine ⟨by rw [pow_succ]; exact natDegree_mul_le.trans (by omega), ?_⟩
        rw [pow_succ, pow_succ, show Llin ^ m * Llin = Llin ^ m * X * C (single (-3) (1 : k)) + Llin ^ m * C (-hd) by dsimp [Llin]; ring,
          Polynomial.coeff_add, coeff_mul_C, coeff_mul_C,
          coeff_eq_zero_of_natDegree_lt (by omega : (Llin ^ m).natDegree < m + 1), zero_mul, add_zero,
          Polynomial.coeff_mul_X, ih.2]
    rw [(hlead 6).2, L1_single_pow, L1_single_mul_single]; simp
  refine ⟨?_, hQ_odd 5 (by decide), hQ_odd 3 (by decide), hQ_odd 1 (by decide)⟩
  ext i; rcases i with _ | _ | _ | _ | _ | _ | _ | n <;>
    try simp [hc6]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : Q_Z.natDegree < n + 7)]; simp

theorem branchA_contra {F2 G2 : L k} {aP α β c : k} {gQ : k[X]}
    (haP : aP ≠ 0) (hα : α ≠ 0) (hβ : β ≠ 0) (hαβ : α ≠ β) (hc : c ≠ 0)
    (hcapF2 : capped 1 (-4) 0 F2) (hcapG2 : capped 1 (-4) 0 G2)
    (hrowF2 : RowAt (-1) 5 F2 10 (C aP * X ^ 6 * (X + C α) ^ 2 * (X + C (α - β)) ^ 2))
    (hrowG2 : RowAt (-1) 5 G2 15 gQ) (hgQ_ord : gQ.rootMultiplicity 0 = 9)
    (hj2 : jac F2 G2 = single (0, 0) c) : False := by
  obtain ⟨P0, Q0, c', hc', hjac0, hP0_le, hQ0_le, hP0_4, hQ0_6, hP0_sum, hP0_lo, hP0_3_7, hP0_2_8⟩ :=
    branchA_realize haP hα hαβ hc hcapF2 hcapG2 hrowF2 hrowG2 hgQ_ord hj2
  let P_d : (L1 k)[X] := (liftL1 P0).map doubleY
  let Q_d : (L1 k)[X] := (liftL1 Q0).map doubleY
  have hPd_c : ∀ i, P_d.coeff i = doubleY (embedY (P0.coeff i)) := fun i => by simp [P_d, liftL1_coeff]
  have hQd_c : ∀ i, Q_d.coeff i = doubleY (embedY (Q0.coeff i)) := fun i => by simp [Q_d, liftL1_coeff]
  have hPd_form : P_d = C (single 12 (1 : k)) * X ^ 4 + C (P_d.coeff 3) * X ^ 3 +
      C (P_d.coeff 2) * X ^ 2 + C (P_d.coeff 1) * X + C (P_d.coeff 0) := by
    have h4 : P_d.coeff 4 = single 12 (1 : k) := by rw [hPd_c, hP0_4, embedY_monomial, doubleY_single]; rfl
    ext i; rcases i with _ | _ | _ | _ | _ | n <;> try simp [h4]
    rw [hPd_c, hP0_le (n + 5) (by omega), map_zero, map_zero]; simp
  have hQd_form : Q_d = C (single 18 (1 : k)) * X ^ 6 + C (Q_d.coeff 5) * X ^ 5 +
      C (Q_d.coeff 4) * X ^ 4 + C (Q_d.coeff 3) * X ^ 3 + C (Q_d.coeff 2) * X ^ 2 +
      C (Q_d.coeff 1) * X + C (Q_d.coeff 0) := by
    have h6 : Q_d.coeff 6 = single 18 (1 : k) := by rw [hQd_c, hQ0_6, embedY_monomial, doubleY_single]; rfl
    ext i; rcases i with _ | _ | _ | _ | _ | _ | _ | n <;> try simp [h6]
    rw [hQd_c, hQ0_le (n + 7) (by omega), map_zero, map_zero]; simp
  set p3 := P_d.coeff 3; set p2 := P_d.coeff 2; set p1 := P_d.coeff 1; set p0 := P_d.coeff 0
  let hd : L1 k := single (-12) ((1 : k) / 4) * p3
  let Llin : (L1 k)[X] := C (single (-3) (1 : k)) * X + C (-hd)
  let P_Z : (L1 k)[X] := P_d.comp Llin; let Q_Z : (L1 k)[X] := Q_d.comp Llin
  have hJ_d : L1jac P_d Q_d = C (single 1 (2 * c')) * X ^ 2 := by
    have h1 := congrArg liftL1 hjac0; rw [liftL1_jac] at h1
    have h2 : liftL1 (monomial 2 (C c')) = C (single 0 c') * X ^ 2 := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      change Polynomial.map embedY (C (C c')) * (Polynomial.map embedY X) ^ 2 = _
      rw [Polynomial.map_C, Polynomial.map_X, L1_embedY_C]
    rw [h2] at h1
    rw [L1jac_doubleY, h1, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, doubleY_single, ← mul_assoc, ← C_mul, L1_single_mul_single]; simp
  have hJ_Z : L1jac P_Z Q_Z = C (single (-8) (2 * c')) * X ^ 2 +
      C (single (-5) (-4 * c') * hd) * X + C (single (-2) (2 * c') * (hd * hd)) := by
    rw [L1jac_comp_linear, hJ_d]; simp only [mul_comp, C_comp, pow_comp, X_comp]
    have he1 : single (-3) (1 : k) * single 1 (2 * c') * (single (-3) (1 : k) * single (-3) (1 : k)) =
        single (-8) (2 * c') := by simp only [L1_single_mul_single]; congr 1 <;> ring
    have he2 : -(single (-3) (1 : k) * single 1 (2 * c') * (single (-3) (1 : k) * (2 : L1 k))) =
        single (-5) (-4 * c') := by rw [L1_nat 2]; simp only [L1_single_mul_single, L1_single_neg]; congr 1 <;> ring
    have he3 : single (-3) (1 : k) * single 1 (2 * c') = single (-2) (2 * c') := by
      rw [L1_single_mul_single]; congr 1 <;> ring
    have hex : C (single (-3) (1 : k)) * (C (single 1 (2 * c')) * (C (single (-3) (1 : k)) * X + C (-hd)) ^ 2) =
        C (single (-3) (1 : k) * single 1 (2 * c') * (single (-3) (1 : k) * single (-3) (1 : k))) * X ^ 2 +
        C (-(single (-3) (1 : k) * single 1 (2 * c') * (single (-3) (1 : k) * (2 : L1 k))) * hd) * X +
        C (single (-3) (1 : k) * single 1 (2 * c') * (hd * hd)) := by simp only [map_mul, map_neg, map_ofNat]; ring
    rw [hex, he1, he2, he3]
  let A : L1 k := single (-6) ((1 : k) / 2) * p2 - single (-18) ((3 : k) / 16) * (p3 * p3)
  let B : L1 k := single (-3) (1 : k) * p1 - single (-15) ((1 : k) / 2) * (p2 * p3) +
      single (-27) ((1 : k) / 8) * (p3 * p3 * p3)
  let T : L1 k := p0 - single (-12) ((1 : k) / 4) * (p1 * p3) +
      single (-24) ((1 : k) / 16) * (p2 * (p3 * p3)) -
      single (-36) ((3 : k) / 256) * (p3 * p3 * p3 * p3) - A * A
  have hPZ_eq : P_Z = (X ^ 2 + C A) ^ 2 + C B * X + C T := by
    have : P_Z = C (single 12 (1 : k)) * Llin ^ 4 + C p3 * Llin ^ 3 + C p2 * Llin ^ 2 + C p1 * Llin + C p0 := by
      dsimp [P_Z]; conv_lhs => rw [hPd_form]; simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp]
    rw [this]; exact branchA_PZ_form p3 p2 p1 p0
  have hp_ev : ∀ i, IsEvenL1 (P_d.coeff i) := fun i => by rw [hPd_c]; exact isEven_doubleY _
  have hq_ev : ∀ i, IsEvenL1 (Q_d.coeff i) := fun i => by rw [hQd_c]; exact isEven_doubleY _
  have hQZ_comp : Q_Z = C (single 18 (1 : k)) * Llin ^ 6 + C (Q_d.coeff 5) * Llin ^ 5 +
      C (Q_d.coeff 4) * Llin ^ 4 + C (Q_d.coeff 3) * Llin ^ 3 + C (Q_d.coeff 2) * Llin ^ 2 +
      C (Q_d.coeff 1) * Llin + C (Q_d.coeff 0) := by
    dsimp [Q_Z]; conv_lhs => rw [hQd_form]; simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp]
  obtain ⟨hQZ_eq, hq5_odd, hq3_odd, hq1_odd⟩ :=
    branchA_QZ_info (Q_d.coeff 5) (Q_d.coeff 4) (Q_d.coeff 3) (Q_d.coeff 2) (Q_d.coeff 1) (Q_d.coeff 0) hd
      (hq_ev 5) (hq_ev 4) (hq_ev 3) (hq_ev 2) (hq_ev 1) (hq_ev 0)
      (isEven_mul_even (isEven_single (-12) _ (by decide)) (hp_ev 3))
  rw [← hQZ_comp] at hQZ_eq hq5_odd hq3_odd hq1_odd
  have hA_ev : IsEvenL1 A :=
    isEven_sub (isEven_mul_even (isEven_single (-6) _ (by decide)) (hp_ev 2))
      (isEven_mul_even (isEven_single (-18) _ (by decide)) (isEven_mul_even (hp_ev 3) (hp_ev 3)))
  have hB_odd : IsOddL1 B :=
    isOdd_add (isOdd_sub (isOdd_mul_even (isOdd_single (-3) _ (by decide)) (hp_ev 1))
        (isOdd_mul_even (isOdd_single (-15) _ (by decide)) (isEven_mul_even (hp_ev 2) (hp_ev 3))))
      (isOdd_mul_even (isOdd_single (-27) _ (by decide)) (isEven_mul_even (isEven_mul_even (hp_ev 3) (hp_ev 3)) (hp_ev 3)))
  have hT_ev : IsEvenL1 T :=
    isEven_sub (isEven_sub (isEven_add (isEven_sub (hp_ev 0)
        (isEven_mul_even (isEven_single (-12) _ (by decide)) (isEven_mul_even (hp_ev 1) (hp_ev 3))))
      (isEven_mul_even (isEven_single (-24) _ (by decide)) (isEven_mul_even (hp_ev 2) (isEven_mul_even (hp_ev 3) (hp_ev 3)))))
      (isEven_mul_even (isEven_single (-36) _ (by decide))
        (isEven_mul_even (isEven_mul_even (isEven_mul_even (hp_ev 3) (hp_ev 3)) (hp_ev 3)) (hp_ev 3))))
      (isEven_mul_even hA_ev hA_ev)
  have hp_ge : ∀ (i : ℕ) (n : ℤ), n < 4 * (i : ℤ) - 4 → (P_d.coeff i).coeff n = 0 := fun i n hn => by
    rw [hPd_c, doubleY_coeff]; split_ifs with h2
    · rw [embedY_coeff]; split_ifs with h0; (exact hP0_lo i (n / 2).toNat (by omega)); rfl
    · rfl
  have hp_le : ∀ (i : ℕ) (n : ℤ), 20 - 2 * (i : ℤ) < n → (P_d.coeff i).coeff n = 0 := fun i n hn => by
    rw [hPd_c, doubleY_coeff]; split_ifs with h2
    · rw [embedY_coeff]; split_ifs with h0; (exact hP0_sum i (n / 2).toNat (by omega)); rfl
    · rfl
  have hs_ge : ∀ (m : ℤ) (r : k) (n : ℤ), n < m → (single m r : L1 k).coeff n = 0 := fun m r n hn => by
    rw [L1_coeff_single, ite_eq_right (by omega)]
  have hp3_ge : ∀ n < 8, p3.coeff n = 0 := fun n hn => hp_ge 3 n (by omega)
  have hp2_ge : ∀ n < 4, p2.coeff n = 0 := fun n hn => hp_ge 2 n (by omega)
  have hp1_ge : ∀ n < 0, p1.coeff n = 0 := fun n hn => hp_ge 1 n (by omega)
  have hp0_ge : ∀ n < 0, p0.coeff n = 0 := fun n hn => by
    rw [show p0 = doubleY (embedY (P0.coeff 0)) from hPd_c 0, doubleY_coeff]
    split_ifs with h2; (rw [embedY_coeff, ite_eq_right (by omega)]); rfl
  have hA_ge : ∀ n < -2, A.coeff n = 0 :=
    L1_supp_ge_sub (fun n hn => L1_supp_ge_mul (hs_ge (-6) _) hp2_ge n (by omega))
      (fun n hn => L1_supp_ge_mul (hs_ge (-18) _) (L1_supp_ge_mul hp3_ge hp3_ge) n (by omega))
  have hB_ge : ∀ n < -3, B.coeff n = 0 :=
    L1_supp_ge_add (L1_supp_ge_sub (fun n hn => L1_supp_ge_mul (hs_ge (-3) _) hp1_ge n (by omega))
        (fun n hn => L1_supp_ge_mul (hs_ge (-15) _) (L1_supp_ge_mul hp2_ge hp3_ge) n (by omega)))
      (fun n hn => L1_supp_ge_mul (hs_ge (-27) _) (L1_supp_ge_mul (L1_supp_ge_mul hp3_ge hp3_ge) hp3_ge) n (by omega))
  have hT_ge : ∀ n < -4, T.coeff n = 0 :=
    L1_supp_ge_sub (L1_supp_ge_sub (L1_supp_ge_add (L1_supp_ge_sub (fun n hn => hp0_ge n (by omega))
        (fun n hn => L1_supp_ge_mul (hs_ge (-12) _) (L1_supp_ge_mul hp1_ge hp3_ge) n (by omega)))
      (fun n hn => L1_supp_ge_mul (hs_ge (-24) _) (L1_supp_ge_mul hp2_ge (L1_supp_ge_mul hp3_ge hp3_ge)) n (by omega)))
      (fun n hn => L1_supp_ge_mul (hs_ge (-36) _) (L1_supp_ge_mul (L1_supp_ge_mul (L1_supp_ge_mul hp3_ge hp3_ge) hp3_ge) hp3_ge) n (by omega)))
      (fun n hn => L1_supp_ge_mul hA_ge hA_ge n (by omega))
  have hhd_le : ∀ n : ℤ, 2 < n → hd.coeff n = 0 := fun n hn => by
    rw [show hd = single (-12) ((1 : k) / 4) * p3 from rfl, L1_coeff_single_mul, hp_le 3 (n - -12) (by omega), mul_zero]
  have hA10_ne : A.coeff 10 ≠ 0 := by
    have hA10 : A.coeff 10 = -(α⁻¹ - (α - β)⁻¹) ^ 2 / 4 := by
      dsimp only [A]; rw [L1_coeff_sub, L1_coeff_single_mul, L1_coeff_single_mul]
      have hp2_16 : p2.coeff 16 = α⁻¹ ^ 2 + 4 * α⁻¹ * (α - β)⁻¹ + (α - β)⁻¹ ^ 2 := by
        rw [show p2 = doubleY (embedY (P0.coeff 2)) from hPd_c 2, doubleY_coeff,
          ite_eq_left (by decide), show (16 : ℤ) / 2 = 8 by decide, embedY_coeff, ite_eq_left (by decide)]
        exact hP0_2_8
      have hp3_le : ∀ n : ℤ, 14 < n → p3.coeff n = 0 := fun n hn => hp_le 3 n (by omega)
      have hp3_14 : p3.coeff 14 = 2 * (α⁻¹ + (α - β)⁻¹) := by
        rw [show p3 = doubleY (embedY (P0.coeff 3)) from hPd_c 3, doubleY_coeff,
          ite_eq_left (by decide), show (14 : ℤ) / 2 = 7 by decide, embedY_coeff, ite_eq_left (by decide)]
        exact hP0_3_7
      have hp3sq_28 : (p3 * p3).coeff 28 = (2 * (α⁻¹ + (α - β)⁻¹)) ^ 2 := by
        have htop := L1_top_coeff_mul hp3_le hp3_le
        rw [show (14 : ℤ) + 14 = 28 by decide, hp3_14] at htop; rw [htop]; ring
      rw [show (10 : ℤ) - -6 = 16 by decide, show (10 : ℤ) - -18 = 28 by decide, hp2_16, hp3sq_28]; ring
    rw [hA10]
    have hu12 : α⁻¹ ≠ (α - β)⁻¹ := fun heq => hβ (by have h := inv_injective heq; linear_combination h)
    exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 (sub_ne_zero.mpr hu12))) (by norm_num)
  rw [hPZ_eq, hQZ_eq] at hJ_Z
  exact branchA_deg4_kill hc' hA10_ne hA_ev hB_odd hT_ev hq5_odd hq3_odd hq1_odd hB_ge hT_ge hhd_le hJ_Z

end BranchA

end BlueWindowClass.C50
