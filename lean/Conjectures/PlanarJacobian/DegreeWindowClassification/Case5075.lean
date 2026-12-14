import Conjectures.PlanarJacobian.DegreeWindowClassification.Case5075Reduce
import Conjectures.PlanarJacobian.DegreeWindowClassification.Case5075A
import Conjectures.PlanarJacobian.DegreeWindowClassification.Case5075Solve
import Conjectures.PlanarJacobian.DegreeWindowClassification.Case5075Mason
import Conjectures.PlanarJacobian.DegreeWindowClassification.Case5075Kill
import Conjectures.PlanarJacobian.DegreeWindowClassification.LowerSlope

noncomputable section
namespace WindowClass.C50

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra WindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

set_option maxHeartbeats 2500000 in
private theorem branchB_contra {F2 G2 : L k} {aP α β1 β2 c : k} {gQ : k[X]}
    (haP : aP ≠ 0) (hα : α ≠ 0) (hβ1 : β1 ≠ 0) (hαβ1 : α ≠ β1) (hαβ2 : α ≠ β2) (hc : c ≠ 0)
    (hcapF2 : capped 1 (-4) 0 F2) (hcapG2 : capped 1 (-4) 0 G2)
    (hrowF2 : RowAt (-1) 5 F2 10 (C aP * X ^ 4 * ((X + C α) * (X + C (α - β1)) * (X + C (α - β2))) ^ 2))
    (hrowG2 : RowAt (-1) 5 G2 15 gQ) (hgQ_ord : gQ.rootMultiplicity 0 = 6)
    (hj2 : jac F2 G2 = single (0, 0) c) : False := by
  obtain ⟨P0, Q0, c', hc', hjac0, hP0_le, hQ0_le, hP0_6, hQ0_9, hP0_sum, hP0_5_5, hP0_4_6, hP0_3_7⟩ :=
    branchB_realize haP hα hαβ1 hαβ2 hc hcapF2 hcapG2 hrowF2 hrowG2 hgQ_ord hj2
  let P1 : (L1 k)[X] := liftL1 P0; let Q1 : (L1 k)[X] := liftL1 Q0
  have hP1_c : ∀ i, P1.coeff i = embedY (P0.coeff i) := fun i => liftL1_coeff P0 i
  have hQ1_c : ∀ i, Q1.coeff i = embedY (Q0.coeff i) := fun i => liftL1_coeff Q0 i
  have hP1_6 : P1.coeff 6 = single 4 (1 : k) := by rw [hP1_c, hP0_6, embedY_monomial] <;> rfl
  have hQ1_9 : Q1.coeff 9 = single 6 (1 : k) := by rw [hQ1_c, hQ0_9, embedY_monomial] <;> rfl
  have hP1_deg : P1.natDegree ≤ 6 := natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [hP1_c, hP0_le i hi, map_zero]
  have hQ1_deg : Q1.natDegree ≤ 9 := natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by rw [hQ1_c, hQ0_le i hi, map_zero]
  let s : L1 k := single (-4) ((1 : k) / 6) * P1.coeff 5
  let P_U : (L1 k)[X] := P1.comp (X - C s); let Q_U : (L1 k)[X] := Q1.comp (X - C s)
  have hJ_U : L1jac P_U Q_U = C (single 0 c') * (X - C s) ^ 2 := by
    have h1 := congrArg liftL1 hjac0; rw [liftL1_jac] at h1
    have h2 : liftL1 (monomial 2 (C c')) = C (single 0 c') * X ^ 2 := by
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
      change Polynomial.map embedY (C (C c')) * (Polynomial.map embedY X) ^ 2 = _
      rw [Polynomial.map_C, Polynomial.map_X, L1_embedY_C]
    rw [h2] at h1
    have hlin : (X - C s : (L1 k)[X]) = C (1 : L1 k) * X + C (-s) := by simp [sub_eq_add_neg]
    dsimp only [P_U, Q_U]
    rw [hlin, L1jac_comp_linear, h1, mul_comp, C_comp, pow_comp, X_comp, ← hlin, map_one, one_mul]
  have hP1_form : P1 = C (single 4 (1 : k)) * X ^ 6 + C (P1.coeff 5) * X ^ 5 + C (P1.coeff 4) * X ^ 4 +
      C (P1.coeff 3) * X ^ 3 + C (P1.coeff 2) * X ^ 2 + C (P1.coeff 1) * X + C (P1.coeff 0) := by
    apply Polynomial.ext; intro i; by_cases hi : i ≤ 6
    · interval_cases i <;> simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, Nat.reduceEqDiff, ↓reduceIte, add_zero, zero_add, hP1_6]
    rw [coeff_eq_zero_of_natDegree_lt (by omega : P1.natDegree < i)]; simp only [Polynomial.coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]; split_ifs <;> first | omega | simp
  set c4 : L1 k := P1.coeff 4 - (5 : L1 k) * P1.coeff 5 * s + (15 : L1 k) * single 4 (1 : k) * s ^ 2
  set c3 : L1 k := P1.coeff 3 - (4 : L1 k) * P1.coeff 4 * s + (10 : L1 k) * P1.coeff 5 * s ^ 2 - (20 : L1 k) * single 4 (1 : k) * s ^ 3
  set c2 : L1 k := P1.coeff 2 - (3 : L1 k) * P1.coeff 3 * s + (6 : L1 k) * P1.coeff 4 * s ^ 2 -
      (10 : L1 k) * P1.coeff 5 * s ^ 3 + (15 : L1 k) * single 4 (1 : k) * s ^ 4
  set c1 : L1 k := P1.coeff 1 - (2 : L1 k) * P1.coeff 2 * s + (3 : L1 k) * P1.coeff 3 * s ^ 2 -
      (4 : L1 k) * P1.coeff 4 * s ^ 3 + (5 : L1 k) * P1.coeff 5 * s ^ 4 - (6 : L1 k) * single 4 (1 : k) * s ^ 5
  set c0 : L1 k := P1.coeff 0 - P1.coeff 1 * s + P1.coeff 2 * s ^ 2 - P1.coeff 3 * s ^ 3 +
      P1.coeff 4 * s ^ 4 - P1.coeff 5 * s ^ 5 + single 4 (1 : k) * s ^ 6
  have hPU_alg : P_U = C (single 4 (1 : k)) * X ^ 6 + C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 := by
    have h5kill : P1.coeff 5 - (6 : L1 k) * single 4 (1 : k) * s = 0 := by
      dsimp only [s]; rw [L1_nat 6, ← mul_assoc, L1_single_mul_single, L1_single_mul_single]
      rw [show single ((0 : ℤ) + 4 + -4) ((6 : k) * 1 * ((1 : k) / 6)) = (1 : L1 k) by
        rw [show (0 : ℤ) + 4 + -4 = 0 by decide, show (6 : k) * 1 * ((1 : k) / 6) = 1 by norm_num] <;> rfl,
        one_mul, sub_self]
    have hcomp : P_U = C (single 4 (1 : k)) * (X - C s) ^ 6 + C (P1.coeff 5) * (X - C s) ^ 5 +
        C (P1.coeff 4) * (X - C s) ^ 4 + C (P1.coeff 3) * (X - C s) ^ 3 +
        C (P1.coeff 2) * (X - C s) ^ 2 + C (P1.coeff 1) * (X - C s) + C (P1.coeff 0) := by
      dsimp only [P_U]; conv_lhs => rw [hP1_form]; simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp]
    rw [hcomp]
    have hring : C (single 4 (1 : k)) * (X - C s) ^ 6 + C (P1.coeff 5) * (X - C s) ^ 5 +
        C (P1.coeff 4) * (X - C s) ^ 4 + C (P1.coeff 3) * (X - C s) ^ 3 +
        C (P1.coeff 2) * (X - C s) ^ 2 + C (P1.coeff 1) * (X - C s) + C (P1.coeff 0) =
        C (single 4 (1 : k)) * X ^ 6 + C (P1.coeff 5 - (6 : L1 k) * single 4 (1 : k) * s) * X ^ 5 +
        C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 := by
      dsimp only [c4, c3, c2, c1, c0]; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
    rw [hring, h5kill, map_zero, zero_mul, add_zero]
  let a : L1 k := single (-2) ((1 : k) / 2) * c4; let b : L1 k := single (-2) ((1 : k) / 2) * c3
  let e2 : L1 k := c2 - a ^ 2; let e1 : L1 k := c1 - (2 : L1 k) * a * b; let e0 : L1 k := c0 - b ^ 2
  set H : (L1 k)[X] := C (single 2 (1 : k)) * X ^ 3 + C a * X + C b
  set E : (L1 k)[X] := C e2 * X ^ 2 + C e1 * X + C e0
  have hPU_H2E : P_U = H ^ 2 + E := by
    have h4 : (single 2 (1 : k) : L1 k) ^ 2 = single 4 (1 : k) := by rw [L1_single_pow]; congr 1; norm_num
    have h2id : (2 : L1 k) * single 2 (1 : k) * single (-2) ((1 : k) / 2) = 1 := by
      rw [L1_nat 2, L1_single_mul_single, L1_single_mul_single]
      rw [show (0 : ℤ) + 2 + -2 = 0 by decide, show (2 : k) * 1 * ((1 : k) / 2) = 1 by norm_num] <;> rfl
    have h2a : (2 : L1 k) * single 2 (1 : k) * a = c4 := by dsimp only [a]; rw [← mul_assoc, h2id, one_mul]
    have h2b : (2 : L1 k) * single 2 (1 : k) * b = c3 := by dsimp only [b]; rw [← mul_assoc, h2id, one_mul]
    have hRHS : H ^ 2 + E = C ((single 2 (1 : k) : L1 k) ^ 2) * X ^ 6 + C ((2 : L1 k) * single 2 (1 : k) * a) * X ^ 4 +
        C ((2 : L1 k) * single 2 (1 : k) * b) * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0 := by
      dsimp only [H, E, e2, e1, e0]; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; ring
    rw [hRHS, h4, h2a, h2b]; exact hPU_alg
  let D : (L1 k)[X] := Q_U - (H ^ 3 + C (single 0 ((3 : k) / 2)) * (E * H))
  have hQU_eq : Q_U = H ^ 3 + C (single 0 ((3 : k) / 2)) * (E * H) + D := by dsimp only [D]; ring
  have hD_deg : D.natDegree ≤ 8 := by
    have hlin_deg : (X - C s : (L1 k)[X]).natDegree ≤ 1 := by compute_degree!
    have hQU_deg : Q_U.natDegree ≤ 9 := natDegree_comp_le.trans (by nlinarith)
    have hQU_c9 : Q_U.coeff 9 = single 6 (1 : k) := by
      have hrem_deg : (Q1 - C (single 6 (1 : k)) * X ^ 9).natDegree ≤ 8 := natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
        rw [Polynomial.coeff_sub, coeff_C_mul_X_pow]
        by_cases h9 : i = 9; · subst h9; simp [hQ1_9]
        · rw [coeff_eq_zero_of_natDegree_lt (by omega), ite_eq_right h9, sub_zero]
      dsimp only [Q_U]; conv_lhs => rw [show Q1 = C (single 6 (1 : k)) * X ^ 9 + (Q1 - C (single 6 (1 : k)) * X ^ 9) by ring]
      have hrem9 : ((Q1 - C (single 6 (1 : k)) * X ^ 9).comp (X - C s)).coeff 9 = 0 := by
        apply coeff_eq_zero_of_natDegree_lt
        exact natDegree_comp_le.trans_lt (by nlinarith)
      rw [add_comp, mul_comp, C_comp, pow_comp, X_comp, Polynomial.coeff_add,
        hrem9, add_zero, coeff_C_mul]
      have hmon : ((X - C s : (L1 k)[X]) ^ 9).coeff 9 = 1 := by
        have h9m := (monic_X_sub_C s).pow 9
        have hd9 : ((X - C s : (L1 k)[X]) ^ 9).natDegree = 9 := by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
        simpa [Polynomial.Monic, Polynomial.leadingCoeff, hd9] using h9m
      rw [hmon, mul_one]
    have hH_deg : H.natDegree ≤ 3 := by dsimp only [H]; compute_degree!
    have hH2_deg : (H ^ 2).natDegree ≤ 6 := by rw [pow_two]; exact natDegree_mul_le.trans (by omega)
    have hH3_deg : (H ^ 3).natDegree ≤ 9 := by rw [pow_succ]; exact natDegree_mul_le.trans (by omega)
    have hH3_c9 : (H ^ 3).coeff 9 = single 6 (1 : k) := by
      rw [pow_succ, show (9 : ℕ) = 6 + 3 by decide, poly_mul_top hH2_deg hH_deg,
        pow_two, show (6 : ℕ) = 3 + 3 by decide, poly_mul_top hH_deg hH_deg,
        show H.coeff 3 = single 2 (1 : k) by dsimp [H]; simp, L1_single_mul_single, L1_single_mul_single] <;> norm_num
    have hEH_deg : (C (single 0 ((3 : k) / 2)) * (E * H)).natDegree ≤ 5 := by dsimp only [E, H]; compute_degree!
    rw [natDegree_le_iff_coeff_eq_zero]; intro i hi
    dsimp only [D]; rw [Polynomial.coeff_sub, Polynomial.coeff_add]
    by_cases h9 : i = 9
    · subst h9; rw [hQU_c9, hH3_c9, coeff_eq_zero_of_natDegree_lt (by omega : _ < 9), add_zero, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q_U.natDegree < i),
        coeff_eq_zero_of_natDegree_lt (by omega : (H ^ 3).natDegree < i),
        coeff_eq_zero_of_natDegree_lt (by omega : _ < i), add_zero, sub_zero]
  have hP1_hi : ∀ (i : ℕ) (n : ℤ), 10 - (i : ℤ) < n → (P1.coeff i).coeff n = 0 := fun i n hn => by
    rw [hP1_c, embedY_coeff]; split_ifs with h0; (exact hP0_sum i n.toNat (by omega)); rfl
  have hs_hi : ∀ n, 1 < n → s.coeff n = 0 := fun n hn => by
    dsimp only [s]; rw [L1_coeff_single_mul, hP1_hi 5 (n - -4) (by omega), mul_zero]
  have hs2_hi : ∀ n, 2 < n → (s ^ 2).coeff n = 0 := by rw [pow_two]; exact fun n hn => L1_supp_le_mul hs_hi hs_hi n (by omega)
  have hs3_hi : ∀ n, 3 < n → (s ^ 3).coeff n = 0 := by rw [pow_succ]; exact fun n hn => L1_supp_le_mul hs2_hi hs_hi n (by omega)
  have hsingle_hi : ∀ (m : ℤ) (r : k) (n : ℤ), m < n → (single m r : L1 k).coeff n = 0 := fun m r n hn => by
    rw [L1_coeff_single, ite_eq_right (by omega)]
  have ha_hi : ∀ n, 4 < n → a.coeff n = 0 := fun n hn => by
    dsimp only [a, c4]; rw [L1_coeff_single_mul]
    rw [L1_supp_le_add (L1_supp_le_sub (fun m hm => hP1_hi 4 m (by omega)) (by rw [L1_nat 5]; exact fun m hm => L1_supp_le_mul (L1_supp_le_mul (hsingle_hi 0 _) (fun x hx => hP1_hi 5 x (by omega))) hs_hi m (by omega)))
      (by rw [L1_nat 15]; exact fun m hm => L1_supp_le_mul (L1_supp_le_mul (hsingle_hi 0 _) (hsingle_hi 4 _)) hs2_hi m (by omega)) (n - -2) (by omega), mul_zero]
  have hb_hi : ∀ n, 5 < n → b.coeff n = 0 := fun n hn => by
    dsimp only [b, c3]; rw [L1_coeff_single_mul]
    rw [L1_supp_le_sub (L1_supp_le_add (L1_supp_le_sub (fun m hm => hP1_hi 3 m (by omega))
        (by rw [L1_nat 4]; exact fun m hm => L1_supp_le_mul (L1_supp_le_mul (hsingle_hi 0 _) (fun x hx => hP1_hi 4 x (by omega))) hs_hi m (by omega)))
      (by rw [L1_nat 10]; exact fun m hm => L1_supp_le_mul (L1_supp_le_mul (hsingle_hi 0 _) (fun x hx => hP1_hi 5 x (by omega))) hs2_hi m (by omega)))
      (by rw [L1_nat 20]; exact fun m hm => L1_supp_le_mul (L1_supp_le_mul (hsingle_hi 0 _) (hsingle_hi 4 _)) hs3_hi m (by omega)) (n - -2) (by omega), mul_zero]
  have hnoncube : a.coeff 4 ≠ 0 ∨ b.coeff 5 ≠ 0 := by
    set u1 : k := α⁻¹; set u2 : k := (α - β1)⁻¹; set u3 : k := (α - β2)⁻¹
    set s1 : k := (u1 + u2 + u3) / 3; set w1 : k := u1 - s1; set w2 : k := u2 - s1; set w3 : k := u3 - s1
    have hp5_5 : (P1.coeff 5).coeff 5 = 2 * (u1 + u2 + u3) := by rw [hP1_c, embedY_coeff, ite_eq_left (by decide)]; exact hP0_5_5
    have hp4_6 : (P1.coeff 4).coeff 6 = (u1 + u2 + u3) ^ 2 + 2 * (u1 * u2 + u2 * u3 + u3 * u1) := by rw [hP1_c, embedY_coeff, ite_eq_left (by decide)]; exact hP0_4_6
    have hp3_7 : (P1.coeff 3).coeff 7 = 2 * (u1 + u2 + u3) * (u1 * u2 + u2 * u3 + u3 * u1) + 2 * (u1 * u2 * u3) := by rw [hP1_c, embedY_coeff, ite_eq_left (by decide)]; exact hP0_3_7
    have hs_1 : s.coeff 1 = s1 := by dsimp only [s, s1]; rw [L1_coeff_single_mul, show (1 : ℤ) - -4 = 5 by decide, hp5_5]; ring
    have hs2_2 : (s ^ 2).coeff 2 = s1 ^ 2 := by rw [pow_two, show (2 : ℤ) = 1 + 1 by decide, L1_top_coeff_mul hs_hi hs_hi, hs_1, pow_two]
    have hs3_3 : (s ^ 3).coeff 3 = s1 ^ 3 := by rw [pow_succ, show (3 : ℤ) = 2 + 1 by decide, L1_top_coeff_mul hs2_hi hs_hi, hs2_2, hs_1]; ring
    have ha4_val : a.coeff 4 = w1 * w2 + w2 * w3 + w3 * w1 := by
      dsimp only [a, c4]; rw [L1_coeff_single_mul, show (4 : ℤ) - -2 = 6 by decide, L1_coeff_add, L1_coeff_sub]
      have ht1 : ((5 : L1 k) * P1.coeff 5 * s).coeff 6 = 5 * (P1.coeff 5).coeff 5 * s1 := by
        rw [L1_nat 5, mul_assoc, L1_coeff_single_mul, sub_zero]
        have ht := L1_top_coeff_mul (fun x hx => hP1_hi 5 x (by omega)) hs_hi
        rw [show (10 - ((5 : ℕ) : ℤ)) + 1 = 6 by decide, hs_1] at ht; rw [ht]; push_cast <;> ring
      have ht2 : ((15 : L1 k) * single 4 (1 : k) * s ^ 2).coeff 6 = 15 * s1 ^ 2 := by
        rw [L1_nat 15, L1_single_mul_single, L1_coeff_single_mul, show (6 : ℤ) - (0 + 4) = 2 by decide, hs2_2]; push_cast; ring
      rw [hp4_6, ht1, ht2, hp5_5]; dsimp only [w1, w2, w3, s1]; ring
    have hb5_val : b.coeff 5 = w1 * w2 * w3 := by
      dsimp only [b, c3]; rw [L1_coeff_single_mul, show (5 : ℤ) - -2 = 7 by decide, L1_coeff_sub, L1_coeff_add, L1_coeff_sub]
      have ht1 : ((4 : L1 k) * P1.coeff 4 * s).coeff 7 = 4 * (P1.coeff 4).coeff 6 * s1 := by
        rw [L1_nat 4, mul_assoc, L1_coeff_single_mul, sub_zero]
        have ht := L1_top_coeff_mul (fun x hx => hP1_hi 4 x (by omega)) hs_hi
        rw [show (10 - ((4 : ℕ) : ℤ)) + 1 = 7 by decide, hs_1] at ht; rw [ht]; push_cast <;> ring
      have ht2 : ((10 : L1 k) * P1.coeff 5 * s ^ 2).coeff 7 = 10 * (P1.coeff 5).coeff 5 * s1 ^ 2 := by
        rw [L1_nat 10, mul_assoc, L1_coeff_single_mul, sub_zero]
        have ht := L1_top_coeff_mul (fun x hx => hP1_hi 5 x (by omega)) hs2_hi
        rw [show (10 - ((5 : ℕ) : ℤ)) + 2 = 7 by decide, hs2_2] at ht; rw [ht]; push_cast <;> ring
      have ht3 : ((20 : L1 k) * single 4 (1 : k) * s ^ 3).coeff 7 = 20 * s1 ^ 3 := by
        rw [L1_nat 20, L1_single_mul_single, L1_coeff_single_mul, show (7 : ℤ) - (0 + 4) = 3 by decide, hs3_3]; push_cast; ring
      rw [hp3_7, ht1, ht2, ht3, hp4_6, hp5_5]; dsimp only [w1, w2, w3, s1]; ring
    by_contra hboth; push Not at hboth; obtain ⟨h40, h50⟩ := hboth
    rw [ha4_val] at h40; rw [hb5_val] at h50
    have hsumw : w1 + w2 + w3 = 0 := by dsimp only [w1, w2, w3, s1]; ring
    have hw1 : w1 = 0 := eq_zero_of_pow_eq_zero (by linear_combination (w1 ^ 2) * hsumw - w1 * h40 + h50 : w1 ^ 3 = 0)
    have hw2 : w2 = 0 := eq_zero_of_pow_eq_zero (by linear_combination (w2 ^ 2) * hsumw - w2 * h40 + h50 : w2 ^ 3 = 0)
    have hα_eq : α = α - β1 := inv_injective (by dsimp only [w1, w2] at hw1 hw2; linear_combination hw1 - hw2)
    exact hβ1 (by linear_combination hα_eq)
  rw [hPU_H2E, hQU_eq] at hJ_U
  obtain ⟨e0', r1, r0, hJ_red⟩ := branchB_reduce_D hD_deg hJ_U
  obtain ⟨he2_ne, v, C1, ha_rel, hb_rel, heq2, heq1, heq0⟩ := branchB_solve_low hc' hJ_red
  obtain ⟨o, d, ho, hd, hed_nz, heo_lo, hed_hi, hv_lo⟩ := branchB_mason_stothers he2_ne hc' heq2
  exact branchB_kill_d1_d2 hc' ho hd hed_nz heo_lo hed_hi hv_lo hs_hi ha_hi hb_hi hnoncube ha_rel hb_rel heq2 heq1 heq0


section MainTheorem

/- Excludes the `(2, 3), (5, 20)` (`deg = (50, 75)`) window class. -/
set_option maxHeartbeats 2500000 in
theorem exclude_5_20_23 {P Q : Plane k} (s0 : StandardPQ P Q 2 3 5 20) : False := by
  classical
  obtain ⟨P', Q', s, hcorner1, hQ_cap1, hQ_corner, hQ_supp⟩ := s0.diagonal_center
  obtain ⟨c, hc, hj⟩ := rotated_bracket (P := P') (Q := Q') s.jacobian
  obtain ⟨dx, dy, g, u, v, f, l, step, hg_root, _⟩ := s.record
  have hsteps := step_5_20 step
  change (5 - dx = 1 ∧ 20 - dy = 0 ∧ g = 2) ∨ (5 - dx = 1 ∧ 20 - dy = 0 ∧ g = 3) at hsteps
  have hdy_le : dy ≤ 20 := l.bound
  have hdx : dx = 4 := by rcases hsteps with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
  have hdy : dy = 20 := by rcases hsteps with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
  have hg23 : g = 2 ∨ g = 3 := by rcases hsteps with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> [exact Or.inl h3; exact Or.inr h3]
  subst hdx; subst hdy
  obtain ⟨u_root, hu_ne, hu_rm⟩ := hg_root.resolve_left (by rcases hg23 with rfl | rfl <;> decide)
  have hrowP_emb : RowAt 5 (-1) (embed P') 10 (C u * f ^ 2) :=
    reweight (r := 5) (t := -1) (e := 10) (by decide) (by decide) (by simp [start]) (by simp [start]) l.face.left
  have hrowQ_emb : RowAt 5 (-1) (embed Q') 15 (C v * f ^ 3) :=
    reweight (r := 5) (t := -1) (e := 15) (by decide) (by decide) (by simp [start]) (by simp [start]) l.face.right
  obtain ⟨Rp, hRp_eq, hrowP_rot⟩ := rotate_face_general (A := 1) (B := 5) (M := 2) (by decide) (by decide) (by decide) hrowP_emb
  obtain ⟨Rq, hRq_eq, hrowQ_rot⟩ := rotate_face_general (A := 1) (B := 5) (M := 3) (by decide) (by decide) (by decide) hrowQ_emb
  have hmainP : RowAt (-1) 5 (rotated P') 10 (X ^ 2 * Rp) := by
    change RowAt (-1) 5 (rotated P') 10 _ at hrowP_rot; rwa [pow_one, comp_X] at hrowP_rot
  have hmainQ : RowAt (-1) 5 (rotated Q') 15 (X ^ 3 * Rq) := by
    change RowAt (-1) 5 (rotated Q') 15 _ at hrowQ_rot; rwa [pow_one, comp_X] at hrowQ_rot
  let α : k := u_root ^ 5
  have hα_ne : α ≠ 0 := pow_ne_zero 5 hu_ne
  have hRp_ne : Rp ≠ 0 := fun h => hrowP_emb.nz (by rw [hRp_eq, h, zero_comp])
  have hRq_ne : Rq ≠ 0 := fun h => hrowQ_emb.nz (by rw [hRq_eq, h, zero_comp])
  have hRp_deg : Rp.natDegree = 8 := by
    have h1 := congrArg natDegree hRp_eq
    rw [natDegree_C_mul l.face.scaleP, natDegree_pow, l.face.degree, natDegree_comp, natDegree_X_pow] at h1; simp only [start] at h1; omega
  have hRp_rm : Rp.rootMultiplicity α = 2 * g := by
    have h1 : (C u * f ^ 2).rootMultiplicity u_root = 2 * g := by
      rw [rootMultiplicity_C_mul l.face.scaleP, pow_two, rootMultiplicity_mul (mul_ne_zero l.face.root l.face.root), hu_rm]; ring
    rwa [hRp_eq, pullback_order hRp_ne hu_ne (by decide : 0 < 5)] at h1
  have hRq_rm : Rq.rootMultiplicity α = 3 * g := by
    have h1 : (C v * f ^ 3).rootMultiplicity u_root = 3 * g := by
      rw [rootMultiplicity_C_mul l.face.scaleQ, pow_succ, pow_two,
        rootMultiplicity_mul (mul_ne_zero (mul_ne_zero l.face.root l.face.root) l.face.root),
        rootMultiplicity_mul (mul_ne_zero l.face.root l.face.root), hu_rm]; ring
    rwa [hRq_eq, pullback_order hRq_ne hu_ne (by decide : 0 < 5)] at h1
  have hf0_ne : f.eval 0 ≠ 0 := fun h0 => by
    have hbot : f.rootMultiplicity 0 = 0 := by simpa [start] using l.bottom
    have := (rootMultiplicity_pos l.face.root).mpr h0; omega
  have hRp0_ne : Rp.eval 0 ≠ 0 := by
    have h1 := congrArg (Polynomial.eval 0) hRp_eq
    simp only [eval_mul, eval_C, eval_pow, eval_comp, eval_X, zero_pow (by decide : 5 ≠ 0)] at h1
    rw [← h1]; exact mul_ne_zero l.face.scaleP (pow_ne_zero 2 hf0_ne)
  have hRp_even : ∀ w : k, 2 ∣ Rp.rootMultiplicity w := fun w => by
    by_cases hw : w = 0
    · subst hw; rw [rootMultiplicity_eq_zero hRp0_ne]; exact dvd_zero 2
    · obtain ⟨z, hz⟩ := IsAlgClosed.exists_root ((X : k[X]) ^ 5 - C w) (by rw [degree_X_pow_sub_C (by decide) w]; decide)
      simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hz
      have hz0 : z ≠ 0 := fun h => hw (by rw [← hz, h, zero_pow (by decide : 5 ≠ 0)])
      have h1 : (C u * f ^ 2).rootMultiplicity z = Rp.rootMultiplicity w := by
        rw [hRp_eq, pullback_order hRp_ne hz0 (by decide : 0 < 5), hz]
      rw [← h1, rootMultiplicity_C_mul l.face.scaleP, pow_two, rootMultiplicity_mul (mul_ne_zero l.face.root l.face.root)]
      exact ⟨f.rootMultiplicity z, by ring⟩
  have hF_supp0 : ∀ e ∈ (rotated P').coeff.support, e.2 ≤ 10 := fun e he => by
    rw [rotated_support] at he; obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp he; exact (s.left u0 hu0).1
  have hmainP_deg : (X ^ 2 * Rp).natDegree = 2 * 5 := by
    rw [natDegree_mul (pow_ne_zero 2 X_ne_zero) hRp_ne, natDegree_X_pow, hRp_deg]
  have hmainP_rα : (X ^ 2 * Rp).IsRoot α := by
    have hr := (rootMultiplicity_pos hRp_ne).mp (by rw [hRp_rm]; rcases hg23 with rfl | rfl <;> decide)
    simp [IsRoot, IsRoot.def.mp hr]
  obtain ⟨β0, γ0, hcapF1, hcapG1, hrowF1, _, _, hj1⟩ :=
    advance_to_four (p := 2) (q := 3) (a := 5) (A := 1) (B := 5) (d0 := 10)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hmainP hmainP_deg (by decide) (by simp [IsRoot]) hmainP_rα hα_ne.symm
      (fun m h10 h2 => by obtain ⟨k1, rfl⟩ := h2; obtain ⟨k2, hk2⟩ := h10; omega)
      hcorner1 hF_supp0 hQ_cap1 hQ_corner hQ_supp hc hj
  set F1 := shiftMap 3 γ0 (shiftMap 2 β0 (rotated P')); set G1 := shiftMap 3 γ0 (shiftMap 2 β0 (rotated Q'))
  have hrowG1 : RowAt (-1) 5 G1 15 (X ^ 3 * Rq) :=
    shiftMap_preserves_neg_face (A := 1) (B := 5) (N := 3) (by decide) (by decide)
      (shiftMap_preserves_neg_face (A := 1) (B := 5) (N := 2) (by decide) (by decide) hmainQ)
  set F2 := shiftMap 5 α F1; set G2 := shiftMap 5 α G1
  have hcapF2 : capped 1 (-4) 0 F2 := shiftMap_preserves_capped_below (by decide : 4 ≤ 5) α hcapF1
  have hcapG2 : capped 1 (-4) 0 G2 := shiftMap_preserves_capped_below (by decide : 4 ≤ 5) α hcapG1
  have hrowF2 : RowAt (-1) 5 F2 10 ((X ^ 2 * Rp).comp (X + C α)) := shiftMap_self_row α hrowF1
  have hrowG2 : RowAt (-1) 5 G2 15 ((X ^ 3 * Rq).comp (X + C α)) := shiftMap_self_row α hrowG1
  have hj2 : jac F2 G2 = single (0, 0) c := by rw [shiftMap_jac, hj1, shiftMap_constant]
  have hgQ_ord : ((X ^ 3 * Rq).comp (X + C α)).rootMultiplicity 0 = 3 * g := by
    have h1 := rootMultiplicity_comp_C_mul_X_add_C (X ^ 3 * Rq) 1 α 0 isUnit_one
    simp only [map_one, one_mul, mul_zero, zero_add] at h1
    rw [h1, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero 3 X_ne_zero) hRq_ne),
      rootMultiplicity_eq_zero (by simp [IsRoot, hα_ne]), zero_add, hRq_rm]
  obtain ⟨Qrem, hQrem_eq, hQrem_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Rp hRp_ne α
  rw [hRp_rm] at hQrem_eq
  have hQrem_ne : Qrem ≠ 0 := fun h => hRp_ne (by rw [hQrem_eq, h, mul_zero])
  have hQrem_deg : Qrem.natDegree = 8 - 2 * g := by
    have h1 := congrArg natDegree hQrem_eq
    rw [hRp_deg, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero α)) hQrem_ne, natDegree_pow, natDegree_X_sub_C, mul_one] at h1; omega
  have hQrem_0 : Qrem.eval 0 ≠ 0 := fun h0 => hRp0_ne (by rw [hQrem_eq, eval_mul, h0, mul_zero])
  have hQrem_α : Qrem.eval α ≠ 0 := fun hα0 => hQrem_ndvd (dvd_iff_isRoot.mpr hα0)
  have hQrem_even : ∀ z : k, 2 ∣ Qrem.rootMultiplicity z := fun z => by
    have hmul : Rp.rootMultiplicity z = ((X - C α) ^ (2 * g)).rootMultiplicity z + Qrem.rootMultiplicity z := by
      rw [hQrem_eq, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero α)) hQrem_ne)]
    have hpow : ∀ n : ℕ, ((X - C α) ^ n).rootMultiplicity z = n * (X - C α).rootMultiplicity z := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero α)) (X_sub_C_ne_zero α)), ih, Nat.succ_mul]
    rw [hpow, Nat.mul_assoc] at hmul; obtain ⟨m, hm⟩ := hRp_even z
    exact ⟨m - g * (X - C α).rootMultiplicity z, by omega⟩
  rcases hg23 with rfl | rfl
  · obtain ⟨aP, β1, β2, haP, hQrem_form⟩ := poly_even_mult_deg4 hQrem_ne hQrem_deg hQrem_even
    have hβ1 : β1 ≠ 0 := fun h0 => hQrem_0 (by rw [hQrem_form, h0]; simp)
    have hαβ1 : α ≠ β1 := fun heq => hQrem_α (by rw [hQrem_form, heq]; simp)
    have hαβ2 : α ≠ β2 := fun heq => hQrem_α (by rw [hQrem_form, heq]; simp)
    have hcomp_eq : (X ^ 2 * Rp).comp (X + C α) =
        C aP * X ^ 4 * ((X + C α) * (X + C (α - β1)) * (X + C (α - β2))) ^ 2 := by
      rw [hQrem_eq, hQrem_form]; simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
      rw [show X + C α - C β1 = X + C (α - β1) by rw [map_sub]; ring,
        show X + C α - C β2 = X + C (α - β2) by rw [map_sub]; ring]; ring
    rw [hcomp_eq] at hrowF2
    exact branchB_contra haP hα_ne hβ1 hαβ1 hαβ2 hc hcapF2 hcapG2 hrowF2 hrowG2 hgQ_ord hj2
  · obtain ⟨aP, β, haP, hQrem_form⟩ := poly_even_mult_deg2 hQrem_ne hQrem_deg hQrem_even
    have hβ : β ≠ 0 := fun h0 => hQrem_0 (by rw [hQrem_form, h0]; simp)
    have hαβ : α ≠ β := fun heq => hQrem_α (by rw [hQrem_form, heq]; simp)
    have hcomp_eq : (X ^ 2 * Rp).comp (X + C α) = C aP * X ^ 6 * (X + C α) ^ 2 * (X + C (α - β)) ^ 2 := by
      rw [hQrem_eq, hQrem_form]; simp only [mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
      rw [show X + C α - C β = X + C (α - β) by rw [map_sub]; ring]; ring
    rw [hcomp_eq] at hrowF2
    exact branchA_contra haP hα_ne hβ hαβ hc hcapF2 hcapG2 hrowF2 hrowG2 hgQ_ord hj2

end MainTheorem

end WindowClass.C50
