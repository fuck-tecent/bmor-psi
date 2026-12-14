import Conjectures.PlanarJacobian.BlueWindowInverseBound.Case5075Top
import Conjectures.PlanarJacobian.BlueWindowInverseBound.LowerSlope

noncomputable section
namespace BlueWindowClass.C50

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra BlueWindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

section BranchB
set_option maxHeartbeats 500000 in
theorem branchB_reduce_D {a b e2 e1 e0 s : L1 k} {D : (L1 k)[X]} {c' : k}
    (hD_deg : D.natDegree ≤ 8)
    (hJ : L1jac ((C (single 2 (1 : k)) * X ^ 3 + C a * X + C b) ^ 2 + (C e2 * X ^ 2 + C e1 * X + C e0))
      ((C (single 2 (1 : k)) * X ^ 3 + C a * X + C b) ^ 3 +
        C (single 0 ((3 : k) / 2)) * ((C e2 * X ^ 2 + C e1 * X + C e0) *
          (C (single 2 (1 : k)) * X ^ 3 + C a * X + C b)) + D) =
      C (single 0 c') * (X - C s) ^ 2) :
    ∃ (e0' r1 r0 : L1 k),
      L1jac ((C (single 2 (1 : k)) * X ^ 3 + C a * X + C b) ^ 2 + (C e2 * X ^ 2 + C e1 * X + C e0'))
        ((C (single 2 (1 : k)) * X ^ 3 + C a * X + C b) ^ 3 +
          C (single 0 ((3 : k) / 2)) * ((C e2 * X ^ 2 + C e1 * X + C e0') *
            (C (single 2 (1 : k)) * X ^ 3 + C a * X + C b)) + (C r1 * X + C r0)) =
        C (single 0 c') * (X - C s) ^ 2 := by
  let H : (L1 k)[X] := C (single 2 (1 : k)) * X ^ 3 + C a * X + C b
  have hRHS_deg : (C (single 0 c') * (X - C s) ^ 2).natDegree ≤ 2 := by compute_degree!
  have hkill : ∀ {e0x : L1 k} {Dx : (L1 k)[X]} {m : ℕ}, 2 ≤ m → Dx.natDegree ≤ m →
      L1jac (H ^ 2 + (C e2 * X ^ 2 + C e1 * X + C e0x))
        (H ^ 3 + C (single 0 ((3 : k) / 2)) * ((C e2 * X ^ 2 + C e1 * X + C e0x) * H) + Dx) =
        C (single 0 c') * (X - C s) ^ 2 →
      single 1 (3 : k) * dY (Dx.coeff m) - single 0 ((2 * (m : ℤ) : ℤ) : k) * Dx.coeff m = 0 := by
    intro e0x Dx m hm hdeg hJx
    have h2J := congrArg ((2 : (L1 k)[X]) * ·) hJx; rw [L1jac_H2_E_two] at h2J
    have hc := congrArg (fun P : (L1 k)[X] => P.coeff (m + 5)) h2J
    rw [branchB_top_D_coeff (a:=a) (b:=b) (e2:=e2) (e1:=e1) (e0:=e0x) hm hdeg] at hc
    have hr0 : ((2 : (L1 k)[X]) * (C (single 0 c') * (X - C s) ^ 2)).coeff (m + 5) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le (by rw [natDegree_ofNat]; omega))
    rw [hr0] at hc; exact L1_mul_left_cancel (L1_single_ne (m := 3) (a := (4 : k)) (by norm_num)) (by rw [mul_zero]; exact hc)
  have hdrop : ∀ {Dx : (L1 k)[X]} {m : ℕ}, Dx.natDegree ≤ m + 1 → Dx.coeff (m + 1) = 0 → Dx.natDegree ≤ m := by
    intro Dx m hle h0; rw [natDegree_le_iff_coeff_eq_zero]; intro j hj
    by_cases h1 : j = m + 1; (rwa [h1]); exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hD7 : D.natDegree ≤ 7 := hdrop hD_deg (L1_ode_3n_zero (m := 16) (by decide) (hkill (by decide) hD_deg hJ))
  have hD6 : D.natDegree ≤ 6 := hdrop hD7 (L1_ode_3n_zero (m := 14) (by decide) (hkill (by decide) hD7 hJ))
  have hk6 := hkill (e0x := e0) (Dx := D) (m := 6) (by decide) hD6 hJ
  rw [show 2 * ((6 : ℕ) : ℤ) = 3 * 4 by decide] at hk6
  obtain ⟨c6, hc6⟩ := L1_ode_3n_single (f := D.coeff 6) (r := 4) hk6
  let E0 : (L1 k)[X] := C e2 * X ^ 2 + C e1 * X + C e0
  let D1 : (L1 k)[X] := D - C (single 0 c6) * (H ^ 2 + E0)
  have hJ1 : L1jac (H ^ 2 + E0) (H ^ 3 + C (single 0 ((3 : k) / 2)) * (E0 * H) + D1) =
      C (single 0 c') * (X - C s) ^ 2 := by
    rw [show H ^ 3 + C (single 0 ((3 : k) / 2)) * (E0 * H) + D1 =
        (H ^ 3 + C (single 0 ((3 : k) / 2)) * (E0 * H) + D) - C (single 0 c6) * (H ^ 2 + E0) by dsimp [D1]; ring,
      L1jac_sub_right, L1jac_mul_right, L1jac_C_single0_right, L1jac_self, mul_zero, mul_zero, add_zero, sub_zero]
    exact hJ
  have hH_deg : H.natDegree ≤ 3 := by dsimp only [H]; compute_degree!
  have hE0_deg : E0.natDegree ≤ 2 := by dsimp only [E0]; compute_degree!
  have hP0_deg : (H ^ 2 + E0).natDegree ≤ 6 :=
    (natDegree_add_le _ _).trans (max_le (by rw [pow_two]; exact natDegree_mul_le.trans (by omega)) (by omega))
  have hP0_c6 : (H ^ 2 + E0).coeff 6 = single 4 (1 : k) := by
    rw [Polynomial.coeff_add, coeff_eq_zero_of_natDegree_lt (by omega : E0.natDegree < 6), add_zero,
      pow_two, show (6 : ℕ) = 3 + 3 by decide, poly_mul_top hH_deg hH_deg,
      show H.coeff 3 = single 2 (1 : k) by dsimp [H]; simp, L1_single_mul_single] <;> norm_num
  have hD1_6 : D1.natDegree ≤ 6 :=
    (natDegree_sub_le _ _).trans (max_le hD6 (natDegree_mul_le.trans (by rw [natDegree_C]; omega)))
  have hD1_5 : D1.natDegree ≤ 5 := hdrop hD1_6 (by
    dsimp only [D1]; rw [Polynomial.coeff_sub, coeff_C_mul, hc6, hP0_c6, L1_single_mul_single]; simp)
  have hD1_4 : D1.natDegree ≤ 4 := hdrop hD1_5 (L1_ode_3n_zero (m := 10) (by decide) (hkill (by decide) hD1_5 hJ1))
  have hD1_3 : D1.natDegree ≤ 3 := hdrop hD1_4 (L1_ode_3n_zero (m := 8) (by decide) (hkill (by decide) hD1_4 hJ1))
  have hk3 := hkill (e0x := e0) (Dx := D1) (m := 3) (by decide) hD1_3 hJ1
  rw [show 2 * ((3 : ℕ) : ℤ) = 3 * 2 by decide] at hk3
  obtain ⟨c3, hc3⟩ := L1_ode_3n_single (f := D1.coeff 3) (r := 2) hk3
  let e0' : L1 k := e0 + single 0 ((2 : k) / 3 * c3)
  let E1 : (L1 k)[X] := C e2 * X ^ 2 + C e1 * X + C e0'
  let D2 : (L1 k)[X] := D1 - C (single 0 c3) * H
  have hJ2 : L1jac (H ^ 2 + E1) (H ^ 3 + C (single 0 ((3 : k) / 2)) * (E1 * H) + D2) =
      C (single 0 c') * (X - C s) ^ 2 := by
    have hE1 : E1 = E0 + C (single 0 ((2 : k) / 3 * c3)) := by dsimp only [E1, E0, e0']; rw [map_add]; ring
    have hprod : C (single (0 : ℤ) ((3 : k) / 2)) * C (single (0 : ℤ) ((2 : k) / 3 * c3)) = C (single (0 : ℤ) c3) := by
      rw [← C_mul, L1_single_mul_single]; congr 1; congr 1 <;> ring
    have hQeq : H ^ 3 + C (single 0 ((3 : k) / 2)) * (E1 * H) + D2 =
        H ^ 3 + C (single 0 ((3 : k) / 2)) * (E0 * H) + D1 := by rw [hE1]; dsimp only [D2]; linear_combination H * hprod
    rw [hQeq, hE1, ← add_assoc, L1jac_add_left, L1jac_C_single0_left, add_zero]; exact hJ1
  have hD2_3 : D2.natDegree ≤ 3 :=
    (natDegree_sub_le _ _).trans (max_le hD1_3 (natDegree_mul_le.trans (by rw [natDegree_C]; omega)))
  have hD2_2 : D2.natDegree ≤ 2 := hdrop hD2_3 (by
    dsimp only [D2]; rw [Polynomial.coeff_sub, coeff_C_mul, hc3, show H.coeff 3 = single 2 (1 : k) by dsimp [H]; simp,
      L1_single_mul_single]; simp)
  have hD2_1 : D2.natDegree ≤ 1 := hdrop hD2_2 (L1_ode_3n_zero (m := 4) (by decide) (hkill (by decide) hD2_2 hJ2))
  have hD2_eq : D2 = C (D2.coeff 1) * X + C (D2.coeff 0) := by
    apply Polynomial.ext; intro i; match i with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      rw [coeff_eq_zero_of_natDegree_lt (by omega : D2.natDegree < n + 2)]
      simp
  refine ⟨e0', D2.coeff 1, D2.coeff 0, ?_⟩
  rw [hD2_eq] at hJ2
  exact hJ2

end BranchB
end BlueWindowClass.C50
