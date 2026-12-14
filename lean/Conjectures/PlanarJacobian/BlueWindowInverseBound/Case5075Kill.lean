import Conjectures.PlanarJacobian.BlueWindowInverseBound.Case5075Helpers
import Conjectures.PlanarJacobian.BlueWindowInverseBound.LowerSlope

noncomputable section
namespace BlueWindowClass.C50

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra BlueWindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]

set_option maxHeartbeats 2500000 in
theorem branchB_kill_d1_d2 {a b e2 e1 v s : L1 k} {c' C1 : k} {o d : ℤ}
    (hc' : c' ≠ 0) (ho : o = 0 ∨ o = 1) (hd : d = 1 ∨ d = 2) (hed_nz : e2.coeff d ≠ 0)
    (heo_lo : ∀ n < o, e2.coeff n = 0) (hed_hi : ∀ n, d < n → e2.coeff n = 0)
    (hv_lo : ∀ n < -2, v.coeff n = 0) (hs_hi : ∀ n, 1 < n → s.coeff n = 0)
    (ha_hi : ∀ n, 4 < n → a.coeff n = 0) (hb_hi : ∀ n, 5 < n → b.coeff n = 0)
    (hnoncube : a.coeff 4 ≠ 0 ∨ b.coeff 5 ≠ 0)
    (ha_rel : a * e2 ^ 2 = single 2 (1 : k) * ((2 : k) • (e2 * v) - (3 : k) • (e1 ^ 2)))
    (hb_rel : b * e2 ^ 3 = single 2 (1 : k) * ((2 : k) • (e1 ^ 3) - (2 : k) • (e1 * e2 * v)))
    (heq2 : e2 ^ 3 - single 4 (6 : k) * v ^ 2 = single 3 (-(8 : k) / 3 * c') + single 4 C1)
    (heq1 : single 1 (3 : k) * dY (e1 * e2 ^ 2) - single 0 (10 : k) * (e1 * e2 ^ 2) = single 3 (-(16 : k) / 3 * c') * s)
    (heq0 : single 3 (8 : k) * (e2 ^ 2 * (single 0 c' * s ^ 2)) =
      (3 : k) • (single 5 (12 : k) * (e1 ^ 2 * v * dY v) - single 5 (8 : k) * (e2 * v ^ 2 * dY v) +
        single 1 (6 : k) * (e1 * e2 ^ 3 * dY e1) - single 1 (1 : k) * (e2 ^ 4 * dY v) - single 0 (4 : k) * (e1 ^ 2 * e2 ^ 3))) : False := by
  have he1e2_hi : ∀ n : ℤ, 4 < n → (e1 * e2 ^ 2).coeff n = 0 := fun n hn => by
    have hc := congrArg (fun x : L1 k => x.coeff n) heq1
    rw [L1_coeff_sub, L1_coeff_single_mul, L1_coeff_single_mul, dY_coeff, show n - 1 + 1 = n by ring,
      sub_zero, L1_coeff_single_mul, hs_hi (n - 3) (by omega), mul_zero] at hc
    have hfac : ((3 * n - 10 : ℤ) : k) * (e1 * e2 ^ 2).coeff n = 0 := by push_cast; linear_combination hc
    exact (mul_eq_zero.mp hfac).resolve_left (Int.cast_ne_zero.mpr (by omega))
  have he1_hi : ∀ n : ℤ, 4 - 2 * d < n → e1.coeff n = 0 := by
    by_cases he1_0 : e1 = 0
    · intro n _; rw [he1_0]; exact L1_coeff_zero n
    · obtain ⟨_, de1, _, _, hde1_nz, _, hde1_hi⟩ := L1_min_max_supp he1_0
      have hde1_le : de1 ≤ 4 - 2 * d := by
        by_contra hgt
        have htop := L1_top_coeff_mul hde1_hi (L1_supp_le_mul hed_hi hed_hi)
        rw [L1_top_coeff_mul hed_hi hed_hi, ← pow_two] at htop
        have h0 := he1e2_hi (de1 + (d + d)) (by omega); rw [htop] at h0
        exact mul_ne_zero hde1_nz (mul_ne_zero hed_nz hed_nz) h0
      exact fun n hn => hde1_hi n (by omega)
  have hv_hi : ∀ n : ℤ, d - 1 < n → v.coeff n = 0 := by
    by_cases hv0 : v = 0
    · intro n _; rw [hv0]; exact L1_coeff_zero n
    · obtain ⟨_, Mv, _, _, hMv_nz, _, hMv_hi⟩ := L1_min_max_supp hv0
      have hMv_le : Mv ≤ d - 1 := by
        by_contra hgt
        have he3_hi : ∀ n, 3 * d < n → (e2 ^ 3).coeff n = 0 := by
          rw [pow_succ, pow_two]; exact fun n hn => L1_supp_le_mul (L1_supp_le_mul hed_hi hed_hi) hed_hi n (by omega)
        have hc := congrArg (fun x : L1 k => x.coeff (4 + 2 * Mv)) heq2
        rw [L1_coeff_sub, he3_hi _ (by omega), L1_coeff_single_mul, show 4 + 2 * Mv - 4 = Mv + Mv by ring,
          pow_two, L1_top_coeff_mul hMv_hi hMv_hi, zero_sub, L1_coeff_add, L1_coeff_single, L1_coeff_single,
          ite_eq_right (by omega), ite_eq_right (by omega), add_zero] at hc
        exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (mul_ne_zero hMv_nz hMv_nz)) hc
      exact fun n hn => hMv_hi n (by omega)
  have he2sq_hi : ∀ n, 2 * d < n → (e2 ^ 2).coeff n = 0 := by rw [pow_two]; exact fun n hn => L1_supp_le_mul hed_hi hed_hi n (by omega)
  have he2sq_top : (e2 ^ 2).coeff (2 * d) = e2.coeff d ^ 2 := by rw [pow_two, show 2 * d = d + d by ring, L1_top_coeff_mul hed_hi hed_hi, pow_two]
  have he2cb_hi : ∀ n, 3 * d < n → (e2 ^ 3).coeff n = 0 := by rw [pow_succ]; exact fun n hn => L1_supp_le_mul he2sq_hi hed_hi n (by omega)
  have he2cb_top : (e2 ^ 3).coeff (3 * d) = e2.coeff d ^ 3 := by rw [pow_succ, show 3 * d = 2 * d + d by ring, L1_top_coeff_mul he2sq_hi hed_hi, he2sq_top]; ring
  rcases hd with rfl | rfl
  swap
  · have ha4 : a.coeff 4 = 0 := by
      have hc := congrArg (fun x : L1 k => x.coeff 8) ha_rel
      have hL := L1_top_coeff_mul ha_hi he2sq_hi; rw [show (4 : ℤ) + 2 * 2 = 8 by decide, he2sq_top] at hL
      rw [hL, L1_coeff_single_mul, show (8 : ℤ) - 2 = 6 by decide, L1_coeff_sub, L1_coeff_smul, L1_coeff_smul,
        L1_supp_le_mul hed_hi hv_hi 6 (by omega), show (e1 ^ 2).coeff 6 = 0 by rw [pow_two]; exact L1_supp_le_mul he1_hi he1_hi 6 (by omega)] at hc
      simp only [mul_zero, sub_self] at hc; exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero 2 hed_nz)
    have hb5 : b.coeff 5 = 0 := by
      have hc := congrArg (fun x : L1 k => x.coeff 11) hb_rel
      have hL := L1_top_coeff_mul hb_hi he2cb_hi; rw [show (5 : ℤ) + 3 * 2 = 11 by decide, he2cb_top] at hL
      rw [hL, L1_coeff_single_mul, show (11 : ℤ) - 2 = 9 by decide, L1_coeff_sub, L1_coeff_smul, L1_coeff_smul,
        show (e1 ^ 3).coeff 9 = 0 by rw [pow_succ, pow_two]; exact L1_supp_le_mul (L1_supp_le_mul he1_hi he1_hi) he1_hi 9 (by omega),
        L1_supp_le_mul (L1_supp_le_mul he1_hi hed_hi) hv_hi 9 (by omega)] at hc
      simp only [mul_zero, sub_self] at hc; exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero 3 hed_nz)
    exact hnoncube.elim (fun h => h ha4) (fun h => h hb5)
  -- Case d = 1
  set d1 : k := e2.coeff 1; set d0 : k := e2.coeff 0; set f2 : k := e1.coeff 2
  set v0 : k := v.coeff 0; set vm1 : k := v.coeff (-1); set vm2 : k := v.coeff (-2)
  have he1_hi2 : ∀ n, 2 < n → e1.coeff n = 0 := fun n hn => he1_hi n (by omega)
  have hv_hi0 : ∀ n, 0 < n → v.coeff n = 0 := fun n hn => hv_hi n (by omega)
  have hf2_ne : f2 ≠ 0 := by
    intro hf2_0
    have ha4 : a.coeff 4 = 0 := by
      have hc := congrArg (fun x : L1 k => x.coeff 6) ha_rel
      have hL := L1_top_coeff_mul ha_hi he2sq_hi; rw [show (4 : ℤ) + 2 * 1 = 6 by decide, he2sq_top] at hL
      have hR2 : (e1 ^ 2).coeff 4 = f2 * f2 := by rw [pow_two, show (4 : ℤ) = 2 + 2 by decide]; exact L1_top_coeff_mul he1_hi2 he1_hi2
      rw [hL, L1_coeff_single_mul, show (6 : ℤ) - 2 = 4 by decide, L1_coeff_sub, L1_coeff_smul, L1_coeff_smul,
        L1_supp_le_mul hed_hi hv_hi0 4 (by omega), hR2, hf2_0] at hc
      simp only [mul_zero, zero_sub, neg_zero] at hc; exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero 2 hed_nz)
    have hb5 : b.coeff 5 = 0 := by
      have hc := congrArg (fun x : L1 k => x.coeff 8) hb_rel
      have hL := L1_top_coeff_mul hb_hi he2cb_hi; rw [show (5 : ℤ) + 3 * 1 = 8 by decide, he2cb_top] at hL
      have hR1 : (e1 ^ 3).coeff 6 = f2 * f2 * f2 := by
        rw [pow_succ, pow_two, show (6 : ℤ) = (2 + 2) + 2 by decide,
          L1_top_coeff_mul (L1_supp_le_mul he1_hi2 he1_hi2) he1_hi2, L1_top_coeff_mul he1_hi2 he1_hi2]
      rw [hL, L1_coeff_single_mul, show (8 : ℤ) - 2 = 6 by decide, L1_coeff_sub, L1_coeff_smul, L1_coeff_smul,
        hR1, L1_supp_le_mul (L1_supp_le_mul he1_hi2 hed_hi) hv_hi0 6 (by omega), hf2_0] at hc
      simp only [mul_zero, zero_mul, sub_zero] at hc; exact (mul_eq_zero.mp hc).resolve_right (pow_ne_zero 3 hed_nz)
    exact hnoncube.elim (fun h => h ha4) (fun h => h hb5)
  have he2_form : e2 = single 1 d1 + single 0 d0 := L1_ext fun n => by
    rw [L1_coeff_add, L1_coeff_single, L1_coeff_single]
    by_cases h1 : 1 = n; · subst h1; simp [d1]
    · by_cases h0 : 0 = n; · subst h0; simp [d0]
      · rw [ite_eq_right h1, ite_eq_right h0, add_zero]
        by_cases hgt : 1 < n; (exact hed_hi n hgt); exact heo_lo n (by omega)
  have hv_form : v = single (-2) vm2 + single (-1) vm1 + single 0 v0 := L1_ext fun n => by
    rw [L1_coeff_add, L1_coeff_add, L1_coeff_single, L1_coeff_single, L1_coeff_single]
    by_cases hm2 : -2 = n; · subst hm2; simp [vm2]
    · by_cases hm1 : -1 = n; · subst hm1; simp [vm1]
      · by_cases h0 : 0 = n; · subst h0; simp [v0]
        · rw [ite_eq_right hm2, ite_eq_right hm1, ite_eq_right h0, add_zero, add_zero]
          by_cases hgt : 0 < n; (exact hv_hi0 n hgt); exact hv_lo n (by omega)
  -- Explicit powers via single_add (zero split_ifs blowup!)
  have he2_cb_exp : e2 ^ 3 = single 3 (d1 ^ 3) + single 2 (3 * d1 ^ 2 * d0) +
      single 1 (3 * d1 * d0 ^ 2) + single 0 (d0 ^ 3) := by
    rw [he2_form, pow_succ, pow_two]; simp only [add_mul, mul_add, L1_single_mul_single]
    have h1 : (1 : ℤ) + 1 + 1 = 3 := by decide
    have h2a : (1 : ℤ) + 1 + 0 = 2 := by decide
    have h2b : (1 : ℤ) + 0 + 1 = 2 := by decide
    have h2c : (0 : ℤ) + 1 + 1 = 2 := by decide
    have h3a : (1 : ℤ) + 0 + 0 = 1 := by decide
    have h3b : (0 : ℤ) + 1 + 0 = 1 := by decide
    have h3c : (0 : ℤ) + 0 + 1 = 1 := by decide
    have h4 : (0 : ℤ) + 0 + 0 = 0 := by decide
    rw [h1, h2a, h2b, h2c, h3a, h3b, h3c, h4]
    have s3 : single 3 (d1 * d1 * d1) = (single 3 (d1 ^ 3) : L1 k) := by congr 1; ring
    have s2 : single 2 (d1 * d1 * d0) + single 2 (d1 * d0 * d1) + single 2 (d0 * d1 * d1) =
        (single 2 (3 * d1 ^ 2 * d0) : L1 k) := by rw [← single_add, ← single_add]; congr 1; ring
    have s1 : single 1 (d1 * d0 * d0) + single 1 (d0 * d1 * d0) + single 1 (d0 * d0 * d1) =
        (single 1 (3 * d1 * d0 ^ 2) : L1 k) := by rw [← single_add, ← single_add]; congr 1; ring
    have s0 : single 0 (d0 * d0 * d0) = (single 0 (d0 ^ 3) : L1 k) := by congr 1; ring
    linear_combination s3 + s2 + s1 + s0
  have hv2_exp : single 4 (6 : k) * v ^ 2 = single 0 (6 * vm2 ^ 2) + single 1 (12 * vm2 * vm1) +
      single 2 (6 * (vm1 ^ 2 + 2 * vm2 * v0)) + single 3 (12 * vm1 * v0) + single 4 (6 * v0 ^ 2) := by
    rw [hv_form, pow_two]; simp only [add_mul, mul_add, L1_single_mul_single]
    have e0 : (4 : ℤ) + (-2 + -2) = 0 := by decide
    have e1a : (4 : ℤ) + (-2 + -1) = 1 := by decide
    have e1b : (4 : ℤ) + (-1 + -2) = 1 := by decide
    have e2a : (4 : ℤ) + (-2 + 0) = 2 := by decide
    have e2b : (4 : ℤ) + (-1 + -1) = 2 := by decide
    have e2c : (4 : ℤ) + (0 + -2) = 2 := by decide
    have e3a : (4 : ℤ) + (-1 + 0) = 3 := by decide
    have e3b : (4 : ℤ) + (0 + -1) = 3 := by decide
    have e4 : (4 : ℤ) + (0 + 0) = 4 := by decide
    rw [e0, e1a, e1b, e2a, e2b, e2c, e3a, e3b, e4]
    have s0 : single 0 (6 * (vm2 * vm2)) = (single 0 (6 * vm2 ^ 2) : L1 k) := by congr 1; ring
    have s1 : single 1 (6 * (vm2 * vm1)) + single 1 (6 * (vm1 * vm2)) =
        (single 1 (12 * vm2 * vm1) : L1 k) := by rw [← single_add]; congr 1; ring
    have s2 : single 2 (6 * (vm2 * v0)) + single 2 (6 * (vm1 * vm1)) + single 2 (6 * (v0 * vm2)) =
        (single 2 (6 * (vm1 ^ 2 + 2 * vm2 * v0)) : L1 k) := by rw [← single_add, ← single_add]; congr 1; ring
    have s3 : single 3 (6 * (vm1 * v0)) + single 3 (6 * (v0 * vm1)) =
        (single 3 (12 * vm1 * v0) : L1 k) := by rw [← single_add]; congr 1; ring
    have s4 : single 4 (6 * (v0 * v0)) = (single 4 (6 * v0 ^ 2) : L1 k) := by congr 1; ring
    rw [show 6 * (vm1 ^ 2 + 2 * vm2 * v0) = 6 * vm1 ^ 2 + 6 * (2 * vm2 * v0) by ring] at s2
    linear_combination s0 + s1 + s2 + s3 + s4
  rw [he2_cb_exp, hv2_exp] at heq2
  have hc0 : d0 ^ 3 - 6 * vm2 ^ 2 = 0 := by
    have h := congrArg (fun x : L1 k => x.coeff 0) heq2; simp only [L1_coeff_sub, L1_coeff_add, L1_coeff_single] at h; simpa using h
  have hc1 : 3 * d1 * d0 ^ 2 - 12 * vm2 * vm1 = 0 := by
    have h := congrArg (fun x : L1 k => x.coeff 1) heq2; simp only [L1_coeff_sub, L1_coeff_add, L1_coeff_single] at h; simpa using h
  have hc2 : 3 * d1 ^ 2 * d0 - 6 * (vm1 ^ 2 + 2 * vm2 * v0) = 0 := by
    have h := congrArg (fun x : L1 k => x.coeff 2) heq2; simp only [L1_coeff_sub, L1_coeff_add, L1_coeff_single] at h; simpa using h
  have hc3 : d1 ^ 3 - 12 * vm1 * v0 = -(8 : k) / 3 * c' := by
    have h := congrArg (fun x : L1 k => x.coeff 3) heq2; simp only [L1_coeff_sub, L1_coeff_add, L1_coeff_single] at h; simpa using h
  have hsq_id : single 3 (8 : k) * (e2 ^ 2 * (single 0 (-2 * c') * s) ^ 2) =
      single 0 (4 * c') * (single 3 (8 : k) * (e2 ^ 2 * (single 0 c' * s ^ 2))) := by
    have : (single 0 (-2 * c') * s : L1 k) ^ 2 = single 0 (4 * c') * (single 0 c' * s ^ 2) := by
      rw [mul_pow, pow_two, L1_single_mul_single, ← mul_assoc (single 0 (4 * c')), L1_single_mul_single]; congr 1; congr 1 <;> ring
    rw [this]; ring
  have hs1_val : -(16 : k) / 3 * c' * s.coeff 1 = 2 * (f2 * d1 ^ 2) := by
    have h4 := congrArg (fun x : L1 k => x.coeff 4) heq1
    rw [L1_coeff_sub, L1_coeff_single_mul, L1_coeff_single_mul, dY_coeff, show (4 : ℤ) - 1 + 1 = 4 by decide,
      sub_zero, L1_coeff_single_mul, show (4 : ℤ) - 3 = 1 by decide] at h4
    have htop4 := L1_top_coeff_mul he1_hi2 he2sq_hi; rw [show (2 : ℤ) + 2 * 1 = 4 by decide, he2sq_top] at htop4
    rw [htop4] at h4; push_cast at h4; linear_combination -h4
  have hLHS7 : (single 3 (8 : k) * (e2 ^ 2 * (single 0 (-2 * c') * s) ^ 2)).coeff 7 = (9 : k) / 2 * d1 ^ 6 * f2 ^ 2 := by
    rw [L1_coeff_single_mul, show (7 : ℤ) - 3 = 4 by decide]
    have hms_hi : ∀ n, 1 < n → (single 0 (-2 * c') * s).coeff n = 0 := fun n hn => by
      rw [L1_coeff_single_mul, hs_hi (n - 0) (by omega), mul_zero]
    have hms2_hi : ∀ n, 2 < n → ((single 0 (-2 * c') * s) ^ 2).coeff n = 0 := by
      rw [pow_two]; exact fun n hn => L1_supp_le_mul hms_hi hms_hi n (by omega)
    have htop := L1_top_coeff_mul he2sq_hi hms2_hi; rw [show 2 * (1 : ℤ) + 2 = 4 by decide, he2sq_top] at htop
    rw [htop, pow_two (single 0 (-2 * c') * s), show (2 : ℤ) = 1 + 1 by decide, L1_top_coeff_mul hms_hi hms_hi, L1_coeff_single_mul, sub_zero,
      show (-2 * c') * s.coeff 1 = (3 : k) / 4 * (f2 * d1 ^ 2) by linear_combination ((3 : k) / 8) * hs1_val]; ring
  have hRHS7 : (single 0 (4 * c') * (single 3 (8 : k) * (e2 ^ 2 * (single 0 c' * s ^ 2)))).coeff 7 =
      48 * c' * f2 ^ 2 * (2 * d1 ^ 3 - 3 * v0 * vm1) := by
    rw [heq0, L1_coeff_single_mul, sub_zero, L1_coeff_smul]
    have hdv_hi : ∀ n, -2 < n → (dY v).coeff n = 0 := fun n hn => by
      rw [hv_form, map_add, map_add, dY_single, dY_single, dY_single,
        L1_coeff_add, L1_coeff_add, L1_coeff_single, L1_coeff_single, L1_coeff_single,
        ite_eq_right (by omega), ite_eq_right (by omega), show ((0 : ℤ) : k) * v0 = 0 by simp]; simp
    have hdv_m2 : (dY v).coeff (-2) = -vm1 := by
      rw [hv_form, map_add, map_add, dY_single, dY_single, dY_single,
        L1_coeff_add, L1_coeff_add, L1_coeff_single, L1_coeff_single, L1_coeff_single]; simp
    have hvdv_hi : ∀ n, -2 < n → (v * dY v).coeff n = 0 := fun n hn => L1_supp_le_mul hv_hi0 hdv_hi n (by omega)
    have hvdv_m2 : (v * dY v).coeff (-2) = -v0 * vm1 := by
      have ht := L1_top_coeff_mul hv_hi0 hdv_hi; rw [show (0 : ℤ) + -2 = -2 by decide, hdv_m2] at ht; rw [ht]; ring
    have he1sq_hi : ∀ n, 4 < n → (e1 ^ 2).coeff n = 0 := by rw [pow_two]; exact fun n hn => L1_supp_le_mul he1_hi2 he1_hi2 n (by omega)
    have he1sq_4 : (e1 ^ 2).coeff 4 = f2 ^ 2 := by rw [pow_two, show (4 : ℤ) = 2 + 2 by decide, L1_top_coeff_mul he1_hi2 he1_hi2, pow_two]
    have ht1 : (single 5 (12 : k) * (e1 ^ 2 * v * dY v)).coeff 7 = -12 * f2 ^ 2 * v0 * vm1 := by
      rw [L1_coeff_single_mul, show (7 : ℤ) - 5 = 2 by decide, mul_assoc]
      have ht := L1_top_coeff_mul he1sq_hi hvdv_hi; rw [show (4 : ℤ) + -2 = 2 by decide, he1sq_4, hvdv_m2] at ht; rw [ht]; ring
    have ht2 : (single 5 (8 : k) * (e2 * v ^ 2 * dY v)).coeff 7 = 0 := by
      rw [L1_coeff_single_mul, show (7 : ℤ) - 5 = 2 by decide]
      have hv2_hi : ∀ n, 0 < n → (v ^ 2).coeff n = 0 := by rw [pow_two]; exact fun n hn => L1_supp_le_mul hv_hi0 hv_hi0 n (by omega)
      rw [L1_supp_le_mul (L1_supp_le_mul hed_hi hv2_hi) hdv_hi 2 (by omega), mul_zero]
    have hde1_hi : ∀ n, 1 < n → (dY e1).coeff n = 0 := fun n hn => L1_supp_le_dY he1_hi2 n (by omega)
    have ht3 : (single 1 (6 : k) * (e1 * e2 ^ 3 * dY e1)).coeff 7 = 12 * f2 ^ 2 * d1 ^ 3 := by
      rw [L1_coeff_single_mul, show (7 : ℤ) - 1 = 6 by decide]
      have he1e23_hi : ∀ n, 5 < n → (e1 * e2 ^ 3).coeff n = 0 := fun n hn => L1_supp_le_mul he1_hi2 he2cb_hi n (by omega)
      have ht := L1_top_coeff_mul he1e23_hi hde1_hi
      rw [show (5 : ℤ) + 1 = 6 by decide, dY_coeff, show (1 : ℤ) + 1 = 2 by decide] at ht
      have ht' := L1_top_coeff_mul he1_hi2 he2cb_hi; rw [show (2 : ℤ) + 3 * 1 = 5 by decide, he2cb_top] at ht'
      rw [ht, ht']; push_cast; ring
    have ht4 : (single 1 (1 : k) * (e2 ^ 4 * dY v)).coeff 7 = 0 := by
      rw [L1_coeff_single_mul, show (7 : ℤ) - 1 = 6 by decide]
      have he24_hi : ∀ n, 4 < n → (e2 ^ 4).coeff n = 0 := by rw [pow_succ]; exact fun n hn => L1_supp_le_mul he2cb_hi hed_hi n (by omega)
      rw [L1_supp_le_mul he24_hi hdv_hi 6 (by omega), mul_zero]
    have ht5 : (single 0 (4 : k) * (e1 ^ 2 * e2 ^ 3)).coeff 7 = 4 * f2 ^ 2 * d1 ^ 3 := by
      rw [L1_coeff_single_mul, sub_zero]
      have ht := L1_top_coeff_mul he1sq_hi he2cb_hi; rw [show (4 : ℤ) + 3 * 1 = 7 by decide, he1sq_4, he2cb_top] at ht; rw [ht]; ring
    simp only [L1_coeff_sub, L1_coeff_add, ht1, ht2, ht3, ht4, ht5]; ring
  have hmain7 : (9 : k) / 2 * d1 ^ 6 * f2 ^ 2 = 48 * c' * f2 ^ 2 * (2 * d1 ^ 3 - 3 * v0 * vm1) := by
    have h := congrArg (fun x : L1 k => x.coeff 7) hsq_id; rwa [hLHS7, hRHS7] at h
  by_cases hd0 : d0 = 0
  · rw [hd0] at hc0 hc1 hc2
    have hvm2 : vm2 = 0 := eq_zero_of_pow_eq_zero (by linear_combination -(1 / 6 : k) * hc0 : vm2 ^ 2 = 0)
    rw [hvm2] at hc2
    have hvm1 : vm1 = 0 := eq_zero_of_pow_eq_zero (by linear_combination -(1 / 6 : k) * hc2 : vm1 ^ 2 = 0)
    rw [hvm1] at hc3 hmain7
    have h81 : (81 : k) / 2 * d1 ^ 6 * f2 ^ 2 = 0 := by linear_combination hmain7 + (36 * d1 ^ 3 * f2 ^ 2) * hc3
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 hed_nz)) (pow_ne_zero 2 hf2_ne) h81
  · have hvm1_sq : vm1 ^ 2 = (3 : k) / 8 * d0 * d1 ^ 2 := by
      have h0 := (mul_eq_zero.mp (by linear_combination (8 * vm1 ^ 2) * hc0 - (d0 ^ 2 * d1 + 4 * vm2 * vm1) * hc1 :
        d0 ^ 3 * (8 * vm1 ^ 2 - 3 * d0 * d1 ^ 2) = 0)).resolve_left (pow_ne_zero 3 hd0)
      linear_combination (1 / 8 : k) * h0
    have hv0_vm1 : v0 * vm1 = (3 : k) / 32 * d1 ^ 3 := by
      have h4v : 4 * vm2 * v0 = (1 : k) / 4 * d0 * d1 ^ 2 := by linear_combination -(1 / 3 : k) * hc2 - 2 * hvm1_sq
      have h0 := (mul_eq_zero.mp (by linear_combination (32 * v0 * vm1) * hc0 - (16 * vm2 * v0) * hc1 + (12 * d0 ^ 2 * d1) * h4v :
        d0 ^ 3 * (32 * (v0 * vm1) - 3 * d1 ^ 3) = 0)).resolve_left (pow_ne_zero 3 hd0)
      linear_combination (1 / 32 : k) * h0
    have hc'_val : c' = (3 : k) / 64 * d1 ^ 3 := by linear_combination (3 / 8 : k) * hc3 + (9 / 2 : k) * hv0_vm1
    have h81 : (81 : k) / 128 * d1 ^ 6 * f2 ^ 2 = 0 := by
      linear_combination hmain7 + (48 * f2 ^ 2 * (2 * d1 ^ 3 - 3 * v0 * vm1)) * hc'_val - (27 / 4 * d1 ^ 3 * f2 ^ 2) * hv0_vm1
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 6 hed_nz)) (pow_ne_zero 2 hf2_ne) h81

end BlueWindowClass.C50
