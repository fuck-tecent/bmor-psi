import Mathlib

private noncomputable def e_phase (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))

private lemma norm_e_phase (x : ℝ) : ‖e_phase x‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [e_phase, heq, Complex.norm_exp_ofReal_mul_I]

private lemma e_phase_add (x y : ℝ) : e_phase (x + y) = e_phase x * e_phase y := by
  unfold e_phase
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma e_phase_int (k : ℤ) : e_phase (k : ℝ) = 1 := by
  have heq : 2 * Real.pi * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    ring
  rw [e_phase, heq, Complex.exp_int_mul_two_pi_mul_I]

private lemma e_phase_neg (x : ℝ) : e_phase (-x) = starRingEnd ℂ (e_phase x) := by
  have heq : 2 * Real.pi * Complex.I * ((-x : ℝ) : ℂ) = starRingEnd ℂ (2 * Real.pi * Complex.I * (x : ℂ)) := by
    rw [map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  rw [e_phase, e_phase, heq, Complex.exp_conj]

private noncomputable def c_cot (r : ℝ) : ℂ :=
  -(1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos (Real.pi * r) / Real.sin (Real.pi * r) : ℝ) : ℂ)

private lemma sin_pi_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < Real.sin (Real.pi * r) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hr0) (by nlinarith [Real.pi_pos])

private lemma e_phase_sub_one_mul_c_cot_alg (S C : ℂ) (hSC : S ^ 2 + C ^ 2 = 1) :
    (2 * (1 - S ^ 2) - 1 + 2 * C * S * Complex.I - 1) * (-S - C * Complex.I) = 2 * S := by
  calc
    (2 * (1 - S ^ 2) - 1 + 2 * C * S * Complex.I - 1) * (-S - C * Complex.I)
        = 2 * S * (S ^ 2 - Complex.I ^ 2 * C ^ 2) := by ring
    _ = 2 * S * (S ^ 2 + C ^ 2) := by rw [Complex.I_sq]; ring
    _ = 2 * S := by rw [hSC]; ring

private lemma e_phase_sub_one_mul_c_cot {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (e_phase r - 1) * c_cot r = 1 := by
  have hsin : 0 < Real.sin (Real.pi * r) := sin_pi_pos hr0 hr1
  have hsin_ne : Real.sin (Real.pi * r) ≠ 0 := hsin.ne'
  have hexp : e_phase r = (Real.cos (2 * (Real.pi * r)) : ℂ) + (Real.sin (2 * (Real.pi * r)) : ℂ) * Complex.I := by
    have heq : 2 * Real.pi * Complex.I * (r : ℂ) = ((2 * (Real.pi * r) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e_phase, heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hexp, Real.cos_two_mul, Real.sin_two_mul, c_cot]
  push_cast
  have hsq : Complex.cos ((Real.pi : ℂ) * (r : ℂ)) ^ 2 = 1 - Complex.sin ((Real.pi : ℂ) * (r : ℂ)) ^ 2 := by
    rw [← Complex.sin_sq_add_cos_sq ((Real.pi : ℂ) * (r : ℂ))]
    ring
  have hs_neC : Complex.sin ((Real.pi : ℂ) * (r : ℂ)) ≠ 0 := by
    have heq1 : Complex.sin ((Real.pi : ℂ) * (r : ℂ)) = (Real.sin (Real.pi * r) : ℂ) := by
      rw [← Complex.ofReal_mul]
      exact (Complex.ofReal_sin (Real.pi * r)).symm
    rw [heq1]
    exact Complex.ofReal_ne_zero.mpr hsin_ne
  field_simp [hs_neC]
  rw [hsq]
  exact e_phase_sub_one_mul_c_cot_alg _ _ (Complex.sin_sq_add_cos_sq _)

private lemma norm_c_cot {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ‖c_cot r‖ = 1 / (2 * Real.sin (Real.pi * r)) := by
  have hsin : 0 < Real.sin (Real.pi * r) := sin_pi_pos hr0 hr1
  have hc : c_cot r = ((-1 / 2 : ℝ) : ℂ) + ((-(Real.cos (Real.pi * r) / (2 * Real.sin (Real.pi * r))) : ℝ) : ℂ) * Complex.I := by
    rw [c_cot]
    push_cast
    ring
  have hsq : ‖c_cot r‖ ^ 2 = (1 / (2 * Real.sin (Real.pi * r))) ^ 2 := by
    rw [hc, Complex.sq_norm, Complex.normSq_add_mul_I]
    have hs_ne : Real.sin (Real.pi * r) ≠ 0 := hsin.ne'
    have htrig : Real.sin (Real.pi * r) ^ 2 + Real.cos (Real.pi * r) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
    field_simp [hs_ne]
    nlinarith [htrig]
  have hrhs : 0 < 1 / (2 * Real.sin (Real.pi * r)) := by positivity
  nlinarith [norm_nonneg (c_cot r)]

private lemma cot_pi_sub_nonneg {r₁ r₂ : ℝ} (h0 : 0 < r₁) (hle : r₁ ≤ r₂) (h1 : r₂ < 1) :
    0 ≤ Real.cos (Real.pi * r₁) / Real.sin (Real.pi * r₁) - Real.cos (Real.pi * r₂) / Real.sin (Real.pi * r₂) := by
  have hs1 : 0 < Real.sin (Real.pi * r₁) := sin_pi_pos h0 (hle.trans_lt h1)
  have hs2 : 0 < Real.sin (Real.pi * r₂) := sin_pi_pos (h0.trans_le hle) h1
  have heq : Real.cos (Real.pi * r₁) / Real.sin (Real.pi * r₁) - Real.cos (Real.pi * r₂) / Real.sin (Real.pi * r₂) =
      Real.sin (Real.pi * r₂ - Real.pi * r₁) / (Real.sin (Real.pi * r₁) * Real.sin (Real.pi * r₂)) := by
    rw [Real.sin_sub]
    field_simp [hs1.ne', hs2.ne']
  rw [heq]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * r₂ - Real.pi * r₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  exact div_nonneg hsin_nn (mul_pos hs1 hs2).le

private lemma norm_c_cot_sub {r₁ r₂ : ℝ} (h0 : 0 < r₁) (hle : r₁ ≤ r₂) (h1 : r₂ < 1) :
    ‖c_cot r₁ - c_cot r₂‖ =
      (1 / 2) * (Real.cos (Real.pi * r₁) / Real.sin (Real.pi * r₁) - Real.cos (Real.pi * r₂) / Real.sin (Real.pi * r₂)) := by
  have hnn := cot_pi_sub_nonneg h0 hle h1
  have heq : c_cot r₁ - c_cot r₂ =
      ((-(1 / 2) * (Real.cos (Real.pi * r₁) / Real.sin (Real.pi * r₁) - Real.cos (Real.pi * r₂) / Real.sin (Real.pi * r₂)) : ℝ) : ℂ) * Complex.I := by
    rw [c_cot, c_cot]
    push_cast
    ring
  rw [heq, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  ring

private lemma sin_pi_ge_of_mem {δ r : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hr1 : δ ≤ r) (hr2 : r ≤ 1 - δ) :
    Real.sin (Real.pi * δ) ≤ Real.sin (Real.pi * r) := by
  by_cases hr_half : r ≤ 1 / 2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  · rw [← Real.sin_pi_sub (Real.pi * r)]
    have heq : Real.pi - Real.pi * r = Real.pi * (1 - r) := by ring
    rw [heq]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

private lemma two_mul_le_sin_pi {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    2 * δ ≤ Real.sin (Real.pi * δ) := by
  have h := Real.mul_le_sin (x := Real.pi * δ) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have heq : (2 / Real.pi) * (Real.pi * δ) = 2 * δ := by
    field_simp [Real.pi_ne_zero]
  linarith

private lemma sum_by_parts_range (m : ℕ) (x c : ℕ → ℂ) :
    ∑ j ∈ Finset.range (m + 1), (x (j + 1) - x j) * c j =
      x (m + 1) * c m - x 0 * c 0 + ∑ j ∈ Finset.range m, x (j + 1) * (c j - c (j + 1)) := by
  induction m with
  | zero =>
    simp
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma kusmin_landau_Icc (f : ℝ → ℝ) (u v k : ℤ) (huv : u ≤ v) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hmono : ∀ n₁ n₂ : ℤ, u ≤ n₁ → n₁ ≤ n₂ → n₂ ≤ v → f ((n₁ : ℝ) + 1) - f (n₁ : ℝ) ≤ f ((n₂ : ℝ) + 1) - f (n₂ : ℝ))
    (hlo : ∀ n : ℤ, u ≤ n → n ≤ v → (k : ℝ) + δ ≤ f ((n : ℝ) + 1) - f (n : ℝ))
    (hhi : ∀ n : ℤ, u ≤ n → n ≤ v → f ((n : ℝ) + 1) - f (n : ℝ) ≤ (k : ℝ) + 1 - δ) :
    ‖∑ n ∈ Finset.Icc u v, e_phase (f (n : ℝ))‖ ≤ 1 / δ := by
  set m : ℕ := (v - u).toNat
  let idx : ℕ → ℤ := fun j => u + (j : ℤ)
  have hm_eq : u + (m : ℤ) = v := by
    dsimp [m]
    omega
  have hreindex : ∑ n ∈ Finset.Icc u v, e_phase (f (n : ℝ)) = ∑ j ∈ Finset.range (m + 1), e_phase (f ((idx j : ℤ) : ℝ)) := by
    refine (Finset.sum_bij (fun j _ => idx j) ?_ ?_ ?_ ?_).symm
    · intro j hj
      rw [Finset.mem_range] at hj
      rw [Finset.mem_Icc]
      dsimp [idx]
      omega
    · intro a₁ _ a₂ _ h
      dsimp [idx] at h
      omega
    · intro n hn
      rw [Finset.mem_Icc] at hn
      refine ⟨(n - u).toNat, Finset.mem_range.mpr ?_, ?_⟩
      · omega
      · dsimp [idx]
        omega
    · intro j _
      rfl
  rw [hreindex]
  let x : ℕ → ℂ := fun j => e_phase (f ((idx j : ℤ) : ℝ))
  let r : ℕ → ℝ := fun j => f (((idx j : ℤ) : ℝ) + 1) - f ((idx j : ℤ) : ℝ) - (k : ℝ)
  let c : ℕ → ℂ := fun j => c_cot (r j)
  have hr_bounds : ∀ j : ℕ, j ≤ m → δ ≤ r j ∧ r j ≤ 1 - δ := by
    intro j hj
    have hj1 : u ≤ idx j := by dsimp [idx]; omega
    have hj2 : idx j ≤ v := by dsimp [idx]; omega
    dsimp [r]
    exact ⟨by linarith [hlo (idx j) hj1 hj2], by linarith [hhi (idx j) hj1 hj2]⟩
  have hr_open : ∀ j : ℕ, j ≤ m → 0 < r j ∧ r j < 1 := by
    intro j hj
    have hb := hr_bounds j hj
    exact ⟨lt_of_lt_of_le hδ0 hb.1, lt_of_le_of_lt hb.2 (by linarith)⟩
  have hterm : ∀ j ∈ Finset.range (m + 1), x j = (x (j + 1) - x j) * c j := by
    intro j hj
    rw [Finset.mem_range] at hj
    have hjm : j ≤ m := Nat.lt_succ_iff.mp hj
    have ho := hr_open j hjm
    have hadd_arg : ((idx (j + 1) : ℤ) : ℝ) = ((idx j : ℤ) : ℝ) + 1 := by
      dsimp [idx]
      push_cast
      ring
    have hfx : f ((idx (j + 1) : ℤ) : ℝ) = f ((idx j : ℤ) : ℝ) + r j + (k : ℝ) := by
      dsimp [r]
      rw [hadd_arg]
      ring
    have hx1 : x (j + 1) = x j * e_phase (r j) := by
      dsimp [x]
      rw [hfx, e_phase_add, e_phase_add, e_phase_int, mul_one]
    rw [hx1, show x j * e_phase (r j) - x j = x j * (e_phase (r j) - 1) by ring, mul_assoc,
      e_phase_sub_one_mul_c_cot ho.1 ho.2, mul_one]
  have hsum_eq : ∑ j ∈ Finset.range (m + 1), x j =
      x (m + 1) * c m - x 0 * c 0 + ∑ j ∈ Finset.range m, x (j + 1) * (c j - c (j + 1)) := by
    calc
      ∑ j ∈ Finset.range (m + 1), x j = ∑ j ∈ Finset.range (m + 1), (x (j + 1) - x j) * c j :=
        Finset.sum_congr rfl hterm
      _ = x (m + 1) * c m - x 0 * c 0 + ∑ j ∈ Finset.range m, x (j + 1) * (c j - c (j + 1)) :=
        sum_by_parts_range m x c
  change ‖∑ j ∈ Finset.range (m + 1), x j‖ ≤ 1 / δ
  rw [hsum_eq]
  have hsinδ : 0 < Real.sin (Real.pi * δ) := sin_pi_pos hδ0 (by linarith)
  have hm_bd : ‖x (m + 1) * c m‖ ≤ 1 / (2 * Real.sin (Real.pi * δ)) := by
    have hm0 := hr_open m le_rfl
    have hmb := hr_bounds m le_rfl
    rw [norm_mul, norm_e_phase, one_mul]
    dsimp [c]
    rw [norm_c_cot hm0.1 hm0.2]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (sin_pi_ge_of_mem hδ0 hδ1 hmb.1 hmb.2) (by norm_num))
  have h0_bd : ‖x 0 * c 0‖ ≤ 1 / (2 * Real.sin (Real.pi * δ)) := by
    have h00 := hr_open 0 (Nat.zero_le m)
    have h0b := hr_bounds 0 (Nat.zero_le m)
    rw [norm_mul, norm_e_phase, one_mul]
    dsimp [c]
    rw [norm_c_cot h00.1 h00.2]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (sin_pi_ge_of_mem hδ0 hδ1 h0b.1 h0b.2) (by norm_num))
  have htail_bd : ‖∑ j ∈ Finset.range m, x (j + 1) * (c j - c (j + 1))‖ ≤ 1 / Real.sin (Real.pi * δ) := by
    have hstep : ∑ j ∈ Finset.range m, ‖x (j + 1) * (c j - c (j + 1))‖ =
        (1 / 2) * (Real.cos (Real.pi * r 0) / Real.sin (Real.pi * r 0) - Real.cos (Real.pi * r m) / Real.sin (Real.pi * r m)) := by
      have hterm_norm : ∀ j ∈ Finset.range m,
          ‖x (j + 1) * (c j - c (j + 1))‖ =
            (1 / 2) * (Real.cos (Real.pi * r j) / Real.sin (Real.pi * r j)) -
              (1 / 2) * (Real.cos (Real.pi * r (j + 1)) / Real.sin (Real.pi * r (j + 1))) := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hoj := hr_open j (Nat.le_of_lt hj)
        have hoj1 := hr_open (j + 1) hj
        have hle : r j ≤ r (j + 1) := by
          dsimp [r, idx]
          have hidx_le : u + (j : ℤ) ≤ u + ((j + 1 : ℕ) : ℤ) := by omega
          have hm1 := hmono (u + (j : ℤ)) (u + ((j + 1 : ℕ) : ℤ)) (by omega) hidx_le (by omega)
          push_cast at hm1 ⊢
          linarith [hm1]
        rw [norm_mul, norm_e_phase, one_mul]
        dsimp [c]
        rw [norm_c_cot_sub hoj.1 hle hoj1.2]
        ring
      rw [Finset.sum_congr rfl hterm_norm, Finset.sum_range_sub' (fun j => (1 / 2) * (Real.cos (Real.pi * r j) / Real.sin (Real.pi * r j))) m]
      ring
    have h0b := hr_bounds 0 (Nat.zero_le m)
    have hmb := hr_bounds m le_rfl
    have h00 := hr_open 0 (Nat.zero_le m)
    have hm0 := hr_open m le_rfl
    have hcot0 : Real.cos (Real.pi * r 0) / Real.sin (Real.pi * r 0) ≤ 1 / Real.sin (Real.pi * δ) := by
      have hs0 := sin_pi_pos h00.1 h00.2
      calc
        Real.cos (Real.pi * r 0) / Real.sin (Real.pi * r 0) ≤ 1 / Real.sin (Real.pi * r 0) :=
          div_le_div_of_nonneg_right (Real.cos_le_one _) hs0.le
        _ ≤ 1 / Real.sin (Real.pi * δ) :=
          one_div_le_one_div_of_le hsinδ (sin_pi_ge_of_mem hδ0 hδ1 h0b.1 h0b.2)
    have hcotm : -(Real.cos (Real.pi * r m) / Real.sin (Real.pi * r m)) ≤ 1 / Real.sin (Real.pi * δ) := by
      have hsm := sin_pi_pos hm0.1 hm0.2
      have hneg : -Real.cos (Real.pi * r m) ≤ 1 := by linarith [Real.neg_one_le_cos (Real.pi * r m)]
      calc
        -(Real.cos (Real.pi * r m) / Real.sin (Real.pi * r m)) = (-Real.cos (Real.pi * r m)) / Real.sin (Real.pi * r m) := by ring
        _ ≤ 1 / Real.sin (Real.pi * r m) := div_le_div_of_nonneg_right hneg hsm.le
        _ ≤ 1 / Real.sin (Real.pi * δ) := one_div_le_one_div_of_le hsinδ (sin_pi_ge_of_mem hδ0 hδ1 hmb.1 hmb.2)
    refine (norm_sum_le _ _).trans ?_
    rw [hstep]
    linarith
  have hsin_lower : 1 / Real.sin (Real.pi * δ) ≤ 1 / (2 * δ) :=
    one_div_le_one_div_of_le (by positivity) (two_mul_le_sin_pi hδ0.le hδ1)
  have h12 : 2 / Real.sin (Real.pi * δ) ≤ 1 / δ := by
    rw [show 2 / Real.sin (Real.pi * δ) = 2 * (1 / Real.sin (Real.pi * δ)) by ring,
      show 1 / (2 * δ) = (1 / 2) * (1 / δ) by ring] at *
    linarith [hsin_lower]
  calc
    ‖x (m + 1) * c m - x 0 * c 0 + ∑ j ∈ Finset.range m, x (j + 1) * (c j - c (j + 1))‖
        ≤ ‖x (m + 1) * c m - x 0 * c 0‖ + ‖∑ j ∈ Finset.range m, x (j + 1) * (c j - c (j + 1))‖ :=
      norm_add_le _ _
    _ ≤ (‖x (m + 1) * c m‖ + ‖x 0 * c 0‖) + ‖∑ j ∈ Finset.range m, x (j + 1) * (c j - c (j + 1))‖ := by
      gcongr
      exact norm_sub_le _ _
    _ ≤ (1 / (2 * Real.sin (Real.pi * δ)) + 1 / (2 * Real.sin (Real.pi * δ))) + 1 / Real.sin (Real.pi * δ) := by
      linarith
    _ = 2 / Real.sin (Real.pi * δ) := by ring
    _ ≤ 1 / δ := h12

private lemma deriv2_constant_sign_Ioo {a b : ℝ} (hab : a < b) {lam α : ℝ} (hlam : 0 < lam) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc a b))
    (h2 : ∀ x ∈ Set.Icc a b, lam ≤ |deriv (deriv f) x| ∧ |deriv (deriv f) x| ≤ α * lam) :
    (∀ x ∈ Set.Ioo a b, lam ≤ deriv (deriv f) x ∧ deriv (deriv f) x ≤ α * lam) ∨
      (∀ x ∈ Set.Ioo a b, lam ≤ deriv (deriv (fun t => -f t)) x ∧ deriv (deriv (fun t => -f t)) x ≤ α * lam) := by
  have hf_oo : ContDiffOn ℝ 2 f (Set.Ioo a b) := hf.mono Set.Ioo_subset_Icc_self
  have hf1 : ContDiffOn ℝ 1 (deriv f) (Set.Ioo a b) := hf_oo.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hf2 : ContDiffOn ℝ 0 (deriv (deriv f)) (Set.Ioo a b) := hf1.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hcont : ContinuousOn (deriv (deriv f)) (Set.Ioo a b) := hf2.continuousOn
  let m : ℝ := (a + b) / 2
  have hm_oo : m ∈ Set.Ioo a b := by
    dsimp [m]
    exact ⟨by linarith, by linarith⟩
  have hm_cc : m ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hm_oo
  have hm_abs := (h2 m hm_cc).1
  have hm_ne : deriv (deriv f) m ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hm_abs
    linarith
  rcases lt_or_gt_of_ne hm_ne with hm_neg | hm_pos
  · right
    have hneg_all : ∀ x ∈ Set.Ioo a b, deriv (deriv f) x < 0 := by
      intro x hx
      by_contra hx0
      push Not at hx0
      rcases le_total x m with hxm | hmx
      · have hsub : Set.Icc x m ⊆ Set.Ioo a b := fun t ht => ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hm_oo.2⟩
        have h0_mem : (0 : ℝ) ∈ Set.Icc (deriv (deriv f) m) (deriv (deriv f) x) := ⟨hm_neg.le, hx0⟩
        have hivt := intermediate_value_Icc' hxm (hcont.mono hsub) h0_mem
        rcases hivt with ⟨y, hy, hy0⟩
        have hy_abs := (h2 y (Set.Ioo_subset_Icc_self (hsub hy))).1
        rw [hy0, abs_zero] at hy_abs
        linarith
      · have hsub : Set.Icc m x ⊆ Set.Ioo a b := fun t ht => ⟨lt_of_lt_of_le hm_oo.1 ht.1, lt_of_le_of_lt ht.2 hx.2⟩
        have h0_mem : (0 : ℝ) ∈ Set.Icc (deriv (deriv f) m) (deriv (deriv f) x) := ⟨hm_neg.le, hx0⟩
        have hivt := intermediate_value_Icc hmx (hcont.mono hsub) h0_mem
        rcases hivt with ⟨y, hy, hy0⟩
        have hy_abs := (h2 y (Set.Ioo_subset_Icc_self (hsub hy))).1
        rw [hy0, abs_zero] at hy_abs
        linarith
    intro x hx
    have hderiv_neg : deriv (deriv (fun t => -f t)) x = -deriv (deriv f) x := by
      have h1 : deriv (fun t => -f t) = fun t => -deriv f t := by
        ext t
        exact deriv.neg
      rw [h1]
      have h2eq : deriv (fun t => -deriv f t) x = deriv (-deriv f) x := rfl
      rw [h2eq, deriv.neg]
    rw [hderiv_neg]
    have hx_bd := h2 x (Set.Ioo_subset_Icc_self hx)
    rw [abs_of_neg (hneg_all x hx)] at hx_bd
    exact hx_bd
  · left
    have hpos_all : ∀ x ∈ Set.Ioo a b, 0 < deriv (deriv f) x := by
      intro x hx
      by_contra hx0
      push Not at hx0
      rcases le_total x m with hxm | hmx
      · have hsub : Set.Icc x m ⊆ Set.Ioo a b := fun t ht => ⟨lt_of_lt_of_le hx.1 ht.1, lt_of_le_of_lt ht.2 hm_oo.2⟩
        have h0_mem : (0 : ℝ) ∈ Set.Icc (deriv (deriv f) x) (deriv (deriv f) m) := ⟨hx0, hm_pos.le⟩
        have hivt := intermediate_value_Icc hxm (hcont.mono hsub) h0_mem
        rcases hivt with ⟨y, hy, hy0⟩
        have hy_abs := (h2 y (Set.Ioo_subset_Icc_self (hsub hy))).1
        rw [hy0, abs_zero] at hy_abs
        linarith
      · have hsub : Set.Icc m x ⊆ Set.Ioo a b := fun t ht => ⟨lt_of_lt_of_le hm_oo.1 ht.1, lt_of_le_of_lt ht.2 hx.2⟩
        have h0_mem : (0 : ℝ) ∈ Set.Icc (deriv (deriv f) x) (deriv (deriv f) m) := ⟨hx0, hm_pos.le⟩
        have hivt := intermediate_value_Icc' hmx (hcont.mono hsub) h0_mem
        rcases hivt with ⟨y, hy, hy0⟩
        have hy_abs := (h2 y (Set.Ioo_subset_Icc_self (hsub hy))).1
        rw [hy0, abs_zero] at hy_abs
        linarith
    intro x hx
    have hx_bd := h2 x (Set.Ioo_subset_Icc_self hx)
    rw [abs_of_pos (hpos_all x hx)] at hx_bd
    exact hx_bd

private lemma diff_step_bounds {a b : ℤ} {lam α : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc (a : ℝ) (b : ℝ)))
    (h2pos : ∀ x ∈ Set.Ioo (a : ℝ) (b : ℝ), lam ≤ deriv (deriv f) x ∧ deriv (deriv f) x ≤ α * lam) :
    ∀ m n : ℤ, a + 1 ≤ m → m ≤ n → n ≤ b - 2 →
      lam * ((n - m : ℤ) : ℝ) ≤ (f ((n : ℝ) + 1) - f (n : ℝ)) - (f ((m : ℝ) + 1) - f (m : ℝ)) ∧
        (f ((n : ℝ) + 1) - f (n : ℝ)) - (f ((m : ℝ) + 1) - f (m : ℝ)) ≤ α * lam * ((n - m : ℤ) : ℝ) := by
  intro m n ham hmn hnb
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · simp
  · have hltR : (m : ℝ) < (n : ℝ) := Int.cast_lt.mpr hlt
    have hf_oo : ContDiffOn ℝ 2 f (Set.Ioo (a : ℝ) (b : ℝ)) := hf.mono Set.Ioo_subset_Icc_self
    have hf_diff : ∀ t ∈ Set.Ioo (a : ℝ) (b : ℝ), DifferentiableAt ℝ f t :=
      fun t ht => ((hf_oo.differentiableOn (by norm_num)) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    have hf1 : ContDiffOn ℝ 1 (deriv f) (Set.Ioo (a : ℝ) (b : ℝ)) := hf_oo.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hf1_diff : ∀ t ∈ Set.Ioo (a : ℝ) (b : ℝ), DifferentiableAt ℝ (deriv f) t :=
      fun t ht => ((hf1.differentiableOn (by norm_num)) t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
    let h : ℝ → ℝ := fun x => f (x + 1) - f x
    have hh_cont : ContinuousOn h (Set.Icc (m : ℝ) (n : ℝ)) := by
      intro t ht
      have ht0 : t ∈ Set.Ioo (a : ℝ) (b : ℝ) :=
        ⟨by have : ((a + 1 : ℤ) : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr ham; push_cast at this; linarith [ht.1],
         by have : (n : ℝ) ≤ ((b - 2 : ℤ) : ℝ) := Int.cast_le.mpr hnb; push_cast at this; linarith [ht.2]⟩
      have ht1 : t + 1 ∈ Set.Ioo (a : ℝ) (b : ℝ) :=
        ⟨by have : ((a + 1 : ℤ) : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr ham; push_cast at this; linarith [ht.1],
         by have : (n : ℝ) ≤ ((b - 2 : ℤ) : ℝ) := Int.cast_le.mpr hnb; push_cast at this; linarith [ht.2]⟩
      have hadd : ContinuousAt (fun x : ℝ => x + 1) t := continuousAt_id.add continuousAt_const
      have hc1 : ContinuousAt (fun x : ℝ => f (x + 1)) t :=
        ContinuousAt.comp (hf_diff (t + 1) ht1).continuousAt hadd
      have hc0 : ContinuousAt f t := (hf_diff t ht0).continuousAt
      exact (hc1.sub hc0).continuousWithinAt
    have hh_deriv : ∀ t ∈ Set.Ioo (m : ℝ) (n : ℝ), HasDerivAt h (deriv f (t + 1) - deriv f t) t := by
      intro t ht
      have ht0 : t ∈ Set.Ioo (a : ℝ) (b : ℝ) :=
        ⟨by have : ((a + 1 : ℤ) : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr ham; push_cast at this; linarith [ht.1],
         by have : (n : ℝ) ≤ ((b - 2 : ℤ) : ℝ) := Int.cast_le.mpr hnb; push_cast at this; linarith [ht.2]⟩
      have ht1 : t + 1 ∈ Set.Ioo (a : ℝ) (b : ℝ) :=
        ⟨by have : ((a + 1 : ℤ) : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr ham; push_cast at this; linarith [ht.1],
         by have : (n : ℝ) ≤ ((b - 2 : ℤ) : ℝ) := Int.cast_le.mpr hnb; push_cast at this; linarith [ht.2]⟩
      have hd1 : HasDerivAt (fun x : ℝ => f (x + 1)) (deriv f (t + 1)) t := by
        have hcomp := (hf_diff (t + 1) ht1).hasDerivAt.comp t ((hasDerivAt_id t).add_const (1 : ℝ))
        rw [mul_one] at hcomp
        exact hcomp
      exact hd1.sub (hf_diff t ht0).hasDerivAt
    obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope h (fun x => deriv f (x + 1) - deriv f x) hltR hh_cont hh_deriv
    have hξ_sub : Set.Icc ξ (ξ + 1) ⊆ Set.Ioo (a : ℝ) (b : ℝ) := by
      intro t ht
      have h1 : ((a + 1 : ℤ) : ℝ) ≤ (m : ℝ) := Int.cast_le.mpr ham
      have h2 : (n : ℝ) ≤ ((b - 2 : ℤ) : ℝ) := Int.cast_le.mpr hnb
      push_cast at h1 h2
      exact ⟨by linarith [hξ.1, ht.1], by linarith [hξ.2, ht.2]⟩
    have hξ_cont : ContinuousOn (deriv f) (Set.Icc ξ (ξ + 1)) := fun t ht => (hf1_diff t (hξ_sub ht)).continuousAt.continuousWithinAt
    have hξ_deriv : ∀ t ∈ Set.Ioo ξ (ξ + 1), HasDerivAt (deriv f) (deriv (deriv f) t) t :=
      fun t ht => (hf1_diff t (hξ_sub (Set.Ioo_subset_Icc_self ht))).hasDerivAt
    obtain ⟨η, hη, hη_eq⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) (by linarith : ξ < ξ + 1) hξ_cont hξ_deriv
    have hη_oo : η ∈ Set.Ioo (a : ℝ) (b : ℝ) := hξ_sub (Set.Ioo_subset_Icc_self hη)
    have hη_bd := h2pos η hη_oo
    have hslope : (h (n : ℝ) - h (m : ℝ)) / ((n : ℝ) - (m : ℝ)) = deriv (deriv f) η := by
      rw [← hξ_eq, hη_eq, show ξ + 1 - ξ = 1 by ring, div_one]
    have hpos : 0 < (n : ℝ) - (m : ℝ) := sub_pos.mpr hltR
    have hnm_cast : ((n - m : ℤ) : ℝ) = (n : ℝ) - (m : ℝ) := by push_cast; ring
    have hdiff_eq : (f ((n : ℝ) + 1) - f (n : ℝ)) - (f ((m : ℝ) + 1) - f (m : ℝ)) = h (n : ℝ) - h (m : ℝ) := rfl
    rw [hdiff_eq, hnm_cast]
    have hmul : h (n : ℝ) - h (m : ℝ) = deriv (deriv f) η * ((n : ℝ) - (m : ℝ)) := by
      rw [← hslope]
      field_simp [hpos.ne']
    rw [hmul]
    exact ⟨mul_le_mul_of_nonneg_right hη_bd.1 hpos.le, mul_le_mul_of_nonneg_right hη_bd.2 hpos.le⟩

private lemma vdc_pos_case {a b : ℤ} (hab : a + 3 ≤ b) {lam α : ℝ} (hlam : 0 < lam) (hlam14 : lam < 1 / 4)
    (hα : 1 ≤ α) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc (a : ℝ) (b : ℝ)))
    (h2pos : ∀ x ∈ Set.Ioo (a : ℝ) (b : ℝ), lam ≤ deriv (deriv f) x ∧ deriv (deriv f) x ≤ α * lam) :
    ‖∑ n ∈ Finset.Icc (a + 1) (b - 2), e_phase (f (n : ℝ))‖ ≤
      5 * α * ((b - a : ℤ) : ℝ) * Real.sqrt lam + 10 / Real.sqrt lam := by
  let Δ : ℤ → ℝ := fun n => f ((n : ℝ) + 1) - f (n : ℝ)
  set δ : ℝ := Real.sqrt lam
  have hδ0 : 0 < δ := Real.sqrt_pos.mpr hlam
  have hδ12 : δ < 1 / 2 := by
    have hs := Real.sqrt_lt_sqrt hlam.le hlam14
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hs
    exact hs
  have hδ_sq : δ ^ 2 = lam := Real.sq_sqrt hlam.le
  have hstep := diff_step_bounds hf h2pos
  have hmono : ∀ n₁ n₂ : ℤ, a + 1 ≤ n₁ → n₁ ≤ n₂ → n₂ ≤ b - 2 → Δ n₁ ≤ Δ n₂ := by
    intro n₁ n₂ h1 h12 h2
    have hbd := (hstep n₁ n₂ h1 h12 h2).1
    have hnn : (0 : ℝ) ≤ ((n₂ - n₁ : ℤ) : ℝ) := by exact_mod_cast sub_nonneg.mpr h12
    have hnonneg : 0 ≤ lam * ((n₂ - n₁ : ℤ) : ℝ) := mul_nonneg hlam.le hnn
    dsimp [Δ]
    linarith
  let S : Finset ℤ := Finset.Icc (a + 1) (b - 2)
  let K : Finset ℤ := Finset.Icc ⌊Δ (a + 1)⌋ ⌊Δ (b - 2)⌋
  have hS_eq : S = K.biUnion (fun k => S.filter (fun n => ⌊Δ n⌋ = k)) := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, S, K]
    constructor
    · intro hn
      refine ⟨⌊Δ n⌋, ⟨?_, ?_⟩, hn, rfl⟩
      · exact Int.floor_mono (hmono (a + 1) n le_rfl hn.1 hn.2)
      · exact Int.floor_mono (hmono n (b - 2) hn.1 hn.2 le_rfl)
    · rintro ⟨_, _, hn, _⟩
      exact hn
  have hS_disj : Set.PairwiseDisjoint (K : Set ℤ) (fun k => S.filter (fun n => ⌊Δ n⌋ = k)) := by
    intro k₁ _ k₂ _ hne
    exact Finset.disjoint_left.mpr fun n hn₁ hn₂ =>
      hne ((Finset.mem_filter.mp hn₁).2.symm.trans (Finset.mem_filter.mp hn₂).2)
  have hfiber_bd : ∀ k ∈ K, ‖∑ n ∈ S.filter (fun n => ⌊Δ n⌋ = k), e_phase (f (n : ℝ))‖ ≤ 5 / δ := by
    intro k _
    let Sk : Finset ℤ := S.filter (fun n => ⌊Δ n⌋ = k)
    let Ak : Finset ℤ := Sk.filter (fun n => Δ n < (k : ℝ) + δ)
    let Bk : Finset ℤ := Sk.filter (fun n => (k : ℝ) + δ ≤ Δ n ∧ Δ n ≤ (k : ℝ) + 1 - δ)
    let Ck : Finset ℤ := Sk.filter (fun n => (k : ℝ) + 1 - δ < Δ n)
    have hSk_eq : Sk = (Ak ∪ Bk) ∪ Ck := by
      ext n
      simp only [Finset.mem_union, Finset.mem_filter, Ak, Bk, Ck]
      constructor
      · intro hn
        rcases lt_or_ge (Δ n) ((k : ℝ) + δ) with h1 | h1
        · exact Or.inl (Or.inl ⟨hn, h1⟩)
        · rcases le_or_gt (Δ n) ((k : ℝ) + 1 - δ) with h2 | h2
          · exact Or.inl (Or.inr ⟨hn, h1, h2⟩)
          · exact Or.inr ⟨hn, h2⟩
      · rintro ((⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩) <;> exact hn
    have hdisj_AB : Disjoint Ak Bk := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [Finset.mem_filter] at h1 h2
      linarith [h1.2, h2.2.1]
    have hdisj_ABC : Disjoint (Ak ∪ Bk) Ck := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      rw [Finset.mem_filter] at h2
      rcases Finset.mem_union.mp h1 with hA | hB
      · linarith [(Finset.mem_filter.mp hA).2, h2.2, hδ12]
      · linarith [(Finset.mem_filter.mp hB).2.2, h2.2]
    have h2δ : 1 / δ + 1 / δ = 2 / δ := by ring
    have hA_bd : ‖∑ n ∈ Ak, e_phase (f (n : ℝ))‖ ≤ 2 / δ := by
      refine (norm_sum_le _ _).trans ?_
      have hcard_norm : ∑ n ∈ Ak, ‖e_phase (f (n : ℝ))‖ = (Ak.card : ℝ) := by
        simp [norm_e_phase]
      rw [hcard_norm]
      by_cases hA : Ak.Nonempty
      · let n₁ : ℤ := Ak.min' hA
        let n₂ : ℤ := Ak.max' hA
        have hn₁_mem : n₁ ∈ Ak := Finset.min'_mem Ak hA
        have hn₂_mem : n₂ ∈ Ak := Finset.max'_mem Ak hA
        have hn₁_le_n₂ : n₁ ≤ n₂ := Finset.min'_le Ak n₂ hn₂_mem
        have hn₁_S : n₁ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₁_mem).1).1
        have hn₂_S : n₂ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₂_mem).1).1
        rw [Finset.mem_Icc] at hn₁_S hn₂_S
        have hfl₁ : (k : ℝ) ≤ Δ n₁ := by
          have hk1 : ⌊Δ n₁⌋ = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₁_mem).1).2
          rw [← hk1]
          exact Int.floor_le (Δ n₁)
        have hlt₂ : Δ n₂ < (k : ℝ) + δ := (Finset.mem_filter.mp hn₂_mem).2
        have hlam_diff := (hstep n₁ n₂ hn₁_S.1 hn₁_le_n₂ hn₂_S.2).1
        have hdiff_lt : lam * ((n₂ - n₁ : ℤ) : ℝ) < δ := by
          dsimp [Δ] at hfl₁ hlt₂
          linarith
        have hsub_lt : ((n₂ - n₁ : ℤ) : ℝ) < 1 / δ := by
          rw [← hδ_sq] at hdiff_lt
          have : δ * (δ * ((n₂ - n₁ : ℤ) : ℝ)) < δ * 1 := by linarith
          have h1 : δ * ((n₂ - n₁ : ℤ) : ℝ) < 1 := lt_of_mul_lt_mul_left this hδ0.le
          exact (lt_div_iff₀ hδ0).mpr (by linarith)
        have hcard_le : Ak.card ≤ (Finset.Icc n₁ n₂).card := by
          refine Finset.card_le_card fun n hn => Finset.mem_Icc.mpr ⟨Finset.min'_le Ak n hn, Finset.le_max' Ak n hn⟩
        have hIcc_card : ((Finset.Icc n₁ n₂).card : ℝ) = ((n₂ - n₁ : ℤ) : ℝ) + 1 := by
          rw [Int.card_Icc]
          have hnn : 0 ≤ n₂ + 1 - n₁ := by omega
          have hnnZ : ((n₂ + 1 - n₁).toNat : ℤ) = n₂ + 1 - n₁ := Int.toNat_of_nonneg hnn
          have hnnR : ((n₂ + 1 - n₁).toNat : ℝ) = ((n₂ + 1 - n₁ : ℤ) : ℝ) := by exact_mod_cast hnnZ
          rw [hnnR]
          push_cast
          ring
        have h1_lt : (1 : ℝ) < 1 / δ := (lt_div_iff₀ hδ0).mpr (by linarith)
        have hcardR : (Ak.card : ℝ) ≤ ((Finset.Icc n₁ n₂).card : ℝ) := by exact_mod_cast hcard_le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
        simp
        positivity
    have hC_bd : ‖∑ n ∈ Ck, e_phase (f (n : ℝ))‖ ≤ 2 / δ := by
      refine (norm_sum_le _ _).trans ?_
      have hcard_norm : ∑ n ∈ Ck, ‖e_phase (f (n : ℝ))‖ = (Ck.card : ℝ) := by
        simp [norm_e_phase]
      rw [hcard_norm]
      by_cases hC : Ck.Nonempty
      · let n₁ : ℤ := Ck.min' hC
        let n₂ : ℤ := Ck.max' hC
        have hn₁_mem : n₁ ∈ Ck := Finset.min'_mem Ck hC
        have hn₂_mem : n₂ ∈ Ck := Finset.max'_mem Ck hC
        have hn₁_le_n₂ : n₁ ≤ n₂ := Finset.min'_le Ck n₂ hn₂_mem
        have hn₁_S : n₁ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₁_mem).1).1
        have hn₂_S : n₂ ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₂_mem).1).1
        rw [Finset.mem_Icc] at hn₁_S hn₂_S
        have hlt₁ : (k : ℝ) + 1 - δ < Δ n₁ := (Finset.mem_filter.mp hn₁_mem).2
        have hfl₂ : Δ n₂ < (k : ℝ) + 1 := by
          have hk2 : ⌊Δ n₂⌋ = k := (Finset.mem_filter.mp (Finset.mem_filter.mp hn₂_mem).1).2
          rw [← hk2]
          exact Int.lt_floor_add_one (Δ n₂)
        have hlam_diff := (hstep n₁ n₂ hn₁_S.1 hn₁_le_n₂ hn₂_S.2).1
        have hdiff_lt : lam * ((n₂ - n₁ : ℤ) : ℝ) < δ := by
          dsimp [Δ] at hlt₁ hfl₂
          linarith
        have hsub_lt : ((n₂ - n₁ : ℤ) : ℝ) < 1 / δ := by
          rw [← hδ_sq] at hdiff_lt
          have : δ * (δ * ((n₂ - n₁ : ℤ) : ℝ)) < δ * 1 := by linarith
          have h1 : δ * ((n₂ - n₁ : ℤ) : ℝ) < 1 := lt_of_mul_lt_mul_left this hδ0.le
          exact (lt_div_iff₀ hδ0).mpr (by linarith)
        have hcard_le : Ck.card ≤ (Finset.Icc n₁ n₂).card := by
          refine Finset.card_le_card fun n hn => Finset.mem_Icc.mpr ⟨Finset.min'_le Ck n hn, Finset.le_max' Ck n hn⟩
        have hIcc_card : ((Finset.Icc n₁ n₂).card : ℝ) = ((n₂ - n₁ : ℤ) : ℝ) + 1 := by
          rw [Int.card_Icc]
          have hnn : 0 ≤ n₂ + 1 - n₁ := by omega
          have hnnZ : ((n₂ + 1 - n₁).toNat : ℤ) = n₂ + 1 - n₁ := Int.toNat_of_nonneg hnn
          have hnnR : ((n₂ + 1 - n₁).toNat : ℝ) = ((n₂ + 1 - n₁ : ℤ) : ℝ) := by exact_mod_cast hnnZ
          rw [hnnR]
          push_cast
          ring
        have h1_lt : (1 : ℝ) < 1 / δ := (lt_div_iff₀ hδ0).mpr (by linarith)
        have hcardR : (Ck.card : ℝ) ≤ ((Finset.Icc n₁ n₂).card : ℝ) := by exact_mod_cast hcard_le
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hC]
        simp
        positivity
    have hB_bd : ‖∑ n ∈ Bk, e_phase (f (n : ℝ))‖ ≤ 1 / δ := by
      by_cases hB : Bk.Nonempty
      · let u : ℤ := Bk.min' hB
        let v : ℤ := Bk.max' hB
        have hu_mem : u ∈ Bk := Finset.min'_mem Bk hB
        have hv_mem : v ∈ Bk := Finset.max'_mem Bk hB
        have huv : u ≤ v := Finset.min'_le Bk v hv_mem
        have hu_S : u ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hu_mem).1).1
        have hv_S : v ∈ S := (Finset.mem_filter.mp (Finset.mem_filter.mp hv_mem).1).1
        rw [Finset.mem_Icc] at hu_S hv_S
        have hu_bd := (Finset.mem_filter.mp hu_mem).2
        have hv_bd := (Finset.mem_filter.mp hv_mem).2
        have hBk_eq : Bk = Finset.Icc u v := by
          ext n
          constructor
          · intro hn
            exact Finset.mem_Icc.mpr ⟨Finset.min'_le Bk n hn, Finset.le_max' Bk n hn⟩
          · intro hn
            rw [Finset.mem_Icc] at hn
            have hn_S : n ∈ S := Finset.mem_Icc.mpr ⟨le_trans hu_S.1 hn.1, le_trans hn.2 hv_S.2⟩
            have hdn_lo : (k : ℝ) + δ ≤ Δ n := le_trans hu_bd.1 (hmono u n hu_S.1 hn.1 (le_trans hn.2 hv_S.2))
            have hdn_hi : Δ n ≤ (k : ℝ) + 1 - δ := le_trans (hmono n v (le_trans hu_S.1 hn.1) hn.2 hv_S.2) hv_bd.2
            have hfl : ⌊Δ n⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hn_S, hfl⟩, hdn_lo, hdn_hi⟩
        rw [hBk_eq]
        refine kusmin_landau_Icc f u v k huv δ hδ0 hδ12.le ?_ ?_ ?_
        · intro n₁ n₂ h1 h12 h2
          exact hmono n₁ n₂ (le_trans hu_S.1 h1) h12 (le_trans h2 hv_S.2)
        · intro n h1 h2
          exact le_trans hu_bd.1 (hmono u n hu_S.1 h1 (le_trans h2 hv_S.2))
        · intro n h1 h2
          exact le_trans (hmono n v (le_trans hu_S.1 h1) h2 hv_S.2) hv_bd.2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hB]
        simp
        positivity
    change ‖∑ n ∈ Sk, e_phase (f (n : ℝ))‖ ≤ 5 / δ
    rw [hSk_eq, Finset.sum_union hdisj_ABC, Finset.sum_union hdisj_AB]
    calc
      ‖(∑ n ∈ Ak, e_phase (f (n : ℝ)) + ∑ n ∈ Bk, e_phase (f (n : ℝ))) + ∑ n ∈ Ck, e_phase (f (n : ℝ))‖
          ≤ ‖∑ n ∈ Ak, e_phase (f (n : ℝ)) + ∑ n ∈ Bk, e_phase (f (n : ℝ))‖ + ‖∑ n ∈ Ck, e_phase (f (n : ℝ))‖ :=
        norm_add_le _ _
      _ ≤ (‖∑ n ∈ Ak, e_phase (f (n : ℝ))‖ + ‖∑ n ∈ Bk, e_phase (f (n : ℝ))‖) + ‖∑ n ∈ Ck, e_phase (f (n : ℝ))‖ := by
        gcongr
        exact norm_add_le _ _
      _ ≤ (2 / δ + 1 / δ) + 2 / δ := by linarith
      _ = 5 / δ := by ring
  have hsum_all : ‖∑ n ∈ S, e_phase (f (n : ℝ))‖ ≤ (K.card : ℝ) * (5 / δ) := by
    rw [hS_eq, Finset.sum_biUnion hS_disj]
    calc
      ‖∑ k ∈ K, ∑ n ∈ S.filter (fun n => ⌊Δ n⌋ = k), e_phase (f (n : ℝ))‖
          ≤ ∑ k ∈ K, ‖∑ n ∈ S.filter (fun n => ⌊Δ n⌋ = k), e_phase (f (n : ℝ))‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ K, (5 / δ) := Finset.sum_le_sum hfiber_bd
      _ = (K.card : ℝ) * (5 / δ) := by simp
  have hK_bd : (K.card : ℝ) ≤ α * lam * ((b - a : ℤ) : ℝ) + 2 := by
    have hab12 : a + 1 ≤ b - 2 := by omega
    have hk_le : ⌊Δ (a + 1)⌋ ≤ ⌊Δ (b - 2)⌋ := Int.floor_mono (hmono (a + 1) (b - 2) le_rfl hab12 le_rfl)
    have hK_card : (K.card : ℝ) = ((⌊Δ (b - 2)⌋ - ⌊Δ (a + 1)⌋ : ℤ) : ℝ) + 1 := by
      dsimp [K]
      rw [Int.card_Icc]
      have hnn : 0 ≤ ⌊Δ (b - 2)⌋ + 1 - ⌊Δ (a + 1)⌋ := by omega
      have hnnZ : ((⌊Δ (b - 2)⌋ + 1 - ⌊Δ (a + 1)⌋).toNat : ℤ) = ⌊Δ (b - 2)⌋ + 1 - ⌊Δ (a + 1)⌋ :=
        Int.toNat_of_nonneg hnn
      have hnnR : ((⌊Δ (b - 2)⌋ + 1 - ⌊Δ (a + 1)⌋).toNat : ℝ) = ((⌊Δ (b - 2)⌋ + 1 - ⌊Δ (a + 1)⌋ : ℤ) : ℝ) := by
        exact_mod_cast hnnZ
      rw [hnnR]
      push_cast
      ring
    have hfl1 : Δ (a + 1) - 1 < (⌊Δ (a + 1)⌋ : ℝ) := by linarith [Int.lt_floor_add_one (Δ (a + 1))]
    have hfl2 : (⌊Δ (b - 2)⌋ : ℝ) ≤ Δ (b - 2) := Int.floor_le (Δ (b - 2))
    have hdiff_hi := (hstep (a + 1) (b - 2) le_rfl hab12 le_rfl).2
    have hcast_sub : ((⌊Δ (b - 2)⌋ - ⌊Δ (a + 1)⌋ : ℤ) : ℝ) = (⌊Δ (b - 2)⌋ : ℝ) - (⌊Δ (a + 1)⌋ : ℝ) := by
      push_cast; ring
    have hba12 : (((b - 2) - (a + 1) : ℤ) : ℝ) ≤ ((b - a : ℤ) : ℝ) := by
      have : (b - 2) - (a + 1) ≤ b - a := by omega
      exact_mod_cast this
    have hαlam_nn : 0 ≤ α * lam := by positivity
    have hle1 : α * lam * (((b - 2) - (a + 1) : ℤ) : ℝ) ≤ α * lam * ((b - a : ℤ) : ℝ) :=
      mul_le_mul_of_nonneg_left hba12 hαlam_nn
    rw [hK_card, hcast_sub]
    dsimp [Δ] at hfl1 hfl2
    linarith
  have hmul_eq : (α * lam * ((b - a : ℤ) : ℝ) + 2) * (5 / δ) = 5 * α * ((b - a : ℤ) : ℝ) * δ + 10 / δ := by
    rw [← hδ_sq]
    field_simp [hδ0.ne']
    ring
  calc
    ‖∑ n ∈ S, e_phase (f (n : ℝ))‖ ≤ (K.card : ℝ) * (5 / δ) := hsum_all
    _ ≤ (α * lam * ((b - a : ℤ) : ℝ) + 2) * (5 / δ) :=
      mul_le_mul_of_nonneg_right hK_bd (by positivity)
    _ = 5 * α * ((b - a : ℤ) : ℝ) * δ + 10 / δ := hmul_eq

private lemma vdc_neg_phase_norm (a b : ℤ) (f : ℝ → ℝ) :
    ‖∑ n ∈ Finset.Icc (a + 1) (b - 2), e_phase (f (n : ℝ))‖ =
      ‖∑ n ∈ Finset.Icc (a + 1) (b - 2), e_phase ((fun t : ℝ => -f t) (n : ℝ))‖ := by
  have heq_neg : ∑ n ∈ Finset.Icc (a + 1) (b - 2), e_phase ((fun t : ℝ => -f t) (n : ℝ)) =
      starRingEnd ℂ (∑ n ∈ Finset.Icc (a + 1) (b - 2), e_phase (f (n : ℝ))) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun n _ => e_phase_neg (f (n : ℝ))
  rw [heq_neg, Complex.norm_conj]

private lemma vdc_case3 {a b : ℤ} (hab : a < b) (hab3 : a + 3 ≤ b) {lam α : ℝ} (hlam : 0 < lam)
    (hlam14 : lam < 1 / 4) (hα : 1 ≤ α) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc (a : ℝ) (b : ℝ)))
    (h2 : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), lam ≤ |deriv (deriv f) x| ∧ |deriv (deriv f) x| ≤ α * lam) :
    ‖∑ n ∈ Finset.Icc (a + 1) (b - 2), e_phase (f (n : ℝ))‖ ≤
      5 * α * ((b - a : ℤ) : ℝ) * Real.sqrt lam + 10 / Real.sqrt lam := by
  have habR : (a : ℝ) < (b : ℝ) := Int.cast_lt.mpr hab
  rcases deriv2_constant_sign_Ioo habR hlam hf h2 with hpos | hneg
  · exact vdc_pos_case hab3 hlam hlam14 hα hf hpos
  · have hf_neg : ContDiffOn ℝ 2 (fun t : ℝ => -f t) (Set.Icc (a : ℝ) (b : ℝ)) := hf.neg
    have hpos_res := vdc_pos_case (f := fun t : ℝ => -f t) hab3 hlam hlam14 hα hf_neg hneg
    rw [vdc_neg_phase_norm a b f]
    exact hpos_res

private lemma vdc_main :
    ∃ C : ℝ, 0 < C ∧
      ∀ a b : ℤ, a < b →
        ∀ lam α : ℝ, 0 < lam → 1 ≤ α →
          ∀ f : ℝ → ℝ,
            ContDiffOn ℝ 2 f (Set.Icc (a : ℝ) (b : ℝ)) →
            (∀ x ∈ Set.Icc (a : ℝ) (b : ℝ),
              lam ≤ |deriv (deriv f) x| ∧ |deriv (deriv f) x| ≤ α * lam) →
            ‖Finset.sum (Finset.Ioc a b) (fun n : ℤ =>
              Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ)))‖ ≤
              C * (α * ((b - a : ℤ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam) := by
  refine ⟨11, by norm_num, fun a b hab lam α hlam hα f hf h2 => ?_⟩
  have hsum_ep : Finset.sum (Finset.Ioc a b) (fun n : ℤ => Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ))) =
      ∑ n ∈ Finset.Ioc a b, e_phase (f (n : ℝ)) := rfl
  rw [hsum_ep]
  have hba1 : (1 : ℝ) ≤ ((b - a : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ b - a)
  have hs0 : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have ham_gm : 2 ≤ Real.sqrt lam + 1 / Real.sqrt lam := by
    have hsq : 0 ≤ (Real.sqrt lam - 1) ^ 2 := sq_nonneg _
    field_simp [hs0.ne']
    nlinarith [hsq]
  have hlower2 : 2 ≤ α * ((b - a : ℤ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam := by
    have hmul : Real.sqrt lam ≤ α * ((b - a : ℤ) : ℝ) * Real.sqrt lam := by
      have : 1 ≤ α * ((b - a : ℤ) : ℝ) := by nlinarith
      nlinarith
    linarith
  have htriv : ‖∑ n ∈ Finset.Ioc a b, e_phase (f (n : ℝ))‖ ≤ ((b - a : ℤ) : ℝ) := by
    refine (norm_sum_le _ _).trans_eq ?_
    have hn : ∑ n ∈ Finset.Ioc a b, ‖e_phase (f (n : ℝ))‖ = ((Finset.Ioc a b).card : ℝ) := by
      simp [norm_e_phase]
    rw [hn, Int.card_Ioc]
    have hnn : 0 ≤ b - a := by omega
    have hnnZ : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg hnn
    exact_mod_cast hnnZ
  by_cases hba2 : b ≤ a + 2
  · have htriv2 : ((b - a : ℤ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : b - a ≤ 2)
    linarith [htriv]
  · push Not at hba2
    have hab3 : a + 3 ≤ b := by omega
    by_cases hlam14 : 1 / 4 ≤ lam
    · have hs12 : 1 / 2 ≤ Real.sqrt lam := by
        have hs := Real.sqrt_le_sqrt hlam14
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hs
        exact hs
      have hba_le : ((b - a : ℤ) : ℝ) ≤ 2 * α * ((b - a : ℤ) : ℝ) * Real.sqrt lam := by
        have h1 : ((b - a : ℤ) : ℝ) ≤ 2 * ((b - a : ℤ) : ℝ) * Real.sqrt lam := by nlinarith
        have h2 : 0 ≤ 2 * ((b - a : ℤ) : ℝ) * Real.sqrt lam := by positivity
        nlinarith [h1, h2]
      have hdiv0 : 0 ≤ 1 / Real.sqrt lam := by positivity
      linarith [htriv, hba_le, hdiv0]
    · push Not at hlam14
      have hsplit : ∑ n ∈ Finset.Ioc a b, e_phase (f (n : ℝ)) =
          e_phase (f (b : ℝ)) + e_phase (f ((b - 1 : ℤ) : ℝ)) + ∑ n ∈ Finset.Icc (a + 1) (b - 2), e_phase (f (n : ℝ)) := by
        have hIoc_eq : Finset.Ioc a b = insert b (insert (b - 1) (Finset.Icc (a + 1) (b - 2))) := by
          ext n
          simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Icc]
          omega
        have hb_mem : b ∉ insert (b - 1) (Finset.Icc (a + 1) (b - 2)) := by
          simp only [Finset.mem_insert, Finset.mem_Icc]
          omega
        have hb1_mem : b - 1 ∉ Finset.Icc (a + 1) (b - 2) := by
          simp only [Finset.mem_Icc]
          omega
        rw [hIoc_eq, Finset.sum_insert hb_mem, Finset.sum_insert hb1_mem]
        ring
      have hIcc_bd : ‖∑ n ∈ Finset.Icc (a + 1) (b - 2), e_phase (f (n : ℝ))‖ ≤
          5 * α * ((b - a : ℤ) : ℝ) * Real.sqrt lam + 10 / Real.sqrt lam :=
        vdc_case3 hab hab3 hlam hlam14 hα hf h2
      have h2_norm : ‖e_phase (f (b : ℝ)) + e_phase (f ((b - 1 : ℤ) : ℝ))‖ ≤ 2 := by
        calc
          ‖e_phase (f (b : ℝ)) + e_phase (f ((b - 1 : ℤ) : ℝ))‖
              ≤ ‖e_phase (f (b : ℝ))‖ + ‖e_phase (f ((b - 1 : ℤ) : ℝ))‖ := norm_add_le _ _
          _ = 2 := by rw [norm_e_phase, norm_e_phase]; norm_num
      have htotal : ‖∑ n ∈ Finset.Ioc a b, e_phase (f (n : ℝ))‖ ≤
          5 * α * ((b - a : ℤ) : ℝ) * Real.sqrt lam + 10 / Real.sqrt lam + 2 := by
        rw [hsplit]
        calc
          ‖e_phase (f (b : ℝ)) + e_phase (f ((b - 1 : ℤ) : ℝ)) + ∑ n ∈ Finset.Icc (a + 1) (b - 2), e_phase (f (n : ℝ))‖
              ≤ ‖e_phase (f (b : ℝ)) + e_phase (f ((b - 1 : ℤ) : ℝ))‖ + ‖∑ n ∈ Finset.Icc (a + 1) (b - 2), e_phase (f (n : ℝ))‖ :=
            norm_add_le _ _
          _ ≤ 2 + (5 * α * ((b - a : ℤ) : ℝ) * Real.sqrt lam + 10 / Real.sqrt lam) := by linarith
          _ = 5 * α * ((b - a : ℤ) : ℝ) * Real.sqrt lam + 10 / Real.sqrt lam + 2 := by ring
      have hnn : 0 ≤ α * ((b - a : ℤ) : ℝ) * Real.sqrt lam := by positivity
      have h10 : 10 / Real.sqrt lam = 10 * (1 / Real.sqrt lam) := by ring
      have h5 : 5 * α * ((b - a : ℤ) : ℝ) * Real.sqrt lam = 5 * (α * ((b - a : ℤ) : ℝ) * Real.sqrt lam) := by ring
      rw [h10, h5] at htotal
      linarith

theorem Conjectures.Goldbach.VanDerCorput1922SecondDerivativeExponentialSum : (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ a b : ℤ, a < b →
    ∀ lam α : ℝ, 0 < lam → 1 ≤ α →
      ∀ f : ℝ → ℝ,
        ContDiffOn ℝ 2 f (Set.Icc (a : ℝ) (b : ℝ)) →
        (∀ x ∈ Set.Icc (a : ℝ) (b : ℝ),
          lam ≤ |deriv (deriv f) x| ∧ |deriv (deriv f) x| ≤ α * lam) →
        ‖Finset.sum (Finset.Ioc a b) (fun n : ℤ =>
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ) : ℂ)))‖ ≤
          C * (α * ((b - a : ℤ) : ℝ) * Real.sqrt lam + 1 / Real.sqrt lam)) := by
  exact vdc_main
