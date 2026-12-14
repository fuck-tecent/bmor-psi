import Mathlib

/- Source from the Goldbach proofs repository, Apache-2.0.
   lean/Conjectures/Goldbach/KusminLandau1927FirstDerivativeExponentialSum.lean at 2968202bc5fa.
   Local module paths have been adapted for this submission bundle. -/

-- The discrete inequality and its cotangent estimates are adapted under Apache-2.0
-- from apolynoid, lean/Conjectures/Goldbach/VanDerCorput1922SecondDerivativeExponentialSum.lean
-- at d0f6a7cc82d27d18e6744e89e3a8f394a2d0619e in CGandGameEngineLearner/goldbach-proofs.
namespace KusminLandau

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

-- Extending the phase by the endpoint tangent supplies the last increment
-- without requiring any derivative hypothesis beyond the closed interval.
private noncomputable def extend (f : ℝ → ℝ) (b x : ℝ) :=
  if x ≤ b then f x else f b + (x-b)*deriv f b

private lemma mean_increment {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {b n : ℤ} (hn : n ≤ b) :
    ∃ t : ℝ, (n:ℝ) ≤ t ∧ t ≤ (n:ℝ)+1 ∧ t ≤ (b:ℝ) ∧
      extend f b ((n:ℝ)+1) - extend f b n = deriv f t := by
  by_cases h : n = b
  · subst n
    refine ⟨b, le_rfl, by linarith, le_rfl, ?_⟩
    norm_num [extend]
  have hnb : (n:ℝ)+1 ≤ b := by exact_mod_cast (show n+1 ≤ b by omega)
  obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f (show (n:ℝ) < n+1 by linarith)
    hf.continuous.continuousOn ((hf.differentiable (by norm_num)).differentiableOn)
  refine ⟨t, ht.1.le, ht.2.le, ht.2.le.trans hnb, ?_⟩
  simpa [extend, hnb, (show (n:ℝ) ≤ b by exact_mod_cast hn)] using he.symm

theorem continuous_estimate (a b : ℕ) (hab : a ≤ b) (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hm : MonotoneOn (deriv f) (Set.Icc (a:ℝ) (b:ℝ)))
    (l : ℝ) (hl : 0 < l) (hl' : l ≤ 1/2)
    (hd : ∀ t : ℝ, (a:ℝ) ≤ t → t ≤ (b:ℝ) → l ≤ deriv f t ∧ deriv f t ≤ 1-l) :
    ‖∑ n ∈ Finset.Icc a b, e_phase (f (n:ℝ))‖ ≤ 1/l := by
  let g := extend f (b:ℝ)
  have inc (n : ℤ) (han : (a:ℤ) ≤ n) (hnb : n ≤ b) :
      ∃ t ∈ Set.Icc (a:ℝ) (b:ℝ), (n:ℝ) ≤ t ∧ t ≤ (n:ℝ)+1 ∧
        g ((n:ℝ)+1)-g n = deriv f t := by
    obtain ⟨t,ht,hup,hb',he⟩ := mean_increment hf hnb
    exact ⟨t,⟨(show (a:ℝ) ≤ n by exact_mod_cast han).trans ht,by simpa using hb'⟩,
      ht,hup,by simpa [g] using he⟩
  have hdis := kusmin_landau_Icc g a b 0 (by exact_mod_cast hab) l hl hl' (by
    intro n m ha hnm hb
    rcases eq_or_lt_of_le hnm with rfl|h
    · rfl
    obtain ⟨s,hsa,_,hs,hse⟩ := inc n ha (hnm.trans hb)
    obtain ⟨t,hta,ht,_,hte⟩ := inc m (ha.trans hnm) hb
    rw [hse, hte]
    apply hm hsa hta
    have h' : (n:ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
    exact hs.trans (h'.trans ht)) (by
    intro n ha hb
    obtain ⟨t,ht,_,_,he⟩ := inc n ha hb
    simpa only [Int.cast_zero,zero_add,he] using (hd t ht.1 ht.2).1) (by
    intro n ha hb
    obtain ⟨t,ht,_,_,he⟩ := inc n ha hb
    simpa only [Int.cast_zero,zero_add,he] using (hd t ht.1 ht.2).2)
  refine (le_of_eq ?_).trans hdis
  congr 1
  apply Finset.sum_bij' (fun (n:ℕ) _ => (n:ℤ)) (fun (n:ℤ) _ => n.toNat)
  · intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    exact_mod_cast hn
  · intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    omega
  · intro n _; simp
  · intro n hn
    rw [Finset.mem_Icc] at hn
    omega
  · intro n hn
    have h : (n:ℝ) ≤ b := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    simp [g, extend,h]

end KusminLandau

theorem Conjectures.Goldbach.KusminLandau1927FirstDerivativeExponentialSum : (letI := Classical.propDecidable;
∃ C : ℝ, 0 < C ∧
  ∀ (a b : ℕ), a ≤ b →
    ∀ (f : ℝ → ℝ), ContDiff ℝ 1 f →
      MonotoneOn (deriv f) (Set.Icc (a : ℝ) (b : ℝ)) →
      ∀ l : ℝ, 0 < l → l ≤ (1 : ℝ) / 2 →
        (∀ t : ℝ, (a : ℝ) ≤ t → t ≤ (b : ℝ) → l ≤ deriv f t ∧ deriv f t ≤ 1 - l) →
        ‖Finset.sum (Finset.Icc a b) (fun n : ℕ =>
          Complex.exp (2 * Real.pi * Complex.I * (f (n : ℝ))))‖ ≤
          C / l) := by
  refine ⟨1,zero_lt_one,?_⟩
  intro a b hab f hf hm l hl hl' hd
  exact KusminLandau.continuous_estimate a b hab f hf hm l hl hl' hd
