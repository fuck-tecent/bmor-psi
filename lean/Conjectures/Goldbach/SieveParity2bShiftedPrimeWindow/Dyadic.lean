import Conjectures.Goldbach.SieveParity2bShiftedPrimeWindow.Active

/-
Adapted under Apache-2.0 from caciniep (CacinieP), CGandGameEngineLearner/goldbach-proofs.
lean/Conjectures/SieveParity/FordDivisorParityGrhClosure.lean
Commit bd297fbee6b2212a0535985d0d03c57621402c22.
Changes include splitting out the required lemmas into a new namespace for the window problem.
-/

open scoped BigOperators Classical

namespace ShiftedPrimeWindow

/- Apply Cauchy–Schwarz after extracting the active product. The remaining
coefficient enters through its divisor bound, allowing arbitrary coordinate windows. -/
open Classical in
set_option maxHeartbeats 4000000 in
lemma ramare_cauchy_schwarz_step_gk {k_div H M N₀ M₁ M₂ N₁ N₂ Y : ℕ} {A_Q C_Y F_max : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (hY1 : 1 ≤ Y) (hCY : 0 ≤ C_Y) (hFmax : 0 ≤ F_max)
    (hMN : M * N₀ ≤ M₂ * N₂) (hM2N2 : M₂ * N₂ < H)
    {I_M I_N A_Y : Finset ℕ}
    (hIM_sub : I_M ⊆ Finset.Ioc M₁ M₂) (hIN_sub : I_N ⊆ Finset.Ioc N₁ N₂)
    (hAY_sub : A_Y ⊆ Finset.Icc Y (4 * Y))
    {η : ℝ → ℝ} {b f_q : ℕ → ℝ} (hf_q : ∀ q, |f_q q| ≤ F_max * (tauK k_div q : ℝ))
    (hSY : ∑ q ∈ Finset.Icc 1 H,
      ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
        ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 ≤
      C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / (Real.log (H : ℝ)) ^ A_Q) :
    |∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
      if a ∣ (H - m * n) then
        f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
      else 0| ≤
      F_max * Real.sqrt C_Y * (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (k_div ^ 2) /
        (Real.log (H : ℝ)) ^ (A_Q / 2) := by
  classical
  set L := Real.log (H : ℝ)
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  let innerR : ℕ → ℝ := fun q =>
    ∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
      η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n
  have hTclean_eq :
      (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
        if a ∣ (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0) =
      ∑ q ∈ Finset.Icc 1 (H / Y), f_q q * innerR q := by
    set Tri := ((A_Y ×ˢ I_M) ×ˢ I_N).filter (fun p => p.1.1 ∣ H - p.1.2 * p.2)
    have hL :
        (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
          if a ∣ (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
          else 0) =
        ∑ p ∈ Tri, f_q ((H - p.1.2 * p.2) / p.1.1) *
          (η ((p.1.1 : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius p.1.2 : ℝ) * b p.2) := by
      trans ∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N,
          if a ∣ (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
          else 0
      · calc
          ∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y, _
              = ∑ m ∈ I_M, ∑ a ∈ A_Y, ∑ n ∈ I_N, _ := Finset.sum_congr rfl fun m _ => Finset.sum_comm
          _ = ∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N, _ := Finset.sum_comm
      · simp only [Tri, Finset.sum_filter, Finset.sum_product]
    have hR : ∑ q ∈ Finset.Icc 1 (H / Y), f_q q * innerR q =
        ∑ p ∈ Tri, f_q ((H - p.1.2 * p.2) / p.1.1) *
          (η ((p.1.1 : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius p.1.2 : ℝ) * b p.2) := by
      have hmaps : ∀ p ∈ Tri, (H - p.1.2 * p.2) / p.1.1 ∈ Finset.Icc 1 (H / Y) := by
        intro ⟨⟨a, m⟩, n⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hprod, hadvd⟩
        dsimp only at hprod hadvd ⊢
        rcases Finset.mem_product.mp hprod with ⟨ham, hn⟩
        rcases Finset.mem_product.mp ham with ⟨ha, hm⟩
        have haY : Y ≤ a := (Finset.mem_Icc.mp (hAY_sub ha)).1
        have hmn_lt : m * n < H := lt_of_le_of_lt (Nat.mul_le_mul
          (Finset.mem_Ioc.mp (hIM_sub hm)).2 (Finset.mem_Ioc.mp (hIN_sub hn)).2) hM2N2
        have hq1 : 1 ≤ (H - m * n) / a := Nat.div_pos (Nat.le_of_dvd (by omega) hadvd) (by omega)
        have hqHY : (H - m * n) / a ≤ H / Y := by
          rw [Nat.le_div_iff_mul_le (by omega)]
          calc ((H - m * n) / a) * Y ≤ ((H - m * n) / a) * a := Nat.mul_le_mul_left _ haY
            _ = H - m * n := Nat.div_mul_cancel hadvd
            _ ≤ H := Nat.sub_le H (m * n)
        exact Finset.mem_Icc.mpr ⟨hq1, hqHY⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [innerR, Finset.mul_sum]
      have hfib_eq : Tri.filter (fun p => (H - p.1.2 * p.2) / p.1.1 = q) =
          ((A_Y ×ˢ I_M) ×ˢ I_N).filter (fun p => H - p.1.2 * p.2 = p.1.1 * q) := by
        ext ⟨⟨a, m⟩, n⟩
        simp only [Tri, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨⟨ha, hm⟩, hn⟩, hadvd⟩, hqeq⟩
          refine ⟨⟨⟨ha, hm⟩, hn⟩, ?_⟩
          rw [← hqeq, Nat.mul_div_cancel' hadvd]
        · rintro ⟨⟨⟨ha, hm⟩, hn⟩, heq⟩
          have hapos : 0 < a := by have := (Finset.mem_Icc.mp (hAY_sub ha)).1; omega
          refine ⟨⟨⟨⟨ha, hm⟩, hn⟩, ⟨q, heq⟩⟩, ?_⟩
          rw [heq, Nat.mul_div_cancel_left q hapos]
      rw [hfib_eq]
      have hcongr : ∑ p ∈ ((A_Y ×ˢ I_M) ×ˢ I_N).filter (fun p => H - p.1.2 * p.2 = p.1.1 * q),
            f_q ((H - p.1.2 * p.2) / p.1.1) *
              (η ((p.1.1 : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius p.1.2 : ℝ) * b p.2) =
          ∑ p ∈ ((A_Y ×ˢ I_M) ×ˢ I_N).filter (fun p => H - p.1.2 * p.2 = p.1.1 * q),
            f_q q * (η ((p.1.1 : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius p.1.2 : ℝ) * b p.2) := by
        refine Finset.sum_congr rfl fun ⟨⟨a, m⟩, n⟩ hp => ?_
        rcases Finset.mem_filter.mp hp with ⟨hprod, heq⟩
        dsimp only at hprod heq ⊢
        have ha := (Finset.mem_product.mp (Finset.mem_product.mp hprod).1).1
        dsimp only at ha
        have hapos : 0 < a := by have := (Finset.mem_Icc.mp (hAY_sub ha)).1; omega
        rw [heq, Nat.mul_div_cancel_left q hapos]
      rw [hcongr, Finset.sum_filter, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_filter]
    rw [hL, hR]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (H / Y)) f_q innerR
  have hF1 : ∑ q ∈ Finset.Icc 1 (H / Y), (f_q q) ^ 2 ≤
      F_max ^ 2 * ((H : ℝ) / (Y : ℝ)) * (L + 1) ^ (k_div ^ 2) := by
    have hlog_le : Real.log (max ((H / Y : ℕ) : ℝ) 1) ≤ L := by
      apply Real.log_le_log (by positivity)
      apply max_le
      · exact_mod_cast Nat.div_le_self H Y
      · exact_mod_cast (by omega : 1 ≤ H)
    have hpow_le : (Real.log (max ((H / Y : ℕ) : ℝ) 1) + 1) ^ (k_div ^ 2 - 1) ≤ (L + 1) ^ (k_div ^ 2) := by
      have h1 : (Real.log (max ((H / Y : ℕ) : ℝ) 1) + 1) ^ (k_div ^ 2 - 1) ≤ (L + 1) ^ (k_div ^ 2 - 1) :=
        pow_le_pow_left₀ (by have := Real.log_nonneg (le_max_right ((H / Y : ℕ) : ℝ) 1); linarith)
          (by linarith) _
      exact le_trans h1 (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _))
    calc
      ∑ q ∈ Finset.Icc 1 (H / Y), (f_q q) ^ 2
          ≤ ∑ q ∈ Finset.Icc 1 (H / Y), F_max ^ 2 * (tauK k_div q : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun q _ => ?_
            rw [← sq_abs]
            have hsqq := pow_le_pow_left₀ (abs_nonneg _) (hf_q q) 2
            simpa [mul_pow] using hsqq
      _ = F_max ^ 2 * ∑ q ∈ Finset.Icc 1 (H / Y), (tauK k_div q : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ F_max ^ 2 * (((H / Y : ℕ) : ℝ) *
            (Real.log (max ((H / Y : ℕ) : ℝ) 1) + 1) ^ (k_div ^ 2 - 1)) :=
            mul_le_mul_of_nonneg_left (sum_tauK_sq_le k_div (H / Y) hkd) (by positivity)
      _ ≤ F_max ^ 2 * (((H : ℝ) / (Y : ℝ)) * (L + 1) ^ (k_div ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul Nat.cast_div_le hpow_le
              (pow_nonneg (by have := Real.log_nonneg (le_max_right ((H / Y : ℕ) : ℝ) 1); linarith) _)
              (by positivity)) (by positivity)
      _ = F_max ^ 2 * ((H : ℝ) / (Y : ℝ)) * (L + 1) ^ (k_div ^ 2) := by ring
  have hF2 : ∑ q ∈ Finset.Icc 1 (H / Y), (innerR q) ^ 2 ≤
      C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := by
    have hsub : Finset.Icc 1 (H / Y) ⊆ Finset.Icc 1 H := fun q hq =>
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hq).1, le_trans (Finset.mem_Icc.mp hq).2 (Nat.div_le_self H Y)⟩
    have hnorm : ∀ q, (innerR q) ^ 2 =
        ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
          ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 := by
      intro q
      have hcast : ((innerR q : ℝ) : ℂ) =
          ∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
            ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ) := by
        simp only [innerR, Complex.ofReal_sum, Complex.ofReal_mul]
      rw [← hcast, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    calc
      ∑ q ∈ Finset.Icc 1 (H / Y), (innerR q) ^ 2
          = ∑ q ∈ Finset.Icc 1 (H / Y),
              ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
                ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 :=
            Finset.sum_congr rfl fun q _ => hnorm q
      _ ≤ ∑ q ∈ Finset.Icc 1 H,
            ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
              ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
      _ ≤ C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q := hSY
  have hMN_le_H : (M : ℝ) * (N₀ : ℝ) ≤ (H : ℝ) := by exact_mod_cast le_trans hMN hM2N2.le
  have hsq : |∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ A_Y,
      if a ∣ (H - m * n) then
        f_q ((H - m * n) / a) * (η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
      else 0| ^ 2 ≤ (F_max * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2)) ^ 2 := by
    rw [sq_abs, hTclean_eq]
    have hprod : (∑ q ∈ Finset.Icc 1 (H / Y), (f_q q) ^ 2) *
          (∑ q ∈ Finset.Icc 1 (H / Y), (innerR q) ^ 2) ≤
        (F_max ^ 2 * ((H : ℝ) / (Y : ℝ)) * (L + 1) ^ (k_div ^ 2)) *
          (C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) :=
      mul_le_mul hF1 hF2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hY_cancel : (F_max ^ 2 * ((H : ℝ) / (Y : ℝ)) * (L + 1) ^ (k_div ^ 2)) *
          (C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) =
        F_max ^ 2 * C_Y * (H : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (L + 1) ^ (k_div ^ 2) / L ^ A_Q := by
      have hYne : (Y : ℝ) ≠ 0 := hYpos.ne'
      field_simp [hYne]
    have hLpow_sq : (L + 1) ^ (k_div ^ 2) ≤ ((L + 1) ^ (k_div ^ 2)) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ (L + 1) ^ (k_div ^ 2) := one_le_pow₀ (by linarith)
      nlinarith
    have hle_H2 : F_max ^ 2 * C_Y * (H : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (L + 1) ^ (k_div ^ 2) / L ^ A_Q ≤
        F_max ^ 2 * C_Y * (H : ℝ) ^ 2 * ((L + 1) ^ (k_div ^ 2)) ^ 2 / L ^ A_Q := by
      have h1 : (H : ℝ) * ((M : ℝ) * (N₀ : ℝ)) ≤ (H : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hMN_le_H (by positivity)
      have h2 : (H : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (L + 1) ^ (k_div ^ 2) ≤
          (H : ℝ) ^ 2 * ((L + 1) ^ (k_div ^ 2)) ^ 2 :=
        mul_le_mul h1 hLpow_sq (by positivity) (by positivity)
      have h3 : F_max ^ 2 * C_Y * ((H : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (L + 1) ^ (k_div ^ 2)) ≤
          F_max ^ 2 * C_Y * ((H : ℝ) ^ 2 * ((L + 1) ^ (k_div ^ 2)) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h4 : F_max ^ 2 * C_Y * (H : ℝ) * ((M : ℝ) * (N₀ : ℝ)) * (L + 1) ^ (k_div ^ 2) ≤
          F_max ^ 2 * C_Y * (H : ℝ) ^ 2 * ((L + 1) ^ (k_div ^ 2)) ^ 2 := by linarith
      exact div_le_div_of_nonneg_right h4 (Real.rpow_pos_of_pos hLpos _).le
    have hrhs : (F_max * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2)) ^ 2 =
        F_max ^ 2 * C_Y * (H : ℝ) ^ 2 * ((L + 1) ^ (k_div ^ 2)) ^ 2 / L ^ A_Q := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hCY,
        ← Real.rpow_natCast (L ^ (A_Q / 2)), ← Real.rpow_mul hLpos.le]
      congr 2; ring
    linarith [hCS, hprod, hY_cancel, hle_H2, hrhs]
  exact le_of_sq_le_sq hsq (by positivity)

open Classical in
set_option maxHeartbeats 4000000 in
lemma ramare_box_bound_gen {k_div H K M N₀ M₁ M₂ N₁ N₂ : ℕ} {ε C_β A_Q C_Y : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (hε0 : 0 < ε) (hε1 : ε < 1) (hK : 1 ≤ K) (hCY : 0 ≤ C_Y)
    (hMN : M * N₀ ≤ M₂ * N₂) (hM2N2 : M₂ * N₂ < H)
    {J Jp : Finset ℕ}
    (hJp : Jp ∈ (Finset.range ⌊(1 / 2 - ε / 4) * Real.log (Real.log (H : ℝ)) / Real.log 2⌋₊).powersetCard K)
    {η : ℝ → ℝ}
    (hη_supp : ∀ u, u ≤ 1 ∨ 4 ≤ u → η u = 0)
    (hη_range : ∀ u, 0 ≤ η u ∧ η u ≤ 1)
    (hη_part : ∀ x : ℝ, 2 ≤ x → ∀ N : ℕ, x < (2 : ℝ) ^ (N + 1) →
      ∑ j ∈ Finset.range (N + 1), η (x / (2 : ℝ) ^ j) = 1)
    {b f_u f_q : ℕ → ℝ} (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β)
    (hf_q_abs : ∀ q, |f_q q| ≤ (k_div : ℝ) ^ K * (tauK k_div q : ℝ))
    (hexp_ge2 : (2 : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    (hexp_lt : Real.exp (2 * (Real.log (H : ℝ)) ^ (1 / 2 - ε / 8)) <
      (2 : ℝ) ^ (Nat.ceil (4 * Real.log (H : ℝ)) + 1)) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    let inInt := fun j p : ℕ =>
      p.Prime ∧ ¬ p ∣ H ∧
        Real.exp ((2 : ℝ) ^ j * L ^ (ε / 8)) < (p : ℝ) ∧
        (p : ℝ) ≤ Real.exp (2 * ((2 : ℝ) ^ j * L ^ (ε / 8)))
    let isActiveProd := fun a : ℕ => ∃ f : ℕ → ℕ, (∀ j ∈ Jp, inInt j (f j)) ∧ a = ∏ j ∈ Jp, f j
    let noActiveSq := fun u : ℕ => ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    let I_M := (Finset.Ioc M₁ M₂).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H)
    let I_N := Finset.Ioc N₁ N₂
    let Y_set := (Finset.range (Nat.ceil (4 * L) + 1)).filter (fun t =>
      Real.exp (L ^ (ε / 8)) / 4 ≤ ((2 ^ t : ℕ) : ℝ) ∧
        ((2 ^ t : ℕ) : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)))
    (∀ u, 1 ≤ u → patBlock ε H J u → noActiveSq u →
      f_u u = ∑ a ∈ u.divisors.filter isActiveProd, f_q (u / a)) →
    (∀ u, 1 ≤ u → ¬ patBlock ε H J u → noActiveSq u →
      ∀ a ∈ u.divisors.filter isActiveProd, f_q (u / a) = 0) →
    (∀ t ∈ Y_set,
      let Y := 2 ^ t
      let A_Y := (Finset.Icc Y (4 * Y)).filter isActiveProd
      ∑ q ∈ Finset.Icc 1 H,
        ‖∑ a ∈ A_Y, ∑ m ∈ I_M, ∑ n ∈ I_N.filter (fun n => H - m * n = a * q),
          ((η ((a : ℝ) / (Y : ℝ)) * (ArithmeticFunction.moebius m : ℝ)) : ℂ) * (b n : ℂ)‖ ^ 2 ≤
        C_Y * ((M : ℝ) * (N₀ : ℝ)) * (Y : ℝ) / L ^ A_Q) →
    |∑ m ∈ I_M, ∑ n ∈ I_N,
      if patBlock ε H J (H - m * n) ∧ noActiveSq (H - m * n) then
        (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n)
      else 0| ≤
      (Y_set.card : ℝ) *
        ((k_div : ℝ) ^ K * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) +
         L ^ C_β * (k_div : ℝ) ^ K * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) *
           (L + 1) ^ ((2 * k_div) ^ 2 + 2) / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) := by
  classical
  intro L z inInt isActiveProd noActiveSq I_M I_N Y_set hramare_pos hramare_neg hSY
  let F_max : ℝ := (k_div : ℝ) ^ K
  have hFmax : 0 ≤ F_max := by positivity
  have hpointwise : ∀ m ∈ I_M, ∀ n ∈ I_N,
      (if patBlock ε H J (H - m * n) ∧ noActiveSq (H - m * n) then
        (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n)
       else 0) =
      ∑ t ∈ Y_set, ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
        if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
            (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0 := by
    intro m hm n hn
    have hmle : m ≤ M₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2
    have hnle : n ≤ N₂ := (Finset.mem_Ioc.mp hn).2
    have hmn_lt : m * n < H := lt_of_le_of_lt (Nat.mul_le_mul hmle hnle) hM2N2
    set u := H - m * n
    have hu1 : 1 ≤ u := by omega
    by_cases hnsq : noActiveSq u
    · by_cases hpat : patBlock ε H J u
      · conv_lhs => simp only [hpat, hnsq, and_self, ↓reduceIte]
        set D := u.divisors.filter isActiveProd
        have hsum_a : ∀ a ∈ D,
            ∑ t ∈ Y_set, (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
              η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) else 0) = 1 := by
          intro a ha
          have hact := (Finset.mem_filter.mp ha).2
          obtain ⟨_, _, _, _, ha_lo, ha_hi⟩ := activeProd_props hH hε0 hε1 hK hJp hact
          have ha_ge2 : (2 : ℝ) ≤ (a : ℝ) := by linarith
          have ha_lt : (a : ℝ) < (2 : ℝ) ^ (Nat.ceil (4 * L) + 1) := lt_of_le_of_lt ha_hi hexp_lt
          have hpart := hη_part (a : ℝ) ha_ge2 (Nat.ceil (4 * L)) ha_lt
          rw [← hpart]
          symm
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hcast : ((2 ^ t : ℕ) : ℝ) = (2 : ℝ) ^ t := by push_cast; rfl
          by_cases hη0 : η ((a : ℝ) / (2 : ℝ) ^ t) = 0
          · rw [hcast]; split_ifs <;> simp [hη0]
          · have h14 : ¬ ((a : ℝ) / (2 : ℝ) ^ t ≤ 1 ∨ 4 ≤ (a : ℝ) / (2 : ℝ) ^ t) :=
              fun h => hη0 (hη_supp _ h)
            push Not at h14
            rcases h14 with ⟨h14a, h14b⟩
            have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
            have h2t_lt : (2 : ℝ) ^ t < (a : ℝ) := (one_lt_div h2t_pos).mp h14a
            have ha_lt4 : (a : ℝ) < 4 * (2 : ℝ) ^ t := (div_lt_iff₀ h2t_pos).mp h14b
            have hY_in' : Real.exp (L ^ (ε / 8)) / 4 ≤ (2 : ℝ) ^ t ∧
                (2 : ℝ) ^ t ≤ Real.exp (2 * L ^ (1 / 2 - ε / 8)) := ⟨by linarith, by linarith⟩
            have ha_Icc : 2 ^ t ≤ a ∧ a ≤ 4 * 2 ^ t := by
              have h1 : ((2 ^ t : ℕ) : ℝ) ≤ (a : ℝ) := by rw [hcast]; exact h2t_lt.le
              have h2 : (a : ℝ) ≤ ((4 * 2 ^ t : ℕ) : ℝ) := by push_cast; exact ha_lt4.le
              exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
            have ha_mem : a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ha_Icc, hact⟩
            simp only [hcast, hY_in', ha_mem, and_self, ↓reduceIte]
        have hswap :
            ∑ t ∈ Y_set, ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
              (if a ∣ u ∧ noActiveSq u then
                f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) else 0) =
            ∑ a ∈ D, ∑ t ∈ Y_set,
              (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
                f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          have hL : ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
                (if a ∣ u ∧ noActiveSq u then
                  f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                    (ArithmeticFunction.moebius m : ℝ) * b n) else 0) =
              ∑ a ∈ ((Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd) ∩ D,
                f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext a
            simp only [Finset.mem_filter, Finset.mem_inter, D, Nat.mem_divisors]
            exact ⟨fun ⟨haA, hadvd, _⟩ => ⟨haA, ⟨hadvd, by omega⟩, haA.2⟩,
              fun ⟨haA, ⟨hadvd, _⟩, _⟩ => ⟨haA, hadvd, hnsq⟩⟩
          have hR : ∑ a ∈ D,
                (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
                  f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                    (ArithmeticFunction.moebius m : ℝ) * b n) else 0) =
              ∑ a ∈ ((Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd) ∩ D,
                f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ => rfl
            ext a; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
          rw [hL, hR]
        rw [hswap]
        have hper_a : ∀ a ∈ D,
            ∑ t ∈ Y_set, (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
                f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) else 0) =
              ((ArithmeticFunction.moebius m : ℝ) * b n) * f_q (u / a) := by
          intro a ha
          have hpull :
              ∑ t ∈ Y_set, (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
                  f_q (u / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                    (ArithmeticFunction.moebius m : ℝ) * b n) else 0) =
                (f_q (u / a) * ((ArithmeticFunction.moebius m : ℝ) * b n)) *
                  ∑ t ∈ Y_set, (if a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd then
                    η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun t _ => by split_ifs <;> ring
          rw [hpull, hsum_a a ha, mul_one]; ring
        rw [Finset.sum_congr rfl hper_a, ← Finset.mul_sum, ← hramare_pos u hu1 hpat hnsq]
      · simp only [hpat, false_and, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun a ha => ?_
        split_ifs with hcond
        · have hadvd := hcond.1
          have hact := (Finset.mem_filter.mp ha).2
          have haD : a ∈ u.divisors.filter isActiveProd :=
            Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hadvd, by omega⟩, hact⟩
          rw [hramare_neg u hu1 hpat hnsq a haD, zero_mul]
        · rfl
    · simp only [hnsq, and_false, ↓reduceIte, Finset.sum_const_zero]
  have hswap_outer :
      ∑ m ∈ I_M, ∑ n ∈ I_N,
        (if patBlock ε H J (H - m * n) ∧ noActiveSq (H - m * n) then
          (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n) else 0) =
      ∑ t ∈ Y_set, ∑ m ∈ I_M, ∑ n ∈ I_N,
        ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
          if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
              (ArithmeticFunction.moebius m : ℝ) * b n) else 0 := by
    have h1 : ∀ m ∈ I_M,
        ∑ n ∈ I_N, (if patBlock ε H J (H - m * n) ∧ noActiveSq (H - m * n) then
            (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n) else 0) =
          ∑ t ∈ Y_set, ∑ n ∈ I_N,
            ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
              if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
                f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
                  (ArithmeticFunction.moebius m : ℝ) * b n) else 0 := fun m hm => by
      rw [Finset.sum_congr rfl fun n hn => hpointwise m hm n hn, Finset.sum_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  rw [hswap_outer]
  have hper_t : ∀ t ∈ Y_set,
      |∑ m ∈ I_M, ∑ n ∈ I_N,
        ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
          if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) *
              (ArithmeticFunction.moebius m : ℝ) * b n) else 0| ≤
      F_max * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) +
        L ^ C_β * F_max * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) *
          (L + 1) ^ ((2 * k_div) ^ 2 + 2) / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
    intro t ht
    have hdiff := ramare_drop_noActiveSq_err_gk (k_div := k_div) (N₁ := N₁) (ε := ε) (C_β := C_β)
      (F_max := F_max) (Y := 2 ^ t) hkd hH hM2N2 hFmax hexp_ge2
      (Finset.filter_subset (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H) (Finset.Ioc M₁ M₂))
      (Finset.Subset.rfl : Finset.Ioc N₁ N₂ ⊆ Finset.Ioc N₁ N₂) hη_range hb hf_q_abs
      (A_Y := (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd)
    have hclean := ramare_cauchy_schwarz_step_gk (k_div := k_div) (M := M) (N₀ := N₀)
      (A_Q := A_Q) (C_Y := C_Y) (F_max := F_max)
      hkd hH (Nat.one_le_pow t 2 (by decide)) hCY hFmax hMN hM2N2
      (Finset.filter_subset (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ Nat.Coprime m H) (Finset.Ioc M₁ M₂))
      (Finset.Subset.rfl : Finset.Ioc N₁ N₂ ⊆ Finset.Ioc N₁ N₂)
      (Finset.filter_subset isActiveProd (Finset.Icc (2 ^ t) (4 * 2 ^ t)))
      hf_q_abs (hSY t ht)
    dsimp only at hdiff hclean
    have htri := abs_add_le
      ((∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
          if a ∣ (H - m * n) ∧ noActiveSq (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
          else 0) -
       (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
          if a ∣ (H - m * n) then
            f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
          else 0))
      (∑ m ∈ I_M, ∑ n ∈ I_N, ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd,
        if a ∣ (H - m * n) then
          f_q ((H - m * n) / a) * (η ((a : ℝ) / ((2 ^ t : ℕ) : ℝ)) * (ArithmeticFunction.moebius m : ℝ) * b n)
        else 0)
    rw [sub_add_cancel] at htri
    linarith [htri, hdiff, hclean]
  calc
    |∑ t ∈ Y_set, ∑ m ∈ I_M, ∑ n ∈ I_N,
      ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd, _|
        ≤ ∑ t ∈ Y_set, |∑ m ∈ I_M, ∑ n ∈ I_N,
            ∑ a ∈ (Finset.Icc (2 ^ t) (4 * 2 ^ t)).filter isActiveProd, _| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ Y_set, (F_max * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) +
          L ^ C_β * F_max * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) *
            (L + 1) ^ ((2 * k_div) ^ 2 + 2) / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) :=
          Finset.sum_le_sum hper_t
    _ = (Y_set.card : ℝ) * (F_max * Real.sqrt C_Y * (H : ℝ) * (L + 1) ^ (k_div ^ 2) / L ^ (A_Q / 2) +
          L ^ C_β * F_max * ((2 * k_div : ℕ) : ℝ) ^ 2 * (H : ℝ) *
            (L + 1) ^ ((2 * k_div) ^ 2 + 2) / Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]

/- Split the rough factors into dyadic ranges and subdivide each range.
Only boxes crossing the hyperbolic product boundary require a separate count. -/
set_option maxHeartbeats 4000000 in
lemma dyadic_partition_Ioo {W H : ℕ} (hW : 1 ≤ W) (hWH : W ^ 2 < H) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Ioo (W ^ 2) H, f m =
      ∑ s ∈ Finset.Icc (Nat.log 2 (W ^ 2)) (Nat.log 2 H),
        ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)), f m := by
  have hdisj : Set.PairwiseDisjoint
      (Finset.Icc (Nat.log 2 (W ^ 2)) (Nat.log 2 H) : Set ℕ)
      (fun s => Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))) := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rcases Finset.mem_Ioc.mp hm₁ with ⟨h1lo, h1hi⟩
    rcases Finset.mem_Ioc.mp hm₂ with ⟨h2lo, h2hi⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 * 2 ^ s₁ ≤ 2 ^ s₂ := by
        have : s₁ + 1 ≤ s₂ := hlt
        calc
          2 * 2 ^ s₁ = 2 ^ (s₁ + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ s₂ := Nat.pow_le_pow_right (by decide) this
      have : m ≤ 2 * 2 ^ s₁ := le_trans h1hi (min_le_left _ _)
      have : 2 ^ s₂ < m := lt_of_le_of_lt (le_max_left _ _) h2lo
      omega
    · have hpow : 2 * 2 ^ s₂ ≤ 2 ^ s₁ := by
        have : s₂ + 1 ≤ s₁ := hgt
        calc
          2 * 2 ^ s₂ = 2 ^ (s₂ + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ s₁ := Nat.pow_le_pow_right (by decide) this
      have : m ≤ 2 * 2 ^ s₂ := le_trans h2hi (min_le_left _ _)
      have : 2 ^ s₁ < m := lt_of_le_of_lt (le_max_left _ _) h1lo
      omega
  have hunion :
      (Finset.Icc (Nat.log 2 (W ^ 2)) (Nat.log 2 H)).biUnion
        (fun s => Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))) =
      Finset.Ioo (W ^ 2) H := by
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_Ioo]
    constructor
    · rintro ⟨s, _, hlo, hhi⟩
      have h1 : W ^ 2 < m := lt_of_le_of_lt (le_max_right _ _) hlo
      have h2 : m ≤ H - 1 := le_trans hhi (min_le_right _ _)
      omega
    · rintro ⟨hW2m, hmH⟩
      have hW2_pos : 1 ≤ W ^ 2 := by nlinarith
      refine ⟨Nat.log 2 (m - 1), ?_, ?_, ?_⟩
      · exact ⟨Nat.log_mono_right (by omega), Nat.log_mono_right (by omega)⟩
      · have hle : 2 ^ Nat.log 2 (m - 1) ≤ m - 1 := Nat.pow_log_le_self 2 (by omega)
        exact max_lt (by omega) hW2m
      · have hlt : m - 1 < 2 ^ (Nat.log 2 (m - 1) + 1) :=
          Nat.lt_pow_succ_log_self (by decide) (m - 1)
        rw [pow_succ, mul_comm] at hlt
        exact le_min (by omega) (by omega)
  rw [← hunion, Finset.sum_biUnion hdisj]

set_option maxHeartbeats 4000000 in
lemma subbox_partition_Ioc {M lo hi K : ℕ} (hK : 1 ≤ K)
    (hMlo : M ≤ lo) (hlohi : lo ≤ hi) (hhi2M : hi ≤ 2 * M) (f : ℕ → ℝ) :
    let step := M / K + 1
    ∑ m ∈ Finset.Ioc lo hi, f m =
      ∑ i ∈ Finset.range K,
        ∑ m ∈ Finset.Ioc (min hi (lo + i * step)) (min hi (lo + (i + 1) * step)), f m := by
  intro step
  have hstep_pos : 0 < step := Nat.succ_pos _
  have hM_lt : M < K * step := by
    have hdm := Nat.div_add_mod M K
    have hmod : M % K < K := Nat.mod_lt M (by omega)
    have hmul : K * step = K * (M / K) + K := by simp only [step]; ring
    omega
  have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
      (fun i => Finset.Ioc (min hi (lo + i * step)) (min hi (lo + (i + 1) * step))) := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    rcases Finset.mem_Ioc.mp hm₁ with ⟨h1lo, h1hi⟩
    rcases Finset.mem_Ioc.mp hm₂ with ⟨h2lo, h2hi⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : lo + (i₁ + 1) * step ≤ lo + i₂ * step :=
        Nat.add_le_add_left (Nat.mul_le_mul_right step hlt) lo
      have : min hi (lo + (i₁ + 1) * step) ≤ min hi (lo + i₂ * step) :=
        min_le_min_left hi hle
      omega
    · have hle : lo + (i₂ + 1) * step ≤ lo + i₁ * step :=
        Nat.add_le_add_left (Nat.mul_le_mul_right step hgt) lo
      have : min hi (lo + (i₂ + 1) * step) ≤ min hi (lo + i₁ * step) :=
        min_le_min_left hi hle
      omega
  have hunion :
      (Finset.range K).biUnion
        (fun i => Finset.Ioc (min hi (lo + i * step)) (min hi (lo + (i + 1) * step))) =
      Finset.Ioc lo hi := by
    ext m
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨i, _, hlo_m, hhi_m⟩
      have h1 : lo ≤ min hi (lo + i * step) := le_min hlohi (Nat.le_add_right _ _)
      have h2 : m ≤ hi := le_trans hhi_m (min_le_left _ _)
      omega
    · rintro ⟨hlom, hmhi⟩
      let i := (m - lo - 1) / step
      have hi_lt : i < K := by
        apply Nat.div_lt_of_lt_mul
        have : m - lo - 1 < M := by omega
        linarith [hM_lt]
      refine ⟨i, hi_lt, ?_, ?_⟩
      · have h1 : i * step ≤ m - lo - 1 := Nat.div_mul_le_self (m - lo - 1) step
        have h2 : lo + i * step < m := by omega
        exact lt_of_le_of_lt (min_le_right _ _) h2
      · have h1 : m - lo - 1 < (i + 1) * step := by
          have hlt := Nat.lt_div_mul_add (a := m - lo - 1) hstep_pos
          change m - lo - 1 < i * step + step at hlt
          have hmul : i * step + step = (i + 1) * step := by ring
          omega
        exact le_min hmhi (by omega)
  rw [← hunion, Finset.sum_biUnion hdisj]

set_option maxHeartbeats 4000000 in
lemma boundary_box_count_le {X M N₀ M₁ M₂ lo_N hi_N K : ℕ}
    (hK : 1 ≤ K) (hKM : K ≤ M)
    (hMM1 : M ≤ M₁) (hM12 : M₁ ≤ M₂) (hMdiff : M₂ - M₁ ≤ M / K + 1)
    (hNhi : hi_N ≤ 2 * N₀) :
    let step_N := N₀ / K + 1
    let N₁ := fun j : ℕ => min hi_N (lo_N + j * step_N)
    let N₂ := fun j : ℕ => min hi_N (lo_N + (j + 1) * step_N)
    ((Finset.range K).filter (fun j => N₁ j < N₂ j ∧ M₁ * N₁ j < X ∧ X ≤ M₂ * N₂ j)).card ≤ 5 := by
  intro step_N N₁ N₂
  let S := (Finset.range K).filter (fun j => N₁ j < N₂ j ∧ M₁ * N₁ j < X ∧ X ≤ M₂ * N₂ j)
  by_cases hne : S.Nonempty
  · let j₀ := S.min' hne
    have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hne
    have hsub : S ⊆ Finset.Icc j₀ (j₀ + 4) := by
      intro j hj
      have hj₀_le : j₀ ≤ j := Finset.min'_le S j hj
      refine Finset.mem_Icc.mpr ⟨hj₀_le, ?_⟩
      by_contra hgt
      have hgap : 4 ≤ j - j₀ - 1 := by omega
      have h0_cond := (Finset.mem_filter.mp hj₀_mem).2
      have hj_cond := (Finset.mem_filter.mp hj).2
      have hN1_eq : N₁ j = lo_N + j * step_N := by
        have hlt_hi : N₁ j < hi_N := lt_of_lt_of_le hj_cond.1 (min_le_left _ _)
        exact min_eq_right (by
          by_contra h
          have : hi_N ≤ lo_N + j * step_N := le_of_not_ge h
          have : N₁ j = hi_N := min_eq_left this
          omega)
      have hN2_le : N₂ j₀ ≤ lo_N + (j₀ + 1) * step_N := min_le_right _ _
      have hN2_2N : N₂ j₀ ≤ 2 * N₀ := le_trans (min_le_left _ _) hNhi
      have hstep_gap : N₂ j₀ + (j - j₀ - 1) * step_N ≤ N₁ j := by
        rw [hN1_eq]
        have heq : (j₀ + 1) * step_N + (j - j₀ - 1) * step_N = j * step_N := by
          rw [← add_mul]
          congr 1; omega
        omega
      have hlt_prod : M₁ * N₁ j < M₂ * N₂ j₀ := lt_of_lt_of_le hj_cond.2.1 h0_cond.2.2
      have hM2_split : M₂ * N₂ j₀ = M₁ * N₂ j₀ + (M₂ - M₁) * N₂ j₀ := by
        rw [← add_mul, Nat.add_sub_cancel' hM12]
      have hM1_mul : M₁ * N₂ j₀ + M₁ * ((j - j₀ - 1) * step_N) ≤ M₁ * N₁ j := by
        rw [← mul_add]; exact Nat.mul_le_mul_left M₁ hstep_gap
      have hcore : M₁ * ((j - j₀ - 1) * step_N) < (M₂ - M₁) * N₂ j₀ := by omega
      have hLHS : 4 * M * step_N ≤ M₁ * ((j - j₀ - 1) * step_N) := by
        calc
          4 * M * step_N = M * (4 * step_N) := by ring
          _ ≤ M₁ * ((j - j₀ - 1) * step_N) :=
            Nat.mul_le_mul hMM1 (Nat.mul_le_mul_right step_N hgap)
      have hRHS : (M₂ - M₁) * N₂ j₀ ≤ (M / K + 1) * (2 * N₀) :=
        Nat.mul_le_mul hMdiff hN2_2N
      have hstrict : 4 * M * step_N < (M / K + 1) * (2 * N₀) := lt_of_le_of_lt hLHS (lt_of_lt_of_le hcore hRHS)
      have hmulK : 4 * M * (K * step_N) < ((M / K + 1) * K) * (2 * N₀) := by
        have := Nat.mul_lt_mul_of_pos_left hstrict (by omega : 0 < K)
        have h1 : K * (4 * M * step_N) = 4 * M * (K * step_N) := by ring
        have h2 : K * ((M / K + 1) * (2 * N₀)) = ((M / K + 1) * K) * (2 * N₀) := by ring
        omega
      have hMK : (M / K + 1) * K ≤ 2 * M := by
        have hdm : M / K * K ≤ M := Nat.div_mul_le_self M K
        have : (M / K + 1) * K = M / K * K + K := by ring
        omega
      have hNK : N₀ ≤ K * step_N := by
        have hdm := Nat.div_add_mod N₀ K
        have hmod : N₀ % K < K := Nat.mod_lt N₀ (by omega)
        have : K * step_N = K * (N₀ / K) + K := by simp only [step_N]; ring
        omega
      have hcontra : ((M / K + 1) * K) * (2 * N₀) ≤ 4 * M * (K * step_N) := by
        calc
          ((M / K + 1) * K) * (2 * N₀) ≤ (2 * M) * (2 * (K * step_N)) :=
            Nat.mul_le_mul hMK (Nat.mul_le_mul_left 2 hNK)
          _ = 4 * M * (K * step_N) := by ring
      omega
    calc
      S.card ≤ (Finset.Icc j₀ (j₀ + 4)).card := Finset.card_le_card hsub
      _ = 5 := by rw [Nat.card_Icc]; omega
  · change S.card ≤ 5
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    omega

set_option maxHeartbeats 4000000 in
lemma sum_tauK2_mul_tauK_sq_le (k_div H : ℕ) (hkd : 1 ≤ k_div) (hH : 4 ≤ H) :
    ∑ u ∈ Finset.Ioo 0 H, ((H - u).divisors.card : ℝ) * (tauK k_div u : ℝ) ^ 2 ≤
      (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (k_div ^ 4 + 4) := by
  set L := Real.log (H : ℝ)
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ioo 0 H)
    (fun u => ((H - u).divisors.card : ℝ)) (fun u => (tauK k_div u : ℝ) ^ 2)
  have hF1 : ∑ u ∈ Finset.Ioo 0 H, ((H - u).divisors.card : ℝ) ^ 2 ≤ (H : ℝ) * (L + 1) ^ 4 := by
    have hsub : (Finset.Ioo 0 H).image (fun u => H - u) ⊆ Finset.Icc 1 H := by
      intro v hv
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      rcases Finset.mem_Ioo.mp hu with ⟨hu0, huH⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hinj : Set.InjOn (fun u => H - u) ((Finset.Ioo 0 H) : Set ℕ) := by
      intro a ha b hb hab
      have haH := (Finset.mem_Ioo.mp ha).2
      have hbH := (Finset.mem_Ioo.mp hb).2
      dsimp only at hab; omega
    have htau2 := sum_tauK_sq_le 2 H (by norm_num)
    rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ))] at htau2
    calc ∑ u ∈ Finset.Ioo 0 H, ((H - u).divisors.card : ℝ) ^ 2
        = ∑ v ∈ (Finset.Ioo 0 H).image (fun u => H - u), ((v.divisors.card : ℝ) ^ 2) :=
          (Finset.sum_image (f := fun v : ℕ => (v.divisors.card : ℝ) ^ 2)
            (g := fun u => H - u) (fun a ha b hb hab => hinj ha hb hab)).symm
      _ ≤ ∑ v ∈ Finset.Icc 1 H, ((v.divisors.card : ℝ) ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ v ∈ Finset.Icc 1 H, (tauK 2 v : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun v _ => by rw [tauK_two]
      _ ≤ (H : ℝ) * (L + 1) ^ (2 ^ 2 - 1) := htau2
      _ ≤ (H : ℝ) * (L + 1) ^ 4 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by decide)) (by positivity)
  have hF2 : ∑ u ∈ Finset.Ioo 0 H, ((tauK k_div u : ℝ) ^ 2) ^ 2 ≤ (H : ℝ) * (L + 1) ^ (k_div ^ 4) := by
    have hsub : Finset.Ioo 0 H ⊆ Finset.Icc 1 H := fun u hu => by
      rcases Finset.mem_Ioo.mp hu with ⟨hu0, huH⟩
      exact Finset.mem_Icc.mpr ⟨by omega, huH.le⟩
    have htau4 := sum_tauK_le (k_div ^ 4) H (one_le_pow₀ hkd)
    rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ))] at htau4
    calc ∑ u ∈ Finset.Ioo 0 H, ((tauK k_div u : ℝ) ^ 2) ^ 2
        ≤ ∑ u ∈ Finset.Icc 1 H, ((tauK k_div u : ℝ) ^ 2) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ u ∈ Finset.Icc 1 H, (tauK (k_div ^ 4) u : ℝ) := by
          refine Finset.sum_le_sum fun u hu => ?_
          have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
          have hpow : ((tauK k_div u : ℝ) ^ 2) ^ 2 = (tauK k_div u : ℝ) ^ 4 := by ring
          rw [hpow]
          exact_mod_cast tauK_pow_le k_div 4 u hu1
      _ ≤ (H : ℝ) * (L + 1) ^ (k_div ^ 4 - 1) := htau4
      _ ≤ (H : ℝ) * (L + 1) ^ (k_div ^ 4) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)) (by positivity)
  have hsq : (∑ u ∈ Finset.Ioo 0 H, ((H - u).divisors.card : ℝ) * (tauK k_div u : ℝ) ^ 2) ^ 2 ≤
      ((H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4)) ^ 2 := by
    have hprod : (∑ u ∈ Finset.Ioo 0 H, ((H - u).divisors.card : ℝ) ^ 2) *
          (∑ u ∈ Finset.Ioo 0 H, ((tauK k_div u : ℝ) ^ 2) ^ 2) ≤
        ((H : ℝ) * (L + 1) ^ 4) * ((H : ℝ) * (L + 1) ^ (k_div ^ 4)) :=
      mul_le_mul hF1 hF2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hpow_le : (L + 1) ^ (k_div ^ 4 + 4) ≤ ((L + 1) ^ (k_div ^ 4 + 4)) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ (L + 1) ^ (k_div ^ 4 + 4) := one_le_pow₀ (by linarith)
      nlinarith
    have hmid : ((H : ℝ) * (L + 1) ^ 4) * ((H : ℝ) * (L + 1) ^ (k_div ^ 4)) =
        (H : ℝ) ^ 2 * (L + 1) ^ (k_div ^ 4 + 4) := by
      rw [pow_add]; ring
    have hrhs : ((H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4)) ^ 2 =
        (H : ℝ) ^ 2 * ((L + 1) ^ (k_div ^ 4 + 4)) ^ 2 := by ring
    rw [hrhs]
    calc (∑ u ∈ Finset.Ioo 0 H, ((H - u).divisors.card : ℝ) * (tauK k_div u : ℝ) ^ 2) ^ 2
        ≤ (∑ u ∈ Finset.Ioo 0 H, ((H - u).divisors.card : ℝ) ^ 2) *
            (∑ u ∈ Finset.Ioo 0 H, ((tauK k_div u : ℝ) ^ 2) ^ 2) := hCS
      _ ≤ (H : ℝ) ^ 2 * (L + 1) ^ (k_div ^ 4 + 4) := hprod.trans_eq hmid
      _ ≤ (H : ℝ) ^ 2 * ((L + 1) ^ (k_div ^ 4 + 4)) ^ 2 :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
  exact le_of_sq_le_sq hsq (by positivity)

open Classical in
set_option maxHeartbeats 4000000 in
lemma sum_pairs_tauK_le_sqrt_card {k_div H : ℕ} (hkd : 1 ≤ k_div) (hH : 4 ≤ H)
    (S : Finset (ℕ × ℕ)) (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 < H) :
    ∑ p ∈ S, (tauK k_div (H - p.1 * p.2) : ℝ) ≤
      Real.sqrt (S.card : ℝ) * Real.sqrt (H : ℝ) * (Real.log (H : ℝ) + 1) ^ (k_div ^ 4 + 4) := by
  classical
  set L := Real.log (H : ℝ)
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ))
    (fun p => (tauK k_div (H - p.1 * p.2) : ℝ))
  have hF1 : ∑ _p ∈ S, (1 : ℝ) ^ 2 = (S.card : ℝ) := by simp
  have hF2 : ∑ p ∈ S, (tauK k_div (H - p.1 * p.2) : ℝ) ^ 2 ≤ (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4) := by
    have hmaps : ∀ p ∈ S, H - p.1 * p.2 ∈ Finset.Ioo 0 H := by
      intro p hp
      rcases hS p hp with ⟨hp1, hp2, hlt⟩
      have hpos : 0 < p.1 * p.2 := Nat.mul_pos (by omega) (by omega)
      exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine le_trans (Finset.sum_le_sum fun u hu => ?_) (sum_tauK2_mul_tauK_sq_le k_div H hkd hH)
    rcases Finset.mem_Ioo.mp hu with ⟨hu0, huH⟩
    have hfib : ∑ p ∈ S.filter (fun p => H - p.1 * p.2 = u), (tauK k_div (H - p.1 * p.2) : ℝ) ^ 2 =
        ((S.filter (fun p => H - p.1 * p.2 = u)).card : ℝ) * (tauK k_div u : ℝ) ^ 2 := by
      rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hfib]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hcard : (S.filter (fun p => H - p.1 * p.2 = u)).card ≤ (H - u).divisors.card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      · have hpS := (Finset.mem_filter.mp hp).1
        have hlt := (hS p hpS).2.2
        have hsub := (Finset.mem_filter.mp hp).2
        have hprod : p.1 * p.2 = H - u := by omega
        exact Nat.mem_divisors.mpr ⟨⟨p.2, hprod.symm⟩, by omega⟩
      · have hp1S := (Finset.mem_filter.mp hp₁).1
        have hp2S := (Finset.mem_filter.mp hp₂).1
        have hlt1 := (hS p₁ hp1S).2.2
        have hlt2 := (hS p₂ hp2S).2.2
        have hp1_pos : 0 < p₁.1 := by have := (hS p₁ hp1S).1; omega
        have hsub1 := (Finset.mem_filter.mp hp₁).2
        have hsub2 := (Finset.mem_filter.mp hp₂).2
        have hprod1 : p₁.1 * p₁.2 = H - u := by omega
        have hprod2 : p₂.1 * p₂.2 = H - u := by omega
        exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [hprod1, ← hprod2, heq]))
    exact_mod_cast hcard
  have hsq : (∑ p ∈ S, (tauK k_div (H - p.1 * p.2) : ℝ)) ^ 2 ≤
      (Real.sqrt (S.card : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4)) ^ 2 := by
    have hpow_le : (L + 1) ^ (k_div ^ 4 + 4) ≤ ((L + 1) ^ (k_div ^ 4 + 4)) ^ 2 := by
      have hge1 : (1 : ℝ) ≤ (L + 1) ^ (k_div ^ 4 + 4) := one_le_pow₀ (by linarith)
      nlinarith
    have hCS' : (∑ p ∈ S, (tauK k_div (H - p.1 * p.2) : ℝ)) ^ 2 ≤
        (S.card : ℝ) * ∑ p ∈ S, (tauK k_div (H - p.1 * p.2) : ℝ) ^ 2 := by
      simpa [hF1] using hCS
    have hrhs : (Real.sqrt (S.card : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4)) ^ 2 =
        (S.card : ℝ) * ((H : ℝ) * ((L + 1) ^ (k_div ^ 4 + 4)) ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    rw [hrhs]
    calc (∑ p ∈ S, (tauK k_div (H - p.1 * p.2) : ℝ)) ^ 2
        ≤ (S.card : ℝ) * ∑ p ∈ S, (tauK k_div (H - p.1 * p.2) : ℝ) ^ 2 := hCS'
      _ ≤ (S.card : ℝ) * ((H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4)) :=
          mul_le_mul_of_nonneg_left hF2 (Nat.cast_nonneg _)
      _ ≤ (S.card : ℝ) * ((H : ℝ) * ((L + 1) ^ (k_div ^ 4 + 4)) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  exact le_of_sq_le_sq hsq (by positivity)

open Classical in
set_option maxHeartbeats 4000000 in
lemma coprime_H_rough_strip_tail_gen {k_div H X U : ℕ} (hkd : 1 ≤ k_div) (hH : 4 ≤ H)
    (hXH : X ≤ H) {C_β : ℝ} (b : ℕ → ℝ) (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β)
    (P : ℕ → Prop) (f_u : ℕ → ℝ) (hf_u : ∀ u, |f_u u| ≤ (tauK k_div u : ℝ)) :
    let L := Real.log (H : ℝ)
    let z := Real.exp (L ^ ((3 : ℝ) / 4))
    |∑ m ∈ (Finset.Ioo U H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H),
      ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < X ∧ P (H - m * r)),
        (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)| ≤
      2 * L ^ C_β * (H : ℝ) * L * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt z := by
  classical
  intro L z
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : (0 : ℝ) < L := by linarith
  have hzpos : (0 : ℝ) < z := Real.exp_pos _
  set M_bad := (Finset.Ioo U H).filter (fun m => (m = 1 ∨ z < (m.minFac : ℝ)) ∧ ¬ Nat.Coprime m H)
  set Pairs := (M_bad ×ˢ Finset.Ioo U H).filter (fun p => p.1 * p.2 < X)
  have htri :
      |∑ m ∈ M_bad, ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < X ∧ P (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)| ≤
      L ^ C_β * ∑ p ∈ Pairs, (tauK k_div (H - p.1 * p.2) : ℝ) := by
    calc |∑ m ∈ M_bad, ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < X ∧ P (H - m * r)), _|
        ≤ ∑ m ∈ M_bad, ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < X ∧ P (H - m * r)),
            |(ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ m ∈ M_bad, ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < X),
            L ^ C_β * (tauK k_div (H - m * r) : ℝ) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hsub : (Finset.Ioo U H).filter (fun r => m * r < X ∧ P (H - m * r)) ⊆
              (Finset.Ioo U H).filter (fun r => m * r < X) := fun r hr => by
            rcases Finset.mem_filter.mp hr with ⟨hrI, hmr, _⟩
            exact Finset.mem_filter.mpr ⟨hrI, hmr⟩
          refine le_trans (Finset.sum_le_sum fun r _ => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
          rw [abs_mul, abs_mul]
          have h12 : |(ArithmeticFunction.moebius m : ℝ)| * |b r| ≤ 1 * L ^ C_β :=
            mul_le_mul (abs_moebius_real_le_one m) (hb r) (abs_nonneg _) zero_le_one
          calc |(ArithmeticFunction.moebius m : ℝ)| * |b r| * |f_u (H - m * r)|
              ≤ (1 * L ^ C_β) * (tauK k_div (H - m * r) : ℝ) :=
                mul_le_mul h12 (hf_u _) (abs_nonneg _) (by positivity)
            _ = L ^ C_β * (tauK k_div (H - m * r) : ℝ) := by ring
      _ = L ^ C_β * ∑ p ∈ Pairs, (tauK k_div (H - p.1 * p.2) : ℝ) := by
          rw [Finset.mul_sum]
          simp only [Pairs, Finset.sum_filter, Finset.sum_product]
  set PH := H.primeFactors.filter (fun p : ℕ => z < (p : ℝ))
  have hPH_card : (PH.card : ℝ) ≤ L ^ ((1 : ℝ) / 4) := by
    have hprod_dvd : ∏ p ∈ PH, p ∣ H :=
      Finset.prod_primes_dvd H (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).prime)
        (fun p hp => Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    have hprod_le : (∏ p ∈ PH, (p : ℝ)) ≤ (H : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (by omega) hprod_dvd
    have hz_pow : z ^ PH.card ≤ ∏ p ∈ PH, (p : ℝ) := by
      rw [← Finset.prod_const]
      exact prod_le_prod_nonneg (fun _ _ => hzpos.le) (fun p hp => (Finset.mem_filter.mp hp).2.le)
    have hlog : (PH.card : ℝ) * Real.log z ≤ L := by
      have := Real.log_le_log (pow_pos hzpos _) (le_trans hz_pow hprod_le)
      rwa [Real.log_pow] at this
    rw [show Real.log z = L ^ ((3 : ℝ) / 4) from Real.log_exp _] at hlog
    have hL34pos : 0 < L ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hLpos _
    rw [← le_div_iff₀ hL34pos] at hlog
    have hdiv : L / L ^ ((3 : ℝ) / 4) = L ^ ((1 : ℝ) / 4) := by
      rw [div_eq_iff hL34pos.ne', ← Real.rpow_add hLpos]; norm_num
    exact hlog.trans_eq hdiv
  have hcover : M_bad ⊆ PH.biUnion (fun p => (Finset.Icc 1 H).filter (fun m => p ∣ m)) := by
    intro m hm
    rcases Finset.mem_filter.mp hm with ⟨hmI, hmR, hncop⟩
    rcases Finset.mem_Ioo.mp hmI with ⟨hmU, hmH⟩
    rw [Nat.coprime_iff_gcd_eq_one] at hncop
    set p := (Nat.gcd m H).minFac
    have hp : p.Prime := Nat.minFac_prime hncop
    have hpm : p ∣ m := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hpH : p ∣ H := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hpz : z < (p : ℝ) := by
      rcases hmR with rfl | hgt
      · exact absurd hpm hp.not_dvd_one
      · exact lt_of_lt_of_le hgt (by exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hpm)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpH, by omega⟩, hpz⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hmH.le⟩, hpm⟩⟩
  have hper_p : ∀ p ∈ PH,
      ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
        ∑ _r ∈ (Finset.Icc 1 H).filter (fun r => m * r ≤ H), (1 : ℝ) ≤
        (H : ℝ) * (L + 1) / z := by
    intro p hp
    have hpz : z < (p : ℝ) := (Finset.mem_filter.mp hp).2
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hbij :
        ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
          (((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card : ℝ) ≤
        ∑ m' ∈ Finset.Icc 1 H, (H : ℝ) / ((p : ℝ) * (m' : ℝ)) := by
      have hsub : ((Finset.Icc 1 H).filter (fun m => p ∣ m)).image (· / p) ⊆ Finset.Icc 1 H := by
        intro m' hm'
        rcases Finset.mem_image.mp hm' with ⟨m, hm, rfl⟩
        rcases Finset.mem_filter.mp hm with ⟨hmI, hpm⟩
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hmI).1; omega) hpm) hprime.pos,
          le_trans (Nat.div_le_self m p) (Finset.mem_Icc.mp hmI).2⟩
      have hinj : Set.InjOn (· / p) (((Finset.Icc 1 H).filter (fun m => p ∣ m)) : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        calc a = p * (a / p) := (Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2).symm
          _ = p * (b / p) := by rw [hab]
          _ = b := Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2
      have hterm : ∀ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
          (((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card : ℝ) ≤
            (H : ℝ) / ((p : ℝ) * ((m / p : ℕ) : ℝ)) := by
        intro m hm
        have hpm := (Finset.mem_filter.mp hm).2
        have hmpos : 0 < m := by have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1; omega
        have hsubR : (Finset.Icc 1 H).filter (fun r => m * r ≤ H) ⊆ Finset.Icc 1 (H / m) := by
          intro r hr
          rcases Finset.mem_filter.mp hr with ⟨hrI, hmr⟩
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hrI).1, (Nat.le_div_iff_mul_le hmpos).mpr (by rwa [mul_comm])⟩
        have hcard : ((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card ≤ H / m := by
          calc ((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card
              ≤ (Finset.Icc 1 (H / m)).card := Finset.card_le_card hsubR
            _ = H / m := by simp
        have hmeq : (p : ℝ) * ((m / p : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hpm
        rw [hmeq]
        exact le_trans (by exact_mod_cast hcard) Nat.cast_div_le
      calc
        ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
            (((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card : ℝ)
            ≤ ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
                (H : ℝ) / ((p : ℝ) * ((m / p : ℕ) : ℝ)) := Finset.sum_le_sum hterm
        _ = ∑ m' ∈ ((Finset.Icc 1 H).filter (fun m => p ∣ m)).image (· / p),
              (H : ℝ) / ((p : ℝ) * (m' : ℝ)) :=
              (Finset.sum_image (f := fun m' : ℕ => (H : ℝ) / ((p : ℝ) * (m' : ℝ)))
                (g := (· / p)) (fun a ha b hb hab => hinj ha hb hab)).symm
        _ ≤ ∑ m' ∈ Finset.Icc 1 H, (H : ℝ) / ((p : ℝ) * (m' : ℝ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hharm := harmonic_le_log_add_one H
    rw [max_eq_left (by exact_mod_cast (by omega : 1 ≤ H) : (1 : ℝ) ≤ (H : ℝ))] at hharm
    have hsum_eq : ∑ m' ∈ Finset.Icc 1 H, (H : ℝ) / ((p : ℝ) * (m' : ℝ)) =
        ((H : ℝ) / (p : ℝ)) * ∑ m' ∈ Finset.Icc 1 H, (1 : ℝ) / (m' : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m' _ => by ring
    calc
      ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
          ∑ _r ∈ (Finset.Icc 1 H).filter (fun r => m * r ≤ H), (1 : ℝ)
          = ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
              (((Finset.Icc 1 H).filter (fun r => m * r ≤ H)).card : ℝ) := by simp
      _ ≤ ∑ m' ∈ Finset.Icc 1 H, (H : ℝ) / ((p : ℝ) * (m' : ℝ)) := hbij
      _ = ((H : ℝ) / (p : ℝ)) * ∑ m' ∈ Finset.Icc 1 H, (1 : ℝ) / (m' : ℝ) := hsum_eq
      _ ≤ ((H : ℝ) / z) * (L + 1) :=
            mul_le_mul (div_le_div_of_nonneg_left hHpos.le hzpos hpz.le) hharm
              (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (H : ℝ) * (L + 1) / z := by ring
  have hcard : (Pairs.card : ℝ) ≤ 2 * (H : ℝ) * L ^ 2 / z := by
    have h1 : (Pairs.card : ℝ) = ∑ m ∈ M_bad, ∑ _r ∈ (Finset.Ioo U H).filter (fun r => m * r < X), (1 : ℝ) := by
      have hnat : Pairs.card = ∑ p ∈ Pairs, (1 : ℕ) := by simp
      rw [hnat, Nat.cast_sum]
      simp only [Nat.cast_one, Pairs, Finset.sum_filter, Finset.sum_product]
    have h2 : (Pairs.card : ℝ) ≤ (PH.card : ℝ) * ((H : ℝ) * (L + 1) / z) := by
      rw [h1]
      calc ∑ m ∈ M_bad, ∑ _r ∈ (Finset.Ioo U H).filter (fun r => m * r < X), (1 : ℝ)
          ≤ ∑ m ∈ M_bad, ∑ _r ∈ (Finset.Icc 1 H).filter (fun r => m * r ≤ H), (1 : ℝ) := by
            refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => zero_le_one
            intro r hr; rcases Finset.mem_filter.mp hr with ⟨hrI, hmr⟩
            rcases Finset.mem_Ioo.mp hrI with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h2.le⟩, by omega⟩
        _ ≤ ∑ m ∈ PH.biUnion (fun p => (Finset.Icc 1 H).filter (fun m => p ∣ m)),
              ∑ _r ∈ (Finset.Icc 1 H).filter (fun r => m * r ≤ H), (1 : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => Finset.sum_nonneg fun _ _ => zero_le_one
        _ ≤ ∑ p ∈ PH, ∑ m ∈ (Finset.Icc 1 H).filter (fun m => p ∣ m),
              ∑ _r ∈ (Finset.Icc 1 H).filter (fun r => m * r ≤ H), (1 : ℝ) :=
            sum_biUnion_le_nonneg PH _ _ fun _ => Finset.sum_nonneg fun _ _ => zero_le_one
        _ ≤ ∑ _p ∈ PH, ((H : ℝ) * (L + 1) / z) := Finset.sum_le_sum hper_p
        _ = (PH.card : ℝ) * ((H : ℝ) * (L + 1) / z) := by simp
    have hL14 : L ^ ((1 : ℝ) / 4) ≤ L := by
      simpa using Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num : (1 : ℝ) / 4 ≤ 1)
    have hL2 : L ^ ((1 : ℝ) / 4) * (L + 1) ≤ 2 * L ^ 2 := by
      have : L + 1 ≤ 2 * L := by linarith
      have hmul := mul_le_mul hL14 this (by linarith) hLpos.le
      linarith [show L * (2 * L) = 2 * L ^ 2 by ring]
    calc (Pairs.card : ℝ)
        ≤ (PH.card : ℝ) * ((H : ℝ) * (L + 1) / z) := h2
      _ ≤ L ^ ((1 : ℝ) / 4) * ((H : ℝ) * (L + 1) / z) := by gcongr
      _ = (H : ℝ) * (L ^ ((1 : ℝ) / 4) * (L + 1)) / z := by ring
      _ ≤ (H : ℝ) * (2 * L ^ 2) / z := by gcongr
      _ = 2 * (H : ℝ) * L ^ 2 / z := by ring
  have hPairs_ok : ∀ p ∈ Pairs, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 < H := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpP, hlt⟩
    rcases Finset.mem_product.mp hpP with ⟨hm, hr⟩
    have hm1 : 1 ≤ p.1 := by have := (Finset.mem_Ioo.mp (Finset.mem_filter.mp hm).1).1; omega
    have hr1 : 1 ≤ p.2 := by have := (Finset.mem_Ioo.mp hr).1; omega
    exact ⟨hm1, hr1, lt_of_lt_of_le hlt hXH⟩
  have hsum := sum_pairs_tauK_le_sqrt_card hkd hH Pairs hPairs_ok
  have hsqrt_card : Real.sqrt (Pairs.card : ℝ) * Real.sqrt (H : ℝ) ≤ 2 * (H : ℝ) * L / Real.sqrt z := by
    have hsq1 : Real.sqrt (Pairs.card : ℝ) ≤ Real.sqrt (2 * (H : ℝ) * L ^ 2 / z) :=
      Real.sqrt_le_sqrt hcard
    have h2 : Real.sqrt (2 * (H : ℝ) * L ^ 2 / z) * Real.sqrt (H : ℝ) =
        Real.sqrt 2 * (H : ℝ) * L / Real.sqrt z := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.sqrt_sq hLpos.le, div_mul_eq_mul_div]
      have hHsq : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hHpos.le
      calc Real.sqrt 2 * Real.sqrt (H : ℝ) * L * Real.sqrt (H : ℝ) / Real.sqrt z
          = Real.sqrt 2 * (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ)) * L / Real.sqrt z := by ring
        _ = Real.sqrt 2 * (H : ℝ) * L / Real.sqrt z := by rw [hHsq]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      have : (Real.sqrt 2) ^ 2 ≤ (2 : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact le_of_sq_le_sq this (by norm_num)
    calc Real.sqrt (Pairs.card : ℝ) * Real.sqrt (H : ℝ)
        ≤ Real.sqrt (2 * (H : ℝ) * L ^ 2 / z) * Real.sqrt (H : ℝ) :=
          mul_le_mul_of_nonneg_right hsq1 (Real.sqrt_nonneg _)
      _ = Real.sqrt 2 * (H : ℝ) * L / Real.sqrt z := h2
      _ ≤ 2 * (H : ℝ) * L / Real.sqrt z := by gcongr
  calc |∑ m ∈ M_bad, ∑ r ∈ (Finset.Ioo U H).filter (fun r => m * r < X ∧ P (H - m * r)), _|
      ≤ L ^ C_β * ∑ p ∈ Pairs, (tauK k_div (H - p.1 * p.2) : ℝ) := htri
    _ ≤ L ^ C_β * (Real.sqrt (Pairs.card : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ L ^ C_β * ((2 * (H : ℝ) * L / Real.sqrt z) * (L + 1) ^ (k_div ^ 4 + 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_card (by positivity)) (by positivity)
    _ = 2 * L ^ C_β * (H : ℝ) * L * (L + 1) ^ (k_div ^ 4 + 4) / Real.sqrt z := by ring

/- A divisor moment bound converts the sparsity of multiples of active
prime squares into an error estimate for the weighted sum. -/
open Classical in
set_option maxHeartbeats 4000000 in
lemma typeII_step2_active_sq_err_gen {k_div H X W : ℕ} {ε C_β : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (hXH : X ≤ H)
    (hexp_ge2 : (2 : ℝ) ≤ Real.exp ((Real.log (H : ℝ)) ^ (ε / 8)))
    {P_m : ℕ → Prop} {P_pat : ℕ → Prop} {b f_u : ℕ → ℝ}
    (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β) (hf_u : ∀ u, |f_u u| ≤ (tauK k_div u : ℝ)) :
    let L := Real.log (H : ℝ)
    let noActiveSq : ℕ → Prop := fun u =>
      ∀ p : ℕ, p.Prime → Real.exp (L ^ (ε / 8)) < (p : ℝ) → ¬ p ^ 2 ∣ u
    |(∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)) -
      (∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r) ∧ noActiveSq (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r))| ≤
      L ^ C_β * (k_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (k_div ^ 2 + 2) /
        Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by
  classical
  intro L noActiveSq
  have hLpos : 0 < L := lt_trans zero_lt_one (one_lt_log_of_four_le hH)
  have hdiff_eq :
      (∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)) -
      (∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r) ∧ noActiveSq (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)) =
      ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r) ∧ ¬ noActiveSq (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsp := Finset.sum_filter_add_sum_filter_not
      ((Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r)))
      (fun r => noActiveSq (H - m * r))
      (fun r => (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r))
    have h1 : ((Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r))).filter
          (fun r => noActiveSq (H - m * r)) =
        (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r) ∧ noActiveSq (H - m * r)) := by
      ext r; simp [and_assoc]
    have h2 : ((Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r))).filter
          (fun r => ¬ noActiveSq (H - m * r)) =
        (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r) ∧ ¬ noActiveSq (H - m * r)) := by
      ext r; simp [and_assoc]
    rw [h1, h2] at hsp
    linarith
  rw [hdiff_eq]
  let E := (Finset.Ioo 0 H).filter (fun u => ∃ p : ℕ, p.Prime ∧ Real.exp (L ^ (ε / 8)) < (p : ℝ) ∧ p ^ 2 ∣ u)
  let Pairs := ((Finset.Ioo (W ^ 2) H) ×ˢ (Finset.Ioo (W ^ 2) H)).filter
    (fun p => p.1 * p.2 < H ∧ ¬ noActiveSq (H - p.1 * p.2))
  have htri : |∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
        ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r) ∧ ¬ noActiveSq (H - m * r)),
          (ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)| ≤
      L ^ C_β * ∑ p ∈ Pairs, (tauK k_div (H - p.1 * p.2) : ℝ) := by
    calc |∑ m ∈ _, ∑ r ∈ _, _|
        ≤ ∑ m ∈ (Finset.Ioo (W ^ 2) H).filter P_m,
            ∑ r ∈ (Finset.Ioo (W ^ 2) H).filter (fun r => m * r < X ∧ P_pat (H - m * r) ∧ ¬ noActiveSq (H - m * r)),
              |(ArithmeticFunction.moebius m : ℝ) * b r * f_u (H - m * r)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ m ∈ Finset.Ioo (W ^ 2) H,
            ∑ r ∈ Finset.Ioo (W ^ 2) H,
              if m * r < H ∧ ¬ noActiveSq (H - m * r) then L ^ C_β * (tauK k_div (H - m * r) : ℝ) else 0 := by
          refine le_trans (Finset.sum_le_sum fun m _ => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          refine le_trans (Finset.sum_le_sum fun r hr => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by split_ifs <;> positivity)
          rcases Finset.mem_filter.mp hr with ⟨_, hmrX, _, hnsq⟩
          have hcond : m * r < H ∧ ¬ noActiveSq (H - m * r) := ⟨lt_of_lt_of_le hmrX hXH, hnsq⟩
          simp only [hcond, abs_mul]
          have h12 : |(ArithmeticFunction.moebius m : ℝ)| * |b r| ≤ 1 * L ^ C_β :=
            mul_le_mul (abs_moebius_real_le_one m) (hb r) (abs_nonneg _) zero_le_one
          calc |(ArithmeticFunction.moebius m : ℝ)| * |b r| * |f_u (H - m * r)|
              ≤ (1 * L ^ C_β) * (tauK k_div (H - m * r) : ℝ) :=
                mul_le_mul h12 (hf_u _) (abs_nonneg _) (by positivity)
            _ = L ^ C_β * (tauK k_div (H - m * r) : ℝ) := by ring
      _ = L ^ C_β * ∑ p ∈ Pairs, (tauK k_div (H - p.1 * p.2) : ℝ) := by
          rw [← Finset.sum_product', ← Finset.sum_filter, Finset.mul_sum]
  have hPairs_le : ∑ p ∈ Pairs, (tauK k_div (H - p.1 * p.2) : ℝ) ≤
      ∑ u ∈ E, (tauK k_div u : ℝ) * ((H - u).divisors.card : ℝ) := by
    have hmaps : ∀ p ∈ Pairs, H - p.1 * p.2 ∈ E := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hpI, hmr, hnsq⟩
      rcases Finset.mem_product.mp hpI with ⟨hm, hr⟩
      have hm1 : 1 ≤ p.1 := by have := (Finset.mem_Ioo.mp hm).1; omega
      have hr1 : 1 ≤ p.2 := by have := (Finset.mem_Ioo.mp hr).1; omega
      have hmr1 : 1 ≤ p.1 * p.2 := Nat.mul_pos (by omega) (by omega)
      simp only [noActiveSq, not_forall, not_not] at hnsq
      rcases hnsq with ⟨q, hqprime, hqgt, hqdvd⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, ⟨q, hqprime, hqgt, hqdvd⟩⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun u hu => ?_
    rcases Finset.mem_Ioo.mp (Finset.mem_filter.mp hu).1 with ⟨hu0, huH⟩
    have hfib : ∑ p ∈ Pairs.filter (fun p => H - p.1 * p.2 = u), (tauK k_div (H - p.1 * p.2) : ℝ) =
        ((Pairs.filter (fun p => H - p.1 * p.2 = u)).card : ℝ) * (tauK k_div u : ℝ) := by
      rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2],
        Finset.sum_const, nsmul_eq_mul]
    rw [hfib, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hcard : (Pairs.filter (fun p => H - p.1 * p.2 = u)).card ≤ (H - u).divisors.card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
      · have hmr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
        have hsub := (Finset.mem_filter.mp hp).2
        have hprod : p.1 * p.2 = H - u := by omega
        exact Nat.mem_divisors.mpr ⟨⟨p.2, hprod.symm⟩, by omega⟩
      · have hmr1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).2.1
        have hmr2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp₂).1).2.1
        have hsub1 := (Finset.mem_filter.mp hp₁).2
        have hsub2 := (Finset.mem_filter.mp hp₂).2
        have hprod1 : p₁.1 * p₁.2 = H - u := by omega
        have hprod2 : p₂.1 * p₂.2 = H - u := by omega
        have hp1_pos : 0 < p₁.1 := by
          rcases Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1 with ⟨hm, _⟩
          have := (Finset.mem_Ioo.mp hm).1; omega
        exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [hprod1, ← hprod2, heq]))
    exact_mod_cast hcard
  have hact := active_prime_square_tail_gk (m_div := k_div) hkd hH hexp_ge2
  calc |∑ m ∈ _, ∑ r ∈ _, _|
      ≤ L ^ C_β * ∑ p ∈ Pairs, (tauK k_div (H - p.1 * p.2) : ℝ) := htri
    _ ≤ L ^ C_β * ((k_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (k_div ^ 2 + 2) /
          Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_trans hPairs_le hact) (by positivity)
    _ = L ^ C_β * (k_div : ℝ) ^ 2 * (H : ℝ) * (L + 1) ^ (k_div ^ 2 + 2) /
          Real.sqrt (⌊Real.exp (L ^ (ε / 8))⌋₊ : ℝ) := by ring

open Classical in
set_option maxHeartbeats 4000000 in
lemma small_dyadic_boxes_bound_gen {k_div H X W K_sub : ℕ} {C_β : ℝ}
    (hkd : 1 ≤ k_div) (hH : 4 ≤ H) (hXH : X ≤ H) (hW : 1 ≤ W) (hWH : W ^ 2 < H) (hK : 1 ≤ K_sub)
    {P_m : ℕ → Prop} {P_mn : ℕ → ℕ → Prop} {b f_u : ℕ → ℝ}
    (hb : ∀ r, |b r| ≤ (Real.log (H : ℝ)) ^ C_β) (hf_u : ∀ u, |f_u u| ≤ (tauK k_div u : ℝ)) :
    let L := Real.log (H : ℝ)
    let S_dyad := Finset.Icc (Nat.log 2 (W ^ 2)) (Nat.log 2 H)
    ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
      (if 4 * 2 ^ s * 2 ^ t * K_sub ≤ H then
        |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
          ∑ n ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
              (fun n => m * n < X ∧ P_mn m n),
            (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n)|
      else 0) ≤
      L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 6) / Real.sqrt (K_sub : ℝ) := by
  classical
  intro L S_dyad
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hL1 : (1 : ℝ) < L := one_lt_log_of_four_le hH
  have hLpos : 0 < L := by linarith
  have hKpos : (0 : ℝ) < (K_sub : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hK
  have hterm : ∀ s ∈ S_dyad, ∀ t ∈ S_dyad,
      (if 4 * 2 ^ s * 2 ^ t * K_sub ≤ H then
        |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
          ∑ n ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
              (fun n => m * n < X ∧ P_mn m n),
            (ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n)|
      else 0) ≤
      ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
        ∑ n ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)),
          if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0 := by
    intro s _ t _
    split_ifs with hsmall
    · calc
        |∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
          ∑ n ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
              (fun n => m * n < X ∧ P_mn m n), _|
            ≤ ∑ m ∈ (Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1))).filter P_m,
                ∑ n ∈ (Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1))).filter
                    (fun n => m * n < X ∧ P_mn m n),
                  |(ArithmeticFunction.moebius m : ℝ) * b n * f_u (H - m * n)| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
              ∑ n ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)),
                if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0 := by
              refine le_trans (Finset.sum_le_sum fun m hm => ?_)
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
              have hm_le : m ≤ 2 * 2 ^ s := le_trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hm).1).2 (min_le_left _ _)
              refine le_trans (Finset.sum_le_sum fun n hn => ?_)
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ => by split_ifs <;> positivity)
              have hn_le : n ≤ 2 * 2 ^ t := le_trans (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).2 (min_le_left _ _)
              have hmnX : m * n < X := (Finset.mem_filter.mp hn).2.1
              have hmnH : m * n < H := lt_of_lt_of_le hmnX hXH
              have hmn_le : m * n ≤ H / K_sub := by
                apply (Nat.le_div_iff_mul_le (by omega : 0 < K_sub)).mpr
                have h1 : m * n ≤ (2 * 2 ^ s) * (2 * 2 ^ t) := Nat.mul_le_mul hm_le hn_le
                have h2 : (2 * 2 ^ s) * (2 * 2 ^ t) * K_sub = 4 * 2 ^ s * 2 ^ t * K_sub := by ring
                calc m * n * K_sub ≤ (2 * 2 ^ s) * (2 * 2 ^ t) * K_sub := Nat.mul_le_mul_right K_sub h1
                  _ = 4 * 2 ^ s * 2 ^ t * K_sub := h2
                  _ ≤ H := hsmall
              simp only [hmn_le, hmnH, and_self, ↓reduceIte, abs_mul]
              have h12 : |(ArithmeticFunction.moebius m : ℝ)| * |b n| ≤ 1 * L ^ C_β :=
                mul_le_mul (abs_moebius_real_le_one m) (hb n) (abs_nonneg _) zero_le_one
              calc |(ArithmeticFunction.moebius m : ℝ)| * |b n| * |f_u (H - m * n)|
                  ≤ (1 * L ^ C_β) * (tauK k_div (H - m * n) : ℝ) :=
                    mul_le_mul h12 (hf_u _) (abs_nonneg _) (by positivity)
                _ = L ^ C_β * (tauK k_div (H - m * n) : ℝ) := by ring
    · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hcollapse :
      ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
        ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
          ∑ n ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)),
            (if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0) =
      ∑ m ∈ Finset.Ioo (W ^ 2) H, ∑ n ∈ Finset.Ioo (W ^ 2) H,
        (if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0) := by
    have hinner : ∀ s ∈ S_dyad,
        ∑ t ∈ S_dyad,
          ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
            ∑ n ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)),
              (if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0) =
        ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
          ∑ n ∈ Finset.Ioo (W ^ 2) H,
            (if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0) := fun s _ => by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m _ =>
        (dyadic_partition_Ioo hW hWH (fun n =>
          if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0)).symm
    rw [Finset.sum_congr rfl hinner]
    exact (dyadic_partition_Ioo hW hWH (fun m => ∑ n ∈ Finset.Ioo (W ^ 2) H,
      if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0)).symm
  let P_sm := ((Finset.Ioo (W ^ 2) H) ×ˢ (Finset.Ioo (W ^ 2) H)).filter
    (fun p => p.1 * p.2 ≤ H / K_sub ∧ p.1 * p.2 < H)
  have hPeq :
      ∑ m ∈ Finset.Ioo (W ^ 2) H, ∑ n ∈ Finset.Ioo (W ^ 2) H,
        (if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0) =
      L ^ C_β * ∑ p ∈ P_sm, (tauK k_div (H - p.1 * p.2) : ℝ) := by
    rw [← Finset.sum_product', ← Finset.sum_filter, Finset.mul_sum]
  have hPsm_card : (P_sm.card : ℝ) ≤ (H : ℝ) * (L + 1) ^ 4 / (K_sub : ℝ) := by
    have hmaps : ∀ p ∈ P_sm, p.1 * p.2 ∈ Finset.Icc 1 (H / K_sub) := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp', hle, _⟩
      rcases Finset.mem_product.mp hp' with ⟨hm, hn⟩
      have hm1 : 1 ≤ p.1 := by have := (Finset.mem_Ioo.mp hm).1; omega
      have hn1 : 1 ≤ p.2 := by have := (Finset.mem_Ioo.mp hn).1; omega
      exact Finset.mem_Icc.mpr ⟨by nlinarith, hle⟩
    have hfib : (P_sm.card : ℝ) =
        ∑ u ∈ Finset.Icc 1 (H / K_sub), ((P_sm.filter (fun p => p.1 * p.2 = u)).card : ℝ) := by
      have h1 : P_sm.card = ∑ u ∈ Finset.Icc 1 (H / K_sub), (P_sm.filter (fun p => p.1 * p.2 = u)).card := by
        simpa using (Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1 * p.2)
          (f := fun _ => (1 : ℕ)) hmaps).symm
      exact_mod_cast h1
    have hdiv_le : (P_sm.card : ℝ) ≤ ∑ u ∈ Finset.Icc 1 (H / K_sub), (u.divisors.card : ℝ) := by
      rw [hfib]
      refine Finset.sum_le_sum fun u hu => ?_
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
      have hcard : (P_sm.filter (fun p => p.1 * p.2 = u)).card ≤ u.divisors.card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ heq => ?_)
        · have hmul := (Finset.mem_filter.mp hp).2
          exact Nat.mem_divisors.mpr ⟨⟨p.2, hmul.symm⟩, by omega⟩
        · have hm1 := (Finset.mem_filter.mp hp₁).2
          have hm2 := (Finset.mem_filter.mp hp₂).2
          have hpos : 0 < p₁.1 := by
            rcases Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp₁).1).1 with ⟨h1, _⟩
            have := (Finset.mem_Ioo.mp h1).1; omega
          exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hpos (by rw [hm1, ← hm2, heq]))
      exact_mod_cast hcard
    have htau2 := sum_tauK_le 2 (H / K_sub) (by norm_num)
    have hlog_le : Real.log (max ((H / K_sub : ℕ) : ℝ) 1) ≤ L := by
      refine Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) ?_
      exact max_le (by exact_mod_cast Nat.div_le_self H K_sub) (by exact_mod_cast (by omega : 1 ≤ H))
    have hlog_nn : 0 ≤ Real.log (max ((H / K_sub : ℕ) : ℝ) 1) + 1 := by
      have := Real.log_nonneg (le_max_right ((H / K_sub : ℕ) : ℝ) 1); linarith
    have hL4 : L + 1 ≤ (L + 1) ^ 4 := by
      have h1 : (L + 1) ^ 1 ≤ (L + 1) ^ 4 := pow_le_pow_right₀ (by linarith) (by decide)
      simpa using h1
    calc (P_sm.card : ℝ)
        ≤ ∑ u ∈ Finset.Icc 1 (H / K_sub), (u.divisors.card : ℝ) := hdiv_le
      _ = ∑ u ∈ Finset.Icc 1 (H / K_sub), (tauK 2 u : ℝ) :=
          Finset.sum_congr rfl fun u _ => by rw [tauK_two]
      _ ≤ ((H / K_sub : ℕ) : ℝ) * (Real.log (max ((H / K_sub : ℕ) : ℝ) 1) + 1) ^ (2 - 1) := htau2
      _ ≤ ((H : ℝ) / (K_sub : ℝ)) * (L + 1) ^ 4 := by
          rw [show (2 - 1 : ℕ) = 1 by decide, pow_one]
          exact mul_le_mul Nat.cast_div_le (le_trans (by linarith) hL4) hlog_nn (by positivity)
      _ = (H : ℝ) * (L + 1) ^ 4 / (K_sub : ℝ) := by ring
  have hPsm_ok : ∀ p ∈ P_sm, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 * p.2 < H := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp', _, hlt⟩
    rcases Finset.mem_product.mp hp' with ⟨hm, hn⟩
    exact ⟨by have := (Finset.mem_Ioo.mp hm).1; omega, by have := (Finset.mem_Ioo.mp hn).1; omega, hlt⟩
  have hsum := sum_pairs_tauK_le_sqrt_card hkd hH P_sm hPsm_ok
  have hsqrt_bd : Real.sqrt (P_sm.card : ℝ) * Real.sqrt (H : ℝ) ≤
      (H : ℝ) * (L + 1) ^ 2 / Real.sqrt (K_sub : ℝ) := by
    have h1 : Real.sqrt (P_sm.card : ℝ) ≤ Real.sqrt ((H : ℝ) * (L + 1) ^ 4 / (K_sub : ℝ)) :=
      Real.sqrt_le_sqrt hPsm_card
    have h2 : Real.sqrt ((H : ℝ) * (L + 1) ^ 4 / (K_sub : ℝ)) * Real.sqrt (H : ℝ) =
        (H : ℝ) * (L + 1) ^ 2 / Real.sqrt (K_sub : ℝ) := by
      have h4 : (L + 1) ^ 4 = ((L + 1) ^ 2) ^ 2 := by ring
      rw [h4, Real.sqrt_div (by positivity), Real.sqrt_mul hHpos.le,
        Real.sqrt_sq (by positivity : 0 ≤ (L + 1) ^ 2), div_mul_eq_mul_div]
      have hHsq : Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) = (H : ℝ) := Real.mul_self_sqrt hHpos.le
      calc Real.sqrt (H : ℝ) * (L + 1) ^ 2 * Real.sqrt (H : ℝ) / Real.sqrt (K_sub : ℝ)
          = (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ)) * (L + 1) ^ 2 / Real.sqrt (K_sub : ℝ) := by ring
        _ = (H : ℝ) * (L + 1) ^ 2 / Real.sqrt (K_sub : ℝ) := by rw [hHsq]
    exact (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)).trans_eq h2
  calc
    ∑ s ∈ S_dyad, ∑ t ∈ S_dyad, _
        ≤ ∑ s ∈ S_dyad, ∑ t ∈ S_dyad,
            ∑ m ∈ Finset.Ioc (max (2 ^ s) (W ^ 2)) (min (2 * 2 ^ s) (H - 1)),
              ∑ n ∈ Finset.Ioc (max (2 ^ t) (W ^ 2)) (min (2 * 2 ^ t) (H - 1)),
                (if m * n ≤ H / K_sub ∧ m * n < H then L ^ C_β * (tauK k_div (H - m * n) : ℝ) else 0) :=
          Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => hterm s hs t ht
    _ = L ^ C_β * ∑ p ∈ P_sm, (tauK k_div (H - p.1 * p.2) : ℝ) := by rw [hcollapse, hPeq]
    _ ≤ L ^ C_β * (Real.sqrt (P_sm.card : ℝ) * Real.sqrt (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 4)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ L ^ C_β * (((H : ℝ) * (L + 1) ^ 2 / Real.sqrt (K_sub : ℝ)) * (L + 1) ^ (k_div ^ 4 + 4)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt_bd (by positivity)) (by positivity)
    _ = L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 6) / Real.sqrt (K_sub : ℝ) := by
          have hpow : (L + 1) ^ 2 * (L + 1) ^ (k_div ^ 4 + 4) = (L + 1) ^ (k_div ^ 4 + 6) := by
            rw [← pow_add]; congr 1; omega
          calc L ^ C_β * (((H : ℝ) * (L + 1) ^ 2 / Real.sqrt (K_sub : ℝ)) * (L + 1) ^ (k_div ^ 4 + 4))
              = L ^ C_β * (H : ℝ) * ((L + 1) ^ 2 * (L + 1) ^ (k_div ^ 4 + 4)) / Real.sqrt (K_sub : ℝ) := by ring
            _ = L ^ C_β * (H : ℝ) * (L + 1) ^ (k_div ^ 4 + 6) / Real.sqrt (K_sub : ℝ) := by rw [hpow]

end ShiftedPrimeWindow
