import Mathlib

theorem Conjectures.TriangleLogSaving.Z05c : (∀ (x T1 T2 tc l C1 A : ℝ) (m0 : ℕ) (nu : ℕ → ℝ)
  (Enorm Eband Elow Ecut Eglue : ℝ),
  Real.exp 2 ≤ x → 0 ≤ T1 → T1 < T2 → T2 ≤ x → 0 ≤ tc → 0 ≤ l →
  0 ≤ C1 → 0 ≤ A →
  (∀ m : ℕ, 2 ≤ m → m < m0 → 0 ≤ nu m) →
  0 ≤ Enorm → 0 ≤ Eband → 0 ≤ Elow → 0 ≤ Ecut → 0 ≤ Eglue →
  ∀ (Ndiff : ℝ), 0 ≤ Ndiff →
  Enorm ≤ C1 * Ndiff →
  Eband ≤ A * ∑ m ∈ Finset.Ico 2 m0, nu m * (Real.log x / (m : ℝ)) ^ 2 →
  Elow ≤ (if T1 < tc + l then A * min T2 (tc + l) * Real.log x else 0) →
  Ecut ≤ 4 * A * Real.sqrt T2 * (Real.log (T2 + 2)) ^ 2 →
  Eglue ≤ A * Real.sqrt T2 * (Real.log (T2 + 2)) ^ 3 →
  Enorm + Eband + Elow + Ecut + Eglue
    ≤ (C1 + 9 * A) *
      (Ndiff +
       Real.sqrt T2 * (Real.log (T2 + 2)) ^ 3 +
       ∑ m ∈ Finset.Ico 2 m0, nu m * (Real.log x / (m : ℝ)) ^ 2 +
       (if T1 < tc + l then min T2 (tc + l) * Real.log x else 0))) := by
  intro x T1 T2 tc l C1 A m0 nu Enorm Eband Elow Ecut Eglue hx hT1 hT12 hT2 htc hl hC1 hA hnu hEn hEb hEl hEc hEg Ndiff hN hEnb hEbb hElb hEcb hEgb
  have hTp : 0 < T2 := lt_of_le_of_lt hT1 hT12
  have hxp : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx : 0 ≤ Real.log x := by
    have hh := Real.log_le_log (Real.exp_pos 2) hx
    rw [Real.log_exp] at hh
    linarith
  have hlog : (1 / 2 : ℝ) ≤ Real.log (T2+2) := by
    have hi : (T2+2)⁻¹ ≤ (1 / 2 : ℝ) := by
      calc
        (T2+2)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        _ = _ := by norm_num
    have hh := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < T2+2)
    linarith
  let S : ℝ := ∑ m ∈ Finset.Ico 2 m0, nu m*(Real.log x/(m : ℝ))^2
  let P : ℝ := Real.sqrt T2*(Real.log (T2+2))^3
  let Q : ℝ := if T1 < tc+l then min T2 (tc+l)*Real.log x else 0
  have hS : 0 ≤ S := by
    apply Finset.sum_nonneg
    intro m hm
    exact mul_nonneg (hnu m (Finset.mem_Ico.mp hm).1 (Finset.mem_Ico.mp hm).2) (sq_nonneg _)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hQ : 0 ≤ Q := by
    dsimp only [Q]
    split_ifs
    · exact mul_nonneg (le_min hTp.le (add_nonneg htc hl)) hlogx
    · rfl
  have hEQ : Elow ≤ A*Q := by
    dsimp only [Q]
    split_ifs at hElb ⊢ with h
    · nlinarith only [hElb]
    · simpa only [mul_zero] using hElb
  have hEP : Ecut ≤ 8*A*P := by
    apply hEcb.trans
    dsimp only [P]
    have hh : 4*(Real.log (T2+2))^2 ≤ 8*(Real.log (T2+2))^3 := by
      nlinarith [sq_nonneg (Real.log (T2+2)),
        mul_nonneg (by linarith : 0 ≤ 2*Real.log (T2+2)-1) (sq_nonneg (Real.log (T2+2)))]
    have hh' := mul_le_mul_of_nonneg_left hh (mul_nonneg hA (Real.sqrt_nonneg T2))
    nlinarith only [hh']
  have hEG : Eglue ≤ A*P := by simpa only [P, mul_assoc] using hEgb
  change Enorm+Eband+Elow+Ecut+Eglue ≤ (C1+9*A)*(Ndiff+P+S+Q)
  calc
    _ ≤ C1*Ndiff + A*S + A*Q + 9*A*P := by linarith only [hEnb,hEbb,hEQ,hEP,hEG]
    _ ≤ _ := by
      nlinarith [mul_nonneg hC1 hP,mul_nonneg hC1 hS,mul_nonneg hC1 hQ,
        mul_nonneg hA hN,mul_nonneg hA hS,mul_nonneg hA hQ]
