import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleDivisorMainPart1
namespace Conjectures.Goldbach.Maynard11over21.TripleDivisor
open Finset Filter
open scoped BigOperators Classical
noncomputable section
lemma sum_sqFull_le_bijection {a : ℤ} {L_Q U_Q L_R U_R q₀ : ℕ}
    (hLQ : 1 ≤ L_Q) (hLR : 1 ≤ L_R) (hq0 : 1 ≤ q₀)
    (F : ℕ → ℕ → ℝ) (hF : ∀ q r, 0 ≤ F q r) :
    (∑ q ∈ (Finset.Icc L_Q U_Q).filter (fun q => Nat.Coprime q a.natAbs),
      ∑ r ∈ (Finset.Icc L_R U_R).filter (fun r => Nat.Coprime r a.natAbs ∧ sqFullPart (q * r) = q₀),
        F q r) ≤
    ∑ b₁ ∈ q₀.divisors,
      let b₂ := q₀ / b₁
      ∑ q₁ ∈ Finset.Icc ((L_Q + b₁ - 1) / b₁) (U_Q / b₁),
        ∑ q₂ ∈ Finset.Icc ((L_R + b₂ - 1) / b₂) (U_R / b₂),
          if Squarefree (q₁ * q₂) ∧ Nat.Coprime (q₁ * q₂) (a.natAbs * q₀) then
            F (b₁ * q₁) (b₂ * q₂)
          else 0 := by
  let SL := ((Finset.Icc L_Q U_Q).filter (fun q => Nat.Coprime q a.natAbs) ×ˢ
      (Finset.Icc L_R U_R).filter (fun r => Nat.Coprime r a.natAbs)).filter
      (fun qr => sqFullPart (qr.1 * qr.2) = q₀)
  let SR := q₀.divisors.sigma (fun b₁ =>
      ((Finset.Icc ((L_Q + b₁ - 1) / b₁) (U_Q / b₁)) ×ˢ
       (Finset.Icc ((L_R + (q₀ / b₁) - 1) / (q₀ / b₁)) (U_R / (q₀ / b₁)))).filter
      (fun q12 => Squarefree (q12.1 * q12.2) ∧ Nat.Coprime (q12.1 * q12.2) (a.natAbs * q₀)))
  have hLHS :
      (∑ q ∈ (Finset.Icc L_Q U_Q).filter (fun q => Nat.Coprime q a.natAbs),
        ∑ r ∈ (Finset.Icc L_R U_R).filter (fun r => Nat.Coprime r a.natAbs ∧ sqFullPart (q * r) = q₀),
          F q r) = ∑ qr ∈ SL, F qr.1 qr.2 := by
    dsimp only [SL]
    conv_rhs => rw [sum_filter, sum_product]
    refine sum_congr rfl fun q _ => ?_
    have hf : (Finset.Icc L_R U_R).filter (fun r => Nat.Coprime r a.natAbs ∧ sqFullPart (q * r) = q₀) =
        ((Finset.Icc L_R U_R).filter (fun r => Nat.Coprime r a.natAbs)).filter
          (fun r => sqFullPart (q * r) = q₀) := by ext r; simp only [mem_filter]; tauto
    rw [hf, sum_filter]
  have hRHS :
      (∑ b₁ ∈ q₀.divisors,
        let b₂ := q₀ / b₁
        ∑ q₁ ∈ Finset.Icc ((L_Q + b₁ - 1) / b₁) (U_Q / b₁),
          ∑ q₂ ∈ Finset.Icc ((L_R + b₂ - 1) / b₂) (U_R / b₂),
            if Squarefree (q₁ * q₂) ∧ Nat.Coprime (q₁ * q₂) (a.natAbs * q₀) then
              F (b₁ * q₁) (b₂ * q₂) else 0) =
      ∑ y ∈ SR, F (y.1 * y.2.1) ((q₀ / y.1) * y.2.2) := by
    dsimp only [SR]
    rw [Finset.sum_sigma]
    refine sum_congr rfl fun b₁ _ => ?_
    rw [sum_filter, sum_product]
  rw [hLHS, hRHS]
  have hgcd_prod (q r : ℕ) (hq : 0 < q) (hr : 0 < r) (hsq : sqFullPart (q * r) = q₀) :
      Nat.gcd q q₀ * Nat.gcd r q₀ = q₀ := by
    have hqr_ne : q * r ≠ 0 := Nat.mul_ne_zero hq.ne' hr.ne'
    have hmul : q₀ * sqFreePart (q * r) = q * r := hsq ▸ sqFullPart_mul_sqFreePart hqr_ne
    have hcop : Nat.Coprime q₀ (sqFreePart (q * r)) := hsq ▸ coprime_sqFullPart_sqFreePart (q * r)
    have hpos_g : 0 < Nat.gcd q q₀ * Nat.gcd r q₀ :=
      Nat.mul_pos (Nat.gcd_pos_of_pos_right q hq0) (Nat.gcd_pos_of_pos_right r hq0)
    refine Nat.eq_of_factorization_eq hpos_g.ne' (by omega) fun p => ?_
    rw [Nat.factorization_mul (Nat.gcd_pos_of_pos_right q hq0).ne' (Nat.gcd_pos_of_pos_right r hq0).ne',
      Finsupp.add_apply, Nat.factorization_gcd hq.ne' (by omega), Nat.factorization_gcd hr.ne' (by omega)]
    by_cases hp : p.Prime
    · by_cases hpd : p ∣ q₀
      · have hp_not_sf : ¬ p ∣ sqFreePart (q * r) := fun h => by
          have := Nat.dvd_gcd hpd h; rw [hcop.gcd_eq_one] at this; exact hp.ne_one (Nat.dvd_one.mp this)
        have hsf0 : (sqFreePart (q * r)).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hp_not_sf
        have hsum_v : q.factorization p + r.factorization p = q₀.factorization p := by
          have h1 := congrArg (fun m => m.factorization p) hmul
          rw [Nat.factorization_mul (by omega) (by
              intro hz; rw [hz, mul_zero] at hmul; exact hqr_ne hmul.symm),
            Nat.factorization_mul hq.ne' hr.ne', Finsupp.add_apply, Finsupp.add_apply, hsf0, add_zero] at h1
          exact h1.symm
        have hq_le : q.factorization p ≤ q₀.factorization p := by omega
        have hr_le : r.factorization p ≤ q₀.factorization p := by omega
        simp only [Finsupp.inf_apply, min_eq_left hq_le, min_eq_left hr_le, hsum_v]
      · have h0 : q₀.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpd
        simp only [Finsupp.inf_apply, h0, Nat.min_zero, add_zero]
    · simp only [Finsupp.inf_apply, Nat.factorization_eq_zero_of_not_prime _ hp, min_self, add_zero]
  let g : ℕ × ℕ → Σ _ : ℕ, ℕ × ℕ :=
    fun qr => ⟨Nat.gcd qr.1 q₀, (qr.1 / Nat.gcd qr.1 q₀, qr.2 / (q₀ / Nat.gcd qr.1 q₀))⟩
  have hmaps : ∀ qr ∈ SL, g qr ∈ SR := by
    rintro ⟨q, r⟩ hqr
    obtain ⟨hmem, hsq⟩ := mem_filter.mp hqr
    obtain ⟨hqm, hrm⟩ := mem_product.mp hmem
    obtain ⟨hqI, hqa⟩ := mem_filter.mp hqm
    obtain ⟨hrI, hra⟩ := mem_filter.mp hrm
    obtain ⟨hqlo, hqhi⟩ := mem_Icc.mp hqI
    obtain ⟨hrlo, hrhi⟩ := mem_Icc.mp hrI
    dsimp only at hqlo hqhi hrlo hrhi hsq
    have hq_pos : 0 < q := by omega
    have hr_pos : 0 < r := by omega
    let b₁ := Nat.gcd q q₀
    let b₂ := q₀ / b₁
    have hb1_q0 : b₁ ∣ q₀ := Nat.gcd_dvd_right q q₀
    have hb1_q : b₁ ∣ q := Nat.gcd_dvd_left q q₀
    have hb1_pos : 0 < b₁ := Nat.gcd_pos_of_pos_right q hq0
    have hb12 : b₁ * b₂ = q₀ := Nat.mul_div_cancel' hb1_q0
    have hb2_pos : 0 < b₂ := Nat.div_pos (Nat.le_of_dvd hq0 hb1_q0) hb1_pos
    have hb2_eq : b₂ = Nat.gcd r q₀ :=
      Nat.eq_of_mul_eq_mul_left hb1_pos (hb12.trans (hgcd_prod q r hq_pos hr_pos hsq).symm)
    have hb2_r : b₂ ∣ r := hb2_eq ▸ Nat.gcd_dvd_left r q₀
    let q₁ := q / b₁
    let q₂ := r / b₂
    have hq_eq : b₁ * q₁ = q := Nat.mul_div_cancel' hb1_q
    have hr_eq : b₂ * q₂ = r := Nat.mul_div_cancel' hb2_r
    have hprod_eq : q₁ * q₂ = sqFreePart (q * r) := by
      apply Nat.eq_of_mul_eq_mul_left hq0
      calc q₀ * (q₁ * q₂) = (b₁ * q₁) * (b₂ * q₂) := by rw [← hb12]; ring
        _ = q * r := by rw [hq_eq, hr_eq]
        _ = q₀ * sqFreePart (q * r) := hsq ▸ (sqFullPart_mul_sqFreePart (Nat.mul_ne_zero hq_pos.ne' hr_pos.ne')).symm
    have hq1_lo : (L_Q + b₁ - 1) / b₁ ≤ q₁ := by
      rw [Nat.div_le_iff_le_mul_add_pred hb1_pos, hq_eq]; omega
    have hq2_lo : (L_R + b₂ - 1) / b₂ ≤ q₂ := by
      rw [Nat.div_le_iff_le_mul_add_pred hb2_pos, hr_eq]; omega
    have hsq12 : Squarefree (q₁ * q₂) := hprod_eq ▸ squarefree_sqFreePart (q * r)
    have hcop_q0 : Nat.Coprime (q₁ * q₂) q₀ :=
      (hprod_eq ▸ (hsq ▸ coprime_sqFullPart_sqFreePart (q * r))).symm
    have hcop_a : Nat.Coprime (q₁ * q₂) a.natAbs :=
      (hqa.mul_left hra).coprime_dvd_left ⟨q₀, by rw [← hb12, ← hq_eq, ← hr_eq]; ring⟩
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hb1_q0, by omega⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hq1_lo, Nat.div_le_div_right hqhi⟩,
        mem_Icc.mpr ⟨hq2_lo, Nat.div_le_div_right hrhi⟩⟩, hsq12, hcop_a.mul_right hcop_q0⟩⟩
  have hdvd_r (q r : ℕ) (hq : 0 < q) (hr : 0 < r) (hs : sqFullPart (q * r) = q₀) :
      (q₀ / Nat.gcd q q₀) ∣ r := by
    have hb1_pos := Nat.gcd_pos_of_pos_right q hq0
    have hb2_eq : q₀ / Nat.gcd q q₀ = Nat.gcd r q₀ :=
      Nat.eq_of_mul_eq_mul_left hb1_pos
        ((Nat.mul_div_cancel' (Nat.gcd_dvd_right q q₀)).trans (hgcd_prod q r hq hr hs).symm)
    exact hb2_eq ▸ Nat.gcd_dvd_left r q₀
  have hinj : Set.InjOn g (SL : Set (ℕ × ℕ)) := by
    rintro ⟨q₁, r₁⟩ h₁ ⟨q₂, r₂⟩ h₂ heq
    have hb1_eq : Nat.gcd q₁ q₀ = Nat.gcd q₂ q₀ := congrArg Sigma.fst heq
    have hpair : (q₁ / Nat.gcd q₁ q₀, r₁ / (q₀ / Nat.gcd q₁ q₀)) =
        (q₂ / Nat.gcd q₂ q₀, r₂ / (q₀ / Nat.gcd q₂ q₀)) := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hq1_pos : 0 < q₁ := by
      have := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp h₁).1).1).1).1; omega
    have hr1_pos : 0 < r₁ := by
      have := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp h₁).1).2).1).1; omega
    have hq2_pos : 0 < q₂ := by
      have := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp h₂).1).1).1).1; omega
    have hr2_pos : 0 < r₂ := by
      have := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp h₂).1).2).1).1; omega
    have hp1 : q₁ / Nat.gcd q₁ q₀ = q₂ / Nat.gcd q₂ q₀ := congrArg Prod.fst hpair
    have hp2 : r₁ / (q₀ / Nat.gcd q₁ q₀) = r₂ / (q₀ / Nat.gcd q₂ q₀) := congrArg Prod.snd hpair
    have hq_eq : q₁ = q₂ := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left q₁ q₀),
          ← Nat.mul_div_cancel' (Nat.gcd_dvd_left q₂ q₀), hp1, hb1_eq]
    have hr_eq : r₁ = r₂ := by
      rw [← Nat.mul_div_cancel' (hdvd_r q₁ r₁ hq1_pos hr1_pos (mem_filter.mp h₁).2),
          ← Nat.mul_div_cancel' (hdvd_r q₂ r₂ hq2_pos hr2_pos (mem_filter.mp h₂).2),
          hp2, hb1_eq]
    exact Prod.ext hq_eq hr_eq
  have hval : ∀ qr ∈ SL, F qr.1 qr.2 = F ((g qr).1 * (g qr).2.1) ((q₀ / (g qr).1) * (g qr).2.2) := by
    rintro ⟨q, r⟩ hqr
    have hq_pos : 0 < q := by
      have := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hqr).1).1).1).1; omega
    have hr_pos : 0 < r := by
      have := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hqr).1).2).1).1; omega
    dsimp only [g]
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left q q₀),
      Nat.mul_div_cancel' (hdvd_r q r hq_pos hr_pos (mem_filter.mp hqr).2)]
  calc
    (∑ qr ∈ SL, F qr.1 qr.2)
      = ∑ qr ∈ SL, F ((g qr).1 * (g qr).2.1) ((q₀ / (g qr).1) * (g qr).2.2) := sum_congr rfl hval
    _ = ∑ y ∈ SL.image g, F (y.1 * y.2.1) ((q₀ / y.1) * y.2.2) :=
        (Finset.sum_image (f := fun y : Σ _ : ℕ, ℕ × ℕ => F (y.1 * y.2.1) ((q₀ / y.1) * y.2.2))
          (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ y ∈ SR, F (y.1 * y.2.1) ((q₀ / y.1) * y.2.2) :=
        sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hmaps) fun _ _ _ => hF _ _




lemma h5TripleDivisorMain_case_A_ineqs {x ε c₁ Q R N₁ N₂ N₃ M : ℝ}
    (hx : 16 ≤ x) (hε : 0 < ε) (hε_le : ε ≤ 1 / 1000) (hc₁ : 0 < c₁)
    (hQ : 1 / 2 ≤ Q) (hR : 1 / 2 ≤ R) (hQR_lo : x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q * R)
    (hN3_pos : 0 < N₃) (hN32 : N₃ ≤ N₂) (hN21 : N₂ ≤ N₁) (hM : 1 / 2 ≤ M)
    (hprod_lo : c₁ * x ≤ N₁ * N₂ * N₃ * M)
    (hM_ub : M < x ^ (1 - 20 * ε) / (Q * R) ^ ((15 : ℝ) / 8))
    (hCaseA : N₁ < x ^ (2 - 15 * ε) / (Q ^ 3 * R ^ 3 * M)) :
    let Q_a : ℝ := 4 * Q * R
    let R_a : ℝ := 1
    Q_a ^ 3 * R_a ^ 2 * M * N₁ ≤ 64 * x ^ (2 - 15 * ε) ∧
    Q_a ^ ((5 : ℝ) / 2) * R_a ^ 3 * M / (x * N₁) ≤ 32 * c₁ ^ (-(1 : ℝ) / 3) * x ^ (-(15 * ε)) ∧
    Q_a ^ ((7 : ℝ) / 2) * R_a ^ 3 * M ^ 2 ≤ 128 * x ^ (2 - 15 * ε) := by
  intro Q_a R_a
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hR_pos : 0 < R := by linarith
  have hQR_pos : 0 < Q * R := mul_pos hQ_pos hR_pos
  have hM_pos : 0 < M := by linarith
  have hN1_pos : 0 < N₁ := lt_of_lt_of_le hN3_pos (hN32.trans hN21)
  have hQR_ge1 : 1 ≤ Q * R := (Real.one_le_rpow hx1 (by linarith)).trans hQR_lo
  refine ⟨?_, ?_, ?_⟩
  ·
    have h1 : Q ^ 3 * R ^ 3 * M * N₁ ≤ x ^ (2 - 15 * ε) := by
      have hlt := (lt_div_iff₀ (by positivity : 0 < Q ^ 3 * R ^ 3 * M)).mp hCaseA
      linarith
    calc Q_a ^ 3 * R_a ^ 2 * M * N₁ = 64 * (Q ^ 3 * R ^ 3 * M * N₁) := by dsimp only [Q_a, R_a]; ring
      _ ≤ 64 * x ^ (2 - 15 * ε) := by linarith
  ·
    have hN1_cube : c₁ * x / M ≤ N₁ ^ 3 := by
      rw [div_le_iff₀ hM_pos]
      have h1 : N₁ * N₂ * N₃ ≤ N₁ ^ 3 := by
        have h23 : N₂ * N₃ ≤ N₁ * N₁ := mul_le_mul hN21 (hN32.trans hN21) hN3_pos.le hN1_pos.le
        calc N₁ * N₂ * N₃ = N₁ * (N₂ * N₃) := by ring
          _ ≤ N₁ * (N₁ * N₁) := mul_le_mul_of_nonneg_left h23 hN1_pos.le
          _ = N₁ ^ 3 := by ring
      exact hprod_lo.trans (mul_le_mul_of_nonneg_right h1 hM_pos.le)
    have hN1_ge : (c₁ * x / M) ^ ((1 : ℝ) / 3) ≤ N₁ := by
      have h1 := Real.rpow_le_rpow (by positivity) hN1_cube (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rwa [← Real.rpow_natCast N₁ 3, ← Real.rpow_mul hN1_pos.le,
        show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at h1
    have h4_52 : (4 : ℝ) ^ ((5 : ℝ) / 2) = 32 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hQa_eq : Q_a ^ ((5 : ℝ) / 2) = 32 * (Q * R) ^ ((5 : ℝ) / 2) := by
      dsimp only [Q_a]
      rw [mul_assoc, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hQR_pos.le, h4_52]
    have hM43 : M ^ ((4 : ℝ) / 3) ≤ x ^ ((4 : ℝ) / 3 - 80 / 3 * ε) / (Q * R) ^ ((5 : ℝ) / 2) := by
      have h1 := Real.rpow_le_rpow hM_pos.le hM_ub.le (by norm_num : (0 : ℝ) ≤ 4 / 3)
      rw [Real.div_rpow (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hQR_pos.le _),
        ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hQR_pos.le] at h1
      convert h1 using 2 <;> [congr 1; congr 1] <;> ring
    have hN1_inv : M / (x * N₁) ≤ c₁ ^ (-(1 : ℝ) / 3) * M ^ ((4 : ℝ) / 3) / x ^ ((4 : ℝ) / 3) := by
      have hc1_rpow : (c₁ * x / M) ^ ((1 : ℝ) / 3) =
          c₁ ^ ((1 : ℝ) / 3) * x ^ ((1 : ℝ) / 3) / M ^ ((1 : ℝ) / 3) := by
        rw [Real.div_rpow (by positivity) hM_pos.le, Real.mul_rpow hc₁.le hx_pos.le]
      have hstep : M / (x * N₁) ≤ M / (x * (c₁ * x / M) ^ ((1 : ℝ) / 3)) :=
        div_le_div_of_nonneg_left hM_pos.le (mul_pos hx_pos (Real.rpow_pos_of_pos (by positivity) _))
          (mul_le_mul_of_nonneg_left hN1_ge hx_pos.le)
      refine hstep.trans_eq ?_
      rw [hc1_rpow]
      have hc1n : c₁ ^ (-(1 : ℝ) / 3) = (c₁ ^ ((1 : ℝ) / 3))⁻¹ := by
        rw [← Real.rpow_neg hc₁.le]; congr 1; ring
      have hMadd : M * M ^ ((1 : ℝ) / 3) = M ^ ((4 : ℝ) / 3) := by
        conv_lhs => arg 1; rw [← Real.rpow_one M]
        rw [← Real.rpow_add hM_pos]; congr 1; norm_num
      have hxadd : x * x ^ ((1 : ℝ) / 3) = x ^ ((4 : ℝ) / 3) := by
        conv_lhs => arg 1; rw [← Real.rpow_one x]
        rw [← Real.rpow_add hx_pos]; congr 1; norm_num
      have h1 : (c₁ ^ ((1 : ℝ) / 3)) ≠ 0 := (Real.rpow_pos_of_pos hc₁ _).ne'
      have h2 : (x ^ ((1 : ℝ) / 3)) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
      have h3 : (M ^ ((1 : ℝ) / 3)) ≠ 0 := (Real.rpow_pos_of_pos hM_pos _).ne'
      have h4 : (x ^ ((4 : ℝ) / 3)) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
      rw [hc1n, ← hMadd, ← hxadd]
      field_simp [h1, h2, h3, h4, hx_pos.ne']
    have hpow_le : x ^ (-(80 / 3 * ε)) ≤ x ^ (-(15 * ε)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    calc
      Q_a ^ ((5 : ℝ) / 2) * R_a ^ 3 * M / (x * N₁)
        = 32 * (Q * R) ^ ((5 : ℝ) / 2) * (M / (x * N₁)) := by
            rw [hQa_eq]; dsimp only [R_a]; ring
      _ ≤ 32 * (Q * R) ^ ((5 : ℝ) / 2) * (c₁ ^ (-(1 : ℝ) / 3) * M ^ ((4 : ℝ) / 3) / x ^ ((4 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left hN1_inv (by positivity)
      _ ≤ 32 * (Q * R) ^ ((5 : ℝ) / 2) *
            (c₁ ^ (-(1 : ℝ) / 3) * (x ^ ((4 : ℝ) / 3 - 80 / 3 * ε) / (Q * R) ^ ((5 : ℝ) / 2)) / x ^ ((4 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hM43 (by positivity)) (by positivity)) (by positivity)
      _ = 32 * c₁ ^ (-(1 : ℝ) / 3) * (x ^ ((4 : ℝ) / 3 - 80 / 3 * ε) / x ^ ((4 : ℝ) / 3)) := by
            have hne : (Q * R) ^ ((5 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hQR_pos _).ne'
            field_simp [hne]
      _ = 32 * c₁ ^ (-(1 : ℝ) / 3) * x ^ (-(80 / 3 * ε)) := by
            rw [← Real.rpow_sub hx_pos]; congr 2; ring
      _ ≤ 32 * c₁ ^ (-(1 : ℝ) / 3) * x ^ (-(15 * ε)) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
  ·
    have h4_72 : (4 : ℝ) ^ ((7 : ℝ) / 2) = 128 := by
      have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [h4, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hQa_eq : Q_a ^ ((7 : ℝ) / 2) = 128 * (Q * R) ^ ((7 : ℝ) / 2) := by
      dsimp only [Q_a]
      rw [mul_assoc, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hQR_pos.le, h4_72]
    have hM2 : M ^ 2 ≤ x ^ (2 - 40 * ε) / (Q * R) ^ ((15 : ℝ) / 4) := by
      have h1 := pow_le_pow_left₀ hM_pos.le hM_ub.le 2
      rw [div_pow, ← Real.rpow_natCast (x ^ _) 2, ← Real.rpow_mul hx_pos.le,
        ← Real.rpow_natCast ((Q * R) ^ _) 2, ← Real.rpow_mul hQR_pos.le] at h1
      convert h1 using 2 <;> [congr 1; congr 1] <;> push_cast <;> ring
    have hQR_le : (Q * R) ^ ((7 : ℝ) / 2) / (Q * R) ^ ((15 : ℝ) / 4) ≤ 1 := by
      rw [← Real.rpow_sub hQR_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hQR_ge1 (by norm_num)
    have hx_le : x ^ (2 - 40 * ε) ≤ x ^ (2 - 15 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])
    calc
      Q_a ^ ((7 : ℝ) / 2) * R_a ^ 3 * M ^ 2
        = 128 * (Q * R) ^ ((7 : ℝ) / 2) * M ^ 2 := by rw [hQa_eq]; dsimp only [R_a]; ring
      _ ≤ 128 * (Q * R) ^ ((7 : ℝ) / 2) * (x ^ (2 - 40 * ε) / (Q * R) ^ ((15 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hM2 (by positivity)
      _ = 128 * ((Q * R) ^ ((7 : ℝ) / 2) / (Q * R) ^ ((15 : ℝ) / 4)) * x ^ (2 - 40 * ε) := by ring
      _ ≤ 128 * 1 * x ^ (2 - 15 * ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQR_le (by norm_num)) hx_le (by positivity) (by norm_num)
      _ = 128 * x ^ (2 - 15 * ε) := by ring


private lemma case_B_term1 {x ε Q R N₁ M : ℝ}
    (hx : 16 ≤ x) (hε : 0 < ε) (hQ : 1 / 2 ≤ Q) (hR : 1 / 2 ≤ R)
    (hQ9R : Q ^ 9 * R < x ^ ((32 : ℝ) / 7))
    (hN1_ub : N₁ ≤ x ^ ((3 : ℝ) / 7 + ε))
    (hM_ub : M < x ^ (1 - 20 * ε) / (Q * R) ^ ((15 : ℝ) / 8))
    (hN1_pos : 0 < N₁) :
    (2 * Q) ^ 3 * (2 * R) ^ 2 * M * N₁ ≤ 32 * x ^ (2 - 15 * ε) := by
  have hx_pos : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hR_pos : 0 < R := by linarith only [hR]
  have hQ9R_8 : Q ^ ((9 : ℝ) / 8) * R ^ ((1 : ℝ) / 8) ≤ x ^ ((4 : ℝ) / 7) := by
    have h1 := Real.rpow_le_rpow (mul_nonneg (pow_nonneg hQ_pos.le 9) hR_pos.le) hQ9R.le (by norm_num : (0 : ℝ) ≤ 1 / 8)
    rw [Real.mul_rpow (pow_nonneg hQ_pos.le 9) hR_pos.le, ← Real.rpow_natCast Q 9,
      ← Real.rpow_mul hQ_pos.le, ← Real.rpow_mul hx_pos.le,
      show ((9 : ℕ) : ℝ) * (1 / 8) = (9 : ℝ) / 8 by norm_num,
      show ((32 : ℝ) / 7) * (1 / 8) = (4 : ℝ) / 7 by norm_num] at h1
    exact h1
  have hrew_QR : Q ^ 3 * R ^ 2 / (Q * R) ^ ((15 : ℝ) / 8) = Q ^ ((9 : ℝ) / 8) * R ^ ((1 : ℝ) / 8) := by
    rw [Real.mul_rpow hQ_pos.le hR_pos.le, ← Real.rpow_natCast Q 3, ← Real.rpow_natCast R 2,
      div_eq_iff (mul_pos (Real.rpow_pos_of_pos hQ_pos _) (Real.rpow_pos_of_pos hR_pos _)).ne']
    have hQp : Q ^ ((9 : ℝ) / 8) * Q ^ ((15 : ℝ) / 8) = Q ^ (3 : ℝ) := by
      rw [← Real.rpow_add hQ_pos]; congr 1; norm_num
    have hRp : R ^ ((1 : ℝ) / 8) * R ^ ((15 : ℝ) / 8) = R ^ (2 : ℝ) := by
      rw [← Real.rpow_add hR_pos]; congr 1; norm_num
    calc Q ^ (3 : ℝ) * R ^ (2 : ℝ)
        = (Q ^ ((9 : ℝ) / 8) * Q ^ ((15 : ℝ) / 8)) * (R ^ ((1 : ℝ) / 8) * R ^ ((15 : ℝ) / 8)) := by rw [hQp, hRp]
      _ = _ := (fun a b c d : ℝ => (by ring : (a * b) * (c * d) = a * c * (b * d))) _ _ _ _
  have hx_comb : x ^ (1 - 20 * ε) * x ^ ((3 : ℝ) / 7 + ε) = x ^ ((10 : ℝ) / 7 - 19 * ε) := by
    rw [← Real.rpow_add hx_pos]; congr 1; ring
  have h32QR_nn : 0 ≤ 32 * Q ^ 3 * R ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hQ_pos.le 3)) (sq_nonneg R)
  have hMub_nn : 0 ≤ x ^ (1 - 20 * ε) / (Q * R) ^ ((15 : ℝ) / 8) :=
    div_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg (mul_nonneg hQ_pos.le hR_pos.le) _)
  calc
    (2 * Q) ^ 3 * (2 * R) ^ 2 * M * N₁
      = 32 * Q ^ 3 * R ^ 2 * M * N₁ := by ring
    _ ≤ 32 * Q ^ 3 * R ^ 2 * (x ^ (1 - 20 * ε) / (Q * R) ^ ((15 : ℝ) / 8)) * x ^ ((3 : ℝ) / 7 + ε) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hM_ub.le h32QR_nn) hN1_ub hN1_pos.le (mul_nonneg h32QR_nn hMub_nn)
    _ = 32 * (Q ^ 3 * R ^ 2 / (Q * R) ^ ((15 : ℝ) / 8)) * (x ^ (1 - 20 * ε) * x ^ ((3 : ℝ) / 7 + ε)) :=
        (fun a b c d e : ℝ => (by ring : 32 * a * b * (c / d) * e = 32 * (a * b / d) * (c * e))) _ _ _ _ _
    _ = 32 * (Q ^ ((9 : ℝ) / 8) * R ^ ((1 : ℝ) / 8)) * x ^ ((10 : ℝ) / 7 - 19 * ε) := by rw [hrew_QR, hx_comb]
    _ ≤ 32 * x ^ ((4 : ℝ) / 7) * x ^ ((10 : ℝ) / 7 - 19 * ε) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ9R_8 (by norm_num)) (Real.rpow_nonneg hx_pos.le _)
    _ = 32 * x ^ (2 - 19 * ε) := by rw [mul_assoc, ← Real.rpow_add hx_pos]; congr 2; ring
    _ ≤ 32 * x ^ (2 - 15 * ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by norm_num)


lemma h5TripleDivisorMain_case_B_ineqs {x ε Q R N₁ M : ℝ}
    (hx : 16 ≤ x) (hε : 0 < ε) (hQ : 1 / 2 ≤ Q) (hR : 1 / 2 ≤ R)
    (hQ7R9 : Q ^ 7 * R ^ 9 < x ^ 4) (hQ9R : Q ^ 9 * R < x ^ ((32 : ℝ) / 7))
    (hN1_ub : N₁ ≤ x ^ ((3 : ℝ) / 7 + ε)) (hM : 1 / 2 ≤ M)
    (hM_ub : M < x ^ (1 - 20 * ε) / (Q * R) ^ ((15 : ℝ) / 8))
    (hCaseB : x ^ (2 - 15 * ε) / (Q ^ 3 * R ^ 3 * M) ≤ N₁) :
    let Q_a : ℝ := 2 * Q
    let R_a : ℝ := 2 * R
    Q_a ^ 3 * R_a ^ 2 * M * N₁ ≤ 32 * x ^ (2 - 15 * ε) ∧
    Q_a ^ ((5 : ℝ) / 2) * R_a ^ 3 * M / (x * N₁) ≤ 64 * x ^ (-(15 * ε)) ∧
    Q_a ^ ((7 : ℝ) / 2) * R_a ^ 3 * M ^ 2 ≤ 256 * x ^ (2 - 15 * ε) := by
  intro Q_a R_a
  have hx_pos : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hR_pos : 0 < R := by linarith only [hR]
  have hQR_pos : 0 < Q * R := mul_pos hQ_pos hR_pos
  have hM_pos : 0 < M := by linarith only [hM]
  have hN1_pos : 0 < N₁ := lt_of_lt_of_le
    (div_pos (Real.rpow_pos_of_pos hx_pos _) (mul_pos (mul_pos (pow_pos hQ_pos 3) (pow_pos hR_pos 3)) hM_pos)) hCaseB
  have hM2 : M ^ 2 ≤ x ^ (2 - 40 * ε) / (Q * R) ^ ((15 : ℝ) / 4) := by
    have h1 := pow_le_pow_left₀ hM_pos.le hM_ub.le 2
    rw [div_pow, ← Real.rpow_natCast (x ^ _) 2, ← Real.rpow_mul hx_pos.le,
      ← Real.rpow_natCast ((Q * R) ^ _) 2, ← Real.rpow_mul hQR_pos.le,
      show (1 - 20 * ε) * ((2 : ℕ) : ℝ) = 2 - 40 * ε by push_cast; ring,
      show ((15 : ℝ) / 8) * ((2 : ℕ) : ℝ) = (15 : ℝ) / 4 by norm_num] at h1
    exact h1
  refine ⟨case_B_term1 hx hε hQ hR hQ9R hN1_ub hM_ub hN1_pos, ?_, ?_⟩
  ·
    have h2_52 : (2 : ℝ) ^ ((5 : ℝ) / 2) ≤ 8 := by
      calc (2 : ℝ) ^ ((5 : ℝ) / 2) ≤ (2 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 8 := by norm_num
    have hQ7R9_4 : Q ^ ((7 : ℝ) / 4) * R ^ ((9 : ℝ) / 4) ≤ x := by
      have h1 := Real.rpow_le_rpow (by positivity) hQ7R9.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast Q 7, ← Real.rpow_natCast R 9,
        ← Real.rpow_natCast x 4, ← Real.rpow_mul hQ_pos.le, ← Real.rpow_mul hR_pos.le,
        ← Real.rpow_mul hx_pos.le, show ((7 : ℕ) : ℝ) * (1 / 4) = (7 : ℝ) / 4 by norm_num,
        show ((9 : ℕ) : ℝ) * (1 / 4) = (9 : ℝ) / 4 by norm_num,
        show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at h1
      exact h1
    have hinvN : 1 / N₁ ≤ Q ^ 3 * R ^ 3 * M / x ^ (2 - 15 * ε) := by
      rw [div_le_div_iff₀ hN1_pos (Real.rpow_pos_of_pos hx_pos _), one_mul]
      have := (div_le_iff₀ (by positivity : 0 < Q ^ 3 * R ^ 3 * M)).mp hCaseB; linarith
    have hrew_QR : Q ^ ((5 : ℝ) / 2) * R ^ 3 * (Q ^ 3 * R ^ 3) / (Q * R) ^ ((15 : ℝ) / 4) =
        Q ^ ((7 : ℝ) / 4) * R ^ ((9 : ℝ) / 4) := by
      rw [Real.mul_rpow hQ_pos.le hR_pos.le, ← Real.rpow_natCast Q 3, ← Real.rpow_natCast R 3,
        div_eq_iff (by positivity)]
      calc Q ^ ((5 : ℝ) / 2) * R ^ (3 : ℝ) * (Q ^ (3 : ℝ) * R ^ (3 : ℝ))
          = (Q ^ ((7 : ℝ) / 4) * Q ^ ((15 : ℝ) / 4)) * (R ^ ((9 : ℝ) / 4) * R ^ ((15 : ℝ) / 4)) := by
            rw [← Real.rpow_add hQ_pos, ← Real.rpow_add hR_pos]
            have hQsum : Q ^ ((5 : ℝ) / 2) * Q ^ (3 : ℝ) = Q ^ ((11 : ℝ) / 2) := by
              rw [← Real.rpow_add hQ_pos]; congr 1; norm_num
            have hRsum : R ^ (3 : ℝ) * R ^ (3 : ℝ) = R ^ (6 : ℝ) := by
              rw [← Real.rpow_add hR_pos]; congr 1; norm_num
            calc Q ^ ((5 : ℝ) / 2) * R ^ (3 : ℝ) * (Q ^ (3 : ℝ) * R ^ (3 : ℝ))
                = (Q ^ ((5 : ℝ) / 2) * Q ^ (3 : ℝ)) * (R ^ (3 : ℝ) * R ^ (3 : ℝ)) := by ring
              _ = Q ^ ((11 : ℝ) / 2) * R ^ (6 : ℝ) := by rw [hQsum, hRsum]
              _ = _ := by congr 1 <;> [congr 1; congr 1] <;> norm_num
        _ = _ := by ring
    have hQa_le : Q_a ^ ((5 : ℝ) / 2) * R_a ^ 3 ≤ 64 * Q ^ ((5 : ℝ) / 2) * R ^ 3 := by
      dsimp only [Q_a, R_a]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hQ_pos.le, mul_pow]
      have h1 : (2 : ℝ) ^ ((5 : ℝ) / 2) * (2 : ℝ) ^ 3 ≤ 64 := by linarith only [h2_52]
      calc (2 : ℝ) ^ ((5 : ℝ) / 2) * Q ^ ((5 : ℝ) / 2) * ((2 : ℝ) ^ 3 * R ^ 3)
          = ((2 : ℝ) ^ ((5 : ℝ) / 2) * (2 : ℝ) ^ 3) * (Q ^ ((5 : ℝ) / 2) * R ^ 3) :=
              (fun a b c d : ℝ => (by ring : a * b * (c * d) = (a * c) * (b * d))) _ _ _ _
        _ ≤ 64 * (Q ^ ((5 : ℝ) / 2) * R ^ 3) :=
              mul_le_mul_of_nonneg_right h1 (mul_nonneg (Real.rpow_nonneg hQ_pos.le _) (pow_nonneg hR_pos.le 3))
        _ = 64 * Q ^ ((5 : ℝ) / 2) * R ^ 3 := (mul_assoc _ _ _).symm
    have hx_comb : x ^ (2 - 40 * ε) / (x * x ^ (2 - 15 * ε)) = x ^ (-(1 + 25 * ε)) := by
      have hden : x * x ^ (2 - 15 * ε) = x ^ (3 - 15 * ε) := by
        (conv_lhs => arg 1; rw [← Real.rpow_one x])
        rw [← Real.rpow_add hx_pos]; congr 1; ring
      rw [hden, ← Real.rpow_sub hx_pos]; congr 1; ring
    have hQ52_nn : 0 ≤ Q ^ ((5 : ℝ) / 2) := Real.rpow_nonneg hQ_pos.le _
    have hR3_nn : 0 ≤ R ^ 3 := pow_nonneg hR_pos.le 3
    have hQR3_nn : 0 ≤ Q ^ 3 * R ^ 3 := mul_nonneg (pow_nonneg hQ_pos.le 3) hR3_nn
    have hx15_nn : 0 ≤ x ^ (2 - 15 * ε) := Real.rpow_nonneg hx_pos.le _
    calc
      Q_a ^ ((5 : ℝ) / 2) * R_a ^ 3 * M / (x * N₁)
        = (Q_a ^ ((5 : ℝ) / 2) * R_a ^ 3) * (M / x) * (1 / N₁) :=
            (fun a b c d e : ℝ => (by ring : a * b * c / (d * e) = a * b * (c / d) * (1 / e))) _ _ _ _ _
      _ ≤ (64 * Q ^ ((5 : ℝ) / 2) * R ^ 3) * (M / x) * (Q ^ 3 * R ^ 3 * M / x ^ (2 - 15 * ε)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hQa_le (div_nonneg hM_pos.le hx_pos.le)) hinvN
            (div_nonneg zero_le_one hN1_pos.le)
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hQ52_nn) hR3_nn) (div_nonneg hM_pos.le hx_pos.le))
      _ = 64 * (Q ^ ((5 : ℝ) / 2) * R ^ 3 * (Q ^ 3 * R ^ 3)) * M ^ 2 / (x * x ^ (2 - 15 * ε)) :=
            (fun a b c m xx xp : ℝ => (by ring : 64 * a * b * (m / xx) * (c * m / xp) = 64 * (a * b * c) * m ^ 2 / (xx * xp))) _ _ _ _ _ _
      _ ≤ 64 * (Q ^ ((5 : ℝ) / 2) * R ^ 3 * (Q ^ 3 * R ^ 3)) * (x ^ (2 - 40 * ε) / (Q * R) ^ ((15 : ℝ) / 4)) /
            (x * x ^ (2 - 15 * ε)) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hM2 (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hQ52_nn hR3_nn) hQR3_nn)))
            (mul_nonneg hx_pos.le hx15_nn)
      _ = 64 * (Q ^ ((5 : ℝ) / 2) * R ^ 3 * (Q ^ 3 * R ^ 3) / (Q * R) ^ ((15 : ℝ) / 4)) *
            (x ^ (2 - 40 * ε) / (x * x ^ (2 - 15 * ε))) :=
            (fun a b c d : ℝ => (by ring : 64 * a * (b / c) / d = 64 * (a / c) * (b / d))) _ _ _ _
      _ = 64 * (Q ^ ((7 : ℝ) / 4) * R ^ ((9 : ℝ) / 4)) * x ^ (-(1 + 25 * ε)) := by rw [hrew_QR, hx_comb]
      _ ≤ 64 * x * x ^ (-(1 + 25 * ε)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ7R9_4 (by norm_num)) (Real.rpow_nonneg hx_pos.le _)
      _ = 64 * x ^ (-(25 * ε)) := by
          rw [mul_assoc]; (conv_lhs => arg 2; arg 1; rw [← Real.rpow_one x])
          rw [← Real.rpow_add hx_pos]; congr 2; ring
      _ ≤ 64 * x ^ (-(15 * ε)) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by norm_num)
  ·
    have h2_72 : (2 : ℝ) ^ ((7 : ℝ) / 2) ≤ 16 := by
      calc (2 : ℝ) ^ ((7 : ℝ) / 2) ≤ (2 : ℝ) ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 16 := by norm_num
    have hQ72_nn : 0 ≤ Q ^ ((7 : ℝ) / 2) := Real.rpow_nonneg hQ_pos.le _
    have hR3_nn : 0 ≤ R ^ 3 := pow_nonneg hR_pos.le 3
    have hQa_le : Q_a ^ ((7 : ℝ) / 2) * R_a ^ 3 ≤ 128 * Q ^ ((7 : ℝ) / 2) * R ^ 3 := by
      dsimp only [Q_a, R_a]
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hQ_pos.le, mul_pow]
      have h1 : (2 : ℝ) ^ ((7 : ℝ) / 2) * (2 : ℝ) ^ 3 ≤ 128 := by linarith only [h2_72]
      calc (2 : ℝ) ^ ((7 : ℝ) / 2) * Q ^ ((7 : ℝ) / 2) * ((2 : ℝ) ^ 3 * R ^ 3)
          = ((2 : ℝ) ^ ((7 : ℝ) / 2) * (2 : ℝ) ^ 3) * (Q ^ ((7 : ℝ) / 2) * R ^ 3) :=
              (fun a b c d : ℝ => (by ring : a * b * (c * d) = (a * c) * (b * d))) _ _ _ _
        _ ≤ 128 * (Q ^ ((7 : ℝ) / 2) * R ^ 3) := mul_le_mul_of_nonneg_right h1 (mul_nonneg hQ72_nn hR3_nn)
        _ = 128 * Q ^ ((7 : ℝ) / 2) * R ^ 3 := (mul_assoc _ _ _).symm
    have hQR_neg : Q ^ ((7 : ℝ) / 2) * R ^ 3 / (Q * R) ^ ((15 : ℝ) / 4) ≤ 2 := by
      have hrew : Q ^ ((7 : ℝ) / 2) * R ^ 3 / (Q * R) ^ ((15 : ℝ) / 4) =
          (2 * Q) ^ (-(1 : ℝ) / 4) * (2 * R) ^ (-(3 : ℝ) / 4) * 2 := by
        rw [Real.mul_rpow hQ_pos.le hR_pos.le,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hQ_pos.le,
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR_pos.le,
          ← Real.rpow_natCast R 3,
          div_eq_iff (mul_pos (Real.rpow_pos_of_pos hQ_pos _) (Real.rpow_pos_of_pos hR_pos _)).ne']
        have h2p : (2 : ℝ) ^ (-(1 : ℝ) / 4) * (2 : ℝ) ^ (-(3 : ℝ) / 4) * 2 = 1 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          norm_num
        have hQp : Q ^ (-(1 : ℝ) / 4) * Q ^ ((15 : ℝ) / 4) = Q ^ ((7 : ℝ) / 2) := by
          rw [← Real.rpow_add hQ_pos]; congr 1; norm_num
        have hRp : R ^ (-(3 : ℝ) / 4) * R ^ ((15 : ℝ) / 4) = R ^ (3 : ℝ) := by
          rw [← Real.rpow_add hR_pos]; congr 1; norm_num
        calc Q ^ ((7 : ℝ) / 2) * R ^ (3 : ℝ)
            = 1 * (Q ^ (-(1 : ℝ) / 4) * Q ^ ((15 : ℝ) / 4)) * (R ^ (-(3 : ℝ) / 4) * R ^ ((15 : ℝ) / 4)) := by
              rw [one_mul, hQp, hRp]
          _ = ((2 : ℝ) ^ (-(1 : ℝ) / 4) * (2 : ℝ) ^ (-(3 : ℝ) / 4) * 2) *
                (Q ^ (-(1 : ℝ) / 4) * Q ^ ((15 : ℝ) / 4)) * (R ^ (-(3 : ℝ) / 4) * R ^ ((15 : ℝ) / 4)) := by rw [h2p]
          _ = _ := (fun c1 c2 q1 q2 r1 r2 : ℝ => (by ring :
                (c1 * c2 * 2) * (q1 * q2) * (r1 * r2) = c1 * q1 * (c2 * r1) * 2 * (q2 * r2))) _ _ _ _ _ _
      rw [hrew]
      have h1 : (2 * Q) ^ (-(1 : ℝ) / 4) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hQ]) (by norm_num)
      have h2 : (2 * R) ^ (-(3 : ℝ) / 4) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hR]) (by norm_num)
      have h3 := mul_le_mul_of_nonneg_right
        (mul_le_mul h1 h2 (Real.rpow_nonneg (by linarith only [hR]) _) zero_le_one) (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [h3]
    have hx_le : x ^ (2 - 40 * ε) ≤ x ^ (2 - 15 * ε) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])
    calc
      Q_a ^ ((7 : ℝ) / 2) * R_a ^ 3 * M ^ 2
        ≤ 128 * Q ^ ((7 : ℝ) / 2) * R ^ 3 * (x ^ (2 - 40 * ε) / (Q * R) ^ ((15 : ℝ) / 4)) :=
          mul_le_mul hQa_le hM2 (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hQ72_nn) hR3_nn)
      _ = 128 * (Q ^ ((7 : ℝ) / 2) * R ^ 3 / (Q * R) ^ ((15 : ℝ) / 4)) * x ^ (2 - 40 * ε) :=
          (fun a b c d : ℝ => (by ring : 128 * a * b * (c / d) = 128 * (a * b / d) * c)) _ _ _ _
      _ ≤ 128 * 2 * x ^ (2 - 15 * ε) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hQR_neg (by norm_num)) hx_le
            (Real.rpow_nonneg hx_pos.le _) (by norm_num)
      _ = 256 * x ^ (2 - 15 * ε) := by rw [show (128 : ℝ) * 2 = 256 by norm_num]



lemma h5TripleDivisorMain_k3_term_algebra_bound
    {x ε c₁ Q R N₁ N₂ N₃ M Q_a R_a C_k3 C_1 C_2 C_3 S_H Y_d : ℝ}
    {Q₁_lo Q₁_hi Q₂_lo Q₂_hi H₁ H₂ H₃ M_max d₀ d₁ e₁ e₂ e₃ a₁ a₂ : ℕ}
    (hx : 16 ≤ x) (_hε : 0 < ε) (hc₁ : 0 < c₁)
    (hQ : 1 / 2 ≤ Q) (hR : 1 / 2 ≤ R)
    (hN3_pos : 0 < N₃) (hN32 : N₃ ≤ N₂) (hN21 : N₂ ≤ N₁) (hM : 1 / 2 ≤ M)
    (hprod_lo : c₁ * x ≤ N₁ * N₂ * N₃ * M)
    (hQa_pos : 0 < Q_a) (hRa_pos : 0 < R_a)
    (hQR_le_QaRa : Q * R ≤ Q_a * R_a) (hRa_le : R_a ≤ 4 * Q * R)
    (hCk3 : 0 < C_k3) (hC1 : 0 < C_1) (hC2 : 0 < C_2) (hC3 : 0 < C_3)
    (hSH : 1 ≤ S_H) (hYd : 1 ≤ Y_d)
    (hQ1_lo : 1 ≤ Q₁_lo) (hQ1_le : Q₁_lo ≤ Q₁_hi) (hQ1_rat : Q₁_hi ≤ 4 * Q₁_lo)
    (hQ2_lo : 1 ≤ Q₂_lo) (hQ2_le : Q₂_lo ≤ Q₂_hi) (hQ2_rat : Q₂_hi ≤ 4 * Q₂_lo)
    (hd0 : 1 ≤ d₀) (hd1 : 1 ≤ d₁) (he1 : e₁ ∣ d₁) (he2 : e₂ ∣ d₁) (he3 : e₃ ∣ d₁)
    (ha1 : 1 ≤ a₁) (ha2 : 1 ≤ a₂) (ha12 : a₁ * a₂ = d₀ * d₁)
    (hQ1a : (Q₁_hi : ℝ) * (a₁ : ℝ) ≤ Q_a) (hQ2a : (Q₂_hi : ℝ) * (a₂ : ℝ) ≤ R_a)
    (hH1' : 1 ≤ H₁ / (d₀ * e₁)) (hH2' : 1 ≤ H₂ / (d₀ * e₂)) (hH3' : 1 ≤ H₃ / (d₀ * e₃))
    (hMmax : 1 ≤ M_max)
    (hH1_ub : (H₁ : ℝ) ≤ S_H * (Q * R) / N₃)
    (hH2_ub : (H₂ : ℝ) ≤ S_H * (Q * R) / N₂)
    (hH3_ub : (H₃ : ℝ) ≤ S_H * (Q * R) / N₁)
    (hM_ub : (M_max : ℝ) ≤ 2 * Y_d * M)
    (hI1 : Q_a ^ 3 * R_a ^ 2 * M * N₁ ≤ C_1 * x ^ (2 - 15 * ε))
    (hI2 : Q_a ^ ((5 : ℝ) / 2) * R_a ^ 3 * M / (x * N₁) ≤ C_2 * x ^ (-(15 * ε)))
    (hI3 : Q_a ^ ((7 : ℝ) / 2) * R_a ^ 3 * M ^ 2 ≤ C_3 * x ^ (2 - 15 * ε)) :
    let H₁' := H₁ / (d₀ * e₁)
    let H₂' := H₂ / (d₀ * e₂)
    let H₃' := H₃ / (d₀ * e₃)
    let X_k3 : ℝ := ((Q₁_hi * Q₂_hi * M_max * H₁' * H₂' * H₃' : ℕ) : ℝ)
    C_k3 * (Real.log ((H₁' * H₂' : ℕ) : ℝ) + 1) * X_k3 ^ (ε / 100) *
      ((Q₁_hi : ℝ) ^ 2 * (Q₂_hi : ℝ) * (M_max : ℝ) * (H₁' : ℝ) ^ 2 * (H₂' : ℝ) ^ 2 * (H₃' : ℝ) +
       (Q₁_hi : ℝ) ^ ((5 : ℝ) / 2) * (Q₂_hi : ℝ) ^ 3 * (M_max : ℝ) ^ 2 * (H₁' : ℝ) * (H₂' : ℝ) * (H₃' : ℝ) ^ 2 +
       ((Q₁_hi : ℝ) ^ 2 / Real.sqrt (Q₁_lo : ℝ)) * ((Q₂_hi : ℝ) ^ 2 / (Q₂_lo : ℝ)) *
         (Real.log (Q₂_hi : ℝ) + 1) * (M_max : ℝ) ^ 2 * (H₁' : ℝ) ^ 2 * (H₂' : ℝ) ^ 2 * (H₃' : ℝ) ^ 2) ≤
    C_k3 * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * (Real.log (4 * Q * R) + 1) * X_k3 ^ (ε / 100) *
      (32 * (C_1 + C_2 + C_3) * S_H ^ 6 * Y_d ^ 2 / min (c₁ ^ 2) c₁) *
      (M ^ 2 * (Q * R) ^ 4 * x ^ (-(15 * ε))) *
      ((d₁ : ℝ) / ((d₀ : ℝ) ^ 2 * ((e₁ * e₂ * e₃ : ℕ) : ℝ))) ^ 2 := by
  intro H₁' H₂' H₃' X_k3
  have hx_pos : 0 < x := by linarith
  have hQ_pos : 0 < Q := by linarith
  have hR_pos : 0 < R := by linarith
  have hQR_pos : 0 < Q * R := mul_pos hQ_pos hR_pos
  have hM_pos : 0 < M := by linarith
  have hN2_pos : 0 < N₂ := lt_of_lt_of_le hN3_pos hN32
  have hN1_pos : 0 < N₁ := lt_of_lt_of_le hN2_pos hN21
  have he1_pos : 0 < e₁ := Nat.pos_of_dvd_of_pos he1 hd1
  have he2_pos : 0 < e₂ := Nat.pos_of_dvd_of_pos he2 hd1
  have he3_pos : 0 < e₃ := Nat.pos_of_dvd_of_pos he3 hd1
  have he1_le : (e₁ : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast Nat.le_of_dvd hd1 he1
  have he2_le : (e₂ : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast Nat.le_of_dvd hd1 he2
  have he3_le : (e₃ : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast Nat.le_of_dvd hd1 he3
  have hd0_pos : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd0
  have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd1
  have ha1_pos : (0 : ℝ) < (a₁ : ℝ) := by exact_mod_cast ha1
  have ha2_pos : (0 : ℝ) < (a₂ : ℝ) := by exact_mod_cast ha2
  have ha12R : (a₁ : ℝ) * (a₂ : ℝ) = (d₀ : ℝ) * (d₁ : ℝ) := by exact_mod_cast ha12
  have hd0_ge1 : (1 : ℝ) ≤ (d₀ : ℝ) := by exact_mod_cast hd0
  have hd1_ge1 : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd1
  have ha1_ge1 : (1 : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast ha1
  have ha2_ge1 : (1 : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast ha2
  have hQ1hi_le : (Q₁_hi : ℝ) ≤ Q_a / (a₁ : ℝ) := (le_div_iff₀ ha1_pos).mpr hQ1a
  have hQ2hi_le : (Q₂_hi : ℝ) ≤ R_a / (a₂ : ℝ) := (le_div_iff₀ ha2_pos).mpr hQ2a
  have hHdiv (H e : ℕ) (he : 0 < e) : ((H / (d₀ * e) : ℕ) : ℝ) ≤ (H : ℝ) / ((d₀ : ℝ) * (e : ℝ)) := by
    rw [le_div_iff₀ (mul_pos hd0_pos (by exact_mod_cast he))]
    exact_mod_cast (Nat.div_mul_le_self H (d₀ * e)).trans_eq (by ring)
  have hH1'_ub : (H₁' : ℝ) ≤ S_H * (Q * R) / (N₃ * (d₀ : ℝ) * (e₁ : ℝ)) :=
    (hHdiv H₁ e₁ he1_pos).trans ((div_le_div_of_nonneg_right hH1_ub (by positivity)).trans_eq (by ring))
  have hH2'_ub : (H₂' : ℝ) ≤ S_H * (Q * R) / (N₂ * (d₀ : ℝ) * (e₂ : ℝ)) :=
    (hHdiv H₂ e₂ he2_pos).trans ((div_le_div_of_nonneg_right hH2_ub (by positivity)).trans_eq (by ring))
  have hH3'_ub : (H₃' : ℝ) ≤ S_H * (Q * R) / (N₁ * (d₀ : ℝ) * (e₃ : ℝ)) :=
    (hHdiv H₃ e₃ he3_pos).trans ((div_le_div_of_nonneg_right hH3_ub (by positivity)).trans_eq (by ring))
  have hinv_N123 : 1 / (N₁ * N₂ * N₃) ≤ M / (c₁ * x) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]; linarith only [hprod_lo]
  have hlogH_le : Real.log ((H₁' * H₂' : ℕ) : ℝ) + 1 ≤ Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1 := by
    have h1 : (0 : ℝ) < ((H₁' * H₂' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hH1' hH2'
    have h2 : ((H₁' * H₂' : ℕ) : ℝ) ≤ ((H₁ * H₂ : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul (Nat.div_le_self _ _) (Nat.div_le_self _ _)
    linarith [Real.log_le_log h1 h2]
  have hlogQ2_le : Real.log (Q₂_hi : ℝ) + 1 ≤ Real.log (4 * Q * R) + 1 := by
    have h1 : (Q₂_hi : ℝ) ≤ 4 * Q * R :=
      hQ2hi_le.trans ((div_le_self hRa_pos.le ha2_ge1).trans hRa_le)
    have hq2pos : (0 : ℝ) < (Q₂_hi : ℝ) := by exact_mod_cast (show 1 ≤ Q₂_hi by omega)
    linarith [Real.log_le_log hq2pos h1]
  have hlog4QR_ge1 : 1 ≤ Real.log (4 * Q * R) + 1 := by
    have h4QR : 1 ≤ 4 * Q * R := by nlinarith only [hQ, hR]
    linarith [Real.log_nonneg h4QR]
  have hmin_pos : 0 < min (c₁ ^ 2) c₁ := lt_min (sq_pos_of_pos hc₁) hc₁
  let F_scale : ℝ := ((d₁ : ℝ) / ((d₀ : ℝ) ^ 2 * ((e₁ * e₂ * e₃ : ℕ) : ℝ))) ^ 2
  have hF_eq : F_scale = (d₁ : ℝ) ^ 2 / ((d₀ : ℝ) ^ 4 * (e₁ : ℝ) ^ 2 * (e₂ : ℝ) ^ 2 * (e₃ : ℝ) ^ 2) := by
    dsimp only [F_scale]; push_cast; ring
  have hx_pow : x ^ (2 - 15 * ε) / x ^ 2 = x ^ (-(15 * ε)) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_sub hx_pos]; congr 1; push_cast; ring

  have hT1 :
      (Q₁_hi : ℝ) ^ 2 * (Q₂_hi : ℝ) * (M_max : ℝ) * (H₁' : ℝ) ^ 2 * (H₂' : ℝ) ^ 2 * (H₃' : ℝ) ≤
      (2 * C_1 * S_H ^ 5 * Y_d / c₁ ^ 2) * (M ^ 2 * (Q * R) ^ 4 * x ^ (-(15 * ε))) * F_scale := by
    have hQ12 : (Q₁_hi : ℝ) ^ 2 * (Q₂_hi : ℝ) ≤ Q_a ^ 2 * R_a / ((a₁ : ℝ) * (d₀ : ℝ) * (d₁ : ℝ)) := by
      have h1 := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ1hi_le 2) hQ2hi_le (Nat.cast_nonneg _) (by positivity)
      refine h1.trans_eq ?_
      rw [div_pow, div_mul_div_comm, show (a₁ : ℝ) ^ 2 * (a₂ : ℝ) = (a₁ : ℝ) * ((a₁ : ℝ) * (a₂ : ℝ)) by ring, ha12R]
      ring
    have hH_prod : (H₁' : ℝ) ^ 2 * (H₂' : ℝ) ^ 2 * (H₃' : ℝ) ≤
        S_H ^ 5 * (Q * R) ^ 5 * N₁ / ((N₁ * N₂ * N₃) ^ 2 * (d₀ : ℝ) ^ 5 * (e₁ : ℝ) ^ 2 * (e₂ : ℝ) ^ 2 * (e₃ : ℝ)) := by
      have h1 := mul_le_mul (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hH1'_ub 2)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hH2'_ub 2) (by positivity) (by positivity))
        hH3'_ub (Nat.cast_nonneg _) (by positivity)
      refine h1.trans_eq ?_
      field_simp [hN1_pos.ne', hN2_pos.ne', hN3_pos.ne', hd0_pos.ne',
        (show (e₁ : ℝ) ≠ 0 by exact_mod_cast he1_pos.ne'),
        (show (e₂ : ℝ) ≠ 0 by exact_mod_cast he2_pos.ne'),
        (show (e₃ : ℝ) ≠ 0 by exact_mod_cast he3_pos.ne')]
    have hfac_d : 1 / ((a₁ : ℝ) * (d₀ : ℝ) * (d₁ : ℝ) * ((d₀ : ℝ) ^ 5 * (e₁ : ℝ) ^ 2 * (e₂ : ℝ) ^ 2 * (e₃ : ℝ))) ≤
        F_scale := by
      rw [hF_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (e₃ : ℝ) ≤ (a₁ : ℝ) * (d₀ : ℝ) ^ 2 * (d₁ : ℝ) ^ 3 := by
        have : (1 : ℝ) ≤ (a₁ : ℝ) * (d₀ : ℝ) ^ 2 * (d₁ : ℝ) ^ 2 :=
          one_le_mul_of_one_le_of_one_le
            (one_le_mul_of_one_le_of_one_le ha1_ge1 (one_le_pow₀ (n := 2) hd0_ge1))
            (one_le_pow₀ (n := 2) hd1_ge1)
        calc (e₃ : ℝ) ≤ (d₁ : ℝ) := he3_le
          _ ≤ (d₁ : ℝ) * ((a₁ : ℝ) * (d₀ : ℝ) ^ 2 * (d₁ : ℝ) ^ 2) := le_mul_of_one_le_right hd1_pos.le this
          _ = (a₁ : ℝ) * (d₀ : ℝ) ^ 2 * (d₁ : ℝ) ^ 3 := by ring
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (d₀ : ℝ) ^ 4 * (e₁ : ℝ) ^ 2 * (e₂ : ℝ) ^ 2 * (e₃ : ℝ))
      linarith only [h2]
    have hN2_inv : 1 / (N₁ * N₂ * N₃) ^ 2 ≤ M ^ 2 / (c₁ ^ 2 * x ^ 2) := by
      have := pow_le_pow_left₀ (by positivity) hinv_N123 2
      simpa only [div_pow, one_pow, mul_pow] using this
    calc
      (Q₁_hi : ℝ) ^ 2 * (Q₂_hi : ℝ) * (M_max : ℝ) * (H₁' : ℝ) ^ 2 * (H₂' : ℝ) ^ 2 * (H₃' : ℝ)
        ≤ (Q_a ^ 2 * R_a / ((a₁ : ℝ) * (d₀ : ℝ) * (d₁ : ℝ))) * (2 * Y_d * M) *
            (S_H ^ 5 * (Q * R) ^ 5 * N₁ / ((N₁ * N₂ * N₃) ^ 2 * (d₀ : ℝ) ^ 5 * (e₁ : ℝ) ^ 2 * (e₂ : ℝ) ^ 2 * (e₃ : ℝ))) := by
          have h12 := mul_le_mul hQ12 hM_ub (Nat.cast_nonneg _) (by positivity)
          have := mul_le_mul h12 hH_prod (by positivity) (by positivity)
          simpa only [mul_assoc] using this
      _ = (2 * S_H ^ 5 * Y_d) * (Q_a ^ 2 * R_a * (Q * R) * M * N₁) * (Q * R) ^ 4 * (1 / (N₁ * N₂ * N₃) ^ 2) *
            (1 / ((a₁ : ℝ) * (d₀ : ℝ) * (d₁ : ℝ) * ((d₀ : ℝ) ^ 5 * (e₁ : ℝ) ^ 2 * (e₂ : ℝ) ^ 2 * (e₃ : ℝ)))) := by ring
      _ ≤ (2 * S_H ^ 5 * Y_d) * (Q_a ^ 3 * R_a ^ 2 * M * N₁) * (Q * R) ^ 4 * (M ^ 2 / (c₁ ^ 2 * x ^ 2)) * F_scale := by
          have hQaRa : Q_a ^ 2 * R_a * (Q * R) * M * N₁ ≤ Q_a ^ 3 * R_a ^ 2 * M * N₁ := by
            have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQR_le_QaRa (by positivity : 0 ≤ M * N₁))
              (by positivity : 0 ≤ Q_a ^ 2 * R_a)
            linarith only [this]
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hQaRa (by positivity)) (by positivity)) hN2_inv (by positivity) (by positivity))
            hfac_d (by positivity) (by positivity)
      _ ≤ (2 * S_H ^ 5 * Y_d) * (C_1 * x ^ (2 - 15 * ε)) * (Q * R) ^ 4 * (M ^ 2 / (c₁ ^ 2 * x ^ 2)) * F_scale := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hI1 (by positivity)) (by positivity)) (by positivity)) (by positivity)
      _ = (2 * C_1 * S_H ^ 5 * Y_d / c₁ ^ 2) * (M ^ 2 * (Q * R) ^ 4 * (x ^ (2 - 15 * ε) / x ^ 2)) * F_scale := by ring
      _ = (2 * C_1 * S_H ^ 5 * Y_d / c₁ ^ 2) * (M ^ 2 * (Q * R) ^ 4 * x ^ (-(15 * ε))) * F_scale := by rw [hx_pow]

  have hT2 :
      (Q₁_hi : ℝ) ^ ((5 : ℝ) / 2) * (Q₂_hi : ℝ) ^ 3 * (M_max : ℝ) ^ 2 * (H₁' : ℝ) * (H₂' : ℝ) * (H₃' : ℝ) ^ 2 ≤
      (4 * C_2 * S_H ^ 4 * Y_d ^ 2 / c₁) * (M ^ 2 * (Q * R) ^ 4 * x ^ (-(15 * ε))) * F_scale := by
    have hQ12 : (Q₁_hi : ℝ) ^ ((5 : ℝ) / 2) * (Q₂_hi : ℝ) ^ 3 ≤
        Q_a ^ ((5 : ℝ) / 2) * R_a ^ 3 / ((a₂ : ℝ) ^ ((1 : ℝ) / 2) * ((d₀ : ℝ) * (d₁ : ℝ)) ^ ((5 : ℝ) / 2)) := by
      have h1 := mul_le_mul (Real.rpow_le_rpow (z := (5 : ℝ) / 2) (Nat.cast_nonneg _) hQ1hi_le (by norm_num))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ2hi_le 3) (by positivity) (by positivity)
      refine h1.trans_eq ?_
      rw [Real.div_rpow hQa_pos.le ha1_pos.le, div_pow, div_mul_div_comm]
      congr 1
      rw [← ha12R, Real.mul_rpow ha1_pos.le ha2_pos.le]
      have ha2_3 : (a₂ : ℝ) ^ 3 = (a₂ : ℝ) ^ ((1 : ℝ) / 2) * (a₂ : ℝ) ^ ((5 : ℝ) / 2) := by
        rw [← Real.rpow_add ha2_pos, ← Real.rpow_natCast (a₂ : ℝ) 3]; congr 1; norm_num
      rw [ha2_3]; ring
    have hH_prod : (H₁' : ℝ) * (H₂' : ℝ) * (H₃' : ℝ) ^ 2 ≤
        S_H ^ 4 * (Q * R) ^ 4 / ((N₁ * N₂ * N₃) * N₁ * (d₀ : ℝ) ^ 4 * (e₁ : ℝ) * (e₂ : ℝ) * (e₃ : ℝ) ^ 2) := by
      have h1 := mul_le_mul (mul_le_mul hH1'_ub hH2'_ub (Nat.cast_nonneg _) (by positivity))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hH3'_ub 2) (by positivity) (by positivity)
      refine h1.trans_eq ?_
      field_simp [hN1_pos.ne', hN2_pos.ne', hN3_pos.ne', hd0_pos.ne',
        (show (e₁ : ℝ) ≠ 0 by exact_mod_cast he1_pos.ne'),
        (show (e₂ : ℝ) ≠ 0 by exact_mod_cast he2_pos.ne'),
        (show (e₃ : ℝ) ≠ 0 by exact_mod_cast he3_pos.ne')]
    have hfac_d : 1 / (((a₂ : ℝ) ^ ((1 : ℝ) / 2) * ((d₀ : ℝ) * (d₁ : ℝ)) ^ ((5 : ℝ) / 2)) *
        ((d₀ : ℝ) ^ 4 * (e₁ : ℝ) * (e₂ : ℝ) * (e₃ : ℝ) ^ 2)) ≤ F_scale := by
      rw [hF_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have hge1_a2 : (1 : ℝ) ≤ (a₂ : ℝ) ^ ((1 : ℝ) / 2) := Real.one_le_rpow ha2_ge1 (by norm_num)
      have hge1_d0 : (1 : ℝ) ≤ (d₀ : ℝ) ^ ((5 : ℝ) / 2) := Real.one_le_rpow hd0_ge1 (by norm_num)
      have hge2_d1 : (d₁ : ℝ) ^ 2 ≤ (d₁ : ℝ) ^ ((5 : ℝ) / 2) := by
        rw [← Real.rpow_natCast (d₁ : ℝ) 2]; exact Real.rpow_le_rpow_of_exponent_le hd1_ge1 (by norm_num)
      have h12 : (e₁ : ℝ) * (e₂ : ℝ) ≤ (d₁ : ℝ) ^ 2 := by
        rw [sq]; exact mul_le_mul he1_le he2_le (Nat.cast_nonneg _) hd1_pos.le
      have hmain : (e₁ : ℝ) * (e₂ : ℝ) ≤ (a₂ : ℝ) ^ ((1 : ℝ) / 2) * ((d₀ : ℝ) * (d₁ : ℝ)) ^ ((5 : ℝ) / 2) := by
        rw [Real.mul_rpow hd0_pos.le hd1_pos.le]
        have hmul1 : (1 : ℝ) * (d₁ : ℝ) ^ 2 ≤
            ((a₂ : ℝ) ^ ((1 : ℝ) / 2) * (d₀ : ℝ) ^ ((5 : ℝ) / 2)) * (d₁ : ℝ) ^ ((5 : ℝ) / 2) :=
          mul_le_mul (one_le_mul_of_one_le_of_one_le hge1_a2 hge1_d0) hge2_d1 (by positivity) (by positivity)
        linarith only [h12, hmul1]
      have h2 := mul_le_mul_of_nonneg_right hmain
        (by positivity : 0 ≤ (d₀ : ℝ) ^ 4 * (d₁ : ℝ) ^ 2 * (e₁ : ℝ) * (e₂ : ℝ) * (e₃ : ℝ) ^ 2)

      have he12_le : (d₁ : ℝ) ^ 2 * (e₁ : ℝ) * (e₂ : ℝ) ≤ (d₁ : ℝ) ^ 2 * ((a₂ : ℝ) ^ ((1 : ℝ) / 2) * ((d₀ : ℝ) * (d₁ : ℝ)) ^ ((5 : ℝ) / 2)) := by
        have := mul_le_mul_of_nonneg_left hmain (sq_nonneg (d₁ : ℝ))
        linarith only [this]
      have hfinal := mul_le_mul_of_nonneg_right he12_le
        (by positivity : 0 ≤ (d₀ : ℝ) ^ 4 * (e₁ : ℝ) * (e₂ : ℝ) * (e₃ : ℝ) ^ 2)

      have h1d1 : (1 : ℝ) ≤ (d₁ : ℝ) ^ 2 := one_le_pow₀ hd1_ge1
      have hstep0 := mul_le_mul_of_nonneg_right h1d1 (by positivity : 0 ≤ (d₀ : ℝ) ^ 4 * (e₁ : ℝ) ^ 2 * (e₂ : ℝ) ^ 2 * (e₃ : ℝ) ^ 2)
      linarith only [hstep0, hfinal]
    calc
      (Q₁_hi : ℝ) ^ ((5 : ℝ) / 2) * (Q₂_hi : ℝ) ^ 3 * (M_max : ℝ) ^ 2 * (H₁' : ℝ) * (H₂' : ℝ) * (H₃' : ℝ) ^ 2
        ≤ (Q_a ^ ((5 : ℝ) / 2) * R_a ^ 3 / ((a₂ : ℝ) ^ ((1 : ℝ) / 2) * ((d₀ : ℝ) * (d₁ : ℝ)) ^ ((5 : ℝ) / 2))) *
            (2 * Y_d * M) ^ 2 *
            (S_H ^ 4 * (Q * R) ^ 4 / ((N₁ * N₂ * N₃) * N₁ * (d₀ : ℝ) ^ 4 * (e₁ : ℝ) * (e₂ : ℝ) * (e₃ : ℝ) ^ 2)) := by
          have hM2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_ub 2
          have h12 := mul_le_mul hQ12 hM2 (by positivity) (by positivity)
          have := mul_le_mul h12 hH_prod (by positivity) (by positivity)
          simpa only [mul_assoc] using this
      _ = (4 * S_H ^ 4 * Y_d ^ 2) * (Q_a ^ ((5 : ℝ) / 2) * R_a ^ 3 / N₁) * M ^ 2 * (Q * R) ^ 4 *
            (1 / (N₁ * N₂ * N₃)) *
            (1 / (((a₂ : ℝ) ^ ((1 : ℝ) / 2) * ((d₀ : ℝ) * (d₁ : ℝ)) ^ ((5 : ℝ) / 2)) *
              ((d₀ : ℝ) ^ 4 * (e₁ : ℝ) * (e₂ : ℝ) * (e₃ : ℝ) ^ 2))) := by ring
      _ ≤ (4 * S_H ^ 4 * Y_d ^ 2) * (Q_a ^ ((5 : ℝ) / 2) * R_a ^ 3 / N₁) * M ^ 2 * (Q * R) ^ 4 *
            (M / (c₁ * x)) * F_scale :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinv_N123 (by positivity)) hfac_d (by positivity) (by positivity)
      _ = (4 * S_H ^ 4 * Y_d ^ 2 / c₁) * (Q_a ^ ((5 : ℝ) / 2) * R_a ^ 3 * M / (x * N₁)) *
            (M ^ 2 * (Q * R) ^ 4) * F_scale := by ring
      _ ≤ (4 * S_H ^ 4 * Y_d ^ 2 / c₁) * (C_2 * x ^ (-(15 * ε))) * (M ^ 2 * (Q * R) ^ 4) * F_scale :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hI2 (by positivity)) (by positivity)) (by positivity)
      _ = (4 * C_2 * S_H ^ 4 * Y_d ^ 2 / c₁) * (M ^ 2 * (Q * R) ^ 4 * x ^ (-(15 * ε))) * F_scale := by ring

  have hT3 :
      ((Q₁_hi : ℝ) ^ 2 / Real.sqrt (Q₁_lo : ℝ)) * ((Q₂_hi : ℝ) ^ 2 / (Q₂_lo : ℝ)) *
        (Real.log (Q₂_hi : ℝ) + 1) * (M_max : ℝ) ^ 2 * (H₁' : ℝ) ^ 2 * (H₂' : ℝ) ^ 2 * (H₃' : ℝ) ^ 2 ≤
      (32 * C_3 * S_H ^ 6 * Y_d ^ 2 / c₁ ^ 2) * (Real.log (4 * Q * R) + 1) *
        (M ^ 2 * (Q * R) ^ 4 * x ^ (-(15 * ε))) * F_scale := by
    have hQ1_32 : (Q₁_hi : ℝ) ^ 2 / Real.sqrt (Q₁_lo : ℝ) ≤ 2 * (Q₁_hi : ℝ) ^ ((3 : ℝ) / 2) := by
      have hq1lo_pos : (0 : ℝ) < (Q₁_lo : ℝ) := by exact_mod_cast hQ1_lo
      have hq1hi_pos : (0 : ℝ) < (Q₁_hi : ℝ) := by exact_mod_cast (show 1 ≤ Q₁_hi by omega)
      have hrat : Real.sqrt (Q₁_hi : ℝ) ≤ 2 * Real.sqrt (Q₁_lo : ℝ) := by
        have h1 : (Q₁_hi : ℝ) ≤ 4 * (Q₁_lo : ℝ) := by exact_mod_cast hQ1_rat
        calc Real.sqrt (Q₁_hi : ℝ) ≤ Real.sqrt (4 * (Q₁_lo : ℝ)) := Real.sqrt_le_sqrt h1
          _ = 2 * Real.sqrt (Q₁_lo : ℝ) := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hq1lo_pos)]
      have hpow : (Q₁_hi : ℝ) ^ 2 = (Q₁_hi : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Q₁_hi : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq1hi_pos, ← Real.rpow_natCast (Q₁_hi : ℝ) 2]; congr 1; norm_num
      rw [hpow]
      calc (Q₁_hi : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Q₁_hi : ℝ)
          ≤ (Q₁_hi : ℝ) ^ ((3 : ℝ) / 2) * (2 * Real.sqrt (Q₁_lo : ℝ)) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
        _ = 2 * (Q₁_hi : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (Q₁_lo : ℝ) := by ring
    have hQ2_1 : (Q₂_hi : ℝ) ^ 2 / (Q₂_lo : ℝ) ≤ 4 * (Q₂_hi : ℝ) := by
      have hq2lo_pos : (0 : ℝ) < (Q₂_lo : ℝ) := by exact_mod_cast hQ2_lo
      rw [div_le_iff₀ hq2lo_pos]
      have h1 : (Q₂_hi : ℝ) ≤ 4 * (Q₂_lo : ℝ) := by exact_mod_cast hQ2_rat
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Q₂_hi)
      linarith only [this]
    have hQ12 : ((Q₁_hi : ℝ) ^ 2 / Real.sqrt (Q₁_lo : ℝ)) * ((Q₂_hi : ℝ) ^ 2 / (Q₂_lo : ℝ)) ≤
        8 * Q_a ^ ((3 : ℝ) / 2) * R_a / ((a₁ : ℝ) ^ ((1 : ℝ) / 2) * (d₀ : ℝ) * (d₁ : ℝ)) := by
      have h1 := mul_le_mul (hQ1_32.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hQ1hi_le (by norm_num)) (by norm_num)))
        (hQ2_1.trans (mul_le_mul_of_nonneg_left hQ2hi_le (by norm_num))) (by positivity) (by positivity)
      refine h1.trans_eq ?_
      rw [Real.div_rpow hQa_pos.le ha1_pos.le]
      have ha1_32 : (a₁ : ℝ) ^ ((3 : ℝ) / 2) = (a₁ : ℝ) ^ ((1 : ℝ) / 2) * (a₁ : ℝ) := by
        conv_rhs => arg 2; rw [← Real.rpow_one (a₁ : ℝ)]
        rw [← Real.rpow_add ha1_pos]; congr 1; norm_num
      have hden : (a₁ : ℝ) ^ ((3 : ℝ) / 2) * (a₂ : ℝ) = (a₁ : ℝ) ^ ((1 : ℝ) / 2) * (d₀ : ℝ) * (d₁ : ℝ) := by
        rw [ha1_32, mul_assoc, ha12R]; ring
      have hrew_q12 : (2 * (Q_a ^ ((3 : ℝ) / 2) / (a₁ : ℝ) ^ ((3 : ℝ) / 2))) * (4 * (R_a / (a₂ : ℝ))) =
          8 * Q_a ^ ((3 : ℝ) / 2) * R_a / ((a₁ : ℝ) ^ ((3 : ℝ) / 2) * (a₂ : ℝ)) := by ring
      rw [hrew_q12, hden]
    have hH_prod : (H₁' : ℝ) ^ 2 * (H₂' : ℝ) ^ 2 * (H₃' : ℝ) ^ 2 ≤
        S_H ^ 6 * (Q * R) ^ 6 / ((N₁ * N₂ * N₃) ^ 2 * (d₀ : ℝ) ^ 6 * (e₁ : ℝ) ^ 2 * (e₂ : ℝ) ^ 2 * (e₃ : ℝ) ^ 2) := by
      have h1 := mul_le_mul (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hH1'_ub 2)
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hH2'_ub 2) (by positivity) (by positivity))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hH3'_ub 2) (by positivity) (by positivity)
      refine h1.trans_eq ?_
      field_simp [hN1_pos.ne', hN2_pos.ne', hN3_pos.ne', hd0_pos.ne',
        (show (e₁ : ℝ) ≠ 0 by exact_mod_cast he1_pos.ne'),
        (show (e₂ : ℝ) ≠ 0 by exact_mod_cast he2_pos.ne'),
        (show (e₃ : ℝ) ≠ 0 by exact_mod_cast he3_pos.ne')]
    have hfac_d : 1 / (((a₁ : ℝ) ^ ((1 : ℝ) / 2) * (d₀ : ℝ) * (d₁ : ℝ)) *
        ((d₀ : ℝ) ^ 6 * (e₁ : ℝ) ^ 2 * (e₂ : ℝ) ^ 2 * (e₃ : ℝ) ^ 2)) ≤ F_scale := by
      rw [hF_eq, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (1 : ℝ) ≤ (a₁ : ℝ) ^ ((1 : ℝ) / 2) * (d₀ : ℝ) ^ 3 * (d₁ : ℝ) ^ 3 :=
        one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow ha1_ge1 (by norm_num)) (one_le_pow₀ (n := 3) hd0_ge1))
          (one_le_pow₀ (n := 3) hd1_ge1)
      have h2 := mul_le_mul_of_nonneg_right h1
        (by positivity : 0 ≤ (d₀ : ℝ) ^ 4 * (e₁ : ℝ) ^ 2 * (e₂ : ℝ) ^ 2 * (e₃ : ℝ) ^ 2)
      linarith only [h2]
    have hN2_inv : 1 / (N₁ * N₂ * N₃) ^ 2 ≤ M ^ 2 / (c₁ ^ 2 * x ^ 2) := by
      have := pow_le_pow_left₀ (by positivity) hinv_N123 2
      simpa only [div_pow, one_pow, mul_pow] using this
    have hQR2 : (Q * R) ^ 2 ≤ (Q_a * R_a) ^ 2 := pow_le_pow_left₀ hQR_pos.le hQR_le_QaRa 2
    have hQ72 : Q_a ^ ((3 : ℝ) / 2) * R_a * (Q_a * R_a) ^ 2 = Q_a ^ ((7 : ℝ) / 2) * R_a ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast Q_a 2]
      calc Q_a ^ ((3 : ℝ) / 2) * R_a * (Q_a ^ (2 : ℝ) * R_a ^ 2)
          = (Q_a ^ ((3 : ℝ) / 2) * Q_a ^ (2 : ℝ)) * R_a ^ 3 := by ring
        _ = Q_a ^ ((7 : ℝ) / 2) * R_a ^ 3 := by rw [← Real.rpow_add hQa_pos]; congr 2; norm_num
    calc
      ((Q₁_hi : ℝ) ^ 2 / Real.sqrt (Q₁_lo : ℝ)) * ((Q₂_hi : ℝ) ^ 2 / (Q₂_lo : ℝ)) *
          (Real.log (Q₂_hi : ℝ) + 1) * (M_max : ℝ) ^ 2 * (H₁' : ℝ) ^ 2 * (H₂' : ℝ) ^ 2 * (H₃' : ℝ) ^ 2
        ≤ (8 * Q_a ^ ((3 : ℝ) / 2) * R_a / ((a₁ : ℝ) ^ ((1 : ℝ) / 2) * (d₀ : ℝ) * (d₁ : ℝ))) *
            (Real.log (4 * Q * R) + 1) * (2 * Y_d * M) ^ 2 *
            (S_H ^ 6 * (Q * R) ^ 6 / ((N₁ * N₂ * N₃) ^ 2 * (d₀ : ℝ) ^ 6 * (e₁ : ℝ) ^ 2 * (e₂ : ℝ) ^ 2 * (e₃ : ℝ) ^ 2)) := by
          have hM2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM_ub 2
          have hlog_nn : 0 ≤ Real.log (Q₂_hi : ℝ) + 1 := by
            linarith [Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q₂_hi by omega) : (1 : ℝ) ≤ (Q₂_hi : ℝ))]
          have h12 := mul_le_mul hQ12 hlogQ2_le hlog_nn (by positivity)
          have h123 := mul_le_mul h12 hM2 (by positivity) (by positivity)
          have := mul_le_mul h123 hH_prod (by positivity) (by positivity)
          simpa only [mul_assoc] using this
      _ = (32 * S_H ^ 6 * Y_d ^ 2) * (Real.log (4 * Q * R) + 1) *
            (Q_a ^ ((3 : ℝ) / 2) * R_a * (Q * R) ^ 2 * M ^ 2) * (Q * R) ^ 4 * (1 / (N₁ * N₂ * N₃) ^ 2) *
            (1 / (((a₁ : ℝ) ^ ((1 : ℝ) / 2) * (d₀ : ℝ) * (d₁ : ℝ)) *
              ((d₀ : ℝ) ^ 6 * (e₁ : ℝ) ^ 2 * (e₂ : ℝ) ^ 2 * (e₃ : ℝ) ^ 2))) := by ring
      _ ≤ (32 * S_H ^ 6 * Y_d ^ 2) * (Real.log (4 * Q * R) + 1) *
            (Q_a ^ ((7 : ℝ) / 2) * R_a ^ 3 * M ^ 2) * (Q * R) ^ 4 * (M ^ 2 / (c₁ ^ 2 * x ^ 2)) * F_scale := by
          have hQstep : Q_a ^ ((3 : ℝ) / 2) * R_a * (Q * R) ^ 2 * M ^ 2 ≤ Q_a ^ ((7 : ℝ) / 2) * R_a ^ 3 * M ^ 2 := by
            rw [← hQ72]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQR2 (by positivity)) (sq_nonneg M)
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hQstep (by positivity)) (by positivity)) hN2_inv (by positivity) (by positivity))
            hfac_d (by positivity) (by positivity)
      _ ≤ (32 * S_H ^ 6 * Y_d ^ 2) * (Real.log (4 * Q * R) + 1) *
            (C_3 * x ^ (2 - 15 * ε)) * (Q * R) ^ 4 * (M ^ 2 / (c₁ ^ 2 * x ^ 2)) * F_scale :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hI3 (by positivity)) (by positivity)) (by positivity)) (by positivity)
      _ = (32 * C_3 * S_H ^ 6 * Y_d ^ 2 / c₁ ^ 2) * (Real.log (4 * Q * R) + 1) *
            (M ^ 2 * (Q * R) ^ 4 * (x ^ (2 - 15 * ε) / x ^ 2)) * F_scale := by ring
      _ = (32 * C_3 * S_H ^ 6 * Y_d ^ 2 / c₁ ^ 2) * (Real.log (4 * Q * R) + 1) *
            (M ^ 2 * (Q * R) ^ 4 * x ^ (-(15 * ε))) * F_scale := by rw [hx_pow]

  have hS5_6 : S_H ^ 5 ≤ S_H ^ 6 := pow_le_pow_right₀ hSH (by norm_num)
  have hS4_6 : S_H ^ 4 ≤ S_H ^ 6 := pow_le_pow_right₀ hSH (by norm_num)
  have hY1_2 : Y_d ≤ Y_d ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hYd
  have hc2_le : 1 / c₁ ^ 2 ≤ 1 / min (c₁ ^ 2) c₁ := one_div_le_one_div_of_le hmin_pos (min_le_left _ _)
  have hc1_le : 1 / c₁ ≤ 1 / min (c₁ ^ 2) c₁ := one_div_le_one_div_of_le hmin_pos (min_le_right _ _)
  have hsum3 :
      (Q₁_hi : ℝ) ^ 2 * (Q₂_hi : ℝ) * (M_max : ℝ) * (H₁' : ℝ) ^ 2 * (H₂' : ℝ) ^ 2 * (H₃' : ℝ) +
      (Q₁_hi : ℝ) ^ ((5 : ℝ) / 2) * (Q₂_hi : ℝ) ^ 3 * (M_max : ℝ) ^ 2 * (H₁' : ℝ) * (H₂' : ℝ) * (H₃' : ℝ) ^ 2 +
      ((Q₁_hi : ℝ) ^ 2 / Real.sqrt (Q₁_lo : ℝ)) * ((Q₂_hi : ℝ) ^ 2 / (Q₂_lo : ℝ)) *
        (Real.log (Q₂_hi : ℝ) + 1) * (M_max : ℝ) ^ 2 * (H₁' : ℝ) ^ 2 * (H₂' : ℝ) ^ 2 * (H₃' : ℝ) ^ 2 ≤
      (Real.log (4 * Q * R) + 1) * (32 * (C_1 + C_2 + C_3) * S_H ^ 6 * Y_d ^ 2 / min (c₁ ^ 2) c₁) *
        (M ^ 2 * (Q * R) ^ 4 * x ^ (-(15 * ε))) * F_scale := by
    have hS_nn : 0 ≤ S_H := by linarith only [hSH]
    have hY_nn : 0 ≤ Y_d := by linarith only [hYd]
    have hA : 2 * C_1 * S_H ^ 5 * Y_d / c₁ ^ 2 ≤
        (Real.log (4 * Q * R) + 1) * (32 * C_1 * S_H ^ 6 * Y_d ^ 2 / min (c₁ ^ 2) c₁) := by
      have hnum : 2 * C_1 * S_H ^ 5 * Y_d ≤ 32 * C_1 * S_H ^ 6 * Y_d ^ 2 :=
        mul_le_mul
          (mul_le_mul (show 2 * C_1 ≤ 32 * C_1 by linarith only [hC1]) hS5_6
            (pow_nonneg hS_nn 5) (mul_nonneg (by norm_num) hC1.le))
          hY1_2 hY_nn (mul_nonneg (mul_nonneg (by norm_num) hC1.le) (pow_nonneg hS_nn 6))
      have hnum_nn : 0 ≤ 32 * C_1 * S_H ^ 6 * Y_d ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC1.le) (pow_nonneg hS_nn 6)) (sq_nonneg Y_d)
      have h1 : 2 * C_1 * S_H ^ 5 * Y_d / c₁ ^ 2 ≤ 32 * C_1 * S_H ^ 6 * Y_d ^ 2 / min (c₁ ^ 2) c₁ :=
        div_le_div₀ hnum_nn hnum hmin_pos (min_le_left _ _)
      exact h1.trans (le_mul_of_one_le_left (div_nonneg hnum_nn hmin_pos.le) hlog4QR_ge1)
    have hB : 4 * C_2 * S_H ^ 4 * Y_d ^ 2 / c₁ ≤
        (Real.log (4 * Q * R) + 1) * (32 * C_2 * S_H ^ 6 * Y_d ^ 2 / min (c₁ ^ 2) c₁) := by
      have hnum : 4 * C_2 * S_H ^ 4 * Y_d ^ 2 ≤ 32 * C_2 * S_H ^ 6 * Y_d ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (show 4 * C_2 ≤ 32 * C_2 by linarith only [hC2]) hS4_6
            (pow_nonneg hS_nn 4) (mul_nonneg (by norm_num) hC2.le))
          (sq_nonneg Y_d)
      have hnum_nn : 0 ≤ 32 * C_2 * S_H ^ 6 * Y_d ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC2.le) (pow_nonneg hS_nn 6)) (sq_nonneg Y_d)
      have h1 : 4 * C_2 * S_H ^ 4 * Y_d ^ 2 / c₁ ≤ 32 * C_2 * S_H ^ 6 * Y_d ^ 2 / min (c₁ ^ 2) c₁ :=
        div_le_div₀ hnum_nn hnum hmin_pos (min_le_right _ _)
      exact h1.trans (le_mul_of_one_le_left (div_nonneg hnum_nn hmin_pos.le) hlog4QR_ge1)
    have hC : 32 * C_3 * S_H ^ 6 * Y_d ^ 2 / c₁ ^ 2 * (Real.log (4 * Q * R) + 1) ≤
        (Real.log (4 * Q * R) + 1) * (32 * C_3 * S_H ^ 6 * Y_d ^ 2 / min (c₁ ^ 2) c₁) := by
      rw [mul_comm]
      have hnum_nn : 0 ≤ 32 * C_3 * S_H ^ 6 * Y_d ^ 2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC3.le) (pow_nonneg hS_nn 6)) (sq_nonneg Y_d)
      have hc3_le : 32 * C_3 * S_H ^ 6 * Y_d ^ 2 / c₁ ^ 2 ≤ 32 * C_3 * S_H ^ 6 * Y_d ^ 2 / min (c₁ ^ 2) c₁ :=
        div_le_div_of_nonneg_left hnum_nn hmin_pos (min_le_left _ _)
      exact mul_le_mul_of_nonneg_left hc3_le (by linarith only [hlog4QR_ge1])
    have hnn_B : 0 ≤ M ^ 2 * (Q * R) ^ 4 * x ^ (-(15 * ε)) :=
      mul_nonneg (mul_nonneg (sq_nonneg M) (pow_nonneg hQR_pos.le 4)) (Real.rpow_nonneg hx_pos.le _)
    have hnn_F : 0 ≤ F_scale := sq_nonneg _
    have h1 := hT1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hnn_B) hnn_F)
    have h2 := hT2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB hnn_B) hnn_F)
    have h3 := hT3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hnn_B) hnn_F)
    have hcomb := add_le_add (add_le_add h1 h2) h3
    refine hcomb.trans_eq ?_
    exact (fun L c1 c2 c3 S Y m B F : ℝ => (by ring :
      L * (32 * c1 * S * Y / m) * B * F + L * (32 * c2 * S * Y / m) * B * F +
        L * (32 * c3 * S * Y / m) * B * F =
      L * (32 * (c1 + c2 + c3) * S * Y / m) * B * F))
      (Real.log (4 * Q * R) + 1) C_1 C_2 C_3 (S_H ^ 6) (Y_d ^ 2) (min (c₁ ^ 2) c₁)
      (M ^ 2 * (Q * R) ^ 4 * x ^ (-(15 * ε))) F_scale
  have hlog_nn : 0 ≤ Real.log ((H₁' * H₂' : ℕ) : ℝ) + 1 := by
    have h12 : (1 : ℝ) ≤ ((H₁' * H₂' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hH1' hH2'
    linarith only [Real.log_nonneg h12]
  have hX_nn : 0 ≤ X_k3 ^ (ε / 100) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hpref : C_k3 * (Real.log ((H₁' * H₂' : ℕ) : ℝ) + 1) * X_k3 ^ (ε / 100) ≤
      C_k3 * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * X_k3 ^ (ε / 100) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogH_le hCk3.le) hX_nn
  have hsum3_nn : 0 ≤
      (Q₁_hi : ℝ) ^ 2 * (Q₂_hi : ℝ) * (M_max : ℝ) * (H₁' : ℝ) ^ 2 * (H₂' : ℝ) ^ 2 * (H₃' : ℝ) +
      (Q₁_hi : ℝ) ^ ((5 : ℝ) / 2) * (Q₂_hi : ℝ) ^ 3 * (M_max : ℝ) ^ 2 * (H₁' : ℝ) * (H₂' : ℝ) * (H₃' : ℝ) ^ 2 +
      ((Q₁_hi : ℝ) ^ 2 / Real.sqrt (Q₁_lo : ℝ)) * ((Q₂_hi : ℝ) ^ 2 / (Q₂_lo : ℝ)) *
        (Real.log (Q₂_hi : ℝ) + 1) * (M_max : ℝ) ^ 2 * (H₁' : ℝ) ^ 2 * (H₂' : ℝ) ^ 2 * (H₃' : ℝ) ^ 2 := by
    have hq2l_nn : 0 ≤ Real.log (Q₂_hi : ℝ) + 1 := by
      have h1 : (1 : ℝ) ≤ (Q₂_hi : ℝ) := by exact_mod_cast (show 1 ≤ Q₂_hi by omega)
      linarith only [Real.log_nonneg h1]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (Nat.cast_nonneg _)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) 3)) (sq_nonneg _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))) hq2l_nn) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  have hpref_nn : 0 ≤ C_k3 * (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) * X_k3 ^ (ε / 100) :=
    mul_nonneg (mul_nonneg hCk3.le (hlog_nn.trans hlogH_le)) hX_nn
  have hfin := mul_le_mul hpref hsum3 hsum3_nn hpref_nn
  refine hfin.trans_eq ?_
  exact (fun ck lh xk lq cs B F : ℝ => (by ring :
    ck * lh * xk * (lq * cs * B * F) = ck * lh * lq * xk * cs * B * F))
    C_k3 (Real.log ((H₁ * H₂ : ℕ) : ℝ) + 1) (X_k3 ^ (ε / 100)) (Real.log (4 * Q * R) + 1)
    (32 * (C_1 + C_2 + C_3) * S_H ^ 6 * Y_d ^ 2 / min (c₁ ^ 2) c₁)
    (M ^ 2 * (Q * R) ^ 4 * x ^ (-(15 * ε))) F_scale





lemma h5TripleDivisorMain_k1_err_sum_bound {ε c₂ C_cop C_K M_sh C_sm D_α : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 1000) (hc₂ : 0 < c₂)
    (hC_cop : 0 < C_cop) (hC_K : 0 < C_K) (hM_sh : 0 < M_sh)
    (hCsm : 0 ≤ C_sm) (hDα : 0 ≤ D_α) :
    let K_deg : ℕ := Nat.ceil (200 / ε) + 1
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q R N₁ N₂ N₃ M : ℝ) (a : ℤ) (q₀ Q₀ Q₁ N₁' N₂' N₃' H₁ H₂ H₃ : ℕ)
        (L₁' L₂' L₃' Δ₁' Δ₂' Δ₃' B_c B_α S_H : ℝ) (M_fin : Finset ℕ),
        x₀ ≤ x → (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R →
        x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q * R → Q * R < x ^ ((11 : ℝ) / 21) →
        x ^ ε ≤ N₃ → N₃ ≤ N₂ → N₂ ≤ N₁ → N₁ ≤ x ^ ((3 : ℝ) / 7 + ε) →
        (1 : ℝ) / 2 ≤ M → N₁ * N₂ * N₃ * M ≤ c₂ * x →
        1 ≤ q₀ → 1 ≤ Q₀ → Q₀ ≤ Q₁ →
        Q * R ≤ (Q₀ : ℝ) * (q₀ : ℝ) → (Q₁ : ℝ) * (q₀ : ℝ) ≤ 4 * Q * R →
        (M_fin.card : ℝ) ≤ 2 * M →
        0 ≤ B_c → B_c ≤ x ^ (ε / 20) →
        0 ≤ B_α → B_α ≤ (Real.log x + 1) ^ D_α →
        1 ≤ S_H → S_H ≤ x ^ (ε / 10) →
        0 < Δ₁' → 0 < Δ₂' → 0 < Δ₃' →
        0 ≤ L₁' → L₁' ≤ 2 * N₃ → L₁' / Δ₁' ≤ 2 * (Real.log x + 1) ^ C_sm →
        0 ≤ L₂' → L₂' ≤ 2 * N₂ → L₂' / Δ₂' ≤ 2 * (Real.log x + 1) ^ C_sm →
        0 ≤ L₃' → L₃' ≤ 2 * N₁ → L₃' / Δ₃' ≤ 2 * (Real.log x + 1) ^ C_sm →
        (N₁' : ℝ) ≤ 3 * N₃ → (N₂' : ℝ) ≤ 3 * N₂ → (N₃' : ℝ) ≤ 3 * N₁ →
        1 ≤ H₁ → (H₁ : ℝ) ≤ S_H * (Q * R) / N₃ → 4 * Q * R / ((H₁ : ℝ) * Δ₁') ≤ x ^ (-(ε / 20)) →
        1 ≤ H₂ → (H₂ : ℝ) ≤ S_H * (Q * R) / N₂ → 4 * Q * R / ((H₂ : ℝ) * Δ₂') ≤ x ^ (-(ε / 20)) →
        1 ≤ H₃ → (H₃ : ℝ) ≤ S_H * (Q * R) / N₁ → 4 * Q * R / ((H₃ : ℝ) * Δ₃') ≤ x ^ (-(ε / 20)) →
        B_c * B_α * (M_fin.card : ℝ) *
          (∑ q ∈ (Finset.Icc Q₀ Q₁).filter (fun q => Nat.Coprime q (a.natAbs * q₀)),
            (2 * C_cop * (((q * q₀).divisors.card : ℝ) / ((q * q₀).totient : ℝ)) *
              ((L₁' / Δ₁') * (N₂' : ℝ) * (N₃' : ℝ) + (N₁' : ℝ) * (L₂' / Δ₂') * (N₃' : ℝ) +
               (N₁' : ℝ) * (N₂' : ℝ) * (L₃' / Δ₃')) +
             2 * M_sh * (L₁' * (N₂' : ℝ) * L₃' / ((q * q₀ : ℕ) : ℝ) ^ 2) * (H₁ : ℝ) * ((q * q₀).divisors.card : ℝ) +
             4 * M_sh ^ 2 * (L₁' * L₂' * L₃' / ((q * q₀ : ℕ) : ℝ) ^ 3) * (H₁ : ℝ) * (H₃ : ℝ) *
               ((q * q₀).divisors.card : ℝ) ^ 2 +
             C_K * (N₂' : ℝ) * (N₃' : ℝ) * (L₁' / Δ₁') * (((q * q₀ : ℕ) : ℝ) / ((H₁ : ℝ) * Δ₁')) ^ K_deg +
             2 * M_sh * C_K * L₁' * (N₂' : ℝ) * (H₁ : ℝ) * (L₃' / Δ₃') *
               (((q * q₀ : ℕ) : ℝ) / ((H₃ : ℝ) * Δ₃')) ^ K_deg +
             4 * M_sh ^ 2 * C_K * L₁' * L₃' * (H₁ : ℝ) * (H₃ : ℝ) * (L₂' / Δ₂') *
               (((q * q₀ : ℕ) : ℝ) / ((H₂ : ℝ) * Δ₂')) ^ K_deg)) ≤
          (1 / 2) * x ^ (1 - ε / 2) := by
  intro K_deg
  obtain ⟨C_d2, hCd2, hdiv2⟩ := ExceptionalModuli.divisors_card_pow_le_rpow 2 (ε := ε / 20) (by linarith)
  obtain ⟨x_l1, hx_l1, hlog1⟩ := eventually_log_add_one_rpow_le (D_α + C_sm + 2) (by linarith) (η := ε / 20) (by linarith)
  let C_big : ℝ :=
    20000 * c₂ * (C_cop * C_d2 + M_sh * C_d2 + M_sh ^ 2 * C_d2 + C_K + M_sh * C_K + M_sh ^ 2 * C_K + 1)
  have hCbig_pos : 0 < C_big := by dsimp only [C_big]; positivity
  obtain ⟨x_c, hx_c⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < ε / 10)).eventually_ge_atTop (2 * C_big))
  refine ⟨max (max 16 x_l1) x_c, (le_max_left 16 x_l1).trans (le_max_left _ _), ?_⟩
  intro x Q R N₁ N₂ N₃ M a q₀ Q₀ Q₁ N₁' N₂' N₃' H₁ H₂ H₃ L₁' L₂' L₃' Δ₁' Δ₂' Δ₃' B_c B_α S_H M_fin
    hx hQ hR hQR_lo hQR_hi hN3 hN32 hN21 hN1 hM hprod hq0 hQ0 hQ01 hQ0_lo hQ1_hi hMcard
    hBc_nn hBc_le hBα_nn hBα_le hSH1 hSH_le hΔ1 hΔ2 hΔ3 hL1_nn hL1_ub hL1_rat hL2_nn hL2_ub hL2_rat
    hL3_nn hL3_ub hL3_rat hN1'_ub hN2'_ub hN3'_ub hH1 hH1_ub hH1_tail hH2 hH2_ub hH2_tail hH3 hH3_ub hH3_tail
  have hx16 : 16 ≤ x := ((le_max_left 16 x_l1).trans (le_max_left _ _)).trans hx
  have hx_pos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hQR_pos : 0 < Q * R := mul_pos (by linarith only [hQ]) (by linarith only [hR])
  have hN3_pos : 0 < N₃ := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hN3
  have hN2_pos : 0 < N₂ := lt_of_lt_of_le hN3_pos hN32
  have hN1_pos : 0 < N₁ := lt_of_lt_of_le hN2_pos hN21
  have hM_pos : 0 < M := by linarith
  have hlog_ge1 : 1 ≤ Real.log x + 1 := by linarith [Real.log_nonneg hx1]
  have hlog_pow : (Real.log x + 1) ^ (D_α + C_sm + 2) ≤ x ^ (ε / 20) :=
    hlog1 x (((le_max_right 16 x_l1).trans (le_max_left _ _)).trans hx)
  have hCbig_le : 2 * C_big ≤ x ^ (ε / 10) := hx_c x ((le_max_right _ x_c).trans hx)
  have hBα_rpow : B_α ≤ x ^ (ε / 20) := by
    refine hBα_le.trans ((Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)).trans hlog_pow)
  have hLsm_rpow : (Real.log x + 1) ^ C_sm ≤ x ^ (ε / 20) :=
    (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)).trans hlog_pow
  have hlog1_rpow : Real.log x + 1 ≤ x ^ (ε / 20) := by
    rw [← Real.rpow_one (Real.log x + 1)]
    exact (Real.rpow_le_rpow_of_exponent_le hlog_ge1 (by linarith)).trans hlog_pow
  have hQR_le_x : Q * R ≤ x :=
    hQR_hi.le.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (11 : ℝ) / 21 ≤ 1)).trans_eq (Real.rpow_one x))
  have h4QR_le_x : 4 * Q * R ≤ 4 * x := by linarith
  have hN_le_x : N₁ ≤ x := hN1.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans_eq (Real.rpow_one x))
  have hN2_le_x : N₂ ≤ x := hN21.trans hN_le_x
  have hN3_le_x : N₃ ≤ x := hN32.trans hN2_le_x
  have hN3_ge1 : 1 ≤ N₃ := (Real.one_le_rpow hx1 hε.le).trans hN3
  have hN2_ge1 : 1 ≤ N₂ := hN3_ge1.trans hN32
  have hN1_ge1 : 1 ≤ N₁ := hN2_ge1.trans hN21
  have hM_le_c2x : M ≤ c₂ * x := by
    have h1 : 1 ≤ N₁ * N₂ * N₃ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1_ge1 hN2_ge1) hN3_ge1
    exact (le_mul_of_one_le_left hM_pos.le h1).trans hprod
  have h1_le_c2x2 : 1 ≤ c₂ * x ^ 2 / (M * (Q * R)) := by
    rw [one_le_div (mul_pos hM_pos hQR_pos)]
    have h1 := mul_le_mul hM_le_c2x hQR_le_x hQR_pos.le (by positivity)
    linarith [show c₂ * x * x = c₂ * x ^ 2 by ring]
  have h4_rpow : (4 : ℝ) ^ (ε / 20) ≤ 2 := by
    calc (4 : ℝ) ^ (ε / 20) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hKdeg_ge : (200 : ℝ) / ε ≤ (K_deg : ℝ) := by
    have := Nat.le_ceil (200 / ε); dsimp only [K_deg]; push_cast; linarith
  have htail_x10 : (x ^ (-(ε / 20))) ^ K_deg ≤ x ^ (-(10 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le hx1 ?_
    have h1 := mul_le_mul_of_nonneg_left hKdeg_ge (by linarith : 0 ≤ ε / 20)
    have h2 : ε / 20 * (200 / ε) = 10 := by field_simp [hε.ne']; ring
    linarith
  have hQcard : (((Finset.Icc Q₀ Q₁).filter (fun q => Nat.Coprime q (a.natAbs * q₀))).card : ℝ) ≤ 4 * Q * R := by
    have h1 : ((Finset.Icc Q₀ Q₁).filter (fun q => Nat.Coprime q (a.natAbs * q₀))).card ≤ Q₁ :=
      (card_filter_le _ _).trans (by simp; omega)
    have hq0_ge1 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq0
    calc (((Finset.Icc Q₀ Q₁).filter (fun q => Nat.Coprime q (a.natAbs * q₀))).card : ℝ)
        ≤ (Q₁ : ℝ) := by exact_mod_cast h1
      _ ≤ (Q₁ : ℝ) * (q₀ : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) hq0_ge1
      _ ≤ 4 * Q * R := hQ1_hi

  have hq_pt (q : ℕ) (hq : q ∈ (Finset.Icc Q₀ Q₁).filter (fun q => Nat.Coprime q (a.natAbs * q₀))) :
      (2 * C_cop * (((q * q₀).divisors.card : ℝ) / ((q * q₀).totient : ℝ)) *
        ((L₁' / Δ₁') * (N₂' : ℝ) * (N₃' : ℝ) + (N₁' : ℝ) * (L₂' / Δ₂') * (N₃' : ℝ) +
         (N₁' : ℝ) * (N₂' : ℝ) * (L₃' / Δ₃')) +
       2 * M_sh * (L₁' * (N₂' : ℝ) * L₃' / ((q * q₀ : ℕ) : ℝ) ^ 2) * (H₁ : ℝ) * ((q * q₀).divisors.card : ℝ) +
       4 * M_sh ^ 2 * (L₁' * L₂' * L₃' / ((q * q₀ : ℕ) : ℝ) ^ 3) * (H₁ : ℝ) * (H₃ : ℝ) *
         ((q * q₀).divisors.card : ℝ) ^ 2 +
       C_K * (N₂' : ℝ) * (N₃' : ℝ) * (L₁' / Δ₁') * (((q * q₀ : ℕ) : ℝ) / ((H₁ : ℝ) * Δ₁')) ^ K_deg +
       2 * M_sh * C_K * L₁' * (N₂' : ℝ) * (H₁ : ℝ) * (L₃' / Δ₃') *
         (((q * q₀ : ℕ) : ℝ) / ((H₃ : ℝ) * Δ₃')) ^ K_deg +
       4 * M_sh ^ 2 * C_K * L₁' * L₃' * (H₁ : ℝ) * (H₃ : ℝ) * (L₂' / Δ₂') *
         (((q * q₀ : ℕ) : ℝ) / ((H₂ : ℝ) * Δ₂')) ^ K_deg) ≤
      (2000 * c₂ * (C_cop * C_d2 + M_sh * C_d2 + M_sh ^ 2 * C_d2 + C_K + M_sh * C_K + M_sh ^ 2 * C_K) /
        (M * (Q * R))) * x ^ (1 - ε + 3 * ε / 10) := by
    obtain ⟨hqlo, hqhi⟩ := mem_Icc.mp (mem_filter.mp hq).1
    have hq1 : 1 ≤ q := by omega
    have hqq0_1 : 1 ≤ q * q₀ := Nat.mul_pos hq1 hq0
    have hqq0_lo : Q * R ≤ ((q * q₀ : ℕ) : ℝ) := by
      have : (Q₀ : ℝ) * (q₀ : ℝ) ≤ ((q * q₀ : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqlo) (Nat.cast_nonneg _)
      exact hQ0_lo.trans this
    have hqq0_hi : ((q * q₀ : ℕ) : ℝ) ≤ 4 * Q * R := by
      have : ((q * q₀ : ℕ) : ℝ) ≤ (Q₁ : ℝ) * (q₀ : ℝ) := by
        rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hqhi) (Nat.cast_nonneg _)
      exact this.trans hQ1_hi
    have hqq0_pos : (0 : ℝ) < ((q * q₀ : ℕ) : ℝ) := lt_of_lt_of_le hQR_pos hqq0_lo
    have htau2 : (((q * q₀).divisors.card : ℝ) ^ 2) ≤ 2 * C_d2 * x ^ (ε / 20) := by
      have h1 := hdiv2 (q * q₀) hqq0_1
      have h2 : ((q * q₀ : ℕ) : ℝ) ^ (ε / 20) ≤ (4 * x) ^ (ε / 20) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (hqq0_hi.trans h4QR_le_x) (by linarith)
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hx_pos.le] at h2
      calc (((q * q₀).divisors.card : ℝ) ^ 2) ≤ C_d2 * ((q * q₀ : ℕ) : ℝ) ^ (ε / 20) := h1
        _ ≤ C_d2 * ((4 : ℝ) ^ (ε / 20) * x ^ (ε / 20)) := mul_le_mul_of_nonneg_left h2 hCd2.le
        _ ≤ C_d2 * (2 * x ^ (ε / 20)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4_rpow (by positivity)) hCd2.le
        _ = 2 * C_d2 * x ^ (ε / 20) := by ring
    have htau1 : ((q * q₀).divisors.card : ℝ) ≤ 2 * C_d2 * x ^ (ε / 20) := by
      have h1 : (1 : ℝ) ≤ ((q * q₀).divisors.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩⟩
      exact (le_mul_of_one_le_right (Nat.cast_nonneg _) h1).trans (by rw [← sq]; exact htau2)
    have hphi_inv : 1 / ((q * q₀).totient : ℝ) ≤ 6 * x ^ (ε / 20) / (Q * R) := by
      have hphipos : (0 : ℝ) < ((q * q₀).totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hqq0_1)
      have h1 := ExceptionalModuli.div_totient_le_two_mul_one_add_log (q * q₀) hqq0_1
      have hlogq : Real.log ((q * q₀ : ℕ) : ℝ) ≤ Real.log (4 * x) :=
        Real.log_le_log hqq0_pos (hqq0_hi.trans h4QR_le_x)
      have hlog4x : 1 + Real.log (4 * x) ≤ 3 * (Real.log x + 1) := by
        rw [Real.log_mul (by norm_num) hx_pos.ne']
        have hlog4 : Real.log 4 ≤ 2 := by
          have : (4 : ℝ) ≤ Real.exp 2 := by
            have := Real.add_one_le_exp (1 : ℝ)
            have h2 : (2 : ℝ) * 2 ≤ Real.exp 1 * Real.exp 1 := mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)
            rw [← Real.exp_add, show (1 : ℝ) + 1 = 2 by norm_num] at h2
            linarith only [h2]
          rwa [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
        linarith [Real.log_nonneg hx1]
      have h2 : 1 / ((q * q₀).totient : ℝ) ≤ 2 * (1 + Real.log ((q * q₀ : ℕ) : ℝ)) / ((q * q₀ : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hphipos hqq0_pos]
        rw [div_le_iff₀ hphipos] at h1; linarith
      calc 1 / ((q * q₀).totient : ℝ)
          ≤ 2 * (3 * (Real.log x + 1)) / (Q * R) := by
            refine h2.trans (div_le_div₀ (by positivity) (by linarith) hQR_pos hqq0_lo)
        _ ≤ 6 * x ^ (ε / 20) / (Q * R) := by
            refine div_le_div_of_nonneg_right ?_ hQR_pos.le; linarith
    have hN123 : N₁ * N₂ * N₃ ≤ c₂ * x / M := (le_div_iff₀ hM_pos).mpr hprod
    have hN12 : N₁ * N₂ ≤ c₂ * x / (M * x ^ ε) := by
      have h1 : N₁ * N₂ * x ^ ε ≤ c₂ * x / M :=
        (mul_le_mul_of_nonneg_left hN3 (by positivity)).trans hN123
      rw [le_div_iff₀ (by positivity)]; rw [le_div_iff₀ hM_pos] at h1; linarith
    have hN13 : N₁ * N₃ ≤ c₂ * x / (M * x ^ ε) :=
      (mul_le_mul_of_nonneg_left hN32 hN1_pos.le).trans hN12
    have hN23 : N₂ * N₃ ≤ c₂ * x / (M * x ^ ε) :=
      (mul_le_mul_of_nonneg_right hN21 hN3_pos.le).trans hN13
    have hpow_cmp (α : ℝ) (hα : α ≤ 1 - ε + 3 * ε / 10) : x ^ α ≤ x ^ (1 - ε + 3 * ε / 10) :=
      Real.rpow_le_rpow_of_exponent_le hx1 hα
    have hx_div_eps : x / x ^ ε = x ^ (1 - ε) := by
      conv_lhs => arg 1; rw [← Real.rpow_one x]
      rw [← Real.rpow_sub hx_pos]
    have htail_i (H : ℕ) (Δ : ℝ) (hH : 1 ≤ H) (hΔ : 0 < Δ) (ht : 4 * Q * R / ((H : ℝ) * Δ) ≤ x ^ (-(ε / 20))) :
        (((q * q₀ : ℕ) : ℝ) / ((H : ℝ) * Δ)) ^ K_deg ≤ x ^ (-(10 : ℝ)) := by
      have h1 : ((q * q₀ : ℕ) : ℝ) / ((H : ℝ) * Δ) ≤ x ^ (-(ε / 20)) :=
        (div_le_div_of_nonneg_right hqq0_hi (by positivity)).trans ht
      exact (pow_le_pow_left₀ (by positivity) h1 K_deg).trans htail_x10
    have hH1_r : (H₁ : ℝ) ≤ x ^ (ε / 10) * (Q * R) / x ^ ε :=
      hH1_ub.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hSH_le hQR_pos.le)
        (Real.rpow_pos_of_pos hx_pos _) hN3)
    have hH3_r : (H₃ : ℝ) ≤ x ^ (ε / 10) * (Q * R) := by
      have h1 := hH3_ub.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hSH_le hQR_pos.le)
        zero_lt_one hN1_ge1)
      simpa only [div_one] using h1
    have hH1_x : (H₁ : ℝ) ≤ x ^ (1 + ε / 10) := by
      have h1 : x ^ (ε / 10) * (Q * R) / x ^ ε ≤ x ^ (ε / 10) * x := by
        calc x ^ (ε / 10) * (Q * R) / x ^ ε ≤ x ^ (ε / 10) * (Q * R) / 1 :=
              div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hx_pos.le _) hQR_pos.le)
                zero_lt_one (Real.one_le_rpow hx1 hε.le)
          _ = x ^ (ε / 10) * (Q * R) := div_one _
          _ ≤ x ^ (ε / 10) * x := mul_le_mul_of_nonneg_left hQR_le_x (Real.rpow_nonneg hx_pos.le _)
      exact hH1_r.trans (h1.trans_eq (by
        rw [mul_comm]; (conv_lhs => arg 1; rw [← Real.rpow_one x]); rw [← Real.rpow_add hx_pos]))
    have hH3_x : (H₃ : ℝ) ≤ x ^ (1 + ε / 10) := by
      exact hH3_r.trans ((mul_le_mul_of_nonneg_left hQR_le_x (Real.rpow_nonneg hx_pos.le _)).trans_eq (by
        rw [mul_comm]; (conv_lhs => arg 1; rw [← Real.rpow_one x]); rw [← Real.rpow_add hx_pos]))
    have hMQ_pos : 0 < M * (Q * R) := mul_pos hM_pos hQR_pos
    have hL1d_nn : 0 ≤ L₁' / Δ₁' := div_nonneg hL1_nn hΔ1.le
    have hL2d_nn : 0 ≤ L₂' / Δ₂' := div_nonneg hL2_nn hΔ2.le
    have hL3d_nn : 0 ≤ L₃' / Δ₃' := div_nonneg hL3_nn hΔ3.le

    have hE1 : 2 * C_cop * (((q * q₀).divisors.card : ℝ) / ((q * q₀).totient : ℝ)) *
        ((L₁' / Δ₁') * (N₂' : ℝ) * (N₃' : ℝ) + (N₁' : ℝ) * (L₂' / Δ₂') * (N₃' : ℝ) +
         (N₁' : ℝ) * (N₂' : ℝ) * (L₃' / Δ₃')) ≤
        2000 * c₂ * (C_cop * C_d2) / (M * (Q * R)) * x ^ (1 - ε + 3 * ε / 10) := by
      have hfac1 : ((q * q₀).divisors.card : ℝ) / ((q * q₀).totient : ℝ) ≤ 12 * C_d2 * x ^ (ε / 10) / (Q * R) := by
        rw [div_eq_mul_one_div]
        have h1 := mul_le_mul htau1 hphi_inv
          (div_nonneg zero_le_one (Nat.cast_nonneg _))
          (mul_nonneg (mul_nonneg zero_le_two hCd2.le) (Real.rpow_nonneg hx_pos.le _))
        refine h1.trans_eq ?_
        have hadd : x ^ (ε / 20) * x ^ (ε / 20) = x ^ (ε / 10) := by
          rw [← Real.rpow_add hx_pos]; congr 1; ring
        rw [mul_div_assoc', mul_comm (2 * C_d2 * x ^ (ε / 20)),
          (fun c p : ℝ => (by ring : 6 * p * (2 * c * p) = 12 * c * (p * p))) C_d2 (x ^ (ε / 20)), hadd]
      have hbrack :
          (L₁' / Δ₁') * (N₂' : ℝ) * (N₃' : ℝ) + (N₁' : ℝ) * (L₂' / Δ₂') * (N₃' : ℝ) +
          (N₁' : ℝ) * (N₂' : ℝ) * (L₃' / Δ₃') ≤ 54 * x ^ (ε / 20) * (c₂ * x / (M * x ^ ε)) := by
        have h2xp : 0 ≤ 2 * x ^ (ε / 20) := mul_nonneg zero_le_two (Real.rpow_nonneg hx_pos.le _)
        have ht1 : (L₁' / Δ₁') * (N₂' : ℝ) * (N₃' : ℝ) ≤ 18 * x ^ (ε / 20) * (c₂ * x / (M * x ^ ε)) := by
          have h1 := mul_le_mul (mul_le_mul (hL1_rat.trans (mul_le_mul_of_nonneg_left hLsm_rpow zero_le_two))
            hN2'_ub (Nat.cast_nonneg _) h2xp) hN3'_ub (Nat.cast_nonneg _)
            (mul_nonneg h2xp (mul_nonneg (by norm_num) hN2_pos.le))
          refine h1.trans ?_
          rw [(fun p a b : ℝ => (by ring : 2 * p * (3 * a) * (3 * b) = 18 * p * (b * a))) (x ^ (ε / 20)) N₂ N₁]
          exact mul_le_mul_of_nonneg_left hN12 (mul_nonneg (by norm_num) (Real.rpow_nonneg hx_pos.le _))
        have ht2 : (N₁' : ℝ) * (L₂' / Δ₂') * (N₃' : ℝ) ≤ 18 * x ^ (ε / 20) * (c₂ * x / (M * x ^ ε)) := by
          have h1 := mul_le_mul (mul_le_mul hN1'_ub (hL2_rat.trans (mul_le_mul_of_nonneg_left hLsm_rpow zero_le_two))
            hL2d_nn (mul_nonneg (by norm_num) hN3_pos.le)) hN3'_ub (Nat.cast_nonneg _)
            (mul_nonneg (mul_nonneg (by norm_num) hN3_pos.le) h2xp)
          refine h1.trans ?_
          rw [(fun p a b : ℝ => (by ring : 3 * a * (2 * p) * (3 * b) = 18 * p * (b * a))) (x ^ (ε / 20)) N₃ N₁]
          exact mul_le_mul_of_nonneg_left hN13 (mul_nonneg (by norm_num) (Real.rpow_nonneg hx_pos.le _))
        have ht3 : (N₁' : ℝ) * (N₂' : ℝ) * (L₃' / Δ₃') ≤ 18 * x ^ (ε / 20) * (c₂ * x / (M * x ^ ε)) := by
          have h1 := mul_le_mul (mul_le_mul hN1'_ub hN2'_ub (Nat.cast_nonneg _) (mul_nonneg (by norm_num) hN3_pos.le))
            (hL3_rat.trans (mul_le_mul_of_nonneg_left hLsm_rpow zero_le_two)) hL3d_nn
            (mul_nonneg (mul_nonneg (by norm_num) hN3_pos.le) (mul_nonneg (by norm_num) hN2_pos.le))
          refine h1.trans ?_
          rw [(fun p a b : ℝ => (by ring : 3 * a * (3 * b) * (2 * p) = 18 * p * (b * a))) (x ^ (ε / 20)) N₃ N₂]
          exact mul_le_mul_of_nonneg_left hN23 (mul_nonneg (by norm_num) (Real.rpow_nonneg hx_pos.le _))
        linarith only [ht1, ht2, ht3]
      have hbrack_nn : 0 ≤ (L₁' / Δ₁') * (N₂' : ℝ) * (N₃' : ℝ) + (N₁' : ℝ) * (L₂' / Δ₂') * (N₃' : ℝ) +
          (N₁' : ℝ) * (N₂' : ℝ) * (L₃' / Δ₃') := add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hL1d_nn (Nat.cast_nonneg _)) (Nat.cast_nonneg _))

          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hL2d_nn) (Nat.cast_nonneg _)))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hL3d_nn)
      have hcomb : 2 * C_cop * (((q * q₀).divisors.card : ℝ) / ((q * q₀).totient : ℝ)) *
          ((L₁' / Δ₁') * (N₂' : ℝ) * (N₃' : ℝ) + (N₁' : ℝ) * (L₂' / Δ₂') * (N₃' : ℝ) +
           (N₁' : ℝ) * (N₂' : ℝ) * (L₃' / Δ₃')) ≤
          2 * C_cop * (12 * C_d2 * x ^ (ε / 10) / (Q * R)) * (54 * x ^ (ε / 20) * (c₂ * x / (M * x ^ ε))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hfac1 (mul_nonneg zero_le_two hC_cop.le)) hbrack hbrack_nn
          (mul_nonneg (mul_nonneg zero_le_two hC_cop.le)
            (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCd2.le) (Real.rpow_nonneg hx_pos.le _)) hQR_pos.le))
      have hrew : 2 * C_cop * (12 * C_d2 * x ^ (ε / 10) / (Q * R)) * (54 * x ^ (ε / 20) * (c₂ * x / (M * x ^ ε))) =
          1296 * c₂ * (C_cop * C_d2) / (M * (Q * R)) * x ^ (1 - ε + 3 * ε / 20) := by
        have h1 : x ^ (ε / 10) * x ^ (ε / 20) * (x / x ^ ε) = x ^ (1 - ε + 3 * ε / 20) := by
          rw [hx_div_eps, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
        rw [← h1]
        exact (fun c1 c2 cc qr m p1 p2 xx xe : ℝ => (by ring :
          2 * c1 * (12 * c2 * p1 / qr) * (54 * p2 * (cc * xx / (m * xe))) =
          1296 * cc * (c1 * c2) / (m * qr) * (p1 * p2 * (xx / xe))))
          C_cop C_d2 c₂ (Q * R) M (x ^ (ε / 10)) (x ^ (ε / 20)) x (x ^ ε)
      refine (hcomb.trans_eq hrew).trans ?_
      have hc_nn : 0 ≤ c₂ * (C_cop * C_d2) := mul_nonneg hc₂.le (mul_nonneg hC_cop.le hCd2.le)
      exact mul_le_mul
        (div_le_div_of_nonneg_right (show 1296 * c₂ * (C_cop * C_d2) ≤ 2000 * c₂ * (C_cop * C_d2) by
          have : 1296 * (c₂ * (C_cop * C_d2)) ≤ 2000 * (c₂ * (C_cop * C_d2)) := by linarith only [hc_nn]
          linarith only [this]) hMQ_pos.le)
        (hpow_cmp _ (by linarith only [hε]))
        (Real.rpow_nonneg hx_pos.le _)
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc₂.le) (mul_nonneg hC_cop.le hCd2.le)) hMQ_pos.le)

    have hE2 : 2 * M_sh * (L₁' * (N₂' : ℝ) * L₃' / ((q * q₀ : ℕ) : ℝ) ^ 2) * (H₁ : ℝ) * ((q * q₀).divisors.card : ℝ) ≤
        2000 * c₂ * (M_sh * C_d2) / (M * (Q * R)) * x ^ (1 - ε + 3 * ε / 10) := by
      have hnum : L₁' * (N₂' : ℝ) * L₃' ≤ 12 * (c₂ * x / M) := by
        have h1 := mul_le_mul (mul_le_mul hL1_ub hN2'_ub (Nat.cast_nonneg _) (mul_nonneg zero_le_two hN3_pos.le))
          hL3_ub hL3_nn (mul_nonneg (mul_nonneg zero_le_two hN3_pos.le) (mul_nonneg (by norm_num) hN2_pos.le))
        refine h1.trans ?_
        rw [(fun a b c : ℝ => (by ring : 2 * c * (3 * b) * (2 * a) = 12 * (a * b * c))) N₁ N₂ N₃]
        exact mul_le_mul_of_nonneg_left hN123 (by norm_num)
      have h12_nn : 0 ≤ 12 * (c₂ * x / M) := mul_nonneg (by norm_num) (div_nonneg (mul_nonneg hc₂.le hx_pos.le) hM_pos.le)
      have hdiv : L₁' * (N₂' : ℝ) * L₃' / ((q * q₀ : ℕ) : ℝ) ^ 2 ≤ 12 * (c₂ * x / M) / (Q * R) ^ 2 :=
        div_le_div₀ h12_nn hnum (sq_pos_of_pos hQR_pos) (pow_le_pow_left₀ hQR_pos.le hqq0_lo 2)
      have hdiv_ub_nn : 0 ≤ 2 * M_sh * (12 * (c₂ * x / M) / (Q * R) ^ 2) :=
        mul_nonneg (mul_nonneg zero_le_two hM_sh.le) (div_nonneg h12_nn (sq_nonneg _))
      have hH1r_nn : 0 ≤ x ^ (ε / 10) * (Q * R) / x ^ ε :=
        div_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _) hQR_pos.le) (Real.rpow_nonneg hx_pos.le _)
      have hcomb : 2 * M_sh * (L₁' * (N₂' : ℝ) * L₃' / ((q * q₀ : ℕ) : ℝ) ^ 2) * (H₁ : ℝ) * ((q * q₀).divisors.card : ℝ) ≤
          2 * M_sh * (12 * (c₂ * x / M) / (Q * R) ^ 2) * (x ^ (ε / 10) * (Q * R) / x ^ ε) * (2 * C_d2 * x ^ (ε / 20)) :=
        mul_le_mul
          (mul_le_mul (mul_le_mul_of_nonneg_left hdiv (mul_nonneg zero_le_two hM_sh.le))
            hH1_r (Nat.cast_nonneg _) hdiv_ub_nn)
          htau1 (Nat.cast_nonneg _) (mul_nonneg hdiv_ub_nn hH1r_nn)
      have hrew : 2 * M_sh * (12 * (c₂ * x / M) / (Q * R) ^ 2) * (x ^ (ε / 10) * (Q * R) / x ^ ε) *
          (2 * C_d2 * x ^ (ε / 20)) = 48 * c₂ * (M_sh * C_d2) / (M * (Q * R)) * x ^ (1 - ε + 3 * ε / 20) := by
        have h1 : x ^ (ε / 10) * x ^ (ε / 20) * (x / x ^ ε) = x ^ (1 - ε + 3 * ε / 20) := by
          rw [hx_div_eps, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
        rw [← h1]
        exact (fun ms cc cd m qr p1 p2 xx xe (hm : m ≠ 0) (hqr : qr ≠ 0) (hxe : xe ≠ 0) => by
          field_simp [hm, hqr, hxe]; ring)
          M_sh c₂ C_d2 M (Q * R) (x ^ (ε / 10)) (x ^ (ε / 20)) x (x ^ ε)
          hM_pos.ne' hQR_pos.ne' (Real.rpow_pos_of_pos hx_pos ε).ne'
      refine (hcomb.trans_eq hrew).trans ?_
      have hc_nn : 0 ≤ c₂ * (M_sh * C_d2) := mul_nonneg hc₂.le (mul_nonneg hM_sh.le hCd2.le)
      exact mul_le_mul
        (div_le_div_of_nonneg_right (show 48 * c₂ * (M_sh * C_d2) ≤ 2000 * c₂ * (M_sh * C_d2) by
          have : 48 * (c₂ * (M_sh * C_d2)) ≤ 2000 * (c₂ * (M_sh * C_d2)) := by linarith only [hc_nn]
          linarith only [this]) hMQ_pos.le)
        (hpow_cmp _ (by linarith only [hε]))
        (Real.rpow_nonneg hx_pos.le _)
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc₂.le) (mul_nonneg hM_sh.le hCd2.le)) hMQ_pos.le)

    have hE3 : 4 * M_sh ^ 2 * (L₁' * L₂' * L₃' / ((q * q₀ : ℕ) : ℝ) ^ 3) * (H₁ : ℝ) * (H₃ : ℝ) *
        ((q * q₀).divisors.card : ℝ) ^ 2 ≤
        2000 * c₂ * (M_sh ^ 2 * C_d2) / (M * (Q * R)) * x ^ (1 - ε + 3 * ε / 10) := by
      have hnum : L₁' * L₂' * L₃' ≤ 8 * (c₂ * x / M) := by
        have h1 := mul_le_mul (mul_le_mul hL1_ub hL2_ub hL2_nn (mul_nonneg zero_le_two hN3_pos.le))
          hL3_ub hL3_nn (mul_nonneg (mul_nonneg zero_le_two hN3_pos.le) (mul_nonneg zero_le_two hN2_pos.le))
        refine h1.trans ?_
        rw [(fun a b c : ℝ => (by ring : 2 * c * (2 * b) * (2 * a) = 8 * (a * b * c))) N₁ N₂ N₃]
        exact mul_le_mul_of_nonneg_left hN123 (by norm_num)
      have h8_nn : 0 ≤ 8 * (c₂ * x / M) := mul_nonneg (by norm_num) (div_nonneg (mul_nonneg hc₂.le hx_pos.le) hM_pos.le)
      have hdiv : L₁' * L₂' * L₃' / ((q * q₀ : ℕ) : ℝ) ^ 3 ≤ 8 * (c₂ * x / M) / (Q * R) ^ 3 :=
        div_le_div₀ h8_nn hnum (pow_pos hQR_pos 3) (pow_le_pow_left₀ hQR_pos.le hqq0_lo 3)
      have h4m_nn : 0 ≤ 4 * M_sh ^ 2 := mul_nonneg (by norm_num) (sq_nonneg M_sh)
      have hdiv_ub_nn : 0 ≤ 4 * M_sh ^ 2 * (8 * (c₂ * x / M) / (Q * R) ^ 3) :=
        mul_nonneg h4m_nn (div_nonneg h8_nn (pow_nonneg hQR_pos.le 3))
      have hH1r_nn : 0 ≤ x ^ (ε / 10) * (Q * R) / x ^ ε :=
        div_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _) hQR_pos.le) (Real.rpow_nonneg hx_pos.le _)
      have hH3r_nn : 0 ≤ x ^ (ε / 10) * (Q * R) := mul_nonneg (Real.rpow_nonneg hx_pos.le _) hQR_pos.le
      have hcomb : 4 * M_sh ^ 2 * (L₁' * L₂' * L₃' / ((q * q₀ : ℕ) : ℝ) ^ 3) * (H₁ : ℝ) * (H₃ : ℝ) *
          ((q * q₀).divisors.card : ℝ) ^ 2 ≤
          4 * M_sh ^ 2 * (8 * (c₂ * x / M) / (Q * R) ^ 3) * (x ^ (ε / 10) * (Q * R) / x ^ ε) *
          (x ^ (ε / 10) * (Q * R)) * (2 * C_d2 * x ^ (ε / 20)) :=
        mul_le_mul
          (mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hdiv h4m_nn) hH1_r (Nat.cast_nonneg _) hdiv_ub_nn)
            hH3_r (Nat.cast_nonneg _) (mul_nonneg hdiv_ub_nn hH1r_nn))
          htau2 (sq_nonneg _) (mul_nonneg (mul_nonneg hdiv_ub_nn hH1r_nn) hH3r_nn)
      have hrew : 4 * M_sh ^ 2 * (8 * (c₂ * x / M) / (Q * R) ^ 3) * (x ^ (ε / 10) * (Q * R) / x ^ ε) *
          (x ^ (ε / 10) * (Q * R)) * (2 * C_d2 * x ^ (ε / 20)) =
          64 * c₂ * (M_sh ^ 2 * C_d2) / (M * (Q * R)) * x ^ (1 - ε + 5 * ε / 20) := by
        have h1 : x ^ (ε / 10) * x ^ (ε / 10) * x ^ (ε / 20) * (x / x ^ ε) = x ^ (1 - ε + 5 * ε / 20) := by
          rw [hx_div_eps, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
        rw [← h1]
        exact (fun ms2 cc cd m qr p1 p2 xx xe (hm : m ≠ 0) (hqr : qr ≠ 0) (hxe : xe ≠ 0) => by
          field_simp [hm, hqr, hxe]; ring)
          (M_sh ^ 2) c₂ C_d2 M (Q * R) (x ^ (ε / 10)) (x ^ (ε / 20)) x (x ^ ε)
          hM_pos.ne' hQR_pos.ne' (Real.rpow_pos_of_pos hx_pos ε).ne'
      refine (hcomb.trans_eq hrew).trans ?_
      have hc_nn : 0 ≤ c₂ * (M_sh ^ 2 * C_d2) := mul_nonneg hc₂.le (mul_nonneg (sq_nonneg M_sh) hCd2.le)
      exact mul_le_mul
        (div_le_div_of_nonneg_right (show 64 * c₂ * (M_sh ^ 2 * C_d2) ≤ 2000 * c₂ * (M_sh ^ 2 * C_d2) by
          have : 64 * (c₂ * (M_sh ^ 2 * C_d2)) ≤ 2000 * (c₂ * (M_sh ^ 2 * C_d2)) := by linarith only [hc_nn]
          linarith only [this]) hMQ_pos.le)
        (hpow_cmp _ (by linarith only [hε]))
        (Real.rpow_nonneg hx_pos.le _)
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc₂.le) (mul_nonneg (sq_nonneg M_sh) hCd2.le)) hMQ_pos.le)

    have hE4 : C_K * (N₂' : ℝ) * (N₃' : ℝ) * (L₁' / Δ₁') * (((q * q₀ : ℕ) : ℝ) / ((H₁ : ℝ) * Δ₁')) ^ K_deg ≤
        2000 * c₂ * C_K / (M * (Q * R)) * x ^ (1 - ε + 3 * ε / 10) := by
      have hN2'_x : (N₂' : ℝ) ≤ 3 * x := hN2'_ub.trans (show 3 * N₂ ≤ 3 * x by linarith only [hN2_le_x])
      have hN3'_x : (N₃' : ℝ) ≤ 3 * x := hN3'_ub.trans (show 3 * N₁ ≤ 3 * x by linarith only [hN_le_x])
      have h3x_nn : 0 ≤ 3 * x := mul_nonneg (by norm_num) hx_pos.le
      have h2xp_nn : 0 ≤ 2 * x ^ (ε / 20) := mul_nonneg zero_le_two (Real.rpow_nonneg hx_pos.le _)
      have htail1_nn : 0 ≤ (((q * q₀ : ℕ) : ℝ) / ((H₁ : ℝ) * Δ₁')) ^ K_deg :=
        pow_nonneg (div_nonneg hqq0_pos.le (mul_nonneg (Nat.cast_nonneg _) hΔ1.le)) _
      have h1 : C_K * (N₂' : ℝ) * (N₃' : ℝ) * (L₁' / Δ₁') * (((q * q₀ : ℕ) : ℝ) / ((H₁ : ℝ) * Δ₁')) ^ K_deg ≤
          C_K * (3 * x) * (3 * x) * (2 * x ^ (ε / 20)) * x ^ (-(10 : ℝ)) :=
        mul_le_mul
          (mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hN2'_x hC_K.le) hN3'_x (Nat.cast_nonneg _)
              (mul_nonneg hC_K.le h3x_nn))
            (hL1_rat.trans (mul_le_mul_of_nonneg_left hLsm_rpow zero_le_two)) hL1d_nn
            (mul_nonneg (mul_nonneg hC_K.le h3x_nn) h3x_nn))
          (htail_i H₁ Δ₁' hH1 hΔ1 hH1_tail) htail1_nn
          (mul_nonneg (mul_nonneg (mul_nonneg hC_K.le h3x_nn) h3x_nn) h2xp_nn)
      have h2 : C_K * (3 * x) * (3 * x) * (2 * x ^ (ε / 20)) * x ^ (-(10 : ℝ)) =
          18 * C_K * x ^ (-8 + ε / 20) := by
        have hp : x * x * x ^ (ε / 20) * x ^ (-(10 : ℝ)) = x ^ (-8 + ε / 20) := by
          (conv_lhs => arg 1; arg 1; arg 1; rw [← Real.rpow_one x])
          (conv_lhs => arg 1; arg 1; arg 2; rw [← Real.rpow_one x])
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
        rw [← hp]
        exact (fun ck xx p1 p2 : ℝ => (by ring : ck * (3 * xx) * (3 * xx) * (2 * p1) * p2 = 18 * ck * (xx * xx * p1 * p2)))
          C_K x (x ^ (ε / 20)) (x ^ (-(10 : ℝ)))
      have h3 : 18 * C_K * x ^ (-8 + ε / 20) ≤ 18 * C_K * (c₂ * x ^ 2 / (M * (Q * R))) * x ^ (-8 + ε / 20) :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (mul_nonneg (by norm_num) hC_K.le) h1_le_c2x2)
          (Real.rpow_nonneg hx_pos.le _)
      have h4 : 18 * C_K * (c₂ * x ^ 2 / (M * (Q * R))) * x ^ (-8 + ε / 20) =
          18 * c₂ * C_K / (M * (Q * R)) * x ^ (-6 + ε / 20) := by
        have hp : x ^ 2 * x ^ (-8 + ε / 20) = x ^ (-6 + ε / 20) := by
          rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]; congr 1; push_cast; ring
        rw [← hp]
        exact (fun ck cc x2 d p : ℝ => (by ring : 18 * ck * (cc * x2 / d) * p = 18 * cc * ck / d * (x2 * p)))
          C_K c₂ (x ^ 2) (M * (Q * R)) (x ^ (-8 + ε / 20))
      refine ((h1.trans_eq h2).trans (h3.trans_eq h4)).trans ?_
      have hc_nn : 0 ≤ c₂ * C_K := mul_nonneg hc₂.le hC_K.le
      exact mul_le_mul
        (div_le_div_of_nonneg_right (show 18 * c₂ * C_K ≤ 2000 * c₂ * C_K by
          have : 18 * (c₂ * C_K) ≤ 2000 * (c₂ * C_K) := by linarith only [hc_nn]
          linarith only [this]) hMQ_pos.le)
        (hpow_cmp _ (by linarith only [hε, hε_le]))
        (Real.rpow_nonneg hx_pos.le _)
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc₂.le) hC_K.le) hMQ_pos.le)

    have hE5 : 2 * M_sh * C_K * L₁' * (N₂' : ℝ) * (H₁ : ℝ) * (L₃' / Δ₃') *
        (((q * q₀ : ℕ) : ℝ) / ((H₃ : ℝ) * Δ₃')) ^ K_deg ≤
        2000 * c₂ * (M_sh * C_K) / (M * (Q * R)) * x ^ (1 - ε + 3 * ε / 10) := by
      have hL1_x : L₁' ≤ 2 * x := hL1_ub.trans (show 2 * N₃ ≤ 2 * x by linarith only [hN3_le_x])
      have hN2'_x : (N₂' : ℝ) ≤ 3 * x := hN2'_ub.trans (show 3 * N₂ ≤ 3 * x by linarith only [hN2_le_x])
      have h2mc_nn : 0 ≤ 2 * M_sh * C_K := mul_nonneg (mul_nonneg zero_le_two hM_sh.le) hC_K.le
      have h2x_nn : 0 ≤ 2 * x := mul_nonneg zero_le_two hx_pos.le
      have h3x_nn : 0 ≤ 3 * x := mul_nonneg (by norm_num) hx_pos.le
      have hxp1_nn : 0 ≤ x ^ (1 + ε / 10) := Real.rpow_nonneg hx_pos.le _
      have h2xp_nn : 0 ≤ 2 * x ^ (ε / 20) := mul_nonneg zero_le_two (Real.rpow_nonneg hx_pos.le _)
      have htail3_nn : 0 ≤ (((q * q₀ : ℕ) : ℝ) / ((H₃ : ℝ) * Δ₃')) ^ K_deg :=
        pow_nonneg (div_nonneg hqq0_pos.le (mul_nonneg (Nat.cast_nonneg _) hΔ3.le)) _
      have h1 : 2 * M_sh * C_K * L₁' * (N₂' : ℝ) * (H₁ : ℝ) * (L₃' / Δ₃') *
          (((q * q₀ : ℕ) : ℝ) / ((H₃ : ℝ) * Δ₃')) ^ K_deg ≤
          2 * M_sh * C_K * (2 * x) * (3 * x) * x ^ (1 + ε / 10) * (2 * x ^ (ε / 20)) * x ^ (-(10 : ℝ)) :=
        mul_le_mul
          (mul_le_mul
            (mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left hL1_x h2mc_nn) hN2'_x (Nat.cast_nonneg _)
                (mul_nonneg h2mc_nn h2x_nn))
              hH1_x (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg h2mc_nn h2x_nn) h3x_nn))
            (hL3_rat.trans (mul_le_mul_of_nonneg_left hLsm_rpow zero_le_two)) hL3d_nn
            (mul_nonneg (mul_nonneg (mul_nonneg h2mc_nn h2x_nn) h3x_nn) hxp1_nn))
          (htail_i H₃ Δ₃' hH3 hΔ3 hH3_tail) htail3_nn
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h2mc_nn h2x_nn) h3x_nn) hxp1_nn) h2xp_nn)
      have h2 : 2 * M_sh * C_K * (2 * x) * (3 * x) * x ^ (1 + ε / 10) * (2 * x ^ (ε / 20)) * x ^ (-(10 : ℝ)) =
          24 * (M_sh * C_K) * x ^ (-7 + 3 * ε / 20) := by
        have hp : x * x * x ^ (1 + ε / 10) * x ^ (ε / 20) * x ^ (-(10 : ℝ)) = x ^ (-7 + 3 * ε / 20) := by
          (conv_lhs => arg 1; arg 1; arg 1; arg 1; rw [← Real.rpow_one x])
          (conv_lhs => arg 1; arg 1; arg 1; arg 2; rw [← Real.rpow_one x])
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
        rw [← hp]
        exact (fun ms ck xx p1 p2 p3 : ℝ => (by ring :
          2 * ms * ck * (2 * xx) * (3 * xx) * p1 * (2 * p2) * p3 = 24 * (ms * ck) * (xx * xx * p1 * p2 * p3)))
          M_sh C_K x (x ^ (1 + ε / 10)) (x ^ (ε / 20)) (x ^ (-(10 : ℝ)))
      have h3 : 24 * (M_sh * C_K) * x ^ (-7 + 3 * ε / 20) ≤
          24 * (M_sh * C_K) * (c₂ * x ^ 2 / (M * (Q * R))) * x ^ (-7 + 3 * ε / 20) :=
        mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (mul_nonneg (by norm_num) (mul_nonneg hM_sh.le hC_K.le)) h1_le_c2x2)
          (Real.rpow_nonneg hx_pos.le _)
      have h4 : 24 * (M_sh * C_K) * (c₂ * x ^ 2 / (M * (Q * R))) * x ^ (-7 + 3 * ε / 20) =
          24 * c₂ * (M_sh * C_K) / (M * (Q * R)) * x ^ (-5 + 3 * ε / 20) := by
        have hp : x ^ 2 * x ^ (-7 + 3 * ε / 20) = x ^ (-5 + 3 * ε / 20) := by
          rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]; congr 1; push_cast; ring
        rw [← hp]
        exact (fun mc cc x2 d p : ℝ => (by ring : 24 * mc * (cc * x2 / d) * p = 24 * cc * mc / d * (x2 * p)))
          (M_sh * C_K) c₂ (x ^ 2) (M * (Q * R)) (x ^ (-7 + 3 * ε / 20))
      refine ((h1.trans_eq h2).trans (h3.trans_eq h4)).trans ?_
      have hc_nn : 0 ≤ c₂ * (M_sh * C_K) := mul_nonneg hc₂.le (mul_nonneg hM_sh.le hC_K.le)
      exact mul_le_mul
        (div_le_div_of_nonneg_right (show 24 * c₂ * (M_sh * C_K) ≤ 2000 * c₂ * (M_sh * C_K) by
          have : 24 * (c₂ * (M_sh * C_K)) ≤ 2000 * (c₂ * (M_sh * C_K)) := by linarith only [hc_nn]
          linarith only [this]) hMQ_pos.le)
        (hpow_cmp _ (by linarith only [hε, hε_le]))
        (Real.rpow_nonneg hx_pos.le _)
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc₂.le) (mul_nonneg hM_sh.le hC_K.le)) hMQ_pos.le)

    have hE6 : 4 * M_sh ^ 2 * C_K * L₁' * L₃' * (H₁ : ℝ) * (H₃ : ℝ) * (L₂' / Δ₂') *
        (((q * q₀ : ℕ) : ℝ) / ((H₂ : ℝ) * Δ₂')) ^ K_deg ≤
        2000 * c₂ * (M_sh ^ 2 * C_K) / (M * (Q * R)) * x ^ (1 - ε + 3 * ε / 10) := by
      have hL1_x : L₁' ≤ 2 * x := hL1_ub.trans (show 2 * N₃ ≤ 2 * x by linarith only [hN3_le_x])
      have hL3_x : L₃' ≤ 2 * x := hL3_ub.trans (show 2 * N₁ ≤ 2 * x by linarith only [hN_le_x])
      have h4mc_nn : 0 ≤ 4 * M_sh ^ 2 * C_K := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg M_sh)) hC_K.le
      have h2x_nn : 0 ≤ 2 * x := mul_nonneg zero_le_two hx_pos.le
      have hxp1_nn : 0 ≤ x ^ (1 + ε / 10) := Real.rpow_nonneg hx_pos.le _
      have h2xp_nn : 0 ≤ 2 * x ^ (ε / 20) := mul_nonneg zero_le_two (Real.rpow_nonneg hx_pos.le _)
      have htail2_nn : 0 ≤ (((q * q₀ : ℕ) : ℝ) / ((H₂ : ℝ) * Δ₂')) ^ K_deg :=
        pow_nonneg (div_nonneg hqq0_pos.le (mul_nonneg (Nat.cast_nonneg _) hΔ2.le)) _
      have h1 : 4 * M_sh ^ 2 * C_K * L₁' * L₃' * (H₁ : ℝ) * (H₃ : ℝ) * (L₂' / Δ₂') *
          (((q * q₀ : ℕ) : ℝ) / ((H₂ : ℝ) * Δ₂')) ^ K_deg ≤
          4 * M_sh ^ 2 * C_K * (2 * x) * (2 * x) * x ^ (1 + ε / 10) * x ^ (1 + ε / 10) *
            (2 * x ^ (ε / 20)) * x ^ (-(10 : ℝ)) :=
        mul_le_mul
          (mul_le_mul
            (mul_le_mul
              (mul_le_mul
                (mul_le_mul (mul_le_mul_of_nonneg_left hL1_x h4mc_nn) hL3_x hL3_nn (mul_nonneg h4mc_nn h2x_nn))
                hH1_x (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg h4mc_nn h2x_nn) h2x_nn))
              hH3_x (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg h4mc_nn h2x_nn) h2x_nn) hxp1_nn))
            (hL2_rat.trans (mul_le_mul_of_nonneg_left hLsm_rpow zero_le_two)) hL2d_nn
            (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h4mc_nn h2x_nn) h2x_nn) hxp1_nn) hxp1_nn))
          (htail_i H₂ Δ₂' hH2 hΔ2 hH2_tail) htail2_nn
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h4mc_nn h2x_nn) h2x_nn) hxp1_nn) hxp1_nn) h2xp_nn)
      have h2 : 4 * M_sh ^ 2 * C_K * (2 * x) * (2 * x) * x ^ (1 + ε / 10) * x ^ (1 + ε / 10) *
          (2 * x ^ (ε / 20)) * x ^ (-(10 : ℝ)) = 32 * (M_sh ^ 2 * C_K) * x ^ (-6 + 5 * ε / 20) := by
        have hp : x * x * x ^ (1 + ε / 10) * x ^ (1 + ε / 10) * x ^ (ε / 20) * x ^ (-(10 : ℝ)) =
            x ^ (-6 + 5 * ε / 20) := by
          (conv_lhs => arg 1; arg 1; arg 1; arg 1; arg 1; rw [← Real.rpow_one x])
          (conv_lhs => arg 1; arg 1; arg 1; arg 1; arg 2; rw [← Real.rpow_one x])
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos,
            ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
          congr 1; ring
        rw [← hp]
        exact (fun ms2 ck xx p1 p2 p3 : ℝ => (by ring :
          4 * ms2 * ck * (2 * xx) * (2 * xx) * p1 * p1 * (2 * p2) * p3 =
          32 * (ms2 * ck) * (xx * xx * p1 * p1 * p2 * p3)))
          (M_sh ^ 2) C_K x (x ^ (1 + ε / 10)) (x ^ (ε / 20)) (x ^ (-(10 : ℝ)))
      have h3 : 32 * (M_sh ^ 2 * C_K) * x ^ (-6 + 5 * ε / 20) ≤
          32 * (M_sh ^ 2 * C_K) * (c₂ * x ^ 2 / (M * (Q * R))) * x ^ (-6 + 5 * ε / 20) :=
        mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg M_sh) hC_K.le)) h1_le_c2x2)
          (Real.rpow_nonneg hx_pos.le _)
      have h4 : 32 * (M_sh ^ 2 * C_K) * (c₂ * x ^ 2 / (M * (Q * R))) * x ^ (-6 + 5 * ε / 20) =
          32 * c₂ * (M_sh ^ 2 * C_K) / (M * (Q * R)) * x ^ (-4 + 5 * ε / 20) := by
        have hp : x ^ 2 * x ^ (-6 + 5 * ε / 20) = x ^ (-4 + 5 * ε / 20) := by
          rw [← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]; congr 1; push_cast; ring
        rw [← hp]
        exact (fun mc cc x2 d p : ℝ => (by ring : 32 * mc * (cc * x2 / d) * p = 32 * cc * mc / d * (x2 * p)))
          (M_sh ^ 2 * C_K) c₂ (x ^ 2) (M * (Q * R)) (x ^ (-6 + 5 * ε / 20))
      refine ((h1.trans_eq h2).trans (h3.trans_eq h4)).trans ?_
      have hc_nn : 0 ≤ c₂ * (M_sh ^ 2 * C_K) := mul_nonneg hc₂.le (mul_nonneg (sq_nonneg M_sh) hC_K.le)
      exact mul_le_mul
        (div_le_div_of_nonneg_right (show 32 * c₂ * (M_sh ^ 2 * C_K) ≤ 2000 * c₂ * (M_sh ^ 2 * C_K) by
          have : 32 * (c₂ * (M_sh ^ 2 * C_K)) ≤ 2000 * (c₂ * (M_sh ^ 2 * C_K)) := by linarith only [hc_nn]
          linarith only [this]) hMQ_pos.le)
        (hpow_cmp _ (by linarith only [hε, hε_le]))
        (Real.rpow_nonneg hx_pos.le _)
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc₂.le) (mul_nonneg (sq_nonneg M_sh) hC_K.le)) hMQ_pos.le)
    have hsum6 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hE1 hE2) hE3) hE4) hE5) hE6
    refine hsum6.trans_eq ?_
    exact (fun c d a1 a2 a3 a4 a5 a6 P : ℝ => (by ring :
      2000 * c * a1 / d * P + 2000 * c * a2 / d * P + 2000 * c * a3 / d * P +
      2000 * c * a4 / d * P + 2000 * c * a5 / d * P + 2000 * c * a6 / d * P =
      2000 * c * (a1 + a2 + a3 + a4 + a5 + a6) / d * P))
      c₂ (M * (Q * R)) (C_cop * C_d2) (M_sh * C_d2) (M_sh ^ 2 * C_d2) C_K (M_sh * C_K) (M_sh ^ 2 * C_K)
      (x ^ (1 - ε + 3 * ε / 10))

  have hsum_q :
      (∑ q ∈ (Finset.Icc Q₀ Q₁).filter (fun q => Nat.Coprime q (a.natAbs * q₀)),
        (2 * C_cop * (((q * q₀).divisors.card : ℝ) / ((q * q₀).totient : ℝ)) *
          ((L₁' / Δ₁') * (N₂' : ℝ) * (N₃' : ℝ) + (N₁' : ℝ) * (L₂' / Δ₂') * (N₃' : ℝ) +
           (N₁' : ℝ) * (N₂' : ℝ) * (L₃' / Δ₃')) +
         2 * M_sh * (L₁' * (N₂' : ℝ) * L₃' / ((q * q₀ : ℕ) : ℝ) ^ 2) * (H₁ : ℝ) * ((q * q₀).divisors.card : ℝ) +
         4 * M_sh ^ 2 * (L₁' * L₂' * L₃' / ((q * q₀ : ℕ) : ℝ) ^ 3) * (H₁ : ℝ) * (H₃ : ℝ) *
           ((q * q₀).divisors.card : ℝ) ^ 2 +
         C_K * (N₂' : ℝ) * (N₃' : ℝ) * (L₁' / Δ₁') * (((q * q₀ : ℕ) : ℝ) / ((H₁ : ℝ) * Δ₁')) ^ K_deg +
         2 * M_sh * C_K * L₁' * (N₂' : ℝ) * (H₁ : ℝ) * (L₃' / Δ₃') *
           (((q * q₀ : ℕ) : ℝ) / ((H₃ : ℝ) * Δ₃')) ^ K_deg +
         4 * M_sh ^ 2 * C_K * L₁' * L₃' * (H₁ : ℝ) * (H₃ : ℝ) * (L₂' / Δ₂') *
           (((q * q₀ : ℕ) : ℝ) / ((H₂ : ℝ) * Δ₂')) ^ K_deg)) ≤
      (8000 * c₂ * (C_cop * C_d2 + M_sh * C_d2 + M_sh ^ 2 * C_d2 + C_K + M_sh * C_K + M_sh ^ 2 * C_K) / M) *
        x ^ (1 - ε + 3 * ε / 10) := by
    calc
      _ ≤ ∑ _q ∈ (Finset.Icc Q₀ Q₁).filter (fun q => Nat.Coprime q (a.natAbs * q₀)),
            (2000 * c₂ * (C_cop * C_d2 + M_sh * C_d2 + M_sh ^ 2 * C_d2 + C_K + M_sh * C_K + M_sh ^ 2 * C_K) /
              (M * (Q * R))) * x ^ (1 - ε + 3 * ε / 10) := sum_le_sum hq_pt
      _ = (((Finset.Icc Q₀ Q₁).filter (fun q => Nat.Coprime q (a.natAbs * q₀))).card : ℝ) *
            ((2000 * c₂ * (C_cop * C_d2 + M_sh * C_d2 + M_sh ^ 2 * C_d2 + C_K + M_sh * C_K + M_sh ^ 2 * C_K) /
              (M * (Q * R))) * x ^ (1 - ε + 3 * ε / 10)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (4 * Q * R) *
            ((2000 * c₂ * (C_cop * C_d2 + M_sh * C_d2 + M_sh ^ 2 * C_d2 + C_K + M_sh * C_K + M_sh ^ 2 * C_K) /
              (M * (Q * R))) * x ^ (1 - ε + 3 * ε / 10)) := by
          have hCsum_nn : 0 ≤ C_cop * C_d2 + M_sh * C_d2 + M_sh ^ 2 * C_d2 + C_K + M_sh * C_K + M_sh ^ 2 * C_K := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hC_cop.le hCd2.le)

              (mul_nonneg hM_sh.le hCd2.le)) (mul_nonneg (sq_nonneg M_sh) hCd2.le)) hC_K.le)
              (mul_nonneg hM_sh.le hC_K.le)) (mul_nonneg (sq_nonneg M_sh) hC_K.le)
          exact mul_le_mul_of_nonneg_right hQcard
            (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc₂.le) hCsum_nn)
              (mul_nonneg hM_pos.le hQR_pos.le)) (Real.rpow_nonneg hx_pos.le _))
      _ = (8000 * c₂ * (C_cop * C_d2 + M_sh * C_d2 + M_sh ^ 2 * C_d2 + C_K + M_sh * C_K + M_sh ^ 2 * C_K) / M) *
            x ^ (1 - ε + 3 * ε / 10) := by
          exact (fun q r s m p (hm : m ≠ 0) (hq : q * r ≠ 0) => by field_simp [hm, hq]; ring)
            Q R (2000 * c₂ * (C_cop * C_d2 + M_sh * C_d2 + M_sh ^ 2 * C_d2 + C_K + M_sh * C_K + M_sh ^ 2 * C_K))
            M (x ^ (1 - ε + 3 * ε / 10)) hM_pos.ne' hQR_pos.ne'
  have hpre : B_c * B_α * (M_fin.card : ℝ) ≤ x ^ (ε / 20) * x ^ (ε / 20) * (2 * M) :=
    mul_le_mul (mul_le_mul hBc_le hBα_rpow hBα_nn (Real.rpow_nonneg hx_pos.le _)) hMcard (Nat.cast_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hx_pos.le _))
  have hCsum_nn : 0 ≤ C_cop * C_d2 + M_sh * C_d2 + M_sh ^ 2 * C_d2 + C_K + M_sh * C_K + M_sh ^ 2 * C_K := add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg hC_cop.le hCd2.le)

      (mul_nonneg hM_sh.le hCd2.le)) (mul_nonneg (sq_nonneg M_sh) hCd2.le)) hC_K.le)
      (mul_nonneg hM_sh.le hC_K.le)) (mul_nonneg (sq_nonneg M_sh) hC_K.le)
  have hC16 : 16000 * c₂ * (C_cop * C_d2 + M_sh * C_d2 + M_sh ^ 2 * C_d2 + C_K + M_sh * C_K + M_sh ^ 2 * C_K) ≤ C_big := by
    dsimp only [C_big]
    nlinarith only [hc₂, hCsum_nn]
  have hsum_q_nn : 0 ≤ ∑ q ∈ (Finset.Icc Q₀ Q₁).filter (fun q => Nat.Coprime q (a.natAbs * q₀)),
      (2 * C_cop * (((q * q₀).divisors.card : ℝ) / ((q * q₀).totient : ℝ)) *
        ((L₁' / Δ₁') * (N₂' : ℝ) * (N₃' : ℝ) + (N₁' : ℝ) * (L₂' / Δ₂') * (N₃' : ℝ) +
         (N₁' : ℝ) * (N₂' : ℝ) * (L₃' / Δ₃')) +
       2 * M_sh * (L₁' * (N₂' : ℝ) * L₃' / ((q * q₀ : ℕ) : ℝ) ^ 2) * (H₁ : ℝ) * ((q * q₀).divisors.card : ℝ) +
       4 * M_sh ^ 2 * (L₁' * L₂' * L₃' / ((q * q₀ : ℕ) : ℝ) ^ 3) * (H₁ : ℝ) * (H₃ : ℝ) *
         ((q * q₀).divisors.card : ℝ) ^ 2 +
       C_K * (N₂' : ℝ) * (N₃' : ℝ) * (L₁' / Δ₁') * (((q * q₀ : ℕ) : ℝ) / ((H₁ : ℝ) * Δ₁')) ^ K_deg +
       2 * M_sh * C_K * L₁' * (N₂' : ℝ) * (H₁ : ℝ) * (L₃' / Δ₃') *
         (((q * q₀ : ℕ) : ℝ) / ((H₃ : ℝ) * Δ₃')) ^ K_deg +
       4 * M_sh ^ 2 * C_K * L₁' * L₃' * (H₁ : ℝ) * (H₃ : ℝ) * (L₂' / Δ₂') *
         (((q * q₀ : ℕ) : ℝ) / ((H₂ : ℝ) * Δ₂')) ^ K_deg) := by
    refine sum_nonneg fun q _ => ?_
    have hL1d : 0 ≤ L₁' / Δ₁' := div_nonneg hL1_nn hΔ1.le
    have hL2d : 0 ≤ L₂' / Δ₂' := div_nonneg hL2_nn hΔ2.le
    have hL3d : 0 ≤ L₃' / Δ₃' := div_nonneg hL3_nn hΔ3.le
    refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_
    · exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC_cop.le) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
        (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hL1d (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hL2d) (Nat.cast_nonneg _)))
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hL3d))
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hM_sh.le)
        (div_nonneg (mul_nonneg (mul_nonneg hL1_nn (Nat.cast_nonneg _)) hL3_nn) (sq_nonneg _)))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg M_sh))
        (div_nonneg (mul_nonneg (mul_nonneg hL1_nn hL2_nn) hL3_nn) (pow_nonneg (Nat.cast_nonneg _) 3)))
        (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_K.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hL1d)
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hΔ1.le)) _)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hM_sh.le) hC_K.le)
        hL1_nn) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hL3d)
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hΔ3.le)) _)
    · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (sq_nonneg M_sh)) hC_K.le) hL1_nn) hL3_nn) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hL2d)
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hΔ2.le)) _)
  calc
    B_c * B_α * (M_fin.card : ℝ) * _
      ≤ (x ^ (ε / 20) * x ^ (ε / 20) * (2 * M)) *
          ((8000 * c₂ * (C_cop * C_d2 + M_sh * C_d2 + M_sh ^ 2 * C_d2 + C_K + M_sh * C_K + M_sh ^ 2 * C_K) / M) *
            x ^ (1 - ε + 3 * ε / 10)) :=
        mul_le_mul hpre hsum_q hsum_q_nn
          (mul_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.rpow_nonneg hx_pos.le _)) (mul_nonneg zero_le_two hM_pos.le))
    _ = (16000 * c₂ * (C_cop * C_d2 + M_sh * C_d2 + M_sh ^ 2 * C_d2 + C_K + M_sh * C_K + M_sh ^ 2 * C_K)) *
          x ^ (1 - ε + 4 * ε / 10) := by
        have hp : x ^ (ε / 20) * x ^ (ε / 20) * x ^ (1 - ε + 3 * ε / 10) = x ^ (1 - ε + 4 * ε / 10) := by
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
        rw [← hp]
        exact (fun p1 p2 m cs p3 (hm : m ≠ 0) => by field_simp [hm]; ring)
          (x ^ (ε / 20)) (x ^ (ε / 20)) M
          (c₂ * (C_cop * C_d2 + M_sh * C_d2 + M_sh ^ 2 * C_d2 + C_K + M_sh * C_K + M_sh ^ 2 * C_K))
          (x ^ (1 - ε + 3 * ε / 10)) hM_pos.ne'
    _ ≤ C_big * x ^ (1 - ε + 4 * ε / 10) := mul_le_mul_of_nonneg_right hC16 (Real.rpow_nonneg hx_pos.le _)
    _ ≤ ((1 / 2) * x ^ (ε / 10)) * x ^ (1 - ε + 4 * ε / 10) :=
        mul_le_mul_of_nonneg_right (by linarith only [hCbig_le]) (Real.rpow_nonneg hx_pos.le _)
    _ = (1 / 2) * x ^ (1 - ε / 2) := by
        rw [mul_assoc, ← Real.rpow_add hx_pos]; congr 2; ring




end
end Conjectures.Goldbach.Maynard11over21.TripleDivisor
