import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropZhangExp

open scoped BigOperators Classical
open Real

namespace Conjectures.Goldbach.Maynard11over21

section PropZhang


















private lemma log_le_rpow_div_z {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith only [h1]

private lemma log_rpow_le_const_rpow_z {E α : ℝ} (hE : 0 < E) (hα : 0 < α) :
    ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ E ≤ (E / α) ^ E * x ^ α := by
  intro x hx
  have hx_pos : 0 < x := by linarith only [hx]
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ (E / α) * x ^ (α / E) := by
    have h0 := log_le_rpow_div_z hx_pos (div_pos hα hE)
    exact h0.trans_eq (by field_simp [hα.ne', hE.ne'])
  calc (Real.log x) ^ E
      ≤ ((E / α) * x ^ (α / E)) ^ E := Real.rpow_le_rpow hlog_nn h1 hE.le
    _ = (E / α) ^ E * (x ^ (α / E)) ^ E := Real.mul_rpow (by positivity) (Real.rpow_nonneg hx_pos.le _)
    _ = (E / α) ^ E * x ^ α := by rw [← Real.rpow_mul hx_pos.le, div_mul_cancel₀ _ hE.ne']

private lemma y0Param_le_rpow_z {x η : ℝ} (hη : 0 < η)
    (hx : max 16 (Real.exp (Real.exp (1 / η))) ≤ x) :
    y0Param x ≤ x ^ η := by
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp (Real.exp (1 / η)) ≤ x := (le_max_right _ _).trans hx
  have hlogx : Real.exp (1 / η) ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hxe
  have hloglogx : 1 / η ≤ Real.log (Real.log x) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogx
  have hll_pos : 0 < Real.log (Real.log x) := lt_of_lt_of_le (by positivity) hloglogx
  have hexp : 1 / Real.log (Real.log x) ≤ η := by
    rw [div_le_iff₀ hll_pos]
    have h1 : 1 ≤ η * Real.log (Real.log x) := by
      have := (div_le_iff₀ hη).mp hloglogx
      linarith only [this]
    linarith only [h1]
  unfold y0Param
  exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) hexp

private lemma const_le_rpow_of_ge_z {C η x : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hx : max 1 (C ^ (1 / η)) ≤ x) :
    C ≤ x ^ η := by
  have h1 : C ^ (1 / η) ≤ x := (le_max_right _ _).trans hx
  have h2 : (C ^ (1 / η)) ^ η ≤ x ^ η := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) h1 hη.le
  rw [← Real.rpow_mul hC.le, one_div_mul_cancel hη.ne', Real.rpow_one] at h2
  exact h2

private lemma dispersionE1_scale
    (a : ℤ) (Q R M N : ℝ) (H₁ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ)
    {S_l S_a : ℝ} (hSl : 0 < S_l) (hSa : 0 < S_a) :
    ‖dispersionE1 a Q R M N H₁ lam α‖ =
      S_l ^ 2 * S_a ^ 2 *
        ‖dispersionE1 a Q R M N H₁ (fun q r => lam q r / (S_l : ℂ))
          (fun n => if n ∈ dyadicIoc N then α n / (S_a : ℂ) else 0)‖ := by
  have hSlC : (S_l : ℂ) ≠ 0 := by exact_mod_cast hSl.ne'
  have hSaC : (S_a : ℂ) ≠ 0 := by exact_mod_cast hSa.ne'
  have heq : dispersionE1 a Q R M N H₁ lam α =
      (((S_l ^ 2 * S_a ^ 2 : ℝ) : ℂ)) *
        dispersionE1 a Q R M N H₁ (fun q r => lam q r / (S_l : ℂ))
          (fun n => if n ∈ dyadicIoc N then α n / (S_a : ℂ) else 0) := by
    unfold dispersionE1
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    rw [← mul_assoc, mul_comm (((S_l ^ 2 * S_a ^ 2 : ℝ) : ℂ)), mul_assoc]
    apply congrArg (((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * ·)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r₂ _
    rw [← mul_assoc, Finset.mul_sum]
    have hsplit : ∀ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
        (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ : ℕ) : ℂ))) *
          (∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0,
              SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
              SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * (((n₁ : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ))) =
        (((S_l ^ 2 * S_a ^ 2 : ℝ) : ℂ) *
          ((lam q r₁ / (S_l : ℂ)) * starRingEnd ℂ (lam q r₂ / (S_l : ℂ)) /
            ((((q * r₂).totient : ℕ) : ℂ) * ((q * r₁ : ℕ) : ℂ)))) *
          (∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ => Nat.Coprime n₂ (q * r₂)),
            (if n₁ ∈ dyadicIoc N then α n₁ / (S_a : ℂ) else 0) *
            starRingEnd ℂ (if n₂ ∈ dyadicIoc N then α n₂ / (S_a : ℂ) else 0) *
            ∑ h ∈ (Finset.Icc (-(H₁ : ℤ)) (H₁ : ℤ)).erase 0,
              SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ : ℕ) : ℝ)) *
              SwitchSqrt.eC (((a : ℝ) * (h : ℝ) * (((n₁ : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ))) := by
      intro n₁ hn₁
      have hn₁_dy : n₁ ∈ dyadicIoc N := (Finset.mem_filter.mp hn₁).1
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n₂ hn₂
      have hn₂_dy : n₂ ∈ dyadicIoc N := (Finset.mem_filter.mp hn₂).1
      rw [ite_eq_left hn₁_dy, ite_eq_left hn₂_dy, map_div₀, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal]
      have hring : ∀ (A B C D E F : ℂ),
          A * B / C * (D * E * F) =
          (((S_l ^ 2 * S_a ^ 2 : ℝ) : ℂ) * (A / (S_l : ℂ) * (B / (S_l : ℂ)) / C)) *
            (D / (S_a : ℂ) * (E / (S_a : ℂ)) * F) := fun _ _ _ _ _ _ => by
        push_cast; field_simp [hSlC, hSaC]
      exact hring _ _ _ _ _ _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hsplit
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma dispersionE2_scale_z
    (a : ℤ) (Q R M N Δ : ℝ) (H₂ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ)
    {S_l S_a : ℝ} (hSl : 0 < S_l) (hSa : 0 < S_a) :
    ‖dispersionE2 a Q R M N Δ H₂ lam α‖ =
      S_l ^ 2 * S_a ^ 2 *
        ‖dispersionE2 a Q R M N Δ H₂ (fun q r => lam q r / (S_l : ℂ))
          (fun n => if n ∈ dyadicIoc N then α n / (S_a : ℂ) else 0)‖ := by
  have hSlC : (S_l : ℂ) ≠ 0 := by exact_mod_cast hSl.ne'
  have hSaC : (S_a : ℂ) ≠ 0 := by exact_mod_cast hSa.ne'
  have heq : dispersionE2 a Q R M N Δ H₂ lam α =
      (((S_l ^ 2 * S_a ^ 2 : ℝ) : ℂ)) *
        dispersionE2 a Q R M N Δ H₂ (fun q r => lam q r / (S_l : ℂ))
          (fun n => if n ∈ dyadicIoc N then α n / (S_a : ℂ) else 0) := by
    unfold dispersionE2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    rw [← mul_assoc, mul_comm (((S_l ^ 2 * S_a ^ 2 : ℝ) : ℂ)), mul_assoc]
    apply congrArg (((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * ·)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r₂ _
    rw [← mul_assoc, Finset.mul_sum]
    have hsplit : ∀ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
        (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
          (∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
              Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
              (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
              SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
              SwitchSqrt.eC (
                ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
                ((a : ℝ) * (h : ℝ) * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℝ)) / (r₂ : ℝ))) =
        (((S_l ^ 2 * S_a ^ 2 : ℝ) : ℂ) *
          ((lam q r₁ / (S_l : ℂ)) * starRingEnd ℂ (lam q r₂ / (S_l : ℂ)) / ((q * r₁ * r₂ : ℕ) : ℂ))) *
          (∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
              Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
              (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
            (if n₁ ∈ dyadicIoc N then α n₁ / (S_a : ℂ) else 0) *
            starRingEnd ℂ (if n₂ ∈ dyadicIoc N then α n₂ / (S_a : ℂ) else 0) *
            ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
              SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
              SwitchSqrt.eC (
                ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
                ((a : ℝ) * (h : ℝ) * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℝ)) / (r₂ : ℝ))) := by
      intro n₁ hn₁
      have hn₁_dy : n₁ ∈ dyadicIoc N := (Finset.mem_filter.mp hn₁).1
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n₂ hn₂
      have hn₂_dy : n₂ ∈ dyadicIoc N := (Finset.mem_filter.mp hn₂).1
      rw [ite_eq_left hn₁_dy, ite_eq_left hn₂_dy, map_div₀, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal]
      have hring : ∀ (A B C D E F : ℂ),
          A * B / C * (D * E * F) =
          (((S_l ^ 2 * S_a ^ 2 : ℝ) : ℂ) * (A / (S_l : ℂ) * (B / (S_l : ℂ)) / C)) *
            (D / (S_a : ℂ) * (E / (S_a : ℂ)) * F) := fun _ _ _ _ _ _ => by
        push_cast; field_simp [hSlC, hSaC]
      exact hring _ _ _ _ _ _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hsplit
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]



private noncomputable def zhangShellD (k : ℕ) : ℝ := (2 : ℝ) ^ k / 2
private noncomputable def zhangShellQ (D Q₂ : ℝ) (b : Bool) : ℝ := if b then 2 * D * Q₂ else D * Q₂
private noncomputable def zhangShellR (Q₁ D : ℝ) (b : Bool) : ℝ := if b then Q₁ / D else Q₁ / (2 * D)

private lemma mem_dyadicIoc_iff_real_z {X : ℝ} (hX : 0 ≤ X) {n : ℕ} :
    n ∈ dyadicIoc X ↔ X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := by
  unfold dyadicIoc
  rw [Finset.mem_Ioc, Nat.floor_lt hX, Nat.le_floor_iff (by linarith only [hX])]

private lemma dyadic_smooth_cover_z {x : ℝ} (hx : 16 ≤ x) {d : ℕ} (hd : 1 ≤ d) (hdy : (d : ℝ) < y0Param x) :
    ∃ k ∈ Finset.range (⌊2 * Real.log x⌋₊ + 2),
      d ∈ dyadicIoc (zhangShellD k) ∧ zhangShellD k < y0Param x ∧ (1 : ℝ) / 2 ≤ zhangShellD k := by
  have hd_pos : 0 < d := hd
  set k : ℕ := Nat.log 2 d
  have h2k_le : (2 : ℝ) ^ k ≤ (d : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hd_lt : (d : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) d
  set k' : ℕ := if d = 2 ^ k then k else k + 1
  have hk'_le : k' ≤ k + 1 := by dsimp only [k']; split_ifs <;> omega
  have hD_lo : (1 : ℝ) / 2 ≤ zhangShellD k' := by
    unfold zhangShellD
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k' := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith only [h1]
  have hD_lt_d : zhangShellD k' < (d : ℝ) := by
    dsimp only [k', zhangShellD]
    split_ifs with heq
    · linarith only [h2k_le, show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
    · have hgt : 2 ^ k < d := lt_of_le_of_ne (Nat.pow_log_le_self 2 (by omega)) (Ne.symm heq)
      have hgtR : (2 : ℝ) ^ k < (d : ℝ) := by exact_mod_cast hgt
      rw [pow_succ]; linarith only [hgtR]
  have hd_le_2D : (d : ℝ) ≤ 2 * zhangShellD k' := by
    dsimp only [k', zhangShellD]
    split_ifs with heq
    · have heqR : (d : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast heq
      linarith only [heqR]
    · linarith only [hd_lt]
  have hmem_dy : d ∈ dyadicIoc (zhangShellD k') :=
    (mem_dyadicIoc_iff_real_z (by linarith only [hD_lo])).mpr ⟨hD_lt_d, hd_le_2D⟩
  have hD_lt_y : zhangShellD k' < y0Param x := hD_lt_d.trans hdy
  have hk_lt : k' < ⌊2 * Real.log x⌋₊ + 2 := by
    have hx_pos : 0 < x := by linarith only [hx]
    have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx])
    have hy0_le_x : y0Param x ≤ x := by
      unfold y0Param
      have hlog16 : 1 < Real.log (16 : ℝ) := by
        have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
        simpa using Real.log_lt_log (Real.exp_pos 1) h1
      have hlogx_gt1 : 1 < Real.log x := hlog16.trans_le (Real.log_le_log (by norm_num) hx)
      have hll_pos : 0 < Real.log (Real.log x) := Real.log_pos hlogx_gt1
      by_cases hll1 : 1 ≤ Real.log (Real.log x)
      · exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx])
          (div_le_one_of_le₀ hll1 hll_pos.le)).trans_eq (Real.rpow_one x)
      ·
        exfalso
        have he2 : Real.exp 2 < 16 := by
          have he := Real.exp_one_lt_d9
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith only [he, h2, Real.exp_pos 1]
        have he_lt_logx : Real.exp 1 < Real.log x := by
          have h2 : (2 : ℝ) < Real.log 16 := by simpa using Real.log_lt_log (Real.exp_pos 2) he2
          have h3 : (2 : ℝ) < Real.log x := h2.trans_le (Real.log_le_log (by norm_num) hx)

          have h16 : Real.exp (Real.exp 1) < 16 := by
            have he1 : Real.exp 1 < 2.72 := by have := Real.exp_one_lt_d9; linarith
            have hexp272 : Real.exp 2.72 < 16 := by
              have h072 : Real.exp (72 / 100 : ℝ) < 2.1 := by
                have h1 := Real.exp_bound (x := (72 / 100 : ℝ)) (n := 4) (by norm_num) (by norm_num)
                rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
                  Finset.sum_range_zero] at h1
                norm_num [Nat.factorial] at h1
                linarith [(abs_le.mp h1).2]
              have h272 : Real.exp 2.72 = Real.exp 1 * Real.exp 1 * Real.exp (72 / 100) := by
                rw [← Real.exp_add, ← Real.exp_add]; congr 1; norm_num
              have he1' : Real.exp 1 < 2.72 := he1
              nlinarith only [h272, he1', h072, Real.exp_pos 1, Real.exp_pos (72 / 100 : ℝ)]
            exact (Real.exp_lt_exp.mpr he1).trans hexp272
          have h16_log : Real.exp 1 < Real.log 16 := by simpa using Real.log_lt_log (Real.exp_pos _) h16
          exact h16_log.trans_le (Real.log_le_log (by norm_num) hx)
        have h1_lt : 1 < Real.log (Real.log x) := by
          simpa using Real.log_lt_log (Real.exp_pos 1) he_lt_logx
        exact hll1 h1_lt.le
    have h2k_lt_x : (2 : ℝ) ^ k < x := lt_of_le_of_lt h2k_le (hdy.trans_le hy0_le_x)
    have hlog2k : (k : ℝ) * Real.log 2 < Real.log x := by
      have h1 := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k) h2k_lt_x
      rwa [Real.log_pow] at h1
    have hlog2_ge : (1 : ℝ) / 2 < Real.log 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) < 2 := by
        have hsq : Real.exp 1 < 4 := by have := Real.exp_one_lt_d9; linarith
        have h2 : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; congr 1; norm_num
        nlinarith only [hsq, h2, Real.exp_pos (1 / 2 : ℝ)]
      simpa using Real.log_lt_log (Real.exp_pos _) h1
    have hk_lt_2log : (k : ℝ) < 2 * Real.log x := by
      have h1 : (k : ℝ) * ((1 : ℝ) / 2) ≤ (k : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_ge.le (Nat.cast_nonneg k)
      linarith only [h1, hlog2k]
    have hk_le_fl : k ≤ ⌊2 * Real.log x⌋₊ := Nat.le_floor hk_lt_2log.le
    omega
  exact ⟨k', Finset.mem_range.mpr hk_lt, hmem_dy, hD_lt_y, hD_lo⟩

private lemma binary_prod_cover_z {A B : ℝ} {a b : ℕ} (hA : (1 : ℝ) / 2 ≤ A) (hB : (1 : ℝ) / 2 ≤ B)
    (ha : a ∈ dyadicIoc A) (hb : b ∈ dyadicIoc B) :
    ∃ s : Bool, (1 : ℝ) / 2 ≤ zhangShellQ A B s ∧ a * b ∈ dyadicIoc (zhangShellQ A B s) := by
  have hA_pos : 0 < A := by linarith only [hA]
  have hB_pos : 0 < B := by linarith only [hB]
  obtain ⟨ha_gt, ha_le⟩ := (mem_dyadicIoc_iff_real_z hA_pos.le).mp ha
  obtain ⟨hb_gt, hb_le⟩ := (mem_dyadicIoc_iff_real_z hB_pos.le).mp hb
  have hab_gt : A * B < ((a * b : ℕ) : ℝ) := by push_cast; exact mul_lt_mul'' ha_gt hb_gt hA_pos.le hB_pos.le
  have hab_le : ((a * b : ℕ) : ℝ) ≤ 4 * A * B := by
    push_cast; linarith only [mul_le_mul ha_le hb_le (Nat.cast_nonneg _) (by positivity)]
  by_cases hmid : ((a * b : ℕ) : ℝ) ≤ 2 * A * B
  · refine ⟨false, ?_, ?_⟩
    · simp only [zhangShellQ, Bool.false_eq_true, ↓reduceIte]
      by_cases hAB : (1 : ℝ) / 2 ≤ A * B
      · exact hAB
      · exfalso
        have hab1 : (1 : ℝ) ≤ ((a * b : ℕ) : ℝ) := by
          have ha1 : 1 ≤ a := by have := (Finset.mem_Ioc.mp ha).1; omega
          have hb1 : 1 ≤ b := by have := (Finset.mem_Ioc.mp hb).1; omega
          exact_mod_cast Nat.mul_pos ha1 hb1
        linarith only [hmid, hAB, hab1]
    · simp only [zhangShellQ, Bool.false_eq_true, ↓reduceIte]
      exact (mem_dyadicIoc_iff_real_z (by positivity)).mpr ⟨hab_gt, by linarith only [hmid]⟩
  · push Not at hmid
    refine ⟨true, ?_, ?_⟩
    · simp only [zhangShellQ, ↓reduceIte]; nlinarith only [hA, hB]
    · simp only [zhangShellQ, ↓reduceIte]
      exact (mem_dyadicIoc_iff_real_z (by positivity)).mpr ⟨hmid, by linarith only [hab_le]⟩

private lemma binary_quot_cover_z {Q D : ℝ} {q d r : ℕ} (hQ : (1 : ℝ) / 2 ≤ Q) (hD : (1 : ℝ) / 2 ≤ D)
    (hq : q ∈ dyadicIoc Q) (hd : d ∈ dyadicIoc D) (hdr : d * r = q) :
    ∃ s : Bool, (1 : ℝ) / 2 ≤ zhangShellR Q D s ∧ r ∈ dyadicIoc (zhangShellR Q D s) := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hD_pos : 0 < D := by linarith only [hD]
  obtain ⟨hq_gt, hq_le⟩ := (mem_dyadicIoc_iff_real_z hQ_pos.le).mp hq
  obtain ⟨hd_gt, hd_le⟩ := (mem_dyadicIoc_iff_real_z hD_pos.le).mp hd
  have hdr_R : (d : ℝ) * (r : ℝ) = (q : ℝ) := by exact_mod_cast hdr
  have hr_gt : Q / (2 * D) < (r : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (d : ℝ) * (r : ℝ) ≤ (2 * D) * (r : ℝ) := mul_le_mul_of_nonneg_right hd_le (Nat.cast_nonneg r)
    linarith only [hq_gt, hdr_R, h1]
  have hr_le : (r : ℝ) ≤ 2 * (Q / D) := by
    have h1 : D * (r : ℝ) ≤ (d : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_right hd_gt.le (Nat.cast_nonneg r)
    rw [show 2 * (Q / D) = (2 * Q) / D by ring, le_div_iff₀ hD_pos]
    linarith only [hq_le, hdr_R, h1]
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
    have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
    have hr_pos : 1 ≤ r := by
      by_contra h0; push Not at h0; have hz : r = 0 := by omega
      rw [hz, mul_zero] at hdr; omega
    exact_mod_cast hr_pos
  by_cases hmid : (r : ℝ) ≤ Q / D
  · refine ⟨false, ?_, ?_⟩
    · simp only [zhangShellR, Bool.false_eq_true, ↓reduceIte]
      have h1 : 1 ≤ Q / D := hr1.trans hmid
      linarith only [h1, show Q / (2 * D) = (Q / D) / 2 by ring]
    · simp only [zhangShellR, Bool.false_eq_true, ↓reduceIte]
      exact (mem_dyadicIoc_iff_real_z (by positivity)).mpr ⟨hr_gt, by linarith only [hmid, show 2 * (Q / (2 * D)) = Q / D by ring]⟩
  · push Not at hmid
    refine ⟨true, ?_, ?_⟩
    · simp only [zhangShellR, ↓reduceIte]
      by_contra hlt; push Not at hlt
      have hle1 : 2 * (Q / D) < 1 := by linarith only [hlt]
      linarith only [hr1, hr_le, hle1]
    · simp only [zhangShellR, ↓reduceIte]
      exact (mem_dyadicIoc_iff_real_z (by positivity)).mpr ⟨hmid, hr_le⟩

private noncomputable def sgnCZ (z : ℂ) : ℂ :=
  if z = 0 then 0 else starRingEnd ℂ z / (‖z‖ : ℂ)

private lemma norm_sgnCZ_le_one (z : ℂ) : ‖sgnCZ z‖ ≤ 1 := by
  unfold sgnCZ
  by_cases hz : z = 0
  · rw [ite_eq_left hz, norm_zero]; exact zero_le_one
  · rw [ite_eq_right hz, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

private lemma sgnCZ_mul_self (z : ℂ) : sgnCZ z * z = (‖z‖ : ℂ) := by
  unfold sgnCZ
  by_cases hz : z = 0
  · rw [ite_eq_left hz, hz, mul_zero, norm_zero, Complex.ofReal_zero]
  · rw [ite_eq_right hz]
    have hnz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
    exact mul_div_cancel_right₀ _ hnz

private noncomputable def zhangShellLam (a : ℤ) (x M N Q₁ Q₂ D : ℝ) (α β : ℕ → ℂ) (q r : ℕ) : ℂ :=
  ∑ d ∈ dyadicIoc D,
    if d ∣ q ∧
       d * r ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs) ∧
       q / d ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs) ∧
       smoothPart (z0Param x) (d * r) = d ∧
       IsRoughGt (z0Param x) r ∧
       (d : ℝ) < y0Param x
    then sgnCZ (bilinearDisc a ((d * r) * (q / d)) M N α β) else 0

private lemma zhangShellLam_norm_le_divisors (a : ℤ) (x M N Q₁ Q₂ D : ℝ) (α β : ℕ → ℂ)
    {q r : ℕ} (hq : 1 ≤ q) :
    ‖zhangShellLam a x M N Q₁ Q₂ D α β q r‖ ≤ (q.divisors.card : ℝ) := by
  unfold zhangShellLam
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ d ∈ dyadicIoc D,
      ‖if d ∣ q ∧
          d * r ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs) ∧
          q / d ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs) ∧
          smoothPart (z0Param x) (d * r) = d ∧
          IsRoughGt (z0Param x) r ∧
          (d : ℝ) < y0Param x
       then sgnCZ (bilinearDisc a ((d * r) * (q / d)) M N α β) else 0‖ ≤
      if d ∈ q.divisors then (1 : ℝ) else 0 := by
    intro d _
    by_cases hc : d ∣ q ∧
        d * r ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs) ∧
        q / d ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs) ∧
        smoothPart (z0Param x) (d * r) = d ∧
        IsRoughGt (z0Param x) r ∧
        (d : ℝ) < y0Param x
    · rw [ite_eq_left hc, ite_eq_left (Nat.mem_divisors.mpr ⟨hc.1, by omega⟩)]
      exact norm_sgnCZ_le_one _
    · rw [ite_eq_right hc, norm_zero]
      split_ifs <;> norm_num
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_le_card (fun d hd => (Finset.mem_filter.mp hd).2)

private lemma zhangShellLam_divisorBounded {a : ℤ} {x M N Q₁ Q₂ D B₀ : ℝ} (hB₀ : 1 ≤ B₀) (α β : ℕ → ℂ) :
    ∀ q r : ℕ, 1 ≤ q → 1 ≤ r →
      ‖zhangShellLam a x M N Q₁ Q₂ D α β q r‖ ≤ (((q * r).divisors.card : ℝ) ^ B₀) := by
  intro q r hq hr
  refine (zhangShellLam_norm_le_divisors a x M N Q₁ Q₂ D α β hq).trans ?_
  have hdvd : q.divisors.card ≤ (q * r).divisors.card :=
    Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.mul_pos hq hr).ne' (dvd_mul_right q r))
  have hqr1 : (1 : ℝ) ≤ ((q * r).divisors.card : ℝ) := by
    exact_mod_cast divisors_card_pos_of_pos (Nat.mul_pos hq hr)
  have h1 : (q.divisors.card : ℝ) ≤ ((q * r).divisors.card : ℝ) := by exact_mod_cast hdvd
  have h2 : ((q * r).divisors.card : ℝ) ≤ ((q * r).divisors.card : ℝ) ^ B₀ := by
    conv_lhs => rw [← Real.rpow_one ((q * r).divisors.card : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hqr1 hB₀
  exact h1.trans h2

private lemma zhangShellLam_roughSupported (a : ℤ) (x M N Q₁ Q₂ D : ℝ) (α β : ℕ → ℂ) :
    LamRoughSupported (z0Param x) (zhangShellLam a x M N Q₁ Q₂ D α β) := by
  intro q r hne
  by_contra hnr
  apply hne
  unfold zhangShellLam
  apply Finset.sum_eq_zero; intro d _
  exact ite_eq_right (fun hc => hnr hc.2.2.2.2.1)

private lemma zhangShellLam_uniform_bound {a : ℤ} {x M N Q₁ Q₂ D Q C_l ε : ℝ}
    (hx : 16 ≤ x) (hε : 0 < ε) (hCl : 0 < C_l)
    (hD : (1 : ℝ) / 2 ≤ D) (hQ₂ : 1 ≤ Q₂) (hQ_lo : D * Q₂ ≤ Q) (hQx : Q ≤ x)
    (hτ_l : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_l * (n : ℝ) ^ (ε / 100))
    (α β : ℕ → ℂ) :
    ∀ q r : ℕ, 1 ≤ q → 1 ≤ r →
      ‖zhangShellLam a x M N Q₁ Q₂ D α β q r‖ ≤ max 1 (C_l * 4 ^ (ε / 100)) * x ^ (ε / 100) := by
  intro q r hq _
  by_cases hz : zhangShellLam a x M N Q₁ Q₂ D α β q r = 0
  · rw [hz, norm_zero]; positivity
  have hex : ∃ d ∈ dyadicIoc D, d ∣ q ∧ q / d ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs) := by
    by_contra hall
    push Not at hall
    apply hz
    unfold zhangShellLam
    apply Finset.sum_eq_zero; intro d hd
    exact ite_eq_right (fun hc => hall d hd hc.1 hc.2.2.1)
  obtain ⟨d, hd_dy, hd_dvd, hq2_mem⟩ := hex
  have hd_le : (d : ℝ) ≤ 2 * D := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd_dy).2).trans (Nat.floor_le (by positivity))
  have hq2_le : ((q / d : ℕ) : ℝ) ≤ 2 * Q₂ :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2_mem).1).2).trans (Nat.floor_le (by positivity))
  have hq_le : (q : ℝ) ≤ 4 * x := by
    have hq_eq : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
    rw [hq_eq]
    have h1 := mul_le_mul hd_le hq2_le (Nat.cast_nonneg _) (by positivity)
    linarith only [h1, hQ_lo, hQx]
  refine (zhangShellLam_norm_le_divisors a x M N Q₁ Q₂ D α β hq).trans ?_
  have hx_pos : 0 < x := by linarith only [hx]
  have hpow : (q : ℝ) ^ (ε / 100) ≤ (4 * x) ^ (ε / 100) :=
    Real.rpow_le_rpow (Nat.cast_nonneg q) hq_le (by positivity)
  rw [Real.mul_rpow (by norm_num) hx_pos.le] at hpow
  calc (q.divisors.card : ℝ)
      ≤ C_l * (q : ℝ) ^ (ε / 100) := hτ_l q hq
    _ ≤ C_l * (4 ^ (ε / 100) * x ^ (ε / 100)) := mul_le_mul_of_nonneg_left hpow hCl.le
    _ = (C_l * 4 ^ (ε / 100)) * x ^ (ε / 100) := by ring
    _ ≤ max 1 (C_l * 4 ^ (ε / 100)) * x ^ (ε / 100) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _)

private lemma zhangShell_sum_identity
    (a : ℤ) (x M N Q₁ Q₂ D Q R : ℝ) (α β : ℕ → ℂ) :
    ((∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          if smoothPart (z0Param x) q₁ ∈ dyadicIoc D ∧
             smoothPart (z0Param x) q₁ * q₂ ∈ dyadicIoc Q ∧
             roughPart (z0Param x) q₁ ∈ dyadicIoc R ∧
             (smoothPart (z0Param x) q₁ : ℝ) < y0Param x
          then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0 : ℝ) : ℂ) =
      ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
          zhangShellLam a x M N Q₁ Q₂ D α β q r * (1 : ℂ) *
            ∑ m ∈ dyadicIoc M, β m * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n) := by
  set Qset₁ := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  set Qset₂ := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
  set Qset := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)
  set Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
  have hRHS_expand :
      (∑ q ∈ Qset, ∑ r ∈ Rset,
          zhangShellLam a x M N Q₁ Q₂ D α β q r * (1 : ℂ) *
            ∑ m ∈ dyadicIoc M, β m * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)) =
      ∑ q ∈ Qset, ∑ r ∈ Rset, ∑ d ∈ dyadicIoc D,
        if d ∣ q ∧ d * r ∈ Qset₁ ∧ q / d ∈ Qset₂ ∧
           smoothPart (z0Param x) (d * r) = d ∧ IsRoughGt (z0Param x) r ∧ (d : ℝ) < y0Param x
        then (‖bilinearDisc a ((d * r) * (q / d)) M N α β‖ : ℂ) else 0 := by
    apply Finset.sum_congr rfl; intro q _
    apply Finset.sum_congr rfl; intro r _
    unfold zhangShellLam
    rw [mul_one, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro d _
    by_cases hc : d ∣ q ∧ d * r ∈ Qset₁ ∧ q / d ∈ Qset₂ ∧
        smoothPart (z0Param x) (d * r) = d ∧ IsRoughGt (z0Param x) r ∧ (d : ℝ) < y0Param x
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hqr : q * r = (d * r) * (q / d) := by
        have hdq := Nat.mul_div_cancel' hc.1
        calc q * r = (d * (q / d)) * r := by rw [hdq]
          _ = (d * r) * (q / d) := by ring
      rw [hqr]
      have hbil : (∑ m ∈ dyadicIoc M, β m * ∑ n ∈ dyadicIoc N, α n * apWeightC a ((d * r) * (q / d)) (m * n)) =
          bilinearDisc a ((d * r) * (q / d)) M N α β := by
        unfold bilinearDisc
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
      rw [hbil]
      exact sgnCZ_mul_self (bilinearDisc a ((d * r) * (q / d)) M N α β)
    · rw [ite_eq_right hc, ite_eq_right hc, zero_mul]
  rw [hRHS_expand]

  set Lset := (Qset₁ ×ˢ Qset₂).filter (fun p =>
    smoothPart (z0Param x) p.1 ∈ dyadicIoc D ∧
    smoothPart (z0Param x) p.1 * p.2 ∈ dyadicIoc Q ∧
    roughPart (z0Param x) p.1 ∈ dyadicIoc R ∧
    (smoothPart (z0Param x) p.1 : ℝ) < y0Param x)
  set Tset := ((Qset ×ˢ Rset) ×ˢ dyadicIoc D).filter (fun t =>
    t.2 ∣ t.1.1 ∧ t.2 * t.1.2 ∈ Qset₁ ∧ t.1.1 / t.2 ∈ Qset₂ ∧
    smoothPart (z0Param x) (t.2 * t.1.2) = t.2 ∧ IsRoughGt (z0Param x) t.1.2 ∧ (t.2 : ℝ) < y0Param x)
  have hLHS_eq :
      ((∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
          if smoothPart (z0Param x) q₁ ∈ dyadicIoc D ∧
             smoothPart (z0Param x) q₁ * q₂ ∈ dyadicIoc Q ∧
             roughPart (z0Param x) q₁ ∈ dyadicIoc R ∧
             (smoothPart (z0Param x) q₁ : ℝ) < y0Param x
          then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0 : ℝ) : ℂ) =
      ∑ p ∈ Lset, (‖bilinearDisc a (p.1 * p.2) M N α β‖ : ℂ) := by
    push_cast
    dsimp only [Lset]
    conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
    apply Finset.sum_congr rfl; intro q₁ _
    apply Finset.sum_congr rfl; intro q₂ _
    split_ifs <;> simp
  have hRHS_eq :
      (∑ q ∈ Qset, ∑ r ∈ Rset, ∑ d ∈ dyadicIoc D,
        if d ∣ q ∧ d * r ∈ Qset₁ ∧ q / d ∈ Qset₂ ∧
           smoothPart (z0Param x) (d * r) = d ∧ IsRoughGt (z0Param x) r ∧ (d : ℝ) < y0Param x
        then (‖bilinearDisc a ((d * r) * (q / d)) M N α β‖ : ℂ) else 0) =
      ∑ t ∈ Tset, (‖bilinearDisc a ((t.2 * t.1.2) * (t.1.1 / t.2)) M N α β‖ : ℂ) := by
    dsimp only [Tset]
    conv_rhs => rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
  rw [hLHS_eq, hRHS_eq]
  refine Finset.sum_bij
    (fun p _ => ((smoothPart (z0Param x) p.1 * p.2, roughPart (z0Param x) p.1), smoothPart (z0Param x) p.1))
    ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hmem, hd_dy, hq_dy, hr_dy, hd_y⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hmem
    have hq₁_pos : 1 ≤ p.1 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).1; omega
    have hq₁_cop : Nat.Coprime p.1 a.natAbs := (Finset.mem_filter.mp hq₁).2
    have hq₂_cop : Nat.Coprime p.2 a.natAbs := (Finset.mem_filter.mp hq₂).2
    have hmul : smoothPart (z0Param x) p.1 * roughPart (z0Param x) p.1 = p.1 :=
      smoothPart_mul_roughPart (z0Param x) (by omega)
    have hsm_pos : 1 ≤ smoothPart (z0Param x) p.1 := smoothPart_pos (z0Param x) (by omega)
    have hsm_cop : Nat.Coprime (smoothPart (z0Param x) p.1) a.natAbs :=
      hq₁_cop.coprime_dvd_left ⟨roughPart (z0Param x) p.1, hmul.symm⟩
    have hrg_cop : Nat.Coprime (roughPart (z0Param x) p.1) a.natAbs :=
      hq₁_cop.coprime_dvd_left ⟨smoothPart (z0Param x) p.1, by rw [mul_comm]; exact hmul.symm⟩
    have hq_mem : smoothPart (z0Param x) p.1 * p.2 ∈ Qset :=
      Finset.mem_filter.mpr ⟨hq_dy, hsm_cop.mul_left hq₂_cop⟩
    have hr_mem : roughPart (z0Param x) p.1 ∈ Rset := Finset.mem_filter.mpr ⟨hr_dy, hrg_cop⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hq_mem, hr_mem⟩, hd_dy⟩, ?_⟩
    refine ⟨dvd_mul_right _ _, by rw [hmul]; exact hq₁,
      by rw [Nat.mul_div_cancel_left _ hsm_pos]; exact hq₂,
      by rw [hmul], roughPart_isRoughGt (z0Param x) (by omega), hd_y⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨hq_eq, hr_eq⟩, hd_eq⟩ := heq
    have hp₁_pos : 1 ≤ p₁.1 := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).1).1; omega
    have hp₂_pos : 1 ≤ p₂.1 := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1).1).1; omega
    have h1 : p₁.1 = p₂.1 := by
      rw [← smoothPart_mul_roughPart (z0Param x) (by omega : p₁.1 ≠ 0),
        ← smoothPart_mul_roughPart (z0Param x) (by omega : p₂.1 ≠ 0), hd_eq, hr_eq]
    have hsm_pos : 0 < smoothPart (z0Param x) p₁.1 := smoothPart_pos (z0Param x) (by omega)
    have h2 : p₁.2 = p₂.2 := Nat.eq_of_mul_eq_mul_left hsm_pos (hq_eq.trans (by rw [hd_eq]))
    exact Prod.ext h1 h2
  · intro t ht
    obtain ⟨hmem, hd_dvd, hq₁, hq₂, hsm_eq, _, hd_y⟩ := Finset.mem_filter.mp ht
    obtain ⟨hqr, hd_dy⟩ := Finset.mem_product.mp hmem
    obtain ⟨hq, hr⟩ := Finset.mem_product.mp hqr
    have hd_pos : 1 ≤ t.2 := by have := (Finset.mem_Ioc.mp hd_dy).1; omega
    have hq₁_pos : 1 ≤ t.2 * t.1.2 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).1; omega
    have hrg_eq : roughPart (z0Param x) (t.2 * t.1.2) = t.1.2 := by
      have hmul := smoothPart_mul_roughPart (z0Param x) (by omega : t.2 * t.1.2 ≠ 0)
      rw [hsm_eq] at hmul
      exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
    have hdq : t.2 * (t.1.1 / t.2) = t.1.1 := Nat.mul_div_cancel' hd_dvd
    refine ⟨(t.2 * t.1.2, t.1.1 / t.2), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq₁, hq₂⟩, ?_⟩
      rw [hsm_eq, hrg_eq, hdq]
      exact ⟨hd_dy, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hr).1, hd_y⟩
    · refine Prod.ext (Prod.ext ?_ hrg_eq) hsm_eq
      rw [hsm_eq, hdq]
  · intro p hp
    have hp_pos : 1 ≤ p.1 := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1).1; omega
    have hsm_pos : 1 ≤ smoothPart (z0Param x) p.1 := smoothPart_pos (z0Param x) (by omega)
    rw [smoothPart_mul_roughPart (z0Param x) (by omega), Nat.mul_div_cancel_left _ hsm_pos]



private lemma zhang_shell_param_bounds
    {ε c₁ x N M Q₁ Q₂ D Q R : ℝ}
    (_hε : 0 < ε) (_hc₁ : 0 < c₁) (hx : 16 ≤ x)
    (hQ₁ : 1 ≤ Q₁) (hQ₂ : 1 ≤ Q₂) (hN : 3 ≤ N) (_hM : 1 ≤ M)
    (hQQ_lo : x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q₁ * Q₂)
    (_hNM_lo : c₁ * x ≤ N * M)
    (hcond1 : Q₁ ^ 12 * Q₂ ^ 7 < x ^ (4 - 19 * ε))
    (hN_hi : N < x ^ (1 - 6 * ε) / Q₂)
    (hD : (1 : ℝ) / 2 ≤ D) (hD_y : D < y0Param x) (hx_y0 : y0Param x ≤ x ^ (ε / 10))
    (hQ : (1 : ℝ) / 2 ≤ Q) (hQ_lo : D * Q₂ ≤ Q) (hQ_hi : Q ≤ 2 * D * Q₂)
    (hR : (1 : ℝ) / 2 ≤ R) (hR_lo : Q₁ / (2 * D) ≤ R) (hR_hi : R ≤ Q₁ / D) :
    (1 / 2) * x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q * R ∧
    Q ^ 7 * R ^ 12 ≤ 4096 * x ^ (4 - 19 * ε) ∧
    Q * N ≤ 2 * x ^ (1 - 6 * ε + ε / 10) ∧
    R ^ 4 / Q ≤ (4096 * 256 : ℝ) * x ^ (-(15 * ε)) := by
  have hx_pos : 0 < x := by linarith only [hx]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hR_pos : 0 < R := by linarith only [hR]
  have hD_pos : 0 < D := by linarith only [hD]
  have hQ₁_pos : 0 < Q₁ := by linarith only [hQ₁]
  have hQ₂_pos : 0 < Q₂ := by linarith only [hQ₂]
  have hN_pos : 0 < N := by linarith only [hN]
  have hQR_lo : (1 / 2) * x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q * R := by
    have h1 : (D * Q₂) * (Q₁ / (2 * D)) ≤ Q * R := mul_le_mul hQ_lo hR_lo (by positivity) hQ_pos.le
    have heq : (D * Q₂) * (Q₁ / (2 * D)) = (1 / 2) * (Q₁ * Q₂) := by field_simp [hD_pos.ne']
    rw [heq] at h1
    exact (mul_le_mul_of_nonneg_left hQQ_lo (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans h1
  have hQ7R12 : Q ^ 7 * R ^ 12 ≤ 4096 * x ^ (4 - 19 * ε) := by
    have hQ7 : Q ^ 7 ≤ 128 * D ^ 7 * Q₂ ^ 7 := by
      have h1 := pow_le_pow_left₀ hQ_pos.le hQ_hi 7
      linarith only [h1, show (2 * D * Q₂) ^ 7 = 128 * D ^ 7 * Q₂ ^ 7 by ring]
    have hR12 : R ^ 12 ≤ Q₁ ^ 12 / D ^ 12 := by
      have h1 := pow_le_pow_left₀ hR_pos.le hR_hi 12
      rwa [div_pow] at h1
    have hD5 : (1 : ℝ) / 32 ≤ D ^ 5 := by
      have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hD 5
      linarith only [h1, show ((1 : ℝ) / 2) ^ 5 = 1 / 32 by norm_num]
    have hD5_inv : 1 / D ^ 5 ≤ 32 := by rw [div_le_iff₀ (pow_pos hD_pos 5)]; linarith only [hD5]
    have hprod : Q ^ 7 * R ^ 12 ≤ (128 / D ^ 5) * (Q₁ ^ 12 * Q₂ ^ 7) := by
      have h1 := mul_le_mul hQ7 hR12 (pow_nonneg hR_pos.le 12) (by positivity)
      refine h1.trans_eq ?_; field_simp [hD_pos.ne']
    have h128 : 128 / D ^ 5 ≤ 4096 := by
      have := mul_le_mul_of_nonneg_left hD5_inv (by norm_num : (0 : ℝ) ≤ 128)
      linarith only [this, show 128 * (1 / D ^ 5) = 128 / D ^ 5 by ring]
    exact hprod.trans (mul_le_mul h128 hcond1.le (by positivity) (by norm_num))
  have hQN_hi : Q * N ≤ 2 * x ^ (1 - 6 * ε + ε / 10) := by
    have hQ2N : Q₂ * N ≤ x ^ (1 - 6 * ε) := by
      have := (lt_div_iff₀ hQ₂_pos).mp hN_hi
      linarith only [this]
    have hDy : D ≤ x ^ (ε / 10) := hD_y.le.trans hx_y0
    have hQ_le : Q ≤ 2 * x ^ (ε / 10) * Q₂ := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDy (by norm_num : (0 : ℝ) ≤ 2)) hQ₂_pos.le
      linarith only [hQ_hi, this]
    calc Q * N ≤ (2 * x ^ (ε / 10) * Q₂) * N := mul_le_mul_of_nonneg_right hQ_le hN_pos.le
      _ = 2 * x ^ (ε / 10) * (Q₂ * N) := by ring
      _ ≤ 2 * x ^ (ε / 10) * x ^ (1 - 6 * ε) := mul_le_mul_of_nonneg_left hQ2N (by positivity)
      _ = 2 * (x ^ (1 - 6 * ε) * x ^ (ε / 10)) := by ring
      _ = 2 * x ^ (1 - 6 * ε + ε / 10) := by rw [← Real.rpow_add hx_pos]
  have hR4Q : R ^ 4 / Q ≤ (4096 * 256 : ℝ) * x ^ (-(15 * ε)) := by
    have hQR8_lo : (1 / 256) * x ^ (4 - 4 * ε) ≤ (Q * R) ^ 8 := by
      have h1 := pow_le_pow_left₀ (by positivity) hQR_lo 8
      rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 2 - ε / 2)) 8, ← Real.rpow_mul hx_pos.le] at h1
      have h2 : ((1 : ℝ) / 2 - ε / 2) * ((8 : ℕ) : ℝ) = 4 - 4 * ε := by push_cast; ring
      have h3 : ((1 : ℝ) / 2) ^ 8 = 1 / 256 := by norm_num
      rw [h2, h3] at h1; exact h1
    have hid : R ^ 4 / Q = (Q ^ 7 * R ^ 12) / (Q * R) ^ 8 := by field_simp [hQ_pos.ne', hR_pos.ne']
    rw [hid]
    have hdiv : (Q ^ 7 * R ^ 12) / (Q * R) ^ 8 ≤ (4096 * x ^ (4 - 19 * ε)) / ((1 / 256) * x ^ (4 - 4 * ε)) :=
      (div_le_div_of_nonneg_right hQ7R12 (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hQR8_lo)
    refine hdiv.trans_eq ?_
    have hpow : x ^ (4 - 19 * ε) / x ^ (4 - 4 * ε) = x ^ (-(15 * ε)) := by
      rw [← Real.rpow_sub hx_pos]; congr 1; ring
    rw [show 4096 * x ^ (4 - 19 * ε) / (1 / 256 * x ^ (4 - 4 * ε)) =
        (4096 * 256) * (x ^ (4 - 19 * ε) / x ^ (4 - 4 * ε)) by ring, hpow]
  exact ⟨hQR_lo, hQ7R12, hQN_hi, hR4Q⟩

private lemma zhang_shell_E1_bound
    {a : ℤ} (ha : a ≠ 0) {ε B₀ c₁ C_z2 C_l C_a : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁) (hCz2 : 0 < C_z2) (hCl : 0 < C_l) (hCa : 0 < C_a)
    (hz2 : ∀ (x Q R M N : ℝ) (H₁ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ),
      16 ≤ x → (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → 1 ≤ M → 1 ≤ N →
      Q ≤ x → R ≤ x → M ≤ x → N ≤ x → (H₁ : ℝ) ≤ x ^ 3 →
      (∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1) →
      (∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1) →
      ‖dispersionE1 a Q R M N H₁ lam α‖ ≤
        C_z2 * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50) * (N ^ 2 / Q) *
          (Real.sqrt ((H₁ : ℝ) / R) + (H₁ : ℝ) / Real.sqrt (Q * R) +
           Q ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 2) * (H₁ : ℝ) / Real.sqrt N))
    (hτ_l : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_l * (n : ℝ) ^ (ε / 100))
    (hτ_a : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ B₀ ≤ C_a * (n : ℝ) ^ (ε / 100))
    {x N M Q₁ Q₂ D Q R : ℝ} {H₁ : ℕ} {α β : ℕ → ℂ}
    (hx : 16 ≤ x) (hQ₁ : 1 ≤ Q₁) (hQ₂ : 1 ≤ Q₂) (hN : 3 ≤ N) (hM : 1 ≤ M)
    (hQQ_lo : x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q₁ * Q₂) (hNM_lo : c₁ * x ≤ N * M)
    (hcond1 : Q₁ ^ 12 * Q₂ ^ 7 < x ^ (4 - 19 * ε)) (hN_hi : N < x ^ (1 - 6 * ε) / Q₂)
    (hD : (1 : ℝ) / 2 ≤ D) (hD_y : D < y0Param x) (hx_y0 : y0Param x ≤ x ^ (ε / 10))
    (hQ : (1 : ℝ) / 2 ≤ Q) (hQ_lo : D * Q₂ ≤ Q) (hQ_hi : Q ≤ 2 * D * Q₂)
    (hR : (1 : ℝ) / 2 ≤ R) (hR_lo : Q₁ / (2 * D) ≤ R) (hR_hi : R ≤ Q₁ / D)
    (hQx : Q ≤ x) (hRx : R ≤ x) (hMx : M ≤ x) (hNx : N ≤ x)
    (hH₁_def : H₁ = ⌊Q * R * x ^ (ε / 100) / M⌋₊) (hH₁_le : (H₁ : ℝ) ≤ x ^ 3)
    (hα : DivisorBounded B₀ α) :
    Q * ‖dispersionE1 a Q R M N H₁ (zhangShellLam a x M N Q₁ Q₂ D α β) α‖ / N ^ 2 ≤
      ((max 1 (C_l * 4 ^ (ε / 100))) ^ 2 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
        C_z2 * (a.natAbs : ℝ) ^ (1 + ε / 50) *
        (Real.sqrt (2 / c₁) + (2 / c₁) * (4096 * 2048 : ℝ) + (4 * Real.sqrt 2) / c₁)) * x ^ (-(2 * ε)) := by
  have hx_pos : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hR_pos : 0 < R := by linarith only [hR]
  have hN_pos : 0 < N := by linarith only [hN]
  have hM_pos : 0 < M := by linarith only [hM]
  obtain ⟨_, hQ7R12, hQN_hi, hR4Q⟩ := zhang_shell_param_bounds hε hc₁ hx hQ₁ hQ₂ hN hM hQQ_lo hNM_lo
    hcond1 hN_hi hD hD_y hx_y0 hQ hQ_lo hQ_hi hR hR_lo hR_hi
  set K_l : ℝ := max 1 (C_l * 4 ^ (ε / 100))
  set K_a : ℝ := max 1 (C_a * 2 ^ (ε / 100))
  set S_l : ℝ := K_l * x ^ (ε / 100)
  set S_a : ℝ := K_a * x ^ (ε / 100)
  have hKl_pos : 0 < K_l := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKa_pos : 0 < K_a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hSl_pos : 0 < S_l := by positivity
  have hSa_pos : 0 < S_a := by positivity
  have hlam_sc : ∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖zhangShellLam a x M N Q₁ Q₂ D α β q r / (S_l : ℂ)‖ ≤ 1 := by
    intro q r hq hr
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hSl_pos.le, div_le_one hSl_pos]
    exact zhangShellLam_uniform_bound hx hε hCl hD hQ₂ hQ_lo hQx hτ_l α β q r hq hr
  have hα_sc : ∀ n : ℕ, 1 ≤ n → ‖if n ∈ dyadicIoc N then α n / (S_a : ℂ) else 0‖ ≤ 1 := by
    intro n hn
    by_cases hmem : n ∈ dyadicIoc N
    · rw [ite_eq_left hmem, norm_div, Complex.norm_real, Real.norm_of_nonneg hSa_pos.le, div_le_one hSa_pos]
      have hn_le : (n : ℝ) ≤ 2 * x :=
        ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hmem).2).trans (Nat.floor_le (by positivity))).trans (by linarith only [hNx])
      have hpow : (n : ℝ) ^ (ε / 100) ≤ (2 * x) ^ (ε / 100) := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by positivity)
      rw [Real.mul_rpow (by norm_num) hx_pos.le] at hpow
      calc ‖α n‖ ≤ (n.divisors.card : ℝ) ^ B₀ := hα n hn
        _ ≤ C_a * (n : ℝ) ^ (ε / 100) := hτ_a n hn
        _ ≤ C_a * (2 ^ (ε / 100) * x ^ (ε / 100)) := mul_le_mul_of_nonneg_left hpow hCa.le
        _ = (C_a * 2 ^ (ε / 100)) * x ^ (ε / 100) := by ring
        _ ≤ K_a * x ^ (ε / 100) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _)
    · rw [ite_eq_right hmem, norm_zero]; exact zero_le_one
  have hE1_bd := hz2 x Q R M N H₁ (fun q r => zhangShellLam a x M N Q₁ Q₂ D α β q r / (S_l : ℂ))
    (fun n => if n ∈ dyadicIoc N then α n / (S_a : ℂ) else 0)
    hx hQ hR hM (by linarith only [hN]) hQx hRx hMx hNx hH₁_le hlam_sc hα_sc
  rw [dispersionE1_scale a Q R M N H₁ _ _ hSl_pos hSa_pos]

  have hH₁_ub : (H₁ : ℝ) ≤ (1 / c₁) * (Q * R * N / x) * x ^ (ε / 100) := by
    rw [hH₁_def]
    have hfl : ((⌊Q * R * x ^ (ε / 100) / M⌋₊ : ℕ) : ℝ) ≤ Q * R * x ^ (ε / 100) / M := Nat.floor_le (by positivity)
    have hM_lb : c₁ * x / N ≤ M := by rw [div_le_iff₀ hN_pos]; linarith only [hNM_lo]
    have h1 : Q * R * x ^ (ε / 100) / M ≤ Q * R * x ^ (ε / 100) / (c₁ * x / N) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hM_lb
    exact hfl.trans (h1.trans_eq (by field_simp [hc₁.ne', hx_pos.ne', hN_pos.ne']))
  have hQNx : Q * N / x ≤ 2 * x ^ (-(59 * ε / 10)) := by
    have h1 := div_le_div_of_nonneg_right hQN_hi hx_pos.le
    refine h1.trans_eq ?_
    rw [mul_div_assoc, show x ^ (1 - 6 * ε + ε / 10) / x = x ^ (1 - 6 * ε + ε / 10) / x ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_sub hx_pos]
    congr 2; ring
  have hr1 : Real.sqrt ((H₁ : ℝ) / R) ≤ Real.sqrt (2 / c₁) * x ^ (-(5 * ε / 2)) := by
    have h1 : (H₁ : ℝ) / R ≤ (2 / c₁) * x ^ (-(589 * ε / 100)) := by
      have h0 : (H₁ : ℝ) / R ≤ (1 / c₁) * (Q * N / x) * x ^ (ε / 100) := by
        refine (div_le_div_of_nonneg_right hH₁_ub hR_pos.le).trans_eq ?_
        field_simp [hR_pos.ne', hc₁.ne', hx_pos.ne']
      calc (H₁ : ℝ) / R ≤ (1 / c₁) * (2 * x ^ (-(59 * ε / 10))) * x ^ (ε / 100) :=
            h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQNx (by positivity)) (by positivity))
        _ = (2 / c₁) * (x ^ (-(59 * ε / 10)) * x ^ (ε / 100)) := by ring
        _ = (2 / c₁) * x ^ (-(589 * ε / 100)) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
    have h2 : (2 / c₁) * x ^ (-(589 * ε / 100)) ≤ (2 / c₁) * x ^ (-(5 * ε)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity)
    refine (Real.sqrt_le_sqrt (h1.trans h2)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (x ^ (-(5 * ε))), ← Real.rpow_mul hx_pos.le]
    congr 2; ring
  have hr2 : (H₁ : ℝ) / Real.sqrt (Q * R) ≤ (2 / c₁) * (4096 * 2048 : ℝ) * x ^ (-(5 * ε / 2)) := by
    have hRQ : R / Q ≤ (8 * 4096 * 256 : ℝ) * x ^ (-(15 * ε)) := by
      have h1_le : (1 : ℝ) ≤ 8 * R ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hR 3
        linarith only [h, show ((1 : ℝ) / 2) ^ 3 = 1 / 8 by norm_num]
      have hle : R / Q ≤ 8 * (R ^ 4 / Q) := by
        have := mul_le_mul_of_nonneg_left h1_le (show (0 : ℝ) ≤ R / Q by positivity)
        linarith only [this, show R / Q * (8 * R ^ 3) = 8 * (R ^ 4 / Q) by ring]
      exact hle.trans ((mul_le_mul_of_nonneg_left hR4Q (by norm_num : (0 : ℝ) ≤ 8)).trans_eq (by ring))
    have hsqrt_RQ : Real.sqrt (R / Q) ≤ (4096 * 2048 : ℝ) * x ^ (-(15 * ε / 2)) := by
      have hc : (8 * 4096 * 256 : ℝ) ≤ (4096 * 2048 : ℝ) ^ 2 := by norm_num
      have h1 : R / Q ≤ (4096 * 2048 : ℝ) ^ 2 * x ^ (-(15 * ε)) :=
        hRQ.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hx_pos.le _))
      refine (Real.sqrt_le_sqrt h1).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4096 * 2048),
        Real.sqrt_eq_rpow (x ^ (-(15 * ε))), ← Real.rpow_mul hx_pos.le]
      congr 2; ring
    have hre : (1 / c₁) * (Q * R * N / x) * x ^ (ε / 100) / Real.sqrt (Q * R) =
        (1 / c₁) * (Q * N / x) * Real.sqrt (R / Q) * x ^ (ε / 100) := by
      have hQR_eq : Q * R / Real.sqrt (Q * R) = Q * Real.sqrt (R / Q) := by
        rw [Real.sqrt_mul hQ_pos.le, Real.sqrt_div hR_pos.le]
        have h1 : Q * R = (Real.sqrt Q * Real.sqrt Q) * (Real.sqrt R * Real.sqrt R) := by
          rw [Real.mul_self_sqrt hQ_pos.le, Real.mul_self_sqrt hR_pos.le]
        calc Q * R / (Real.sqrt Q * Real.sqrt R)
            = (Real.sqrt Q * Real.sqrt Q) * (Real.sqrt R * Real.sqrt R) / (Real.sqrt Q * Real.sqrt R) := by rw [← h1]
          _ = (Real.sqrt Q * Real.sqrt Q) * (Real.sqrt R / Real.sqrt Q) := by
              field_simp [(Real.sqrt_pos.mpr hQ_pos).ne', (Real.sqrt_pos.mpr hR_pos).ne']
          _ = Q * (Real.sqrt R / Real.sqrt Q) := by rw [Real.mul_self_sqrt hQ_pos.le]
      calc (1 / c₁) * (Q * R * N / x) * x ^ (ε / 100) / Real.sqrt (Q * R)
          = (1 / c₁) * ((Q * R / Real.sqrt (Q * R)) * (N / x)) * x ^ (ε / 100) := by ring
        _ = (1 / c₁) * ((Q * Real.sqrt (R / Q)) * (N / x)) * x ^ (ε / 100) := by rw [hQR_eq]
        _ = _ := by ring
    have h0 := (div_le_div_of_nonneg_right hH₁_ub (Real.sqrt_nonneg (Q * R))).trans_eq hre
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hQNx (show (0 : ℝ) ≤ 1 / c₁ by positivity))
      hsqrt_RQ (Real.sqrt_nonneg _) (by positivity)
    have h3 : (1 / c₁) * (2 * x ^ (-(59 * ε / 10))) * ((4096 * 2048 : ℝ) * x ^ (-(15 * ε / 2))) * x ^ (ε / 100) =
        (2 / c₁) * (4096 * 2048 : ℝ) * x ^ (-(1339 * ε / 100)) := by
      calc _ = (2 / c₁) * (4096 * 2048 : ℝ) * (x ^ (-(59 * ε / 10)) * x ^ (-(15 * ε / 2)) * x ^ (ε / 100)) := by ring
        _ = _ := by rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 2; ring
    have h4 : (2 / c₁) * (4096 * 2048 : ℝ) * x ^ (-(1339 * ε / 100)) ≤
        (2 / c₁) * (4096 * 2048 : ℝ) * x ^ (-(5 * ε / 2)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity)
    exact (h0.trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le _))).trans (h3.trans_le h4)
  have hr3 : Q ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 2) * (H₁ : ℝ) / Real.sqrt N ≤
      ((4 * Real.sqrt 2) / c₁) * x ^ (-(5 * ε / 2)) := by
    have hQ6R12 : Q ^ 6 * R ^ 12 / x ^ 4 ≤ 4 ^ 8 * x ^ (-(19 * ε)) := by
      have hQ6 : Q ^ 6 ≤ 2 * Q ^ 7 := by
        have h1 : (1 : ℝ) ≤ 2 * Q := by linarith only [hQ]
        have := mul_le_mul_of_nonneg_left h1 (pow_nonneg hQ_pos.le 6)
        linarith only [this, show Q ^ 6 * (2 * Q) = 2 * Q ^ 7 by ring]
      have h1 : Q ^ 6 * R ^ 12 ≤ 8192 * x ^ (4 - 19 * ε) :=
        (mul_le_mul_of_nonneg_right hQ6 (pow_nonneg hR_pos.le 12)).trans
          (by linarith only [hQ7R12])
      have h8192 : (8192 : ℝ) ≤ 4 ^ 8 := by norm_num
      have h2 := div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_right h8192 (Real.rpow_nonneg hx_pos.le _))) (pow_nonneg hx_pos.le 4)
      refine h2.trans_eq ?_
      rw [mul_div_assoc, ← Real.rpow_natCast x 4, ← Real.rpow_sub hx_pos]
      congr 2; push_cast; ring
    have h8th : Q ^ ((3 : ℝ) / 4) * R ^ ((3 : ℝ) / 2) / Real.sqrt x ≤ 4 * x ^ (-(19 * ε / 8)) := by
      have hlhs_pow : (Q ^ ((3 : ℝ) / 4) * R ^ ((3 : ℝ) / 2) / Real.sqrt x) ^ 8 = Q ^ 6 * R ^ 12 / x ^ 4 := by
        rw [div_pow, mul_pow, ← Real.rpow_natCast (Q ^ ((3 : ℝ) / 4)) 8, ← Real.rpow_mul hQ_pos.le,
          ← Real.rpow_natCast (R ^ ((3 : ℝ) / 2)) 8, ← Real.rpow_mul hR_pos.le,
          Real.sqrt_eq_rpow x, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)) 8, ← Real.rpow_mul hx_pos.le]
        have e1 : (3 : ℝ) / 4 * ((8 : ℕ) : ℝ) = ((6 : ℕ) : ℝ) := by push_cast; norm_num
        have e2 : (3 : ℝ) / 2 * ((8 : ℕ) : ℝ) = ((12 : ℕ) : ℝ) := by push_cast; norm_num
        have e3 : (1 : ℝ) / 2 * ((8 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := by push_cast; norm_num
        rw [e1, e2, e3, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast]
      have hrhs_pow : (4 * x ^ (-(19 * ε / 8))) ^ 8 = 4 ^ 8 * x ^ (-(19 * ε)) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ (-(19 * ε / 8))) 8, ← Real.rpow_mul hx_pos.le]
        congr 2; push_cast; ring
      have hpow_le : (Q ^ ((3 : ℝ) / 4) * R ^ ((3 : ℝ) / 2) / Real.sqrt x) ^ 8 ≤ (4 * x ^ (-(19 * ε / 8))) ^ 8 := by
        rw [hlhs_pow, hrhs_pow]; exact hQ6R12
      exact le_of_pow_le_pow_left₀ (by norm_num : 8 ≠ 0) (by positivity) hpow_le
    have hsqrt_QNx : Real.sqrt (Q * N / x) ≤ Real.sqrt 2 * x ^ (-(59 * ε / 20)) := by
      refine (Real.sqrt_le_sqrt hQNx).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow (x ^ (-(59 * ε / 10))), ← Real.rpow_mul hx_pos.le]
      congr 2; ring
    have hre : Q ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 2) * ((1 / c₁) * (Q * R * N / x) * x ^ (ε / 100)) / Real.sqrt N =
        (1 / c₁) * (Q ^ ((3 : ℝ) / 4) * R ^ ((3 : ℝ) / 2) / Real.sqrt x) * Real.sqrt (Q * N / x) * x ^ (ε / 100) := by
      have hQsplit : Q ^ ((1 : ℝ) / 4) * Q = Q ^ ((3 : ℝ) / 4) * Real.sqrt Q := by
        rw [Real.sqrt_eq_rpow Q, show Q ^ ((1 : ℝ) / 4) * Q = Q ^ ((1 : ℝ) / 4) * Q ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
        congr 1; norm_num
      have hRsplit : R ^ ((1 : ℝ) / 2) * R = R ^ ((3 : ℝ) / 2) := by
        rw [show R ^ ((1 : ℝ) / 2) * R = R ^ ((1 : ℝ) / 2) * R ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hR_pos]
        congr 1; norm_num
      have hNsplit : N / Real.sqrt N = Real.sqrt N := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hN_pos).ne', Real.mul_self_sqrt hN_pos.le]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hQ_pos.le]
      calc Q ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 2) * ((1 / c₁) * (Q * R * N / x) * x ^ (ε / 100)) / Real.sqrt N
          = (1 / c₁) * ((Q ^ ((1 : ℝ) / 4) * Q) * (R ^ ((1 : ℝ) / 2) * R) * (N / Real.sqrt N) / x) * x ^ (ε / 100) := by ring
        _ = (1 / c₁) * ((Q ^ ((3 : ℝ) / 4) * Real.sqrt Q) * R ^ ((3 : ℝ) / 2) * Real.sqrt N / (Real.sqrt x * Real.sqrt x)) * x ^ (ε / 100) := by
            rw [hQsplit, hRsplit, hNsplit, Real.mul_self_sqrt hx_pos.le]
        _ = _ := by ring
    have h0 : Q ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 2) * (H₁ : ℝ) / Real.sqrt N ≤
        (1 / c₁) * (Q ^ ((3 : ℝ) / 4) * R ^ ((3 : ℝ) / 2) / Real.sqrt x) * Real.sqrt (Q * N / x) * x ^ (ε / 100) := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH₁_ub (by positivity)) (Real.sqrt_nonneg N)).trans_eq hre
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left h8th (show (0 : ℝ) ≤ 1 / c₁ by positivity))
      hsqrt_QNx (Real.sqrt_nonneg _) (by positivity)
    have h2 : (1 / c₁) * (4 * x ^ (-(19 * ε / 8))) * (Real.sqrt 2 * x ^ (-(59 * ε / 20))) * x ^ (ε / 100) =
        ((4 * Real.sqrt 2) / c₁) * x ^ (-(1063 * ε / 200)) := by
      calc _ = ((4 * Real.sqrt 2) / c₁) * (x ^ (-(19 * ε / 8)) * x ^ (-(59 * ε / 20)) * x ^ (ε / 100)) := by ring
        _ = _ := by rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 2; ring
    have h3 : ((4 * Real.sqrt 2) / c₁) * x ^ (-(1063 * ε / 200)) ≤ ((4 * Real.sqrt 2) / c₁) * x ^ (-(5 * ε / 2)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity)
    exact (h0.trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le _))).trans (h2.trans_le h3)

  have hsum3 : Real.sqrt ((H₁ : ℝ) / R) + (H₁ : ℝ) / Real.sqrt (Q * R) +
        Q ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 2) * (H₁ : ℝ) / Real.sqrt N ≤
      (Real.sqrt (2 / c₁) + (2 / c₁) * (4096 * 2048 : ℝ) + (4 * Real.sqrt 2) / c₁) * x ^ (-(5 * ε / 2)) := by
    linarith only [hr1, hr2, hr3]
  have hE1_comb : Q * (S_l ^ 2 * S_a ^ 2 * ‖dispersionE1 a Q R M N H₁
        (fun q r => zhangShellLam a x M N Q₁ Q₂ D α β q r / (S_l : ℂ))
        (fun n => if n ∈ dyadicIoc N then α n / (S_a : ℂ) else 0)‖) / N ^ 2 ≤
      S_l ^ 2 * S_a ^ 2 * (C_z2 * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50)) *
        ((Real.sqrt (2 / c₁) + (2 / c₁) * (4096 * 2048 : ℝ) + (4 * Real.sqrt 2) / c₁) * x ^ (-(5 * ε / 2))) := by
    have h1 := mul_le_mul_of_nonneg_left hE1_bd (show (0 : ℝ) ≤ S_l ^ 2 * S_a ^ 2 by positivity)
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hQ_pos.le) (sq_nonneg N)
    have hcancel : Q * (S_l ^ 2 * S_a ^ 2 * (C_z2 * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50) * (N ^ 2 / Q) *
        (Real.sqrt ((H₁ : ℝ) / R) + (H₁ : ℝ) / Real.sqrt (Q * R) +
         Q ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 2) * (H₁ : ℝ) / Real.sqrt N))) / N ^ 2 =
        S_l ^ 2 * S_a ^ 2 * (C_z2 * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50)) *
          (Real.sqrt ((H₁ : ℝ) / R) + (H₁ : ℝ) / Real.sqrt (Q * R) +
           Q ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 2) * (H₁ : ℝ) / Real.sqrt N) := by
      field_simp [hQ_pos.ne', hN_pos.ne']
    rw [hcancel] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hsum3 (by positivity))
  refine hE1_comb.trans ?_
  have hS_pow : S_l ^ 2 * S_a ^ 2 * x ^ (ε / 50) * x ^ (-(5 * ε / 2)) ≤ K_l ^ 2 * K_a ^ 2 * x ^ (-(2 * ε)) := by
    dsimp only [S_l, S_a]
    have h1 : (K_l * x ^ (ε / 100)) ^ 2 * (K_a * x ^ (ε / 100)) ^ 2 * x ^ (ε / 50) * x ^ (-(5 * ε / 2)) =
        K_l ^ 2 * K_a ^ 2 * x ^ (-(244 * ε / 100)) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (x ^ (ε / 100)) 2, ← Real.rpow_mul hx_pos.le]
      calc _ = K_l ^ 2 * K_a ^ 2 * (x ^ (ε / 100 * ((2 : ℕ) : ℝ)) * x ^ (ε / 100 * ((2 : ℕ) : ℝ)) *
            x ^ (ε / 50) * x ^ (-(5 * ε / 2))) := by ring
        _ = _ := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
            congr 2; push_cast; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity)
  have hre_lhs : S_l ^ 2 * S_a ^ 2 * (C_z2 * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50)) *
      ((Real.sqrt (2 / c₁) + (2 / c₁) * (4096 * 2048 : ℝ) + (4 * Real.sqrt 2) / c₁) * x ^ (-(5 * ε / 2))) =
      (S_l ^ 2 * S_a ^ 2 * x ^ (ε / 50) * x ^ (-(5 * ε / 2))) *
        (C_z2 * (a.natAbs : ℝ) ^ (1 + ε / 50) *
          (Real.sqrt (2 / c₁) + (2 / c₁) * (4096 * 2048 : ℝ) + (4 * Real.sqrt 2) / c₁)) := by ring
  rw [hre_lhs]
  exact (mul_le_mul_of_nonneg_right hS_pow (by positivity)).trans_eq (by ring)

private lemma zhang_shell_E2_bound
    {a : ℤ} (ha : a ≠ 0) {ε B₀ c₁ C_z1 C_l C_a : ℝ}
    (hε : 0 < ε) (hc₁ : 0 < c₁) (hCz1 : 0 < C_z1) (hCl : 0 < C_l) (hCa : 0 < C_a)
    (hz1 : ∀ (x Q R M N Δ : ℝ) (H₂ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ),
      16 ≤ x → (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → 1 ≤ M → 1 ≤ N →
      Q ≤ N → Q ≤ x → R ≤ x → M ≤ x → N ≤ x → (H₂ : ℝ) ≤ x ^ 4 → 0 < Δ →
      (∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1) →
      (∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1) →
      ‖dispersionE2 a Q R M N Δ H₂ lam α‖ ≤
        C_z1 * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50) * (N ^ 2 / Q) *
          (Real.sqrt (H₂ : ℝ) / R + Q ^ ((3 : ℝ) / 4) * R * (H₂ : ℝ) / N +
           Q ^ ((1 : ℝ) / 4) * (H₂ : ℝ) / Real.sqrt N + (H₂ : ℝ) / (Real.sqrt Q * R)))
    (hτ_l : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_l * (n : ℝ) ^ (ε / 100))
    (hτ_a : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ B₀ ≤ C_a * (n : ℝ) ^ (ε / 100))
    {x N M Q₁ Q₂ D Q R Δ : ℝ} {H₂ : ℕ} {α β : ℕ → ℂ}
    (hx : 16 ≤ x) (hQ₁ : 1 ≤ Q₁) (hQ₂ : 1 ≤ Q₂) (hN : 3 ≤ N) (hM : 1 ≤ M)
    (hQQ_lo : x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q₁ * Q₂) (hNM_lo : c₁ * x ≤ N * M)
    (hcond1 : Q₁ ^ 12 * Q₂ ^ 7 < x ^ (4 - 19 * ε)) (hN_hi : N < x ^ (1 - 6 * ε) / Q₂)
    (hD : (1 : ℝ) / 2 ≤ D) (hD_y : D < y0Param x) (hx_y0 : y0Param x ≤ x ^ (ε / 10))
    (hQ : (1 : ℝ) / 2 ≤ Q) (hQ_lo : D * Q₂ ≤ Q) (hQ_hi : Q ≤ 2 * D * Q₂)
    (hR : (1 : ℝ) / 2 ≤ R) (hR_lo : Q₁ / (2 * D) ≤ R) (hR_hi : R ≤ Q₁ / D)
    (hQN : Q ≤ N) (hQx : Q ≤ x) (hRx : R ≤ x) (hMx : M ≤ x) (hNx : N ≤ x)
    (hH₂_def : H₂ = ⌊Q * R ^ 2 * x ^ (ε / 100) / M⌋₊) (hH₂_le : (H₂ : ℝ) ≤ x ^ 4)
    (hΔ_pos : 0 < Δ) (hα : DivisorBounded B₀ α) :
    Q * ‖dispersionE2 a Q R M N Δ H₂ (zhangShellLam a x M N Q₁ Q₂ D α β) α‖ / N ^ 2 ≤
      ((max 1 (C_l * 4 ^ (ε / 100))) ^ 2 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
        C_z1 * (a.natAbs : ℝ) ^ (1 + ε / 50) *
        (Real.sqrt (2 / c₁) + 8 / c₁ + (16 * Real.sqrt 2) / c₁ + 4096 / c₁)) * x ^ (-(2 * ε)) := by
  have hx_pos : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hR_pos : 0 < R := by linarith only [hR]
  have hN_pos : 0 < N := by linarith only [hN]
  have hM_pos : 0 < M := by linarith only [hM]
  obtain ⟨hQR_lo, hQ7R12, hQN_hi, hR4Q⟩ := zhang_shell_param_bounds hε hc₁ hx hQ₁ hQ₂ hN hM hQQ_lo hNM_lo
    hcond1 hN_hi hD hD_y hx_y0 hQ hQ_lo hQ_hi hR hR_lo hR_hi
  set K_l : ℝ := max 1 (C_l * 4 ^ (ε / 100))
  set K_a : ℝ := max 1 (C_a * 2 ^ (ε / 100))
  set S_l : ℝ := K_l * x ^ (ε / 100)
  set S_a : ℝ := K_a * x ^ (ε / 100)
  have hKl_pos : 0 < K_l := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKa_pos : 0 < K_a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hSl_pos : 0 < S_l := by positivity
  have hSa_pos : 0 < S_a := by positivity
  have hlam_sc : ∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖zhangShellLam a x M N Q₁ Q₂ D α β q r / (S_l : ℂ)‖ ≤ 1 := by
    intro q r hq hr
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hSl_pos.le, div_le_one hSl_pos]
    exact zhangShellLam_uniform_bound hx hε hCl hD hQ₂ hQ_lo hQx hτ_l α β q r hq hr
  have hα_sc : ∀ n : ℕ, 1 ≤ n → ‖if n ∈ dyadicIoc N then α n / (S_a : ℂ) else 0‖ ≤ 1 := by
    intro n hn
    by_cases hmem : n ∈ dyadicIoc N
    · rw [ite_eq_left hmem, norm_div, Complex.norm_real, Real.norm_of_nonneg hSa_pos.le, div_le_one hSa_pos]
      have hn_le : (n : ℝ) ≤ 2 * x :=
        ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hmem).2).trans (Nat.floor_le (by positivity))).trans (by linarith only [hNx])
      have hpow : (n : ℝ) ^ (ε / 100) ≤ (2 * x) ^ (ε / 100) := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by positivity)
      rw [Real.mul_rpow (by norm_num) hx_pos.le] at hpow
      calc ‖α n‖ ≤ (n.divisors.card : ℝ) ^ B₀ := hα n hn
        _ ≤ C_a * (n : ℝ) ^ (ε / 100) := hτ_a n hn
        _ ≤ C_a * (2 ^ (ε / 100) * x ^ (ε / 100)) := mul_le_mul_of_nonneg_left hpow hCa.le
        _ = (C_a * 2 ^ (ε / 100)) * x ^ (ε / 100) := by ring
        _ ≤ K_a * x ^ (ε / 100) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _)
    · rw [ite_eq_right hmem, norm_zero]; exact zero_le_one
  have hE2_bd := hz1 x Q R M N Δ H₂ (fun q r => zhangShellLam a x M N Q₁ Q₂ D α β q r / (S_l : ℂ))
    (fun n => if n ∈ dyadicIoc N then α n / (S_a : ℂ) else 0)
    hx hQ hR hM (by linarith only [hN]) hQN hQx hRx hMx hNx hH₂_le hΔ_pos hlam_sc hα_sc
  rw [dispersionE2_scale_z a Q R M N Δ H₂ _ _ hSl_pos hSa_pos]
  have hH₂_ub : (H₂ : ℝ) ≤ (1 / c₁) * (Q * R ^ 2 * N / x) * x ^ (ε / 100) := by
    rw [hH₂_def]
    have hfl : ((⌊Q * R ^ 2 * x ^ (ε / 100) / M⌋₊ : ℕ) : ℝ) ≤ Q * R ^ 2 * x ^ (ε / 100) / M := Nat.floor_le (by positivity)
    have hM_lb : c₁ * x / N ≤ M := by rw [div_le_iff₀ hN_pos]; linarith only [hNM_lo]
    have h1 : Q * R ^ 2 * x ^ (ε / 100) / M ≤ Q * R ^ 2 * x ^ (ε / 100) / (c₁ * x / N) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hM_lb
    exact hfl.trans (h1.trans_eq (by field_simp [hc₁.ne', hx_pos.ne', hN_pos.ne']))
  have hQNx : Q * N / x ≤ 2 * x ^ (-(59 * ε / 10)) := by
    have h1 := div_le_div_of_nonneg_right hQN_hi hx_pos.le
    refine h1.trans_eq ?_
    rw [mul_div_assoc, show x ^ (1 - 6 * ε + ε / 10) / x = x ^ (1 - 6 * ε + ε / 10) / x ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_sub hx_pos]
    congr 2; ring
  have hr1 : Real.sqrt (H₂ : ℝ) / R ≤ Real.sqrt (2 / c₁) * x ^ (-(5 * ε / 2)) := by
    have h1 : (H₂ : ℝ) / R ^ 2 ≤ (2 / c₁) * x ^ (-(589 * ε / 100)) := by
      have h0 : (H₂ : ℝ) / R ^ 2 ≤ (1 / c₁) * (Q * N / x) * x ^ (ε / 100) := by
        refine (div_le_div_of_nonneg_right hH₂_ub (sq_nonneg R)).trans_eq ?_
        field_simp [hR_pos.ne', hc₁.ne', hx_pos.ne']
      calc (H₂ : ℝ) / R ^ 2 ≤ (1 / c₁) * (2 * x ^ (-(59 * ε / 10))) * x ^ (ε / 100) :=
            h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQNx (by positivity)) (by positivity))
        _ = (2 / c₁) * (x ^ (-(59 * ε / 10)) * x ^ (ε / 100)) := by ring
        _ = (2 / c₁) * x ^ (-(589 * ε / 100)) := by rw [← Real.rpow_add hx_pos]; congr 2; ring
    have h2 : (2 / c₁) * x ^ (-(589 * ε / 100)) ≤ (2 / c₁) * x ^ (-(5 * ε)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity)
    have hsq : Real.sqrt (H₂ : ℝ) / R = Real.sqrt ((H₂ : ℝ) / R ^ 2) := by
      rw [Real.sqrt_div (Nat.cast_nonneg H₂), Real.sqrt_sq hR_pos.le]
    rw [hsq]
    refine (Real.sqrt_le_sqrt (h1.trans h2)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (x ^ (-(5 * ε))), ← Real.rpow_mul hx_pos.le]
    congr 2; ring
  have hr2 : Q ^ ((3 : ℝ) / 4) * R * (H₂ : ℝ) / N ≤ (8 / c₁) * x ^ (-(5 * ε / 2)) := by
    have h4th : Q ^ ((7 : ℝ) / 4) * R ^ 3 / x ≤ 8 * x ^ (-(19 * ε / 4)) := by
      have hlhs : (Q ^ ((7 : ℝ) / 4) * R ^ 3 / x) ^ 4 = Q ^ 7 * R ^ 12 / x ^ 4 := by
        rw [div_pow, mul_pow, ← Real.rpow_natCast (Q ^ ((7 : ℝ) / 4)) 4, ← Real.rpow_mul hQ_pos.le, ← pow_mul]
        have e1 : (7 : ℝ) / 4 * ((4 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) := by push_cast; norm_num
        rw [e1, Real.rpow_natCast]
      have hrhs : (8 * x ^ (-(19 * ε / 4))) ^ 4 = 4096 * x ^ (-(19 * ε)) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ (-(19 * ε / 4))) 4, ← Real.rpow_mul hx_pos.le]
        have h8 : (8 : ℝ) ^ 4 = 4096 := by norm_num
        rw [h8]; congr 2; push_cast; ring
      have hpow : (Q ^ ((7 : ℝ) / 4) * R ^ 3 / x) ^ 4 ≤ (8 * x ^ (-(19 * ε / 4))) ^ 4 := by
        rw [hlhs, hrhs]
        refine (div_le_div_of_nonneg_right hQ7R12 (pow_nonneg hx_pos.le 4)).trans_eq ?_
        rw [mul_div_assoc, ← Real.rpow_natCast x 4, ← Real.rpow_sub hx_pos]
        congr 2; push_cast; ring
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hpow
    have hre : Q ^ ((3 : ℝ) / 4) * R * ((1 / c₁) * (Q * R ^ 2 * N / x) * x ^ (ε / 100)) / N =
        (1 / c₁) * (Q ^ ((7 : ℝ) / 4) * R ^ 3 / x) * x ^ (ε / 100) := by
      have hQ74 : Q ^ ((3 : ℝ) / 4) * Q = Q ^ ((7 : ℝ) / 4) := by
        rw [show Q ^ ((3 : ℝ) / 4) * Q = Q ^ ((3 : ℝ) / 4) * Q ^ (1 : ℝ) by rw [Real.rpow_one], ← Real.rpow_add hQ_pos]
        congr 1; norm_num
      calc Q ^ ((3 : ℝ) / 4) * R * ((1 / c₁) * (Q * R ^ 2 * N / x) * x ^ (ε / 100)) / N
          = (1 / c₁) * ((Q ^ ((3 : ℝ) / 4) * Q) * R ^ 3 / x) * (N / N) * x ^ (ε / 100) := by ring
        _ = _ := by rw [hQ74, div_self hN_pos.ne', mul_one]
    have h0 := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH₂_ub (by positivity)) hN_pos.le).trans_eq hre
    have h1 : (1 / c₁) * (8 * x ^ (-(19 * ε / 4))) * x ^ (ε / 100) = (8 / c₁) * x ^ (-(474 * ε / 100)) := by
      calc _ = (8 / c₁) * (x ^ (-(19 * ε / 4)) * x ^ (ε / 100)) := by ring
        _ = _ := by rw [← Real.rpow_add hx_pos]; congr 2; ring
    have h2 : (8 / c₁) * x ^ (-(474 * ε / 100)) ≤ (8 / c₁) * x ^ (-(5 * ε / 2)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity)
    exact (h0.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4th (by positivity)) (by positivity))).trans
      (h1.trans_le h2)
  have hr3 : Q ^ ((1 : ℝ) / 4) * (H₂ : ℝ) / Real.sqrt N ≤ ((16 * Real.sqrt 2) / c₁) * x ^ (-(5 * ε / 2)) := by
    have h4th : Q ^ ((3 : ℝ) / 4) * R ^ 2 / Real.sqrt x ≤ 16 * x ^ (-(17 * ε / 4)) := by
      have hQR4_lo : (1 / 16) * x ^ (2 - 2 * ε) ≤ (Q * R) ^ 4 := by
        have h1 := pow_le_pow_left₀ (by positivity) hQR_lo 4
        rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 2 - ε / 2)) 4, ← Real.rpow_mul hx_pos.le] at h1
        have h2 : ((1 : ℝ) / 2 - ε / 2) * ((4 : ℕ) : ℝ) = 2 - 2 * ε := by push_cast; ring
        have h3 : ((1 : ℝ) / 2) ^ 4 = 1 / 16 := by norm_num
        rw [h2, h3] at h1; exact h1
      have hQ3R8 : Q ^ 3 * R ^ 8 / x ^ 2 ≤ 16 ^ 4 * x ^ (-(17 * ε)) := by
        have hid : Q ^ 3 * R ^ 8 / x ^ 2 = (Q ^ 7 * R ^ 12) / ((Q * R) ^ 4 * x ^ 2) := by
          field_simp [hQ_pos.ne', hR_pos.ne', hx_pos.ne']
        rw [hid]
        have hden : (1 / 16) * x ^ (4 - 2 * ε) ≤ (Q * R) ^ 4 * x ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_right hQR4_lo (sq_nonneg x)
          refine le_trans (le_of_eq ?_) h1
          rw [mul_assoc, ← Real.rpow_natCast x 2, ← Real.rpow_add hx_pos]; congr 2; push_cast; ring
        have hdiv : (Q ^ 7 * R ^ 12) / ((Q * R) ^ 4 * x ^ 2) ≤ (4096 * x ^ (4 - 19 * ε)) / ((1 / 16) * x ^ (4 - 2 * ε)) :=
          (div_le_div_of_nonneg_right hQ7R12 (by positivity)).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
        refine hdiv.trans_eq ?_
        have hpow : x ^ (4 - 19 * ε) / x ^ (4 - 2 * ε) = x ^ (-(17 * ε)) := by
          rw [← Real.rpow_sub hx_pos]; congr 1; ring
        have h164 : (4096 : ℝ) * 16 = 16 ^ 4 := by norm_num
        rw [show 4096 * x ^ (4 - 19 * ε) / (1 / 16 * x ^ (4 - 2 * ε)) =
            (4096 * 16) * (x ^ (4 - 19 * ε) / x ^ (4 - 2 * ε)) by ring, h164, hpow]
      have hlhs : (Q ^ ((3 : ℝ) / 4) * R ^ 2 / Real.sqrt x) ^ 4 = Q ^ 3 * R ^ 8 / x ^ 2 := by
        rw [div_pow, mul_pow, ← Real.rpow_natCast (Q ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hQ_pos.le,
          ← pow_mul, Real.sqrt_eq_rpow x, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)) 4, ← Real.rpow_mul hx_pos.le]
        have e1 : (3 : ℝ) / 4 * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) := by push_cast; norm_num
        have e2 : (1 : ℝ) / 2 * ((4 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by push_cast; norm_num
        rw [e1, e2, Real.rpow_natCast, Real.rpow_natCast]
      have hrhs : (16 * x ^ (-(17 * ε / 4))) ^ 4 = 16 ^ 4 * x ^ (-(17 * ε)) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ (-(17 * ε / 4))) 4, ← Real.rpow_mul hx_pos.le]
        congr 2; push_cast; ring
      exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) (by rw [hlhs, hrhs]; exact hQ3R8)
    have hsqrt_QNx : Real.sqrt (Q * N / x) ≤ Real.sqrt 2 * x ^ (-(59 * ε / 20)) := by
      refine (Real.sqrt_le_sqrt hQNx).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow (x ^ (-(59 * ε / 10))), ← Real.rpow_mul hx_pos.le]
      congr 2; ring
    have hre : Q ^ ((1 : ℝ) / 4) * ((1 / c₁) * (Q * R ^ 2 * N / x) * x ^ (ε / 100)) / Real.sqrt N =
        (1 / c₁) * (Q ^ ((3 : ℝ) / 4) * R ^ 2 / Real.sqrt x) * Real.sqrt (Q * N / x) * x ^ (ε / 100) := by
      have hQsplit : Q ^ ((1 : ℝ) / 4) * Q = Q ^ ((3 : ℝ) / 4) * Real.sqrt Q := by
        rw [Real.sqrt_eq_rpow Q, show Q ^ ((1 : ℝ) / 4) * Q = Q ^ ((1 : ℝ) / 4) * Q ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hQ_pos, ← Real.rpow_add hQ_pos]
        congr 1; norm_num
      have hNsplit : N / Real.sqrt N = Real.sqrt N := by
        rw [div_eq_iff (Real.sqrt_pos.mpr hN_pos).ne', Real.mul_self_sqrt hN_pos.le]
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hQ_pos.le]
      calc Q ^ ((1 : ℝ) / 4) * ((1 / c₁) * (Q * R ^ 2 * N / x) * x ^ (ε / 100)) / Real.sqrt N
          = (1 / c₁) * ((Q ^ ((1 : ℝ) / 4) * Q) * R ^ 2 * (N / Real.sqrt N) / x) * x ^ (ε / 100) := by ring
        _ = (1 / c₁) * ((Q ^ ((3 : ℝ) / 4) * Real.sqrt Q) * R ^ 2 * Real.sqrt N / (Real.sqrt x * Real.sqrt x)) * x ^ (ε / 100) := by
            rw [hQsplit, hNsplit, Real.mul_self_sqrt hx_pos.le]
        _ = _ := by ring
    have h0 := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH₂_ub (by positivity)) (Real.sqrt_nonneg N)).trans_eq hre
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left h4th (show (0 : ℝ) ≤ 1 / c₁ by positivity))
      hsqrt_QNx (Real.sqrt_nonneg _) (by positivity)
    have h2 : (1 / c₁) * (16 * x ^ (-(17 * ε / 4))) * (Real.sqrt 2 * x ^ (-(59 * ε / 20))) * x ^ (ε / 100) =
        ((16 * Real.sqrt 2) / c₁) * x ^ (-(719 * ε / 100)) := by
      calc _ = ((16 * Real.sqrt 2) / c₁) * (x ^ (-(17 * ε / 4)) * x ^ (-(59 * ε / 20)) * x ^ (ε / 100)) := by ring
        _ = _ := by rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 2; ring
    have h3 : ((16 * Real.sqrt 2) / c₁) * x ^ (-(719 * ε / 100)) ≤ ((16 * Real.sqrt 2) / c₁) * x ^ (-(5 * ε / 2)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity)
    exact (h0.trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le _))).trans (h2.trans_le h3)
  have hr4 : (H₂ : ℝ) / (Real.sqrt Q * R) ≤ (4096 / c₁) * x ^ (-(5 * ε / 2)) := by
    have hR2Q : R ^ 2 / Q ≤ 2048 ^ 2 * x ^ (-(15 * ε)) := by
      have h1_le : (1 : ℝ) ≤ 4 * R ^ 2 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hR 2
        linarith only [h, show ((1 : ℝ) / 2) ^ 2 = 1 / 4 by norm_num]
      have hle : R ^ 2 / Q ≤ 4 * (R ^ 4 / Q) := by
        have := mul_le_mul_of_nonneg_left h1_le (show (0 : ℝ) ≤ R ^ 2 / Q by positivity)
        linarith only [this, show R ^ 2 / Q * (4 * R ^ 2) = 4 * (R ^ 4 / Q) by ring]
      exact hle.trans ((mul_le_mul_of_nonneg_left hR4Q (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring))
    have hR_rtQ : R / Real.sqrt Q ≤ 2048 * x ^ (-(15 * ε / 2)) := by
      have hsq : R / Real.sqrt Q = Real.sqrt (R ^ 2 / Q) := by
        rw [Real.sqrt_div (sq_nonneg R), Real.sqrt_sq hR_pos.le]
      rw [hsq]
      refine (Real.sqrt_le_sqrt hR2Q).trans_eq ?_
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2048),
        Real.sqrt_eq_rpow (x ^ (-(15 * ε))), ← Real.rpow_mul hx_pos.le]
      congr 2; ring
    have hre : (1 / c₁) * (Q * R ^ 2 * N / x) * x ^ (ε / 100) / (Real.sqrt Q * R) =
        (1 / c₁) * (Q * N / x) * (R / Real.sqrt Q) * x ^ (ε / 100) := by
      field_simp [(Real.sqrt_pos.mpr hQ_pos).ne', hR_pos.ne', hc₁.ne', hx_pos.ne']
    have h0 := (div_le_div_of_nonneg_right hH₂_ub (by positivity : 0 ≤ Real.sqrt Q * R)).trans_eq hre
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hQNx (show (0 : ℝ) ≤ 1 / c₁ by positivity))
      hR_rtQ (by positivity) (by positivity)
    have h2 : (1 / c₁) * (2 * x ^ (-(59 * ε / 10))) * (2048 * x ^ (-(15 * ε / 2))) * x ^ (ε / 100) =
        (4096 / c₁) * x ^ (-(1339 * ε / 100)) := by
      calc _ = (4096 / c₁) * (x ^ (-(59 * ε / 10)) * x ^ (-(15 * ε / 2)) * x ^ (ε / 100)) := by ring
        _ = _ := by rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 2; ring
    have h3 : (4096 / c₁) * x ^ (-(1339 * ε / 100)) ≤ (4096 / c₁) * x ^ (-(5 * ε / 2)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity)
    exact (h0.trans (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le _))).trans (h2.trans_le h3)
  have hsum4 : Real.sqrt (H₂ : ℝ) / R + Q ^ ((3 : ℝ) / 4) * R * (H₂ : ℝ) / N +
        Q ^ ((1 : ℝ) / 4) * (H₂ : ℝ) / Real.sqrt N + (H₂ : ℝ) / (Real.sqrt Q * R) ≤
      (Real.sqrt (2 / c₁) + 8 / c₁ + (16 * Real.sqrt 2) / c₁ + 4096 / c₁) * x ^ (-(5 * ε / 2)) := by
    linarith only [hr1, hr2, hr3, hr4]
  have hE2_comb : Q * (S_l ^ 2 * S_a ^ 2 * ‖dispersionE2 a Q R M N Δ H₂
        (fun q r => zhangShellLam a x M N Q₁ Q₂ D α β q r / (S_l : ℂ))
        (fun n => if n ∈ dyadicIoc N then α n / (S_a : ℂ) else 0)‖) / N ^ 2 ≤
      S_l ^ 2 * S_a ^ 2 * (C_z1 * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50)) *
        ((Real.sqrt (2 / c₁) + 8 / c₁ + (16 * Real.sqrt 2) / c₁ + 4096 / c₁) * x ^ (-(5 * ε / 2))) := by
    have h1 := mul_le_mul_of_nonneg_left hE2_bd (show (0 : ℝ) ≤ S_l ^ 2 * S_a ^ 2 by positivity)
    have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hQ_pos.le) (sq_nonneg N)
    have hcancel : Q * (S_l ^ 2 * S_a ^ 2 * (C_z1 * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50) * (N ^ 2 / Q) *
        (Real.sqrt (H₂ : ℝ) / R + Q ^ ((3 : ℝ) / 4) * R * (H₂ : ℝ) / N +
         Q ^ ((1 : ℝ) / 4) * (H₂ : ℝ) / Real.sqrt N + (H₂ : ℝ) / (Real.sqrt Q * R)))) / N ^ 2 =
        S_l ^ 2 * S_a ^ 2 * (C_z1 * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50)) *
          (Real.sqrt (H₂ : ℝ) / R + Q ^ ((3 : ℝ) / 4) * R * (H₂ : ℝ) / N +
           Q ^ ((1 : ℝ) / 4) * (H₂ : ℝ) / Real.sqrt N + (H₂ : ℝ) / (Real.sqrt Q * R)) := by
      field_simp [hQ_pos.ne', hN_pos.ne']
    rw [hcancel] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hsum4 (by positivity))
  refine hE2_comb.trans ?_
  have hS_pow : S_l ^ 2 * S_a ^ 2 * x ^ (ε / 50) * x ^ (-(5 * ε / 2)) ≤ K_l ^ 2 * K_a ^ 2 * x ^ (-(2 * ε)) := by
    dsimp only [S_l, S_a]
    have h1 : (K_l * x ^ (ε / 100)) ^ 2 * (K_a * x ^ (ε / 100)) ^ 2 * x ^ (ε / 50) * x ^ (-(5 * ε / 2)) =
        K_l ^ 2 * K_a ^ 2 * x ^ (-(244 * ε / 100)) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (x ^ (ε / 100)) 2, ← Real.rpow_mul hx_pos.le]
      calc _ = K_l ^ 2 * K_a ^ 2 * (x ^ (ε / 100 * ((2 : ℕ) : ℝ)) * x ^ (ε / 100 * ((2 : ℕ) : ℝ)) *
            x ^ (ε / 50) * x ^ (-(5 * ε / 2))) := by ring
        _ = _ := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
            congr 2; push_cast; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity)
  have hre_lhs : S_l ^ 2 * S_a ^ 2 * (C_z1 * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50)) *
      ((Real.sqrt (2 / c₁) + 8 / c₁ + (16 * Real.sqrt 2) / c₁ + 4096 / c₁) * x ^ (-(5 * ε / 2))) =
      (S_l ^ 2 * S_a ^ 2 * x ^ (ε / 50) * x ^ (-(5 * ε / 2))) *
        (C_z1 * (a.natAbs : ℝ) ^ (1 + ε / 50) *
          (Real.sqrt (2 / c₁) + 8 / c₁ + (16 * Real.sqrt 2) / c₁ + 4096 / c₁)) := by ring
  rw [hre_lhs]
  exact (mul_le_mul_of_nonneg_right hS_pow (by positivity)).trans_eq (by ring)



private lemma zhang_single_shell
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ C_disp C_z1 C_z2 C_l C_a : ℝ} {C_exp : ℕ} {C_SW : ℝ → ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ (1 : ℝ) / 1000) (hB₀ : 1 ≤ B₀) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hCdisp : 0 < C_disp) (hCz1 : 0 < C_z1) (hCz2 : 0 < C_z2) (hCl : 0 < C_l) (hCa : 0 < C_a)
    (hgd : ∀ (x Q R M N Δ : ℝ),
      16 ≤ x → (10 : ℝ) ≤ x ^ (ε / 100) →
      (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → 16 ≤ N → 1 ≤ M →
      Q ≤ x → R ≤ x → N ≤ x → M ≤ x →
      Real.log x ≤ (1 / ε) * Real.log N →
      Q * (Real.log x) ^ C_exp ≤ N → (Real.log x) ^ C_exp ≤ M →
      0 < Δ → Δ ≤ N / (Real.log x) ^ C_exp → 2 * (a.natAbs : ℝ) < M * N →
      ∀ (lam : ℕ → ℕ → ℂ) (γ β α : ℕ → ℂ),
        LamDivisorBounded B₀ lam →
        LamRoughSupported (z0Param x) lam →
        DivisorBounded B₀ γ → DivisorBounded B₀ β → DivisorBounded B₀ α →
        RoughSupported (z0Param x) α → SiegelWalfiszAt B₀ C_SW N α →
        ‖∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
          ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
            lam q r * γ q *
              ∑ m ∈ dyadicIoc M, β m * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)‖ ≤
          C_disp * M * N / (Real.log x) ^ (A + 2) +
          C_disp * M * Real.sqrt Q * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) *
            (Real.sqrt ‖dispersionE1 a Q R M N ⌊Q * R * x ^ (ε / 100) / M⌋₊ lam α‖ +
             Real.sqrt ‖dispersionE2 a Q R M N Δ ⌊Q * R ^ 2 * x ^ (ε / 100) / M⌋₊ lam α‖))
    (hz1 : ∀ (x Q R M N Δ : ℝ) (H₂ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ),
      16 ≤ x → (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → 1 ≤ M → 1 ≤ N →
      Q ≤ N → Q ≤ x → R ≤ x → M ≤ x → N ≤ x → (H₂ : ℝ) ≤ x ^ 4 → 0 < Δ →
      (∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1) →
      (∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1) →
      ‖dispersionE2 a Q R M N Δ H₂ lam α‖ ≤
        C_z1 * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50) * (N ^ 2 / Q) *
          (Real.sqrt (H₂ : ℝ) / R + Q ^ ((3 : ℝ) / 4) * R * (H₂ : ℝ) / N +
           Q ^ ((1 : ℝ) / 4) * (H₂ : ℝ) / Real.sqrt N + (H₂ : ℝ) / (Real.sqrt Q * R)))
    (hz2 : ∀ (x Q R M N : ℝ) (H₁ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ),
      16 ≤ x → (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → 1 ≤ M → 1 ≤ N →
      Q ≤ x → R ≤ x → M ≤ x → N ≤ x → (H₁ : ℝ) ≤ x ^ 3 →
      (∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1) →
      (∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1) →
      ‖dispersionE1 a Q R M N H₁ lam α‖ ≤
        C_z2 * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50) * (N ^ 2 / Q) *
          (Real.sqrt ((H₁ : ℝ) / R) + (H₁ : ℝ) / Real.sqrt (Q * R) +
           Q ^ ((1 : ℝ) / 4) * R ^ ((1 : ℝ) / 2) * (H₁ : ℝ) / Real.sqrt N))
    (hτ_l : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_l * (n : ℝ) ^ (ε / 100))
    (hτ_a : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ B₀ ≤ C_a * (n : ℝ) ^ (ε / 100))
    {x N M Q₁ Q₂ D Q R : ℝ}
    (hx : 16 ≤ x) (hQ₁ : 1 ≤ Q₁) (hQ₂ : 1 ≤ Q₂) (hN : 3 ≤ N) (hM : 1 ≤ M)
    (hQQ_lo : x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q₁ * Q₂) (hQQ_hi : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21))
    (hNM_lo : c₁ * x ≤ N * M) (hNM_hi : N * M ≤ c₂ * x)
    (hcond1 : Q₁ ^ 12 * Q₂ ^ 7 < x ^ (4 - 19 * ε))
    (hN_lo : x ^ ε * Q₂ < N) (hN_hi : N < x ^ (1 - 6 * ε) / Q₂)
    (hD : (1 : ℝ) / 2 ≤ D) (hD_y : D < y0Param x)
    (hQ : (1 : ℝ) / 2 ≤ Q) (hQ_lo : D * Q₂ ≤ Q) (hQ_hi : Q ≤ 2 * D * Q₂)
    (hR : (1 : ℝ) / 2 ≤ R) (hR_lo : Q₁ / (2 * D) ≤ R) (hR_hi : R ≤ Q₁ / D)
    (hx_10 : (10 : ℝ) ≤ x ^ (ε / 100)) (hx_16 : (16 : ℝ) ≤ x ^ ε) (hx_c2 : c₂ ≤ x ^ ε)
    (hx_y0 : y0Param x ≤ x ^ (ε / 10)) (hx_a : 2 * (a.natAbs : ℝ) < c₁ * x)
    (hx_R : (2 : ℝ) ≤ x ^ ((10 : ℝ) / 21))
    (hx_QN : 2 * (Real.log x) ^ C_exp ≤ x ^ (9 * ε / 10))
    (hx_M : (Real.log x) ^ C_exp ≤ c₁ * x ^ (6 * ε))
    (hx_fin : C_disp * c₂ * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * (Real.log x) ^ (A + 2) *
      (Real.sqrt ((max 1 (C_l * 4 ^ (ε / 100))) ^ 2 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
          C_z2 * (a.natAbs : ℝ) ^ (1 + ε / 50) *
          (Real.sqrt (2 / c₁) + (2 / c₁) * (4096 * 2048 : ℝ) + (4 * Real.sqrt 2) / c₁)) +
       Real.sqrt ((max 1 (C_l * 4 ^ (ε / 100))) ^ 2 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
          C_z1 * (a.natAbs : ℝ) ^ (1 + ε / 50) *
          (Real.sqrt (2 / c₁) + 8 / c₁ + (16 * Real.sqrt 2) / c₁ + 4096 / c₁))) ≤ x ^ ε)
    {α β : ℕ → ℂ} (hα : DivisorBounded B₀ α) (hβ : DivisorBounded B₀ β)
    (hα_r : RoughSupported (z0Param x) α) (hsw : SiegelWalfiszAt B₀ C_SW N α) :
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        if smoothPart (z0Param x) q₁ ∈ dyadicIoc D ∧
           smoothPart (z0Param x) q₁ * q₂ ∈ dyadicIoc Q ∧
           roughPart (z0Param x) q₁ ∈ dyadicIoc R ∧
           (smoothPart (z0Param x) q₁ : ℝ) < y0Param x
        then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
      (C_disp * c₂ + 1) * x / (Real.log x) ^ (A + 2) := by
  have hx_pos : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hR_pos : 0 < R := by linarith only [hR]
  have hN_pos : 0 < N := by linarith only [hN]
  have hM_pos : 0 < M := by linarith only [hM]
  have hQ₂_pos : 0 < Q₂ := by linarith only [hQ₂]
  have hD_pos : 0 < D := by linarith only [hD]
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_gt1]
  have hN_gt_xε : x ^ ε < N := by
    have h1 : x ^ ε ≤ x ^ ε * Q₂ := le_mul_of_one_le_right (Real.rpow_nonneg hx_pos.le _) hQ₂
    exact h1.trans_lt hN_lo
  have hN16 : 16 ≤ N := (hx_16.trans hN_gt_xε.le)
  have hNx : N ≤ x := by
    have h1 : x ^ (1 - 6 * ε) / Q₂ ≤ x ^ (1 - 6 * ε) := div_le_self (Real.rpow_nonneg hx_pos.le _) hQ₂
    have h2 : x ^ (1 - 6 * ε) ≤ x :=
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])).trans_eq (Real.rpow_one x)
    exact (hN_hi.le.trans h1).trans h2
  have hMx : M ≤ x := by
    have h1 : x ^ ε * M ≤ c₂ * x := (mul_le_mul_of_nonneg_right hN_gt_xε.le hM_pos.le).trans hNM_hi
    have h2 : c₂ * x ≤ x ^ ε * x := mul_le_mul_of_nonneg_right hx_c2 hx_pos.le
    exact le_of_mul_le_mul_left (h1.trans h2) (Real.rpow_pos_of_pos hx_pos ε)
  have hRx : R ≤ x := by
    have h1 : R ≤ 2 * Q₁ := by
      have h2D : (1 : ℝ) / 2 ≤ D := hD
      have := hR_hi.trans (div_le_div_of_nonneg_left (by linarith only [hQ₁]) (by norm_num : (0 : ℝ) < 1 / 2) h2D)
      linarith only [this, show Q₁ / (1 / 2) = 2 * Q₁ by ring]
    have h2 : 2 * Q₁ ≤ 2 * (Q₁ * Q₂) := by
      have := le_mul_of_one_le_right (by linarith only [hQ₁] : 0 ≤ Q₁) hQ₂; linarith only [this]
    have h3 : 2 * (Q₁ * Q₂) ≤ 2 * x ^ ((11 : ℝ) / 21) := mul_le_mul_of_nonneg_left hQQ_hi (by norm_num)
    have h4 : 2 * x ^ ((11 : ℝ) / 21) ≤ x := by
      have := mul_le_mul_of_nonneg_right hx_R (Real.rpow_nonneg hx_pos.le ((11 : ℝ) / 21))
      rw [← Real.rpow_add hx_pos, show (10 : ℝ) / 21 + 11 / 21 = 1 by norm_num, Real.rpow_one] at this
      exact this
    exact (h1.trans (h2.trans h3)).trans h4
  have hQN_exp : Q * (Real.log x) ^ C_exp ≤ N := by
    have hDy : D ≤ x ^ (ε / 10) := hD_y.le.trans hx_y0
    have h1 : Q ≤ 2 * x ^ (ε / 10) * Q₂ := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDy (by norm_num : (0 : ℝ) ≤ 2)) hQ₂_pos.le
      linarith only [hQ_hi, this]
    calc Q * (Real.log x) ^ C_exp
        ≤ (2 * x ^ (ε / 10) * Q₂) * (Real.log x) ^ C_exp := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = x ^ (ε / 10) * (2 * (Real.log x) ^ C_exp) * Q₂ := by ring
      _ ≤ x ^ (ε / 10) * x ^ (9 * ε / 10) * Q₂ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_QN (Real.rpow_nonneg hx_pos.le _)) hQ₂_pos.le
      _ = x ^ ε * Q₂ := by rw [← Real.rpow_add hx_pos]; congr 2; ring
      _ ≤ N := hN_lo.le
  have hQN : Q ≤ N := by
    have h1 : (1 : ℝ) ≤ (Real.log x) ^ C_exp := one_le_pow₀ hlogx_gt1.le
    exact (le_mul_of_one_le_right hQ_pos.le h1).trans hQN_exp
  have hQx : Q ≤ x := hQN.trans hNx
  have hM_exp : (Real.log x) ^ C_exp ≤ M := by
    have hM_lb : c₁ * x / N ≤ M := by rw [div_le_iff₀ hN_pos]; linarith only [hNM_lo]
    have hN_le : N ≤ x ^ (1 - 6 * ε) := hN_hi.le.trans (div_le_self (Real.rpow_nonneg hx_pos.le _) hQ₂)
    have h1 : c₁ * x ^ (6 * ε) ≤ c₁ * x / N := by
      have hdiv : c₁ * x / x ^ (1 - 6 * ε) ≤ c₁ * x / N :=
        div_le_div_of_nonneg_left (by positivity) hN_pos hN_le
      refine le_trans (le_of_eq ?_) hdiv
      rw [mul_div_assoc, show x / x ^ (1 - 6 * ε) = x ^ (1 : ℝ) / x ^ (1 - 6 * ε) by rw [Real.rpow_one],
        ← Real.rpow_sub hx_pos]
      congr 2; ring
    exact hx_M.trans (h1.trans hM_lb)
  have hlogN_ge : Real.log x ≤ (1 / ε) * Real.log N := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos ε) hN_gt_xε.le
    rw [Real.log_rpow hx_pos] at h1
    rw [one_div_mul_eq_div, le_div_iff₀ hε]
    linarith only [h1]
  set H₁ : ℕ := ⌊Q * R * x ^ (ε / 100) / M⌋₊
  set H₂ : ℕ := ⌊Q * R ^ 2 * x ^ (ε / 100) / M⌋₊
  have hxe : x ^ (ε / 100) ≤ x := by
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε_le])
  have hH₁_le : (H₁ : ℝ) ≤ x ^ 3 := by
    have hfl : (H₁ : ℝ) ≤ Q * R * x ^ (ε / 100) / M := Nat.floor_le (by positivity)
    have h1 : Q * R ≤ x ^ 2 := by rw [sq]; exact mul_le_mul hQx hRx hR_pos.le hx_pos.le
    have h2 : Q * R * x ^ (ε / 100) ≤ x ^ 3 := by
      have := mul_le_mul h1 hxe (Real.rpow_nonneg hx_pos.le _) (by positivity)
      linarith only [this, show x ^ 2 * x = x ^ 3 by ring]
    exact hfl.trans ((div_le_self (by positivity) hM).trans h2)
  have hH₂_le : (H₂ : ℝ) ≤ x ^ 4 := by
    have hfl : (H₂ : ℝ) ≤ Q * R ^ 2 * x ^ (ε / 100) / M := Nat.floor_le (by positivity)
    have hR2 : R ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hR_pos.le hRx 2
    have h1 : Q * R ^ 2 ≤ x * x ^ 2 := mul_le_mul hQx hR2 (sq_nonneg R) hx_pos.le
    have h2 : Q * R ^ 2 * x ^ (ε / 100) ≤ x ^ 4 := by
      have := mul_le_mul h1 hxe (Real.rpow_nonneg hx_pos.le _) (by positivity)
      linarith only [this, show x * x ^ 2 * x = x ^ 4 by ring]
    exact hfl.trans ((div_le_self (by positivity) hM).trans h2)
  set Δ : ℝ := N / (Real.log x) ^ C_exp
  have hΔ_pos : 0 < Δ := by positivity
  have hγ_B : DivisorBounded B₀ (fun _ => (1 : ℂ)) := fun n hn => by
    simp only [norm_one]
    have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hn
    exact Real.one_le_rpow h1 (by linarith only [hB₀])
  set lam := zhangShellLam a x M N Q₁ Q₂ D α β
  have hsum_nn : 0 ≤ ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        if smoothPart (z0Param x) q₁ ∈ dyadicIoc D ∧
           smoothPart (z0Param x) q₁ * q₂ ∈ dyadicIoc Q ∧
           roughPart (z0Param x) q₁ ∈ dyadicIoc R ∧
           (smoothPart (z0Param x) q₁ : ℝ) < y0Param x
        then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  have hlhs_norm :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          if smoothPart (z0Param x) q₁ ∈ dyadicIoc D ∧
             smoothPart (z0Param x) q₁ * q₂ ∈ dyadicIoc Q ∧
             roughPart (z0Param x) q₁ ∈ dyadicIoc R ∧
             (smoothPart (z0Param x) q₁ : ℝ) < y0Param x
          then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) =
      ‖∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
          lam q r * (1 : ℂ) *
            ∑ m ∈ dyadicIoc M, β m * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)‖ := by
    have hid := zhangShell_sum_identity a x M N Q₁ Q₂ D Q R α β
    rw [← hid, Complex.norm_real, Real.norm_of_nonneg hsum_nn]
  rw [hlhs_norm]
  have hdisp := hgd x Q R M N Δ hx hx_10 hQ hR hN16 hM hQx hRx hNx hMx hlogN_ge hQN_exp hM_exp
    hΔ_pos le_rfl (by linarith only [hx_a, hNM_lo]) lam (fun _ => (1 : ℂ)) β α
    (zhangShellLam_divisorBounded hB₀ α β) (zhangShellLam_roughSupported a x M N Q₁ Q₂ D α β)
    hγ_B hβ hα hα_r hsw
  refine hdisp.trans ?_
  have hmain_le : C_disp * M * N / (Real.log x) ^ (A + 2) ≤ C_disp * c₂ * x / (Real.log x) ^ (A + 2) := by
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hlogx_pos.le _)
    have hm := mul_le_mul_of_nonneg_left hNM_hi hCdisp.le
    linarith only [hm]
  have hE1_ratio := zhang_shell_E1_bound (β := β) ha hε hc₁ hCz2 hCl hCa hz2 hτ_l hτ_a
    hx hQ₁ hQ₂ hN hM hQQ_lo hNM_lo hcond1 hN_hi hD hD_y hx_y0 hQ hQ_lo hQ_hi hR hR_lo hR_hi
    hQx hRx hMx hNx rfl hH₁_le hα
  have hE2_ratio := zhang_shell_E2_bound (β := β) ha hε hc₁ hCz1 hCl hCa hz1 hτ_l hτ_a
    hx hQ₁ hQ₂ hN hM hQQ_lo hNM_lo hcond1 hN_hi hD hD_y hx_y0 hQ hQ_lo hQ_hi hR hR_lo hR_hi
    hQN hQx hRx hMx hNx rfl hH₂_le hΔ_pos hα
  set B₁ : ℝ := (max 1 (C_l * 4 ^ (ε / 100))) ^ 2 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
    C_z2 * (a.natAbs : ℝ) ^ (1 + ε / 50) *
    (Real.sqrt (2 / c₁) + (2 / c₁) * (4096 * 2048 : ℝ) + (4 * Real.sqrt 2) / c₁)
  set B₂ : ℝ := (max 1 (C_l * 4 ^ (ε / 100))) ^ 2 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
    C_z1 * (a.natAbs : ℝ) ^ (1 + ε / 50) *
    (Real.sqrt (2 / c₁) + 8 / c₁ + (16 * Real.sqrt 2) / c₁ + 4096 / c₁)
  have hB1_nn : 0 ≤ B₁ := by positivity
  have hB2_nn : 0 ≤ B₂ := by positivity
  have hsqrt_E1 : Real.sqrt Q * Real.sqrt ‖dispersionE1 a Q R M N H₁ lam α‖ / N ≤ Real.sqrt B₁ * x ^ (-ε) := by
    have h1 : Real.sqrt Q * Real.sqrt ‖dispersionE1 a Q R M N H₁ lam α‖ / N =
        Real.sqrt (Q * ‖dispersionE1 a Q R M N H₁ lam α‖ / N ^ 2) := by
      symm; rw [Real.sqrt_div (by positivity), Real.sqrt_mul hQ_pos.le, Real.sqrt_sq hN_pos.le]
    have h2 : Real.sqrt (B₁ * x ^ (-(2 * ε))) = Real.sqrt B₁ * x ^ (-ε) := by
      rw [Real.sqrt_mul hB1_nn, Real.sqrt_eq_rpow (x ^ (-(2 * ε))), ← Real.rpow_mul hx_pos.le]
      congr 2; ring
    rw [h1, ← h2]
    exact Real.sqrt_le_sqrt hE1_ratio
  have hsqrt_E2 : Real.sqrt Q * Real.sqrt ‖dispersionE2 a Q R M N Δ H₂ lam α‖ / N ≤ Real.sqrt B₂ * x ^ (-ε) := by
    have h1 : Real.sqrt Q * Real.sqrt ‖dispersionE2 a Q R M N Δ H₂ lam α‖ / N =
        Real.sqrt (Q * ‖dispersionE2 a Q R M N Δ H₂ lam α‖ / N ^ 2) := by
      symm; rw [Real.sqrt_div (by positivity), Real.sqrt_mul hQ_pos.le, Real.sqrt_sq hN_pos.le]
    have h2 : Real.sqrt (B₂ * x ^ (-(2 * ε))) = Real.sqrt B₂ * x ^ (-ε) := by
      rw [Real.sqrt_mul hB2_nn, Real.sqrt_eq_rpow (x ^ (-(2 * ε))), ← Real.rpow_mul hx_pos.le]
      congr 2; ring
    rw [h1, ← h2]
    exact Real.sqrt_le_sqrt hE2_ratio
  have herr_le : C_disp * M * Real.sqrt Q * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) *
      (Real.sqrt ‖dispersionE1 a Q R M N H₁ lam α‖ + Real.sqrt ‖dispersionE2 a Q R M N Δ H₂ lam α‖) ≤
      x / (Real.log x) ^ (A + 2) := by
    have hre : C_disp * M * Real.sqrt Q * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) *
        (Real.sqrt ‖dispersionE1 a Q R M N H₁ lam α‖ + Real.sqrt ‖dispersionE2 a Q R M N Δ H₂ lam α‖) =
        (C_disp * (N * M) * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊))) *
          (Real.sqrt Q * Real.sqrt ‖dispersionE1 a Q R M N H₁ lam α‖ / N +
           Real.sqrt Q * Real.sqrt ‖dispersionE2 a Q R M N Δ H₂ lam α‖ / N) := by
      field_simp [hN_pos.ne']
    rw [hre]
    have hsum_sq : Real.sqrt Q * Real.sqrt ‖dispersionE1 a Q R M N H₁ lam α‖ / N +
        Real.sqrt Q * Real.sqrt ‖dispersionE2 a Q R M N Δ H₂ lam α‖ / N ≤
        (Real.sqrt B₁ + Real.sqrt B₂) * x ^ (-ε) := by
      linarith only [hsqrt_E1, hsqrt_E2]
    have hs1 := mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNM_hi hCdisp.le)
        (pow_nonneg hlogx_pos.le (2 ^ (2 * ⌈B₀⌉₊))))
      hsum_sq (by positivity)
      (mul_nonneg (mul_nonneg hCdisp.le (mul_nonneg (lt_of_lt_of_le hc₁ hc₁₂).le hx_pos.le))
        (pow_nonneg hlogx_pos.le (2 ^ (2 * ⌈B₀⌉₊))))
    refine hs1.trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
    have hre2 : C_disp * (c₂ * x) * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) *
        ((Real.sqrt B₁ + Real.sqrt B₂) * x ^ (-ε)) * (Real.log x) ^ (A + 2) =
        (C_disp * c₂ * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * (Real.log x) ^ (A + 2) * (Real.sqrt B₁ + Real.sqrt B₂)) *
          (x * x ^ (-ε)) := by ring
    rw [hre2]
    have hm := mul_le_mul_of_nonneg_right hx_fin (by positivity : 0 ≤ x * x ^ (-ε))
    refine hm.trans_eq ?_
    rw [show x ^ ε * (x * x ^ (-ε)) = x * (x ^ ε * x ^ (-ε)) by ring,
      ← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hsum_eq : C_disp * c₂ * x / (Real.log x) ^ (A + 2) + x / (Real.log x) ^ (A + 2) =
      (C_disp * c₂ + 1) * x / (Real.log x) ^ (A + 2) := by ring
  linarith only [hmain_le, herr_le, hsum_eq]

private noncomputable def zhangShellTerm (a : ℤ) (x M N Q₁ Q₂ : ℝ) (α β : ℕ → ℂ)
    (k : ℕ) (bQ bR : Bool) (q₁ q₂ : ℕ) : ℝ :=
  let D := zhangShellD k
  let Q := zhangShellQ D Q₂ bQ
  let R := zhangShellR Q₁ D bR
  if (1 : ℝ) / 2 ≤ D ∧ D < y0Param x ∧ (1 : ℝ) / 2 ≤ Q ∧ (1 : ℝ) / 2 ≤ R then
    (if smoothPart (z0Param x) q₁ ∈ dyadicIoc D ∧
        smoothPart (z0Param x) q₁ * q₂ ∈ dyadicIoc Q ∧
        roughPart (z0Param x) q₁ ∈ dyadicIoc R ∧
        (smoothPart (z0Param x) q₁ : ℝ) < y0Param x
     then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0)
  else 0

private lemma zhangShellTerm_nonneg (a : ℤ) (x M N Q₁ Q₂ : ℝ) (α β : ℕ → ℂ)
    (k : ℕ) (bQ bR : Bool) (q₁ q₂ : ℕ) :
    0 ≤ zhangShellTerm a x M N Q₁ Q₂ α β k bQ bR q₁ q₂ := by
  unfold zhangShellTerm; dsimp only
  split_ifs <;> [exact norm_nonneg _; exact le_rfl; exact le_rfl]

private lemma zhang_main_shell_cover
    {a : ℤ} {x M N Q₁ Q₂ : ℝ} (hx : 16 ≤ x) (hQ₁ : 1 ≤ Q₁) (hQ₂ : 1 ≤ Q₂)
    (α β : ℕ → ℂ) :
    let Qset₁ := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
    let Qset₂ := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
    let K_rng : Finset ℕ := Finset.range (⌊2 * Real.log x⌋₊ + 2)
    (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
      if (smoothPart (z0Param x) q₁ : ℝ) < y0Param x
      then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
    ∑ k ∈ K_rng, ∑ bQ ∈ (Finset.univ : Finset Bool), ∑ bR ∈ (Finset.univ : Finset Bool),
      ∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, zhangShellTerm a x M N Q₁ Q₂ α β k bQ bR q₁ q₂ := by
  dsimp only
  set Qset₁ := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  set Qset₂ := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
  set K_rng : Finset ℕ := Finset.range (⌊2 * Real.log x⌋₊ + 2)
  set B_set : Finset Bool := Finset.univ
  set f := zhangShellTerm a x M N Q₁ Q₂ α β
  have hf_nn : ∀ k bQ bR q₁ q₂, 0 ≤ f k bQ bR q₁ q₂ := zhangShellTerm_nonneg a x M N Q₁ Q₂ α β
  have hpoint : ∀ q₁ ∈ Qset₁, ∀ q₂ ∈ Qset₂,
      (if (smoothPart (z0Param x) q₁ : ℝ) < y0Param x then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
      ∑ k ∈ K_rng, ∑ bQ ∈ B_set, ∑ bR ∈ B_set, f k bQ bR q₁ q₂ := by
    intro q₁ hq₁ q₂ hq₂
    by_cases hy : (smoothPart (z0Param x) q₁ : ℝ) < y0Param x
    · rw [ite_eq_left hy]
      have hq₁_dy : q₁ ∈ dyadicIoc Q₁ := (Finset.mem_filter.mp hq₁).1
      have hq₂_dy : q₂ ∈ dyadicIoc Q₂ := (Finset.mem_filter.mp hq₂).1
      have hq₁_pos : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp hq₁_dy).1; omega
      have hsm_pos : 1 ≤ smoothPart (z0Param x) q₁ := smoothPart_pos (z0Param x) (by omega)
      obtain ⟨k, hk_mem, hsm_dy, hD_y, hD_lo⟩ := dyadic_smooth_cover_z hx hsm_pos hy
      obtain ⟨bQ, hQ_ge, hQ_dy⟩ := binary_prod_cover_z hD_lo (by linarith only [hQ₂]) hsm_dy hq₂_dy
      obtain ⟨bR, hR_ge, hR_dy⟩ := binary_quot_cover_z (by linarith only [hQ₁]) hD_lo hq₁_dy hsm_dy
        (smoothPart_mul_roughPart (z0Param x) (by omega : q₁ ≠ 0))
      have hval : ‖bilinearDisc a (q₁ * q₂) M N α β‖ = f k bQ bR q₁ q₂ := by
        dsimp only [f, zhangShellTerm]
        have hA : (1 : ℝ) / 2 ≤ zhangShellD k ∧ zhangShellD k < y0Param x ∧
            (1 : ℝ) / 2 ≤ zhangShellQ (zhangShellD k) Q₂ bQ ∧
            (1 : ℝ) / 2 ≤ zhangShellR Q₁ (zhangShellD k) bR := ⟨hD_lo, hD_y, hQ_ge, hR_ge⟩
        have hB : smoothPart (z0Param x) q₁ ∈ dyadicIoc (zhangShellD k) ∧
            smoothPart (z0Param x) q₁ * q₂ ∈ dyadicIoc (zhangShellQ (zhangShellD k) Q₂ bQ) ∧
            roughPart (z0Param x) q₁ ∈ dyadicIoc (zhangShellR Q₁ (zhangShellD k) bR) ∧
            (smoothPart (z0Param x) q₁ : ℝ) < y0Param x := ⟨hsm_dy, hQ_dy, hR_dy, hy⟩
        rw [ite_eq_left hA, ite_eq_left hB]
      rw [hval]
      have h3 : f k bQ bR q₁ q₂ ≤ ∑ bR' ∈ B_set, f k bQ bR' q₁ q₂ :=
        Finset.single_le_sum (fun bR' _ => hf_nn k bQ bR' q₁ q₂) (Finset.mem_univ bR)
      have h2 : ∑ bR' ∈ B_set, f k bQ bR' q₁ q₂ ≤ ∑ bQ' ∈ B_set, ∑ bR' ∈ B_set, f k bQ' bR' q₁ q₂ :=
        Finset.single_le_sum (fun bQ' _ => Finset.sum_nonneg fun bR' _ => hf_nn k bQ' bR' q₁ q₂) (Finset.mem_univ bQ)
      have h1 : ∑ bQ' ∈ B_set, ∑ bR' ∈ B_set, f k bQ' bR' q₁ q₂ ≤
          ∑ k' ∈ K_rng, ∑ bQ' ∈ B_set, ∑ bR' ∈ B_set, f k' bQ' bR' q₁ q₂ :=
        Finset.single_le_sum (fun k' _ => Finset.sum_nonneg fun bQ' _ => Finset.sum_nonneg fun bR' _ => hf_nn k' bQ' bR' q₁ q₂) hk_mem
      exact h3.trans (h2.trans h1)
    · rw [ite_eq_right hy]
      exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun bQ _ => Finset.sum_nonneg fun bR _ => hf_nn k bQ bR q₁ q₂
  have hsum_pt := Finset.sum_le_sum fun q₁ hq₁ => Finset.sum_le_sum fun q₂ hq₂ => hpoint q₁ hq₁ q₂ hq₂
  refine hsum_pt.trans_eq ?_
  have hswap1 : ∀ (g : ℕ → ℕ → ℕ → ℝ),
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, ∑ k ∈ K_rng, g k q₁ q₂) =
      ∑ k ∈ K_rng, ∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, g k q₁ q₂ := fun g => by
    have h1 : ∀ q₁, (∑ q₂ ∈ Qset₂, ∑ k ∈ K_rng, g k q₁ q₂) = ∑ k ∈ K_rng, ∑ q₂ ∈ Qset₂, g k q₁ q₂ :=
      fun q₁ => Finset.sum_comm
    simp_rw [h1]; exact Finset.sum_comm
  have hswapB : ∀ (g : Bool → ℕ → ℕ → ℝ),
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, ∑ b ∈ B_set, g b q₁ q₂) =
      ∑ b ∈ B_set, ∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, g b q₁ q₂ := fun g => by
    have h1 : ∀ q₁, (∑ q₂ ∈ Qset₂, ∑ b ∈ B_set, g b q₁ q₂) = ∑ b ∈ B_set, ∑ q₂ ∈ Qset₂, g b q₁ q₂ :=
      fun q₁ => Finset.sum_comm
    simp_rw [h1]; exact Finset.sum_comm
  rw [hswap1]
  apply Finset.sum_congr rfl; intro k _
  rw [hswapB]
  apply Finset.sum_congr rfl; intro bQ _
  exact hswapB _




theorem propZhang_proved : PropZhangHyp := by
  intro a ha ε A B₀ c₁ c₂ C_SW hε hε_le hA hB₀ hc₁ hc₁₂
  have hc₂ : 0 < c₂ := by linarith only [hc₁, hc₁₂]
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  obtain ⟨C_tail, hCtail, htail⟩ :=
    rough_moduli_bilinear_tail a ha ((10 : ℝ) / 21) A B₀ c₂ (by norm_num) hA hB₀ hc₂
  have hCN : 1 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith only [hε_le]
  obtain ⟨C_exp, C_disp, hCdisp, hgd⟩ :=
    general_dispersion a (ε / 100) (A + 2) B₀ (1 / ε) C_SW
      (by positivity) (by positivity) hB₀ hCN
  obtain ⟨C_z1, hCz1, hz1⟩ := zhang_exp1 (η := ε / 50) (by positivity)
  obtain ⟨C_z2, hCz2, hz2⟩ := zhang_exp2 (η := ε / 50) (by positivity)
  obtain ⟨C_l, hCl, hτ_l'⟩ := divisors_rpow_le_rpow (B := 1) (ε := ε / 100) zero_le_one (by positivity)
  have hτ_l : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_l * (n : ℝ) ^ (ε / 100) := fun n hn => by
    simpa using hτ_l' n hn
  obtain ⟨C_a, hCa, hτ_a⟩ :=
    divisors_rpow_le_rpow (B := B₀) (ε := ε / 100) (by linarith only [hB₀]) (by positivity)

  set E_exp : ℝ := (C_exp : ℝ) + 1
  have hEexp_pos : 0 < E_exp := by positivity
  set C_qn : ℝ := 2 * (E_exp / (9 * ε / 20)) ^ E_exp
  have hCqn_pos : 0 < C_qn := by positivity
  set C_m : ℝ := (1 / c₁) * (E_exp / (3 * ε)) ^ E_exp
  have hCm_pos : 0 < C_m := by positivity
  set E_fin : ℝ := (2 ^ (2 * ⌈B₀⌉₊) : ℝ) + (A + 2)
  have hEfin_pos : 0 < E_fin := by positivity
  set K_fin : ℝ := C_disp * c₂ *
    (Real.sqrt ((max 1 (C_l * 4 ^ (ε / 100))) ^ 2 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
        C_z2 * (a.natAbs : ℝ) ^ (1 + ε / 50) *
        (Real.sqrt (2 / c₁) + (2 / c₁) * (4096 * 2048 : ℝ) + (4 * Real.sqrt 2) / c₁)) +
     Real.sqrt ((max 1 (C_l * 4 ^ (ε / 100))) ^ 2 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
        C_z1 * (a.natAbs : ℝ) ^ (1 + ε / 50) *
        (Real.sqrt (2 / c₁) + 8 / c₁ + (16 * Real.sqrt 2) / c₁ + 4096 / c₁)))
  have hKfin_pos : 0 < K_fin := by
    have hKl : 0 < max 1 (C_l * 4 ^ (ε / 100)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hKa : 0 < max 1 (C_a * 2 ^ (ε / 100)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have ha_pos : (0 : ℝ) < (a.natAbs : ℝ) := by linarith only [ha1]
    have hs1 : 0 < Real.sqrt (2 / c₁) + (2 / c₁) * (4096 * 2048 : ℝ) + (4 * Real.sqrt 2) / c₁ := by positivity
    have hs2 : 0 < Real.sqrt (2 / c₁) + 8 / c₁ + (16 * Real.sqrt 2) / c₁ + 4096 / c₁ := by positivity
    positivity
  set C_fin : ℝ := K_fin * (E_fin / (ε / 2)) ^ E_fin
  have hCfin_pos : 0 < C_fin := by positivity
  set X1 : ℝ := max 16 ((10 : ℝ) ^ (1 / (ε / 100)))
  set X2 : ℝ := max 1 ((16 : ℝ) ^ (1 / ε))
  set X3 : ℝ := max 1 (c₂ ^ (1 / ε))
  set X4 : ℝ := max 16 (Real.exp (Real.exp (1 / (ε / 10))))
  set X5 : ℝ := (2 * (a.natAbs : ℝ) + 1) / c₁
  set X6 : ℝ := max 1 ((2 : ℝ) ^ (1 / ((10 : ℝ) / 21)))
  set X7 : ℝ := max 1 (C_qn ^ (1 / (9 * ε / 20)))
  set X8 : ℝ := max 1 (C_m ^ (1 / (3 * ε)))
  set X9 : ℝ := max 1 (C_fin ^ (1 / (ε / 2)))
  set X₀ : ℝ := max (max (max (max X1 X2) (max X3 X4)) (max (max X5 X6) (max X7 X8))) X9
  have hX₀_ge_X1 : X1 ≤ X₀ := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hX₀_ge_X2 : X2 ≤ X₀ := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hX₀_ge_X3 : X3 ≤ X₀ := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hX₀_ge_X4 : X4 ≤ X₀ := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hX₀_ge_X5 : X5 ≤ X₀ := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hX₀_ge_X6 : X6 ≤ X₀ := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hX₀_ge_X7 : X7 ≤ X₀ := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hX₀_ge_X8 : X8 ≤ X₀ := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hX₀_ge_X9 : X9 ≤ X₀ := le_max_right _ _
  have hX₀_ge16 : 16 ≤ X₀ := (le_max_left _ _).trans hX₀_ge_X1
  obtain ⟨C_small, hCsmall, hsmall⟩ := bilinearDisc_small_x_bound hX₀_ge16 hA hB₀ hc₂
  set C : ℝ := max C_small (C_tail + 16 * (C_disp * c₂ + 1))
  have hC_pos : 0 < C := lt_of_lt_of_le hCsmall (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro x N M Q₁ Q₂ hx hQ₁ hQ₂ hN hM hQQ_lo hQQ_hi hNM_lo hNM_hi hcond1 hN_lo hN_hi α β hα hβ hα_r hsw
  have hx_pos : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_gt1]
  by_cases hx_le : x ≤ X₀
  · have hQQ_x : Q₁ * Q₂ ≤ x :=
      hQQ_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (11 : ℝ) / 21 ≤ 1)).trans_eq (Real.rpow_one x))
    have hsm := hsmall a x N M Q₁ Q₂ α β hx hx_le (by linarith only [hQ₁]) (by linarith only [hQ₂])
      (by linarith only [hN]) hM hQQ_x hNM_hi hα hβ
    refine hsm.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx_pos.le) (Real.rpow_nonneg hlogx_pos.le _))
  push Not at hx_le

  have hx_10 : (10 : ℝ) ≤ x ^ (ε / 100) :=
    const_le_rpow_of_ge_z (by norm_num) (by positivity)
      (max_le (by linarith only [hx]) ((le_max_right _ _).trans (hX₀_ge_X1.trans hx_le.le)))
  have hx_16 : (16 : ℝ) ≤ x ^ ε := const_le_rpow_of_ge_z (by norm_num) hε (hX₀_ge_X2.trans hx_le.le)
  have hx_c2 : c₂ ≤ x ^ ε := const_le_rpow_of_ge_z hc₂ hε (hX₀_ge_X3.trans hx_le.le)
  have hx_y0 : y0Param x ≤ x ^ (ε / 10) := y0Param_le_rpow_z (by positivity) (hX₀_ge_X4.trans hx_le.le)
  have hx_a : 2 * (a.natAbs : ℝ) < c₁ * x := by
    have h1 : (2 * (a.natAbs : ℝ) + 1) / c₁ < x := lt_of_le_of_lt hX₀_ge_X5 hx_le
    have h2 : 2 * (a.natAbs : ℝ) + 1 < x * c₁ := (div_lt_iff₀ hc₁).mp h1
    linarith only [h2]
  have hx_R : (2 : ℝ) ≤ x ^ ((10 : ℝ) / 21) :=
    const_le_rpow_of_ge_z (by norm_num) (by norm_num) (hX₀_ge_X6.trans hx_le.le)
  have hlog_Cexp_le : (Real.log x) ^ C_exp ≤ (Real.log x) ^ E_exp := by
    rw [← Real.rpow_natCast (Real.log x) C_exp]
    exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by dsimp only [E_exp]; linarith)
  have hx_QN : 2 * (Real.log x) ^ C_exp ≤ x ^ (9 * ε / 10) := by
    have h1 := log_rpow_le_const_rpow_z hEexp_pos (by positivity : (0 : ℝ) < 9 * ε / 20) x hx1
    have h2 : C_qn ≤ x ^ (9 * ε / 20) := const_le_rpow_of_ge_z hCqn_pos (by positivity) (hX₀_ge_X7.trans hx_le.le)
    have h3 : 2 * (Real.log x) ^ C_exp ≤ C_qn * x ^ (9 * ε / 20) := by
      have hm := mul_le_mul_of_nonneg_left (hlog_Cexp_le.trans h1) (by norm_num : (0 : ℝ) ≤ 2)
      refine hm.trans_eq ?_; dsimp only [C_qn]; ring
    have h4 : C_qn * x ^ (9 * ε / 20) ≤ x ^ (9 * ε / 20) * x ^ (9 * ε / 20) :=
      mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx_pos.le _)
    have h5 : x ^ (9 * ε / 20) * x ^ (9 * ε / 20) = x ^ (9 * ε / 10) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
    exact h3.trans (h4.trans_eq h5)
  have hx_M : (Real.log x) ^ C_exp ≤ c₁ * x ^ (6 * ε) := by
    have h1 := log_rpow_le_const_rpow_z hEexp_pos (by positivity : (0 : ℝ) < 3 * ε) x hx1
    have h2 : C_m ≤ x ^ (3 * ε) := const_le_rpow_of_ge_z hCm_pos (by positivity) (hX₀_ge_X8.trans hx_le.le)
    have h3 : (1 / c₁) * (Real.log x) ^ C_exp ≤ C_m * x ^ (3 * ε) := by
      have hm := mul_le_mul_of_nonneg_left (hlog_Cexp_le.trans h1) (by positivity : (0 : ℝ) ≤ 1 / c₁)
      refine hm.trans_eq ?_; dsimp only [C_m]; ring
    have h4 : C_m * x ^ (3 * ε) ≤ x ^ (6 * ε) := by
      have hm := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx_pos.le (3 * ε))
      rw [← Real.rpow_add hx_pos] at hm
      exact hm.trans_eq (by congr 1; ring)
    have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) hc₁.le
    refine le_trans (le_of_eq ?_) h5
    field_simp [hc₁.ne']
  have hx_fin : C_disp * c₂ * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * (Real.log x) ^ (A + 2) *
      (Real.sqrt ((max 1 (C_l * 4 ^ (ε / 100))) ^ 2 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
          C_z2 * (a.natAbs : ℝ) ^ (1 + ε / 50) *
          (Real.sqrt (2 / c₁) + (2 / c₁) * (4096 * 2048 : ℝ) + (4 * Real.sqrt 2) / c₁)) +
       Real.sqrt ((max 1 (C_l * 4 ^ (ε / 100))) ^ 2 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
          C_z1 * (a.natAbs : ℝ) ^ (1 + ε / 50) *
          (Real.sqrt (2 / c₁) + 8 / c₁ + (16 * Real.sqrt 2) / c₁ + 4096 / c₁))) ≤ x ^ ε := by
    have h1 := log_rpow_le_const_rpow_z hEfin_pos (by positivity : (0 : ℝ) < ε / 2) x hx1
    have h2 : C_fin ≤ x ^ (ε / 2) := const_le_rpow_of_ge_z hCfin_pos (by positivity) (hX₀_ge_X9.trans hx_le.le)
    have hlog_comb : (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * (Real.log x) ^ (A + 2) = (Real.log x) ^ E_fin := by
      dsimp only [E_fin]
      rw [← Real.rpow_natCast (Real.log x) (2 ^ (2 * ⌈B₀⌉₊)), ← Real.rpow_add hlogx_pos]
      congr 1; push_cast; rfl
    have hlhs_eq : C_disp * c₂ * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * (Real.log x) ^ (A + 2) *
        (Real.sqrt ((max 1 (C_l * 4 ^ (ε / 100))) ^ 2 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
            C_z2 * (a.natAbs : ℝ) ^ (1 + ε / 50) *
            (Real.sqrt (2 / c₁) + (2 / c₁) * (4096 * 2048 : ℝ) + (4 * Real.sqrt 2) / c₁)) +
         Real.sqrt ((max 1 (C_l * 4 ^ (ε / 100))) ^ 2 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
            C_z1 * (a.natAbs : ℝ) ^ (1 + ε / 50) *
            (Real.sqrt (2 / c₁) + 8 / c₁ + (16 * Real.sqrt 2) / c₁ + 4096 / c₁))) =
        K_fin * (Real.log x) ^ E_fin := by
      rw [← hlog_comb]; dsimp only [K_fin]; ring
    rw [hlhs_eq]
    have h3 : K_fin * (Real.log x) ^ E_fin ≤ C_fin * x ^ (ε / 2) := by
      have hm := mul_le_mul_of_nonneg_left h1 hKfin_pos.le
      refine hm.trans_eq ?_; dsimp only [C_fin]; ring
    have h4 : C_fin * x ^ (ε / 2) ≤ x ^ (ε / 2) * x ^ (ε / 2) :=
      mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx_pos.le _)
    have h5 : x ^ (ε / 2) * x ^ (ε / 2) = x ^ ε := by rw [← Real.rpow_add hx_pos]; congr 1; ring
    exact h3.trans (h4.trans_eq h5)

  set Qset₁ := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  set Qset₂ := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
  have hsplit :
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, ‖bilinearDisc a (q₁ * q₂) M N α β‖) =
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
        if y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ)
        then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) +
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
        if (smoothPart (z0Param x) q₁ : ℝ) < y0Param x
        then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q₁ _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q₂ _
    by_cases hc : y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ)
    · rw [ite_eq_left hc, ite_eq_right (not_lt.mpr hc), add_zero]
    · rw [ite_eq_right hc, ite_eq_left (not_le.mp hc), zero_add]
  have htail_bd :
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
        if y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ)
        then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
      C_tail * x / (Real.log x) ^ A := by
    have hle_or :
        (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
          if y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ)
          then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
        ∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
          if y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ) ∨ y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ)
          then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0 := by
      refine Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => ?_
      by_cases hc : y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ)
      · rw [ite_eq_left hc, ite_eq_left (Or.inl hc)]
      · rw [ite_eq_right hc]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]
    have hQQ_10 : Q₁ * Q₂ ≤ x ^ (1 - (10 : ℝ) / 21) := by
      have heq : (1 : ℝ) - 10 / 21 = 11 / 21 := by norm_num
      rw [heq]; exact hQQ_hi
    exact hle_or.trans (htail x N M Q₁ Q₂ hx (by linarith only [hQ₁]) (by linarith only [hQ₂])
      (by linarith only [hN]) hM hNM_hi hQQ_10 α β hα hβ)

  set K_rng : Finset ℕ := Finset.range (⌊2 * Real.log x⌋₊ + 2)
  set B_set : Finset Bool := Finset.univ
  have hmain_cover := zhang_main_shell_cover (a := a) (M := M) (N := N) hx hQ₁ hQ₂ α β
  dsimp only at hmain_cover
  have hper_shell : ∀ k ∈ K_rng, ∀ bQ ∈ B_set, ∀ bR ∈ B_set,
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, zhangShellTerm a x M N Q₁ Q₂ α β k bQ bR q₁ q₂) ≤
        (C_disp * c₂ + 1) * x / (Real.log x) ^ (A + 2) := by
    intro k _ bQ _ bR _
    unfold zhangShellTerm; dsimp only
    by_cases hok : (1 : ℝ) / 2 ≤ zhangShellD k ∧ zhangShellD k < y0Param x ∧
        (1 : ℝ) / 2 ≤ zhangShellQ (zhangShellD k) Q₂ bQ ∧
        (1 : ℝ) / 2 ≤ zhangShellR Q₁ (zhangShellD k) bR
    · simp only [hok]
      obtain ⟨hD_ge, hD_y, hQ_ge, hR_ge⟩ := hok
      have hQ_lo : zhangShellD k * Q₂ ≤ zhangShellQ (zhangShellD k) Q₂ bQ := by
        cases bQ <;> simp only [zhangShellQ, Bool.false_eq_true, ↓reduceIte] <;> [exact le_rfl; nlinarith only [hD_ge, hQ₂]]
      have hQ_hi : zhangShellQ (zhangShellD k) Q₂ bQ ≤ 2 * zhangShellD k * Q₂ := by
        cases bQ <;> simp only [zhangShellQ, Bool.false_eq_true, ↓reduceIte] <;> [nlinarith only [hD_ge, hQ₂]; exact le_rfl]
      have hR_lo : Q₁ / (2 * zhangShellD k) ≤ zhangShellR Q₁ (zhangShellD k) bR := by
        cases bR <;> simp only [zhangShellR, Bool.false_eq_true, ↓reduceIte]
        · exact le_rfl
        · have hpos : 0 < zhangShellD k := by linarith only [hD_ge]
          rw [div_le_div_iff₀ (by positivity) hpos]; nlinarith only [hQ₁, hpos]
      have hR_hi : zhangShellR Q₁ (zhangShellD k) bR ≤ Q₁ / zhangShellD k := by
        cases bR <;> simp only [zhangShellR, Bool.false_eq_true, ↓reduceIte]
        · have hpos : 0 < zhangShellD k := by linarith only [hD_ge]
          rw [div_le_div_iff₀ (by positivity) hpos]; nlinarith only [hQ₁, hpos]
        · exact le_rfl
      exact zhang_single_shell ha hε hε_le hB₀ hc₁ hc₁₂ hCdisp hCz1 hCz2 hCl hCa hgd (hz1 a ha) (hz2 a ha)
        hτ_l hτ_a hx hQ₁ hQ₂ hN hM hQQ_lo hQQ_hi hNM_lo hNM_hi hcond1 hN_lo hN_hi
        hD_ge hD_y hQ_ge hQ_lo hQ_hi hR_ge hR_lo hR_hi
        hx_10 hx_16 hx_c2 hx_y0 hx_a hx_R hx_QN hx_M hx_fin hα hβ hα_r hsw
    · simp only [hok, ite_false, Finset.sum_const_zero]
      positivity
  have hmain_bd :
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
        if (smoothPart (z0Param x) q₁ : ℝ) < y0Param x
        then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
      16 * (C_disp * c₂ + 1) * x / (Real.log x) ^ A := by
    have hsum_le :
        (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
          if (smoothPart (z0Param x) q₁ : ℝ) < y0Param x
          then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
        ((K_rng.card : ℝ) * 4) * ((C_disp * c₂ + 1) * x / (Real.log x) ^ (A + 2)) := by
      refine hmain_cover.trans ?_
      have h1 := Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun bQ hbQ => Finset.sum_le_sum fun bR hbR =>
        hper_shell k hk bQ hbQ bR hbR
      refine h1.trans_eq ?_
      simp only [Finset.sum_const, nsmul_eq_mul, B_set, Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat]
      ring
    have hKcard : (K_rng.card : ℝ) ≤ 4 * Real.log x := by
      dsimp only [K_rng]
      rw [Finset.card_range, Nat.cast_add, Nat.cast_ofNat]
      have hfl : (⌊2 * Real.log x⌋₊ : ℝ) ≤ 2 * Real.log x := Nat.floor_le (by positivity)
      linarith only [hfl, hlogx_gt1]
    have hcnt : (K_rng.card : ℝ) * 4 ≤ 16 * Real.log x := by linarith only [hKcard]
    have hlog_div : Real.log x / (Real.log x) ^ (A + 2) ≤ 1 / (Real.log x) ^ A := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _) (Real.rpow_pos_of_pos hlogx_pos _), one_mul]
      rw [show Real.log x * (Real.log x) ^ A = (Real.log x) ^ (1 : ℝ) * (Real.log x) ^ A by rw [Real.rpow_one],
        ← Real.rpow_add hlogx_pos]
      exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by linarith)
    refine hsum_le.trans ?_
    have hm1 := mul_le_mul_of_nonneg_right hcnt (show (0 : ℝ) ≤ (C_disp * c₂ + 1) * x / (Real.log x) ^ (A + 2) by positivity)
    refine hm1.trans ?_
    have hre : 16 * Real.log x * ((C_disp * c₂ + 1) * x / (Real.log x) ^ (A + 2)) =
        (16 * (C_disp * c₂ + 1) * x) * (Real.log x / (Real.log x) ^ (A + 2)) := by ring
    rw [hre]
    exact (mul_le_mul_of_nonneg_left hlog_div (by positivity)).trans_eq (by ring)
  rw [hsplit]
  have htot := add_le_add htail_bd hmain_bd
  have hC_ge : C_tail + 16 * (C_disp * c₂ + 1) ≤ C := le_max_right _ _
  have hsum_eq : C_tail * x / (Real.log x) ^ A + 16 * (C_disp * c₂ + 1) * x / (Real.log x) ^ A =
      (C_tail + 16 * (C_disp * c₂ + 1)) * x / (Real.log x) ^ A := by ring
  exact htot.trans (hsum_eq.trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC_ge hx_pos.le) (Real.rpow_nonneg hlogx_pos.le _)))

end PropZhang

end Conjectures.Goldbach.Maynard11over21
