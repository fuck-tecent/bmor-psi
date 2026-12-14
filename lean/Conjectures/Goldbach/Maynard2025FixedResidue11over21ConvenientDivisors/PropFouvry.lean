import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropFouvryExp

open scoped BigOperators Classical
open Real

namespace Conjectures.Goldbach.Maynard11over21

section PropFouvry




















private lemma log_le_rpow_div_f {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith only [h1]

private lemma log_rpow_le_const_rpow_f {E α : ℝ} (hE : 0 < E) (hα : 0 < α) :
    ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ E ≤ (E / α) ^ E * x ^ α := by
  intro x hx
  have hx_pos : 0 < x := by linarith only [hx]
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ (E / α) * x ^ (α / E) := by
    have h0 := log_le_rpow_div_f hx_pos (div_pos hα hE)
    exact h0.trans_eq (by field_simp [hα.ne', hE.ne'])
  calc (Real.log x) ^ E
      ≤ ((E / α) * x ^ (α / E)) ^ E := Real.rpow_le_rpow hlog_nn h1 hE.le
    _ = (E / α) ^ E * (x ^ (α / E)) ^ E := Real.mul_rpow (by positivity) (Real.rpow_nonneg hx_pos.le _)
    _ = (E / α) ^ E * x ^ α := by rw [← Real.rpow_mul hx_pos.le, div_mul_cancel₀ _ hE.ne']

private lemma y0Param_le_rpow_f {x η : ℝ} (hη : 0 < η)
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

private lemma const_le_rpow_of_ge_f {C η x : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hx : max 1 (C ^ (1 / η)) ≤ x) :
    C ≤ x ^ η := by
  have h1 : C ^ (1 / η) ≤ x := (le_max_right _ _).trans hx
  have h2 : (C ^ (1 / η)) ^ η ≤ x ^ η := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) h1 hη.le
  rw [← Real.rpow_mul hC.le, one_div_mul_cancel hη.ne', Real.rpow_one] at h2
  exact h2

private lemma dispersionE1_eq_zero_of_H1_eq_zero
    (a : ℤ) (Q R M N : ℝ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) :
    dispersionE1 a Q R M N 0 lam α = 0 := by
  unfold dispersionE1
  have hempty : (Finset.Icc (-(0 : ℤ)) (0 : ℤ)).erase 0 = ∅ := by
    ext h; simp only [Finset.mem_erase, Finset.mem_Icc, neg_zero, Finset.notMem_empty, iff_false]
    omega
  simp only [Nat.cast_zero, hempty, Finset.sum_empty, mul_zero, Finset.sum_const_zero]

private lemma dispersionE2_eq_zero_of_H2_eq_zero
    (a : ℤ) (Q R M N Δ : ℝ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) :
    dispersionE2 a Q R M N Δ 0 lam α = 0 := by
  unfold dispersionE2
  have hempty : (Finset.Icc (-(0 : ℤ)) (0 : ℤ)).erase 0 = ∅ := by
    ext h; simp only [Finset.mem_erase, Finset.mem_Icc, neg_zero, Finset.notMem_empty, iff_false]
    omega
  simp only [Nat.cast_zero, hempty, Finset.sum_empty, mul_zero, Finset.sum_const_zero]

private lemma dispersionE2_scale_f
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



private noncomputable def fouvryShellD (k : ℕ) : ℝ := (2 : ℝ) ^ k / 2
private noncomputable def fouvryShellQ (D Q₁ : ℝ) (b : Bool) : ℝ := if b then 2 * D * Q₁ else D * Q₁
private noncomputable def fouvryShellR (Q₂ D : ℝ) (b : Bool) : ℝ := if b then Q₂ / D else Q₂ / (2 * D)

private lemma mem_dyadicIoc_iff_real_f {X : ℝ} (hX : 0 ≤ X) {n : ℕ} :
    n ∈ dyadicIoc X ↔ X < (n : ℝ) ∧ (n : ℝ) ≤ 2 * X := by
  unfold dyadicIoc
  rw [Finset.mem_Ioc, Nat.floor_lt hX, Nat.le_floor_iff (by linarith only [hX])]

private lemma dyadic_smooth_cover_f {x : ℝ} (hx : 16 ≤ x) {d : ℕ} (hd : 1 ≤ d) (hdy : (d : ℝ) < y0Param x) :
    ∃ k ∈ Finset.range (⌊2 * Real.log x⌋₊ + 2),
      d ∈ dyadicIoc (fouvryShellD k) ∧ fouvryShellD k < y0Param x ∧ (1 : ℝ) / 2 ≤ fouvryShellD k := by
  have hd_pos : 0 < d := hd
  set k : ℕ := Nat.log 2 d
  have h2k_le : (2 : ℝ) ^ k ≤ (d : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hd_lt : (d : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) d
  set k' : ℕ := if d = 2 ^ k then k else k + 1
  have hk'_le : k' ≤ k + 1 := by dsimp only [k']; split_ifs <;> omega
  have hD_lo : (1 : ℝ) / 2 ≤ fouvryShellD k' := by
    unfold fouvryShellD
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k' := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    linarith only [h1]
  have hD_lt_d : fouvryShellD k' < (d : ℝ) := by
    dsimp only [k', fouvryShellD]
    split_ifs with heq
    · linarith only [h2k_le, show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
    · have hgt : 2 ^ k < d := lt_of_le_of_ne (Nat.pow_log_le_self 2 (by omega)) (Ne.symm heq)
      have hgtR : (2 : ℝ) ^ k < (d : ℝ) := by exact_mod_cast hgt
      rw [pow_succ]; linarith only [hgtR]
  have hd_le_2D : (d : ℝ) ≤ 2 * fouvryShellD k' := by
    dsimp only [k', fouvryShellD]
    split_ifs with heq
    · have heqR : (d : ℝ) = (2 : ℝ) ^ k := by exact_mod_cast heq
      linarith only [heqR]
    · linarith only [hd_lt]
  have hmem_dy : d ∈ dyadicIoc (fouvryShellD k') :=
    (mem_dyadicIoc_iff_real_f (by linarith only [hD_lo])).mpr ⟨hD_lt_d, hd_le_2D⟩
  have hD_lt_y : fouvryShellD k' < y0Param x := hD_lt_d.trans hdy
  have hk_lt : k' < ⌊2 * Real.log x⌋₊ + 2 := by
    have hy0_le_x : y0Param x ≤ x := by
      unfold y0Param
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
          nlinarith only [h272, he1, h072, Real.exp_pos 1, Real.exp_pos (72 / 100 : ℝ)]
        exact (Real.exp_lt_exp.mpr he1).trans hexp272
      have h16_log : Real.exp 1 < Real.log 16 := by simpa using Real.log_lt_log (Real.exp_pos _) h16
      have he_lt_logx : Real.exp 1 < Real.log x := h16_log.trans_le (Real.log_le_log (by norm_num) hx)
      have h1_lt : 1 < Real.log (Real.log x) := by simpa using Real.log_lt_log (Real.exp_pos 1) he_lt_logx
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hx])
        (div_le_one_of_le₀ h1_lt.le (by linarith only [h1_lt]))).trans_eq (Real.rpow_one x)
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

private lemma binary_prod_cover_f {A B : ℝ} {a b : ℕ} (hA : (1 : ℝ) / 2 ≤ A) (hB : (1 : ℝ) / 2 ≤ B)
    (ha : a ∈ dyadicIoc A) (hb : b ∈ dyadicIoc B) :
    ∃ s : Bool, (1 : ℝ) / 2 ≤ fouvryShellQ A B s ∧ a * b ∈ dyadicIoc (fouvryShellQ A B s) := by
  have hA_pos : 0 < A := by linarith only [hA]
  have hB_pos : 0 < B := by linarith only [hB]
  obtain ⟨ha_gt, ha_le⟩ := (mem_dyadicIoc_iff_real_f hA_pos.le).mp ha
  obtain ⟨hb_gt, hb_le⟩ := (mem_dyadicIoc_iff_real_f hB_pos.le).mp hb
  have hab_gt : A * B < ((a * b : ℕ) : ℝ) := by push_cast; exact mul_lt_mul'' ha_gt hb_gt hA_pos.le hB_pos.le
  have hab_le : ((a * b : ℕ) : ℝ) ≤ 4 * A * B := by
    push_cast; linarith only [mul_le_mul ha_le hb_le (Nat.cast_nonneg _) (by positivity)]
  by_cases hmid : ((a * b : ℕ) : ℝ) ≤ 2 * A * B
  · refine ⟨false, ?_, ?_⟩
    · simp only [fouvryShellQ, Bool.false_eq_true, ↓reduceIte]
      by_cases hAB : (1 : ℝ) / 2 ≤ A * B
      · exact hAB
      · exfalso
        have hab1 : (1 : ℝ) ≤ ((a * b : ℕ) : ℝ) := by
          have ha1 : 1 ≤ a := by have := (Finset.mem_Ioc.mp ha).1; omega
          have hb1 : 1 ≤ b := by have := (Finset.mem_Ioc.mp hb).1; omega
          exact_mod_cast Nat.mul_pos ha1 hb1
        linarith only [hmid, hAB, hab1]
    · simp only [fouvryShellQ, Bool.false_eq_true, ↓reduceIte]
      exact (mem_dyadicIoc_iff_real_f (by positivity)).mpr ⟨hab_gt, by linarith only [hmid]⟩
  · push Not at hmid
    refine ⟨true, ?_, ?_⟩
    · simp only [fouvryShellQ, ↓reduceIte]; nlinarith only [hA, hB]
    · simp only [fouvryShellQ, ↓reduceIte]
      exact (mem_dyadicIoc_iff_real_f (by positivity)).mpr ⟨hmid, by linarith only [hab_le]⟩

private lemma binary_quot_cover_f {Q D : ℝ} {q d r : ℕ} (hQ : (1 : ℝ) / 2 ≤ Q) (hD : (1 : ℝ) / 2 ≤ D)
    (hq : q ∈ dyadicIoc Q) (hd : d ∈ dyadicIoc D) (hdr : d * r = q) :
    ∃ s : Bool, (1 : ℝ) / 2 ≤ fouvryShellR Q D s ∧ r ∈ dyadicIoc (fouvryShellR Q D s) := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hD_pos : 0 < D := by linarith only [hD]
  obtain ⟨hq_gt, hq_le⟩ := (mem_dyadicIoc_iff_real_f hQ_pos.le).mp hq
  obtain ⟨hd_gt, hd_le⟩ := (mem_dyadicIoc_iff_real_f hD_pos.le).mp hd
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
    · simp only [fouvryShellR, Bool.false_eq_true, ↓reduceIte]
      have h1 : 1 ≤ Q / D := hr1.trans hmid
      linarith only [h1, show Q / (2 * D) = (Q / D) / 2 by ring]
    · simp only [fouvryShellR, Bool.false_eq_true, ↓reduceIte]
      exact (mem_dyadicIoc_iff_real_f (by positivity)).mpr ⟨hr_gt, by linarith only [hmid, show 2 * (Q / (2 * D)) = Q / D by ring]⟩
  · push Not at hmid
    refine ⟨true, ?_, ?_⟩
    · simp only [fouvryShellR, ↓reduceIte]
      by_contra hlt; push Not at hlt
      have hle1 : 2 * (Q / D) < 1 := by linarith only [hlt]
      linarith only [hr1, hr_le, hle1]
    · simp only [fouvryShellR, ↓reduceIte]
      exact (mem_dyadicIoc_iff_real_f (by positivity)).mpr ⟨hmid, hr_le⟩

private noncomputable def sgnCF (z : ℂ) : ℂ :=
  if z = 0 then 0 else starRingEnd ℂ z / (‖z‖ : ℂ)

private lemma norm_sgnCF_le_one (z : ℂ) : ‖sgnCF z‖ ≤ 1 := by
  unfold sgnCF
  by_cases hz : z = 0
  · rw [ite_eq_left hz, norm_zero]; exact zero_le_one
  · rw [ite_eq_right hz, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

private lemma sgnCF_mul_self (z : ℂ) : sgnCF z * z = (‖z‖ : ℂ) := by
  unfold sgnCF
  by_cases hz : z = 0
  · rw [ite_eq_left hz, hz, mul_zero, norm_zero, Complex.ofReal_zero]
  · rw [ite_eq_right hz]
    have hnz : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq]
    exact mul_div_cancel_right₀ _ hnz

private noncomputable def fouvryShellLam (a : ℤ) (x M N Q₁ Q₂ D : ℝ) (α β : ℕ → ℂ) (q r : ℕ) : ℂ :=
  ∑ d ∈ dyadicIoc D,
    if d ∣ q ∧
       q / d ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs) ∧
       d * r ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs) ∧
       smoothPart (z0Param x) (d * r) = d ∧
       IsRoughGt (z0Param x) r ∧
       (d : ℝ) < y0Param x
    then sgnCF (bilinearDisc a ((q / d) * (d * r)) M N α β) else 0

private lemma fouvryShellLam_norm_le_divisors (a : ℤ) (x M N Q₁ Q₂ D : ℝ) (α β : ℕ → ℂ)
    {q r : ℕ} (hq : 1 ≤ q) :
    ‖fouvryShellLam a x M N Q₁ Q₂ D α β q r‖ ≤ (q.divisors.card : ℝ) := by
  unfold fouvryShellLam
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ d ∈ dyadicIoc D,
      ‖if d ∣ q ∧
          q / d ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs) ∧
          d * r ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs) ∧
          smoothPart (z0Param x) (d * r) = d ∧
          IsRoughGt (z0Param x) r ∧
          (d : ℝ) < y0Param x
       then sgnCF (bilinearDisc a ((q / d) * (d * r)) M N α β) else 0‖ ≤
      if d ∈ q.divisors then (1 : ℝ) else 0 := by
    intro d _
    by_cases hc : d ∣ q ∧
        q / d ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs) ∧
        d * r ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs) ∧
        smoothPart (z0Param x) (d * r) = d ∧
        IsRoughGt (z0Param x) r ∧
        (d : ℝ) < y0Param x
    · rw [ite_eq_left hc, ite_eq_left (Nat.mem_divisors.mpr ⟨hc.1, by omega⟩)]
      exact norm_sgnCF_le_one _
    · rw [ite_eq_right hc, norm_zero]
      split_ifs <;> norm_num
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast Finset.card_le_card (fun d hd => (Finset.mem_filter.mp hd).2)

private lemma fouvryShellLam_divisorBounded {a : ℤ} {x M N Q₁ Q₂ D B₀ : ℝ} (hB₀ : 1 ≤ B₀) (α β : ℕ → ℂ) :
    ∀ q r : ℕ, 1 ≤ q → 1 ≤ r →
      ‖fouvryShellLam a x M N Q₁ Q₂ D α β q r‖ ≤ (((q * r).divisors.card : ℝ) ^ B₀) := by
  intro q r hq hr
  refine (fouvryShellLam_norm_le_divisors a x M N Q₁ Q₂ D α β hq).trans ?_
  have hdvd : q.divisors.card ≤ (q * r).divisors.card :=
    Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.mul_pos hq hr).ne' (dvd_mul_right q r))
  have hqr1 : (1 : ℝ) ≤ ((q * r).divisors.card : ℝ) := by
    exact_mod_cast divisors_card_pos_of_pos (Nat.mul_pos hq hr)
  have h1 : (q.divisors.card : ℝ) ≤ ((q * r).divisors.card : ℝ) := by exact_mod_cast hdvd
  have h2 : ((q * r).divisors.card : ℝ) ≤ ((q * r).divisors.card : ℝ) ^ B₀ := by
    conv_lhs => rw [← Real.rpow_one ((q * r).divisors.card : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hqr1 hB₀
  exact h1.trans h2

private lemma fouvryShellLam_roughSupported (a : ℤ) (x M N Q₁ Q₂ D : ℝ) (α β : ℕ → ℂ) :
    LamRoughSupported (z0Param x) (fouvryShellLam a x M N Q₁ Q₂ D α β) := by
  intro q r hne
  by_contra hnr
  apply hne
  unfold fouvryShellLam
  apply Finset.sum_eq_zero; intro d _
  exact ite_eq_right (fun hc => hnr hc.2.2.2.2.1)

private lemma fouvryShellLam_uniform_bound {a : ℤ} {x M N Q₁ Q₂ D Q C_l ε : ℝ}
    (hx : 16 ≤ x) (hε : 0 < ε) (hCl : 0 < C_l)
    (hD : (1 : ℝ) / 2 ≤ D) (hQ₁ : (1 : ℝ) / 2 ≤ Q₁) (hQ_lo : D * Q₁ ≤ Q) (hQx : Q ≤ x)
    (hτ_l : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_l * (n : ℝ) ^ (ε / 100))
    (α β : ℕ → ℂ) :
    ∀ q r : ℕ, 1 ≤ q → 1 ≤ r →
      ‖fouvryShellLam a x M N Q₁ Q₂ D α β q r‖ ≤ max 1 (C_l * 4 ^ (ε / 100)) * x ^ (ε / 100) := by
  intro q r hq _
  by_cases hz : fouvryShellLam a x M N Q₁ Q₂ D α β q r = 0
  · rw [hz, norm_zero]; positivity
  have hex : ∃ d ∈ dyadicIoc D, d ∣ q ∧ q / d ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs) := by
    by_contra hall
    push Not at hall
    apply hz
    unfold fouvryShellLam
    apply Finset.sum_eq_zero; intro d hd
    exact ite_eq_right (fun hc => hall d hd hc.1 hc.2.1)
  obtain ⟨d, hd_dy, hd_dvd, hq1_mem⟩ := hex
  have hd_le : (d : ℝ) ≤ 2 * D := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd_dy).2).trans (Nat.floor_le (by positivity))
  have hq1_le : ((q / d : ℕ) : ℝ) ≤ 2 * Q₁ :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1_mem).1).2).trans (Nat.floor_le (by positivity))
  have hq_le : (q : ℝ) ≤ 4 * x := by
    have hq_eq : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hd_dvd).symm
    rw [hq_eq]
    have h1 := mul_le_mul hd_le hq1_le (Nat.cast_nonneg _) (by positivity)
    linarith only [h1, hQ_lo, hQx]
  refine (fouvryShellLam_norm_le_divisors a x M N Q₁ Q₂ D α β hq).trans ?_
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

private lemma fouvryShell_sum_identity
    (a : ℤ) (x M N Q₁ Q₂ D Q R : ℝ) (α β : ℕ → ℂ) :
    ((∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          if smoothPart (z0Param x) q₂ ∈ dyadicIoc D ∧
             smoothPart (z0Param x) q₂ * q₁ ∈ dyadicIoc Q ∧
             roughPart (z0Param x) q₂ ∈ dyadicIoc R ∧
             (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
          then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0 : ℝ) : ℂ) =
      ∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
          fouvryShellLam a x M N Q₁ Q₂ D α β q r * (1 : ℂ) *
            ∑ m ∈ dyadicIoc M, β m * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n) := by
  set Qset₁ := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  set Qset₂ := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
  set Qset := (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)
  set Rset := (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs)
  have hRHS_expand :
      (∑ q ∈ Qset, ∑ r ∈ Rset,
          fouvryShellLam a x M N Q₁ Q₂ D α β q r * (1 : ℂ) *
            ∑ m ∈ dyadicIoc M, β m * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)) =
      ∑ q ∈ Qset, ∑ r ∈ Rset, ∑ d ∈ dyadicIoc D,
        if d ∣ q ∧ q / d ∈ Qset₁ ∧ d * r ∈ Qset₂ ∧
           smoothPart (z0Param x) (d * r) = d ∧ IsRoughGt (z0Param x) r ∧ (d : ℝ) < y0Param x
        then (‖bilinearDisc a ((q / d) * (d * r)) M N α β‖ : ℂ) else 0 := by
    apply Finset.sum_congr rfl; intro q _
    apply Finset.sum_congr rfl; intro r _
    unfold fouvryShellLam
    rw [mul_one, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro d _
    by_cases hc : d ∣ q ∧ q / d ∈ Qset₁ ∧ d * r ∈ Qset₂ ∧
        smoothPart (z0Param x) (d * r) = d ∧ IsRoughGt (z0Param x) r ∧ (d : ℝ) < y0Param x
    · rw [ite_eq_left hc, ite_eq_left hc]
      have hqr : q * r = (q / d) * (d * r) := by
        have hdq := Nat.mul_div_cancel' hc.1
        calc q * r = (d * (q / d)) * r := by rw [hdq]
          _ = (q / d) * (d * r) := by ring
      rw [hqr]
      have hbil : (∑ m ∈ dyadicIoc M, β m * ∑ n ∈ dyadicIoc N, α n * apWeightC a ((q / d) * (d * r)) (m * n)) =
          bilinearDisc a ((q / d) * (d * r)) M N α β := by
        unfold bilinearDisc
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring
      rw [hbil]
      exact sgnCF_mul_self (bilinearDisc a ((q / d) * (d * r)) M N α β)
    · rw [ite_eq_right hc, ite_eq_right hc, zero_mul]
  rw [hRHS_expand]
  set Lset := (Qset₁ ×ˢ Qset₂).filter (fun p =>
    smoothPart (z0Param x) p.2 ∈ dyadicIoc D ∧
    smoothPart (z0Param x) p.2 * p.1 ∈ dyadicIoc Q ∧
    roughPart (z0Param x) p.2 ∈ dyadicIoc R ∧
    (smoothPart (z0Param x) p.2 : ℝ) < y0Param x)
  set Tset := ((Qset ×ˢ Rset) ×ˢ dyadicIoc D).filter (fun t =>
    t.2 ∣ t.1.1 ∧ t.1.1 / t.2 ∈ Qset₁ ∧ t.2 * t.1.2 ∈ Qset₂ ∧
    smoothPart (z0Param x) (t.2 * t.1.2) = t.2 ∧ IsRoughGt (z0Param x) t.1.2 ∧ (t.2 : ℝ) < y0Param x)
  have hLHS_eq :
      ((∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
          if smoothPart (z0Param x) q₂ ∈ dyadicIoc D ∧
             smoothPart (z0Param x) q₂ * q₁ ∈ dyadicIoc Q ∧
             roughPart (z0Param x) q₂ ∈ dyadicIoc R ∧
             (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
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
        if d ∣ q ∧ q / d ∈ Qset₁ ∧ d * r ∈ Qset₂ ∧
           smoothPart (z0Param x) (d * r) = d ∧ IsRoughGt (z0Param x) r ∧ (d : ℝ) < y0Param x
        then (‖bilinearDisc a ((q / d) * (d * r)) M N α β‖ : ℂ) else 0) =
      ∑ t ∈ Tset, (‖bilinearDisc a ((t.1.1 / t.2) * (t.2 * t.1.2)) M N α β‖ : ℂ) := by
    dsimp only [Tset]
    conv_rhs => rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
  rw [hLHS_eq, hRHS_eq]
  refine Finset.sum_bij
    (fun p _ => ((smoothPart (z0Param x) p.2 * p.1, roughPart (z0Param x) p.2), smoothPart (z0Param x) p.2))
    ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hmem, hd_dy, hq_dy, hr_dy, hd_y⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq₁, hq₂⟩ := Finset.mem_product.mp hmem
    have hq₂_pos : 1 ≤ p.2 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1).1; omega
    have hq₁_cop : Nat.Coprime p.1 a.natAbs := (Finset.mem_filter.mp hq₁).2
    have hq₂_cop : Nat.Coprime p.2 a.natAbs := (Finset.mem_filter.mp hq₂).2
    have hmul : smoothPart (z0Param x) p.2 * roughPart (z0Param x) p.2 = p.2 :=
      smoothPart_mul_roughPart (z0Param x) (by omega)
    have hsm_pos : 1 ≤ smoothPart (z0Param x) p.2 := smoothPart_pos (z0Param x) (by omega)
    have hsm_cop : Nat.Coprime (smoothPart (z0Param x) p.2) a.natAbs :=
      hq₂_cop.coprime_dvd_left ⟨roughPart (z0Param x) p.2, hmul.symm⟩
    have hrg_cop : Nat.Coprime (roughPart (z0Param x) p.2) a.natAbs :=
      hq₂_cop.coprime_dvd_left ⟨smoothPart (z0Param x) p.2, by rw [mul_comm]; exact hmul.symm⟩
    have hq_mem : smoothPart (z0Param x) p.2 * p.1 ∈ Qset :=
      Finset.mem_filter.mpr ⟨hq_dy, hsm_cop.mul_left hq₁_cop⟩
    have hr_mem : roughPart (z0Param x) p.2 ∈ Rset := Finset.mem_filter.mpr ⟨hr_dy, hrg_cop⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hq_mem, hr_mem⟩, hd_dy⟩, ?_⟩
    refine ⟨dvd_mul_right _ _, by rw [Nat.mul_div_cancel_left _ hsm_pos]; exact hq₁,
      by rw [hmul]; exact hq₂,
      by rw [hmul], roughPart_isRoughGt (z0Param x) (by omega), hd_y⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨⟨hq_eq, hr_eq⟩, hd_eq⟩ := heq
    have hp₁_pos : 1 ≤ p₁.2 := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2).1).1; omega
    have hp₂_pos : 1 ≤ p₂.2 := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2).1).1; omega
    have h2 : p₁.2 = p₂.2 := by
      rw [← smoothPart_mul_roughPart (z0Param x) (by omega : p₁.2 ≠ 0),
        ← smoothPart_mul_roughPart (z0Param x) (by omega : p₂.2 ≠ 0), hd_eq, hr_eq]
    have hsm_pos : 0 < smoothPart (z0Param x) p₁.2 := smoothPart_pos (z0Param x) (by omega)
    have h1 : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_left hsm_pos (hq_eq.trans (by rw [hd_eq]))
    exact Prod.ext h1 h2
  · intro t ht
    obtain ⟨hmem, hd_dvd, hq₁, hq₂, hsm_eq, _, hd_y⟩ := Finset.mem_filter.mp ht
    obtain ⟨hqr, hd_dy⟩ := Finset.mem_product.mp hmem
    obtain ⟨hq, hr⟩ := Finset.mem_product.mp hqr
    have hd_pos : 1 ≤ t.2 := by have := (Finset.mem_Ioc.mp hd_dy).1; omega
    have hq₂_pos : 1 ≤ t.2 * t.1.2 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1).1; omega
    have hrg_eq : roughPart (z0Param x) (t.2 * t.1.2) = t.1.2 := by
      have hmul := smoothPart_mul_roughPart (z0Param x) (by omega : t.2 * t.1.2 ≠ 0)
      rw [hsm_eq] at hmul
      exact Nat.eq_of_mul_eq_mul_left hd_pos hmul
    have hdq : t.2 * (t.1.1 / t.2) = t.1.1 := Nat.mul_div_cancel' hd_dvd
    refine ⟨(t.1.1 / t.2, t.2 * t.1.2), ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hq₁, hq₂⟩, ?_⟩
      rw [hsm_eq, hrg_eq, hdq]
      exact ⟨hd_dy, (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hr).1, hd_y⟩
    · refine Prod.ext (Prod.ext ?_ hrg_eq) hsm_eq
      rw [hsm_eq, hdq]
  · intro p hp
    have hp_pos : 1 ≤ p.2 := by
      have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2).1).1; omega
    have hsm_pos : 1 ≤ smoothPart (z0Param x) p.2 := smoothPart_pos (z0Param x) (by omega)
    rw [Nat.mul_div_cancel_left _ hsm_pos, smoothPart_mul_roughPart (z0Param x) (by omega)]



private lemma fouvry_shell_param_bounds
    {ε x N Q₁ Q₂ D Q R : ℝ}
    (hε : 0 < ε) (hx : 16 ≤ x)
    (hQ₁ : (1 : ℝ) / 2 ≤ Q₁) (hQ₂ : 1 ≤ Q₂) (hN : 3 ≤ N)
    (hQQ_hi : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21))
    (h1 : N ^ 6 * Q₁ ^ 3 * Q₂ ^ 2 < x ^ (2 - 15 * ε))
    (h2 : N ^ 3 * Q₁ ^ 3 * Q₂ ^ 3 < x ^ (2 - 15 * ε))
    (h3 : N ^ 3 * Q₁ ^ 3 * Q₂ ^ 4 < x ^ ((5 : ℝ) / 2 - 15 * ε))
    (h4 : Q₁ * Q₂ < x ^ ((1 : ℝ) / 2 - 2 * ε) * N ^ ((1 : ℝ) / 2))
    (hD : (1 : ℝ) / 2 ≤ D) (hD_y : D < y0Param x) (hx_y0 : y0Param x ≤ x ^ (ε / 100))
    (hQ : (1 : ℝ) / 2 ≤ Q) (hQ_hi : Q ≤ 2 * D * Q₁)
    (hR : (1 : ℝ) / 2 ≤ R) (hR_hi : R ≤ Q₂ / D) :
    N ≤ 2 * x ^ ((1 : ℝ) / 3) ∧
    Q₁ * Q₂ * N ≤ x ^ ((2 : ℝ) / 3 - 5 * ε) ∧
    Q * R ≤ 2 * Q₁ * Q₂ ∧
    Q ^ 3 * R ^ 2 * N ^ 6 ≤ 8 * x ^ (2 - 15 * ε + ε / 100) ∧
    Q ^ 3 * R ^ 3 * N ^ 3 ≤ 8 * x ^ (2 - 15 * ε) ∧
    Q ^ 3 * R ^ 4 * N ^ 3 ≤ 16 * x ^ ((5 : ℝ) / 2 - 15 * ε) ∧
    Q ^ 3 * R ^ 4 * N ^ 6 ≤ 32 * x ^ (3 - 20 * ε) ∧
    (Q * R) ^ 2 / (x * N) ≤ 4 * x ^ (-(4 * ε)) ∧
    R ^ 2 * N ^ 4 ≤ 32 * x ^ 2 ∧
    R ≤ 4 * x ^ ((11 : ℝ) / 21) := by
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hx0 : 0 < x := by linarith only [hx]
  have hQ₁_pos : 0 < Q₁ := by linarith only [hQ₁]
  have hQ₂_pos : 0 < Q₂ := zero_lt_one.trans_le hQ₂
  have hN_pos : 0 < N := by linarith only [hN]
  have hD_pos : 0 < D := by linarith only [hD]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hR_pos : 0 < R := by linarith only [hR]
  have hQ1_3 : (1 : ℝ) / 8 ≤ Q₁ ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hQ₁ 3
    linarith only [this, show ((1 : ℝ) / 2) ^ 3 = 1 / 8 by norm_num]
  have hQ2_2 : (1 : ℝ) ≤ Q₂ ^ 2 := one_le_pow₀ hQ₂
  have hN_ub : N ≤ 2 * x ^ ((1 : ℝ) / 3) := by
    have h6 : N ^ 6 ≤ (2 * x ^ ((1 : ℝ) / 3)) ^ 6 := by
      have hprod : N ^ 6 * ((1 : ℝ) / 8) ≤ N ^ 6 * Q₁ ^ 3 * Q₂ ^ 2 := by
        have h1' : (1 : ℝ) / 8 ≤ Q₁ ^ 3 * Q₂ ^ 2 := by nlinarith only [hQ1_3, hQ2_2]
        have h2' := mul_le_mul_of_nonneg_left h1' (pow_nonneg hN_pos.le 6)
        linarith only [h2']
      have hx2 : x ^ (2 - 15 * ε) ≤ x ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast x 2]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hε])
      have hN6_le : N ^ 6 ≤ 8 * x ^ (2 : ℕ) := by linarith only [hprod, h1, hx2]
      have hrhs : (2 * x ^ ((1 : ℝ) / 3)) ^ 6 = 64 * x ^ (2 : ℕ) := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 3)) 6, ← Real.rpow_mul hx0.le]
        have he : ((1 : ℝ) / 3) * ((6 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by push_cast; norm_num
        rw [he, Real.rpow_natCast]; norm_num
      rw [hrhs]; linarith only [hN6_le, sq_nonneg x]
    exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (by positivity) h6
  have hQ12N : Q₁ * Q₂ * N ≤ x ^ ((2 : ℝ) / 3 - 5 * ε) := by
    have h3p : (Q₁ * Q₂ * N) ^ 3 ≤ (x ^ ((2 : ℝ) / 3 - 5 * ε)) ^ 3 := by
      rw [← Real.rpow_natCast (x ^ ((2 : ℝ) / 3 - 5 * ε)) 3, ← Real.rpow_mul hx0.le]
      have he : ((2 : ℝ) / 3 - 5 * ε) * ((3 : ℕ) : ℝ) = 2 - 15 * ε := by push_cast; ring
      rw [he]
      have hid : (Q₁ * Q₂ * N) ^ 3 = N ^ 3 * Q₁ ^ 3 * Q₂ ^ 3 := by ring
      rw [hid]; exact h2.le
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) h3p
  have hQR_ub : Q * R ≤ 2 * Q₁ * Q₂ := by
    have h0 := mul_le_mul hQ_hi hR_hi hR_pos.le (by positivity)
    exact h0.trans_eq (by field_simp [hD_pos.ne'])
  have hQ3 : Q ^ 3 ≤ 8 * D ^ 3 * Q₁ ^ 3 := by
    have := pow_le_pow_left₀ hQ_pos.le hQ_hi 3
    linarith only [this, show (2 * D * Q₁) ^ 3 = 8 * D ^ 3 * Q₁ ^ 3 by ring]
  have hR2 : R ^ 2 ≤ Q₂ ^ 2 / D ^ 2 := by
    have := pow_le_pow_left₀ hR_pos.le hR_hi 2; rwa [div_pow] at this
  have hR3 : R ^ 3 ≤ Q₂ ^ 3 / D ^ 3 := by
    have := pow_le_pow_left₀ hR_pos.le hR_hi 3; rwa [div_pow] at this
  have hR4 : R ^ 4 ≤ Q₂ ^ 4 / D ^ 4 := by
    have := pow_le_pow_left₀ hR_pos.le hR_hi 4; rwa [div_pow] at this
  have hD_le : D ≤ x ^ (ε / 100) := hD_y.le.trans hx_y0
  have hinvD : 1 / D ≤ 2 := by rw [div_le_iff₀ hD_pos]; linarith only [hD]
  have hQ3R2N6 : Q ^ 3 * R ^ 2 * N ^ 6 ≤ 8 * x ^ (2 - 15 * ε + ε / 100) := by
    have hm1 : Q ^ 3 * R ^ 2 * N ^ 6 ≤ 8 * D * (N ^ 6 * Q₁ ^ 3 * Q₂ ^ 2) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul hQ3 hR2 (sq_nonneg R) (by positivity)) (pow_nonneg hN_pos.le 6)
      exact hm.trans_eq (by field_simp [hD_pos.ne'])
    have hm2 := mul_le_mul (mul_le_mul_of_nonneg_left hD_le (by norm_num : (0 : ℝ) ≤ 8)) h1.le (by positivity) (by positivity)
    refine (hm1.trans hm2).trans_eq ?_
    rw [mul_assoc, mul_comm (x ^ (ε / 100)), ← Real.rpow_add hx0]
  have hQ3R3N3 : Q ^ 3 * R ^ 3 * N ^ 3 ≤ 8 * x ^ (2 - 15 * ε) := by
    have hm1 : Q ^ 3 * R ^ 3 * N ^ 3 ≤ 8 * (N ^ 3 * Q₁ ^ 3 * Q₂ ^ 3) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul hQ3 hR3 (pow_nonneg hR_pos.le 3) (by positivity)) (pow_nonneg hN_pos.le 3)
      exact hm.trans_eq (by field_simp [hD_pos.ne'])
    exact hm1.trans (mul_le_mul_of_nonneg_left h2.le (by norm_num : (0 : ℝ) ≤ 8))
  have hQ3R4N3 : Q ^ 3 * R ^ 4 * N ^ 3 ≤ 16 * x ^ ((5 : ℝ) / 2 - 15 * ε) := by
    have hm1 : Q ^ 3 * R ^ 4 * N ^ 3 ≤ (8 * (1 / D)) * (N ^ 3 * Q₁ ^ 3 * Q₂ ^ 4) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul hQ3 hR4 (pow_nonneg hR_pos.le 4) (by positivity)) (pow_nonneg hN_pos.le 3)
      exact hm.trans_eq (by field_simp [hD_pos.ne'])
    have h8D : 8 * (1 / D) ≤ 16 := by linarith only [hinvD]
    exact hm1.trans (mul_le_mul h8D h3.le (by positivity) (by norm_num))
  have hQ3R4N6 : Q ^ 3 * R ^ 4 * N ^ 6 ≤ 32 * x ^ (3 - 20 * ε) := by
    have hN6_cube : N ^ 6 * Q₁ ^ 3 * Q₂ ^ 4 ≤ 2 * x ^ (3 - 20 * ε) := by
      have hpow : (N ^ 6 * Q₁ ^ 3 * Q₂ ^ 4) ^ 3 ≤ (2 * x ^ (3 - 20 * ε)) ^ 3 := by
        have hq9 : (1 : ℝ) ≤ 8 * Q₁ ^ 3 := by linarith only [hQ1_3]
        have hstep1 : (N ^ 6 * Q₁ ^ 3 * Q₂ ^ 4) ^ 3 ≤ 8 * ((N ^ 6 * Q₁ ^ 3 * Q₂ ^ 2) ^ 2 * (N ^ 3 * Q₁ ^ 3 * Q₂ ^ 4) ^ 2) := by
          have hm := mul_le_mul_of_nonneg_left hq9 (show (0 : ℝ) ≤ N ^ 18 * Q₁ ^ 9 * Q₂ ^ 12 by positivity)
          linarith only [hm,
            show (N ^ 6 * Q₁ ^ 3 * Q₂ ^ 4) ^ 3 = N ^ 18 * Q₁ ^ 9 * Q₂ ^ 12 by ring,
            show N ^ 18 * Q₁ ^ 9 * Q₂ ^ 12 * (8 * Q₁ ^ 3) =
              8 * ((N ^ 6 * Q₁ ^ 3 * Q₂ ^ 2) ^ 2 * (N ^ 3 * Q₁ ^ 3 * Q₂ ^ 4) ^ 2) by ring]
        have ha2 : (N ^ 6 * Q₁ ^ 3 * Q₂ ^ 2) ^ 2 ≤ x ^ (4 - 30 * ε) := by
          refine (pow_le_pow_left₀ (by positivity) h1.le 2).trans_eq ?_
          rw [← Real.rpow_natCast (x ^ (2 - 15 * ε)) 2, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
        have hb2 : (N ^ 3 * Q₁ ^ 3 * Q₂ ^ 4) ^ 2 ≤ x ^ (5 - 30 * ε) := by
          refine (pow_le_pow_left₀ (by positivity) h3.le 2).trans_eq ?_
          rw [← Real.rpow_natCast (x ^ ((5 : ℝ) / 2 - 15 * ε)) 2, ← Real.rpow_mul hx0.le]; congr 1; push_cast; ring
        have hprod := mul_le_mul_of_nonneg_left (mul_le_mul ha2 hb2 (by positivity) (by positivity)) (by norm_num : (0 : ℝ) ≤ 8)
        refine (hstep1.trans hprod).trans_eq ?_
        rw [← Real.rpow_add hx0, mul_pow, ← Real.rpow_natCast (x ^ (3 - 20 * ε)) 3, ← Real.rpow_mul hx0.le]
        have h8 : (2 : ℝ) ^ 3 = 8 := by norm_num
        rw [h8]; congr 2; push_cast; ring
      exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) hpow
    have hm1 : Q ^ 3 * R ^ 4 * N ^ 6 ≤ (8 * (1 / D)) * (N ^ 6 * Q₁ ^ 3 * Q₂ ^ 4) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul hQ3 hR4 (pow_nonneg hR_pos.le 4) (by positivity)) (pow_nonneg hN_pos.le 6)
      exact hm.trans_eq (by field_simp [hD_pos.ne'])
    have h8D : 8 * (1 / D) ≤ 16 := by linarith only [hinvD]
    exact (hm1.trans (mul_le_mul h8D hN6_cube (by positivity) (by norm_num))).trans_eq (by ring)
  have hQR2_xN : (Q * R) ^ 2 / (x * N) ≤ 4 * x ^ (-(4 * ε)) := by
    have h1' : (Q * R) ^ 2 ≤ 4 * (Q₁ * Q₂) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hQR_ub 2
      linarith only [this, show (2 * Q₁ * Q₂) ^ 2 = 4 * (Q₁ * Q₂) ^ 2 by ring]
    have h2' : (Q₁ * Q₂) ^ 2 ≤ x ^ (1 - 4 * ε) * N := by
      refine (pow_le_pow_left₀ (by positivity) h4.le 2).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 2 - 2 * ε)) 2, ← Real.rpow_mul hx0.le,
        ← Real.rpow_natCast (N ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hN_pos.le]
      have e1 : ((1 : ℝ) / 2 - 2 * ε) * ((2 : ℕ) : ℝ) = 1 - 4 * ε := by push_cast; ring
      have e2 : ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 := by push_cast; norm_num
      rw [e1, e2, Real.rpow_one]
    have h3' : (Q * R) ^ 2 ≤ 4 * (x ^ (1 - 4 * ε) * N) := h1'.trans (mul_le_mul_of_nonneg_left h2' (by norm_num))
    refine (div_le_div_of_nonneg_right h3' (by positivity)).trans_eq ?_
    have hx_sub : x ^ (1 - 4 * ε) / x = x ^ (-(4 * ε)) := by
      conv_lhs => rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_sub hx0]; congr 1; ring
    calc 4 * (x ^ (1 - 4 * ε) * N) / (x * N)
        = 4 * (x ^ (1 - 4 * ε) / x) * (N / N) := by ring
      _ = 4 * x ^ (-(4 * ε)) := by rw [hx_sub, div_self hN_pos.ne', mul_one]
  have hR2N4 : R ^ 2 * N ^ 4 ≤ 32 * x ^ 2 := by
    have hR_2Q2 : R ≤ 2 * Q₂ := by
      have := mul_le_mul_of_nonneg_left hinvD hQ₂_pos.le
      linarith only [hR_hi, this, show Q₂ * (1 / D) = Q₂ / D by ring]
    have hR2_le : R ^ 2 ≤ 4 * Q₂ ^ 2 := by
      have := pow_le_pow_left₀ hR_pos.le hR_2Q2 2
      linarith only [this, show (2 * Q₂) ^ 2 = 4 * Q₂ ^ 2 by ring]
    have hN4_le : N ^ 4 ≤ N ^ 6 := pow_le_pow_right₀ (by linarith only [hN]) (by norm_num)
    have hq1_le : (1 : ℝ) ≤ 8 * Q₁ ^ 3 := by linarith only [hQ1_3]
    have hstep1 : R ^ 2 * N ^ 4 ≤ 32 * (N ^ 6 * Q₁ ^ 3 * Q₂ ^ 2) := by
      have hm1 := mul_le_mul hR2_le hN4_le (pow_nonneg hN_pos.le 4) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_left hq1_le (show (0 : ℝ) ≤ 4 * Q₂ ^ 2 * N ^ 6 by positivity)
      linarith only [hm1, hm2, show 4 * Q₂ ^ 2 * N ^ 6 * (8 * Q₁ ^ 3) = 32 * (N ^ 6 * Q₁ ^ 3 * Q₂ ^ 2) by ring]
    have hx2 : x ^ (2 - 15 * ε) ≤ x ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast x 2]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith only [hε])
    exact hstep1.trans (mul_le_mul_of_nonneg_left (h1.le.trans hx2) (by norm_num))
  have hR_4x : R ≤ 4 * x ^ ((11 : ℝ) / 21) := by
    have hR_2Q2 : R ≤ 2 * Q₂ := by
      have := mul_le_mul_of_nonneg_left hinvD hQ₂_pos.le
      linarith only [hR_hi, this, show Q₂ * (1 / D) = Q₂ / D by ring]
    have hQ2_2QQ : Q₂ ≤ 2 * (Q₁ * Q₂) := by nlinarith only [hQ₁, hQ₂]
    have hR_4QQ : R ≤ 4 * (Q₁ * Q₂) := by linarith only [hR_2Q2, hQ2_2QQ]
    exact hR_4QQ.trans (mul_le_mul_of_nonneg_left hQQ_hi (by norm_num))
  exact ⟨hN_ub, hQ12N, hQR_ub, hQ3R2N6, hQ3R3N3, hQ3R4N3, hQ3R4N6, hQR2_xN, hR2N4, hR_4x⟩

private lemma fouvry_shell_E2_6terms
    {ε c₁ x N Q₁ Q₂ Q R Δ : ℝ} {C_exp H₂ : ℕ}
    (hε : 0 < ε) (hε_le : ε ≤ (1 : ℝ) / 1000) (hc₁ : 0 < c₁)
    (hx : 16 ≤ x) (hQ : (1 : ℝ) / 2 ≤ Q) (hR : (1 : ℝ) / 2 ≤ R) (hN : 16 ≤ N)
    (hΔ_eq : Δ = N / (Real.log x) ^ C_exp) (hΔ1 : 1 ≤ Δ)
    (hH₂_ub : (H₂ : ℝ) ≤ (1 / c₁) * (Q * R ^ 2 * N / x) * x ^ (ε / 100))
    (hQ12N : Q₁ * Q₂ * N ≤ x ^ ((2 : ℝ) / 3 - 5 * ε))
    (hQR_ub : Q * R ≤ 2 * Q₁ * Q₂)
    (hQ3R2N6 : Q ^ 3 * R ^ 2 * N ^ 6 ≤ 8 * x ^ (2 - 15 * ε + ε / 100))
    (hQ3R3N3 : Q ^ 3 * R ^ 3 * N ^ 3 ≤ 8 * x ^ (2 - 15 * ε))
    (hQ3R4N3 : Q ^ 3 * R ^ 4 * N ^ 3 ≤ 16 * x ^ ((5 : ℝ) / 2 - 15 * ε))
    (hQ3R4N6 : Q ^ 3 * R ^ 4 * N ^ 6 ≤ 32 * x ^ (3 - 20 * ε))
    (hQR2_xN : (Q * R) ^ 2 / (x * N) ≤ 4 * x ^ (-(4 * ε)))
    (hR_4x : R ≤ 4 * x ^ ((11 : ℝ) / 21))
    (hx_ME : (4 / c₁) * (Real.log x) ^ C_exp ≤ x ^ (3 * ε)) :
    Real.sqrt (Q * (H₂ : ℝ) / N ^ 2) +
      (1 + (H₂ : ℝ) * Q / (N * Δ)) ^ ((1 : ℝ) / 4) *
        ((Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2) ^ ((1 : ℝ) / 4) +
         (Q * (H₂ : ℝ) ^ 2 * N / R) ^ ((1 : ℝ) / 4) +
         ((H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2) ^ ((1 : ℝ) / 4) +
         (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ ((1 : ℝ) / 4)) +
      (H₂ : ℝ) ^ 2 / (Q * R ^ 2 * N) ≤
    (Real.sqrt (4 / c₁) +
     2 * ((8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) + (8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) +
          (32 / c₁ ^ 3) ^ ((1 : ℝ) / 4) + (256 / c₁ ^ 5) ^ ((1 : ℝ) / 8)) +
     8 / c₁ ^ 2) * x ^ (-(19 * ε / 10)) := by
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hx0 : 0 < x := by linarith only [hx]
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hR0 : 0 < R := by linarith only [hR]
  have hN0 : 0 < N := by linarith only [hN]
  have hΔ0 : 0 < Δ := zero_lt_one.trans_le hΔ1
  have hQH2N2 : Q * (H₂ : ℝ) / N ^ 2 ≤ (4 / c₁) * x ^ (-(399 * ε / 100)) := by
    have h0 : Q * (H₂ : ℝ) / N ^ 2 ≤ (1 / c₁) * ((Q * R) ^ 2 / (x * N)) * x ^ (ε / 100) := by
      refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH₂_ub hQ0.le) (sq_nonneg N)).trans_eq ?_
      field_simp [hc₁.ne', hx0.ne', hN0.ne']
    have h1' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQR2_xN (by positivity : (0 : ℝ) ≤ 1 / c₁))
      (Real.rpow_nonneg hx0.le (ε / 100))
    refine (h0.trans h1').trans_eq ?_
    calc (1 / c₁) * (4 * x ^ (-(4 * ε))) * x ^ (ε / 100)
        = (4 / c₁) * (x ^ (-(4 * ε)) * x ^ (ε / 100)) := by ring
      _ = (4 / c₁) * x ^ (-(399 * ε / 100)) := by rw [← Real.rpow_add hx0]; congr 2; ring
  have hH2_sq : (H₂ : ℝ) ^ 2 ≤ (1 / c₁ ^ 2) * (Q ^ 2 * R ^ 4 * N ^ 2 / x ^ 2) * x ^ (2 * ε / 100) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg H₂) hH₂_ub 2).trans_eq ?_
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (x ^ (ε / 100)) 2, ← Real.rpow_mul hx0.le]
    have he : ε / 100 * ((2 : ℕ) : ℝ) = 2 * ε / 100 := by push_cast; ring
    rw [he]; ring
  have hME_le : (1 + (H₂ : ℝ) * Q / (N * Δ)) ^ ((1 : ℝ) / 4) ≤ 2 := by
    have h1' : (H₂ : ℝ) * Q / (N * Δ) = (Q * (H₂ : ℝ) / N ^ 2) * (Real.log x) ^ C_exp := by
      rw [hΔ_eq]
      have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx])
      field_simp [hN0.ne', (pow_pos hlog_pos C_exp).ne']
    have h2' : (H₂ : ℝ) * Q / (N * Δ) ≤ 1 := by
      rw [h1']
      have hlog_nn : 0 ≤ (Real.log x) ^ C_exp := pow_nonneg (Real.log_nonneg hx1) C_exp
      have hm := mul_le_mul_of_nonneg_right hQH2N2 hlog_nn
      have hpow : x ^ (-(399 * ε / 100)) ≤ x ^ (-(3 * ε)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])
      have hm2 : (4 / c₁) * x ^ (-(399 * ε / 100)) * (Real.log x) ^ C_exp ≤
          ((4 / c₁) * (Real.log x) ^ C_exp) * x ^ (-(3 * ε)) := by
        have := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ (4 / c₁) * (Real.log x) ^ C_exp by positivity)
        linarith only [this]
      have hm3 := mul_le_mul_of_nonneg_right hx_ME (Real.rpow_nonneg hx0.le (-(3 * ε)))
      rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero] at hm3
      exact (hm.trans hm2).trans hm3
    have h3' : (1 + (H₂ : ℝ) * Q / (N * Δ)) ^ ((1 : ℝ) / 4) ≤ (2 : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) (by linarith only [h2']) (by norm_num)
    exact h3'.trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 : ℝ) / 4 ≤ 1)).trans_eq (Real.rpow_one 2))
  have ht1 : Real.sqrt (Q * (H₂ : ℝ) / N ^ 2) ≤ Real.sqrt (4 / c₁) * x ^ (-(19 * ε / 10)) := by
    have h0 : (4 / c₁) * x ^ (-(399 * ε / 100)) ≤ (4 / c₁) * x ^ (-(19 * ε / 5)) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity)
    refine (Real.sqrt_le_sqrt (hQH2N2.trans h0)).trans_eq ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (x ^ (-(19 * ε / 5))), ← Real.rpow_mul hx0.le]
    congr 2; ring
  have ht2 : (Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2) ^ ((1 : ℝ) / 4) ≤
      (8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) * x ^ (-(19 * ε / 10)) := by
    have h0 : Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2 ≤ (1 / c₁ ^ 2) * (Q ^ 3 * R ^ 2 * N ^ 6 / x ^ 2) * x ^ (2 * ε / 100) := by
      have hm := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH2_sq hQ0.le) (pow_nonneg hN0.le 4)) (sq_nonneg R)
      exact hm.trans_eq (by field_simp [hc₁.ne', hR0.ne', hx0.ne'])
    have h1' : Q ^ 3 * R ^ 2 * N ^ 6 / x ^ 2 ≤ 8 * x ^ (-(15 * ε) + ε / 100) := by
      refine (div_le_div_of_nonneg_right hQ3R2N6 (sq_nonneg x)).trans_eq ?_
      rw [mul_div_assoc, ← Real.rpow_natCast x 2, ← Real.rpow_sub hx0]; congr 2; push_cast; ring
    have h2' : Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2 ≤ (8 / c₁ ^ 2) * x ^ (-(14 * ε)) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ 1 / c₁ ^ 2))
        (Real.rpow_nonneg hx0.le (2 * ε / 100))
      have hcomb : (1 / c₁ ^ 2) * (8 * x ^ (-(15 * ε) + ε / 100)) * x ^ (2 * ε / 100) =
          (8 / c₁ ^ 2) * x ^ (-(15 * ε) + 3 * ε / 100) := by
        calc _ = (8 / c₁ ^ 2) * (x ^ (-(15 * ε) + ε / 100) * x ^ (2 * ε / 100)) := by ring
          _ = _ := by rw [← Real.rpow_add hx0]; congr 2; ring
      have hle := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε] : -(15 * ε) + 3 * ε / 100 ≤ -(14 * ε))) (by positivity : (0 : ℝ) ≤ 8 / c₁ ^ 2)
      exact (h0.trans hm).trans (hcomb.trans_le hle)
    have h3' : (Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2) ^ ((1 : ℝ) / 4) ≤ (8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) * x ^ (-(7 * ε / 2)) := by
      refine (Real.rpow_le_rpow (by positivity) h2' (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le]
      congr 2; ring
    exact h3'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity))
  have ht3 : (Q * (H₂ : ℝ) ^ 2 * N / R) ^ ((1 : ℝ) / 4) ≤
      (8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) * x ^ (-(19 * ε / 10)) := by
    have h0 : Q * (H₂ : ℝ) ^ 2 * N / R ≤ (1 / c₁ ^ 2) * (Q ^ 3 * R ^ 3 * N ^ 3 / x ^ 2) * x ^ (2 * ε / 100) := by
      have hm := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH2_sq hQ0.le) hN0.le) hR0.le
      exact hm.trans_eq (by field_simp [hc₁.ne', hR0.ne', hx0.ne'])
    have h1' : Q ^ 3 * R ^ 3 * N ^ 3 / x ^ 2 ≤ 8 * x ^ (-(15 * ε)) := by
      refine (div_le_div_of_nonneg_right hQ3R3N3 (sq_nonneg x)).trans_eq ?_
      rw [mul_div_assoc, ← Real.rpow_natCast x 2, ← Real.rpow_sub hx0]; congr 2; push_cast; ring
    have h2' : Q * (H₂ : ℝ) ^ 2 * N / R ≤ (8 / c₁ ^ 2) * x ^ (-(14 * ε)) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ 1 / c₁ ^ 2))
        (Real.rpow_nonneg hx0.le (2 * ε / 100))
      have hcomb : (1 / c₁ ^ 2) * (8 * x ^ (-(15 * ε))) * x ^ (2 * ε / 100) =
          (8 / c₁ ^ 2) * x ^ (-(15 * ε) + 2 * ε / 100) := by
        calc _ = (8 / c₁ ^ 2) * (x ^ (-(15 * ε)) * x ^ (2 * ε / 100)) := by ring
          _ = _ := by rw [← Real.rpow_add hx0]
      have hle := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε] : -(15 * ε) + 2 * ε / 100 ≤ -(14 * ε))) (by positivity : (0 : ℝ) ≤ 8 / c₁ ^ 2)
      exact (h0.trans hm).trans (hcomb.trans_le hle)
    have h3' : (Q * (H₂ : ℝ) ^ 2 * N / R) ^ ((1 : ℝ) / 4) ≤ (8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) * x ^ (-(7 * ε / 2)) := by
      refine (Real.rpow_le_rpow (by positivity) h2' (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le]
      congr 2; ring
    exact h3'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity))
  have ht4 : ((H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2) ^ ((1 : ℝ) / 4) ≤
      (32 / c₁ ^ 3) ^ ((1 : ℝ) / 4) * x ^ (-(19 * ε / 10)) := by
    have hH2_cb : (H₂ : ℝ) ^ 3 ≤ (1 / c₁ ^ 3) * (Q ^ 3 * R ^ 6 * N ^ 3 / x ^ 3) * x ^ (3 * ε / 100) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg H₂) hH₂_ub 3).trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (x ^ (ε / 100)) 3, ← Real.rpow_mul hx0.le]
      have he : ε / 100 * ((3 : ℕ) : ℝ) = 3 * ε / 100 := by push_cast; ring
      rw [he]; ring
    have h0 : (H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2 ≤ (1 / c₁ ^ 3) * (Q ^ 3 * R ^ 4 * N ^ 6 / x ^ 3) * x ^ (3 * ε / 100) := by
      have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hH2_cb (pow_nonneg hN0.le 3)) (sq_nonneg R)
      exact hm.trans_eq (by field_simp [hc₁.ne', hR0.ne', hx0.ne'])
    have h1' : Q ^ 3 * R ^ 4 * N ^ 6 / x ^ 3 ≤ 32 * x ^ (-(20 * ε)) := by
      refine (div_le_div_of_nonneg_right hQ3R4N6 (pow_nonneg hx0.le 3)).trans_eq ?_
      rw [mul_div_assoc, ← Real.rpow_natCast x 3, ← Real.rpow_sub hx0]; congr 2; push_cast; ring
    have h2' : (H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2 ≤ (32 / c₁ ^ 3) * x ^ (-(14 * ε)) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ 1 / c₁ ^ 3))
        (Real.rpow_nonneg hx0.le (3 * ε / 100))
      have hcomb : (1 / c₁ ^ 3) * (32 * x ^ (-(20 * ε))) * x ^ (3 * ε / 100) =
          (32 / c₁ ^ 3) * x ^ (-(20 * ε) + 3 * ε / 100) := by
        calc _ = (32 / c₁ ^ 3) * (x ^ (-(20 * ε)) * x ^ (3 * ε / 100)) := by ring
          _ = _ := by rw [← Real.rpow_add hx0]
      have hle := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε] : -(20 * ε) + 3 * ε / 100 ≤ -(14 * ε))) (by positivity : (0 : ℝ) ≤ 32 / c₁ ^ 3)
      exact (h0.trans hm).trans (hcomb.trans_le hle)
    have h3' : ((H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2) ^ ((1 : ℝ) / 4) ≤ (32 / c₁ ^ 3) ^ ((1 : ℝ) / 4) * x ^ (-(7 * ε / 2)) := by
      refine (Real.rpow_le_rpow (by positivity) h2' (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx0.le _), ← Real.rpow_mul hx0.le]
      congr 2; ring
    exact h3'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity))
  have ht5 : (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ ((1 : ℝ) / 4) ≤
      (256 / c₁ ^ 5) ^ ((1 : ℝ) / 8) * x ^ (-(19 * ε / 10)) := by
    have hH2_5 : (H₂ : ℝ) ^ 5 ≤ (1 / c₁ ^ 5) * (Q ^ 5 * R ^ 10 * N ^ 5 / x ^ 5) * x ^ (5 * ε / 100) := by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg H₂) hH₂_ub 5).trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (x ^ (ε / 100)) 5, ← Real.rpow_mul hx0.le]
      have he : ε / 100 * ((5 : ℕ) : ℝ) = 5 * ε / 100 := by push_cast; ring
      rw [he]; ring
    have hsq_id : (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ 2 =
        Q * (H₂ : ℝ) ^ 5 * N / R ^ 2 := by
      rw [div_pow, mul_pow, mul_pow,
        ← Real.rpow_natCast (Q ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hQ0.le,
        ← Real.rpow_natCast ((H₂ : ℝ) ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul (Nat.cast_nonneg H₂),
        ← Real.rpow_natCast (N ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hN0.le]
      have e1 : (1 : ℝ) / 2 * ((2 : ℕ) : ℝ) = 1 := by push_cast; norm_num
      have e2 : (5 : ℝ) / 2 * ((2 : ℕ) : ℝ) = ((5 : ℕ) : ℝ) := by push_cast; norm_num
      rw [e1, e2, Real.rpow_one, Real.rpow_one, Real.rpow_natCast]
    have hsq_ub : (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ 2 ≤
        (256 / c₁ ^ 5) * x ^ (-(28 * ε)) := by
      rw [hsq_id]
      have h0 : Q * (H₂ : ℝ) ^ 5 * N / R ^ 2 ≤ (1 / c₁ ^ 5) * ((Q ^ 3 * R ^ 4 * N ^ 3) ^ 2 / x ^ 5) * x ^ (5 * ε / 100) := by
        have hm := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH2_5 hQ0.le) hN0.le) (sq_nonneg R)
        exact hm.trans_eq (by field_simp [hc₁.ne', hR0.ne', hx0.ne'])
      have h1' : (Q ^ 3 * R ^ 4 * N ^ 3) ^ 2 / x ^ 5 ≤ 256 * x ^ (-(30 * ε)) := by
        have hsq := pow_le_pow_left₀ (by positivity) hQ3R4N3 2
        have hsq_eq : (16 * x ^ ((5 : ℝ) / 2 - 15 * ε)) ^ 2 = 256 * x ^ (5 - 30 * ε) := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ ((5 : ℝ) / 2 - 15 * ε)) 2, ← Real.rpow_mul hx0.le]
          have h16 : (16 : ℝ) ^ 2 = 256 := by norm_num
          rw [h16]; congr 2; push_cast; ring
        rw [hsq_eq] at hsq
        refine (div_le_div_of_nonneg_right hsq (pow_nonneg hx0.le 5)).trans_eq ?_
        rw [mul_div_assoc, ← Real.rpow_natCast x 5, ← Real.rpow_sub hx0]; congr 2; push_cast; ring
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ 1 / c₁ ^ 5))
        (Real.rpow_nonneg hx0.le (5 * ε / 100))
      have hcomb : (1 / c₁ ^ 5) * (256 * x ^ (-(30 * ε))) * x ^ (5 * ε / 100) =
          (256 / c₁ ^ 5) * x ^ (-(30 * ε) + 5 * ε / 100) := by
        calc _ = (256 / c₁ ^ 5) * (x ^ (-(30 * ε)) * x ^ (5 * ε / 100)) := by ring
          _ = _ := by rw [← Real.rpow_add hx0]
      have hle := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε] : -(30 * ε) + 5 * ε / 100 ≤ -(28 * ε))) (by positivity : (0 : ℝ) ≤ 256 / c₁ ^ 5)
      exact (h0.trans hm).trans (hcomb.trans_le hle)
    have hbase : Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R ≤
        (256 / c₁ ^ 5) ^ ((1 : ℝ) / 2) * x ^ (-(14 * ε)) := by
      have hrt := Real.sqrt_le_sqrt hsq_ub
      rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow (256 / c₁ ^ 5), Real.sqrt_eq_rpow (x ^ (-(28 * ε))), ← Real.rpow_mul hx0.le] at hrt
      exact hrt.trans_eq (by congr 2; ring)
    have h3' : (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ ((1 : ℝ) / 4) ≤
        (256 / c₁ ^ 5) ^ ((1 : ℝ) / 8) * x ^ (-(7 * ε / 2)) := by
      refine (Real.rpow_le_rpow (by positivity) hbase (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hx0.le _),
        ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 256 / c₁ ^ 5), ← Real.rpow_mul hx0.le]
      congr 1 <;> [congr 1; congr 1] <;> ring
    exact h3'.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity))
  have ht6 : (H₂ : ℝ) ^ 2 / (Q * R ^ 2 * N) ≤ (8 / c₁ ^ 2) * x ^ (-(19 * ε / 10)) := by
    have h0 : (H₂ : ℝ) ^ 2 / (Q * R ^ 2 * N) ≤ (1 / c₁ ^ 2) * (((Q * R * N) * R) / x ^ 2) * x ^ (2 * ε / 100) := by
      refine (div_le_div_of_nonneg_right hH2_sq (by positivity)).trans_eq ?_
      field_simp [hc₁.ne', hQ0.ne', hR0.ne', hN0.ne', hx0.ne']
    have hQRN : Q * R * N ≤ 2 * x ^ ((2 : ℝ) / 3) := by
      have h1' : Q * R * N ≤ 2 * (Q₁ * Q₂ * N) := by
        have := mul_le_mul_of_nonneg_right hQR_ub hN0.le; linarith only [this]
      have h2' : Q₁ * Q₂ * N ≤ x ^ ((2 : ℝ) / 3) :=
        hQ12N.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε]))
      exact h1'.trans (mul_le_mul_of_nonneg_left h2' (by norm_num))
    have hprod : (Q * R * N) * R ≤ 8 * x ^ ((25 : ℝ) / 21) := by
      refine (mul_le_mul hQRN hR_4x hR0.le (by positivity)).trans_eq ?_
      calc 2 * x ^ ((2 : ℝ) / 3) * (4 * x ^ ((11 : ℝ) / 21))
          = 8 * (x ^ ((2 : ℝ) / 3) * x ^ ((11 : ℝ) / 21)) := by ring
        _ = 8 * x ^ ((25 : ℝ) / 21) := by rw [← Real.rpow_add hx0]; congr 2; norm_num
    have hdiv : ((Q * R * N) * R) / x ^ 2 ≤ 8 * x ^ (-((17 : ℝ) / 21)) := by
      refine (div_le_div_of_nonneg_right hprod (sq_nonneg x)).trans_eq ?_
      rw [mul_div_assoc, ← Real.rpow_natCast x 2, ← Real.rpow_sub hx0]; congr 2; push_cast; norm_num
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by positivity : (0 : ℝ) ≤ 1 / c₁ ^ 2))
      (Real.rpow_nonneg hx0.le (2 * ε / 100))
    have hcomb : (1 / c₁ ^ 2) * (8 * x ^ (-((17 : ℝ) / 21))) * x ^ (2 * ε / 100) =
        (8 / c₁ ^ 2) * x ^ (-((17 : ℝ) / 21) + 2 * ε / 100) := by
      calc _ = (8 / c₁ ^ 2) * (x ^ (-((17 : ℝ) / 21)) * x ^ (2 * ε / 100)) := by ring
        _ = _ := by rw [← Real.rpow_add hx0]
    have hle := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε_le] : -((17 : ℝ) / 21) + 2 * ε / 100 ≤ -(19 * ε / 10)))
      (by positivity : (0 : ℝ) ≤ 8 / c₁ ^ 2)
    exact (h0.trans hm).trans (hcomb.trans_le hle)
  have h4sum : (Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2) ^ ((1 : ℝ) / 4) +
        (Q * (H₂ : ℝ) ^ 2 * N / R) ^ ((1 : ℝ) / 4) +
        ((H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2) ^ ((1 : ℝ) / 4) +
        (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ ((1 : ℝ) / 4) ≤
      ((8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) + (8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) +
       (32 / c₁ ^ 3) ^ ((1 : ℝ) / 4) + (256 / c₁ ^ 5) ^ ((1 : ℝ) / 8)) * x ^ (-(19 * ε / 10)) :=
    (add_le_add (add_le_add (add_le_add ht2 ht3) ht4) ht5).trans_eq (by ring)
  have hmid := mul_le_mul hME_le h4sum (by positivity) (by norm_num : (0 : ℝ) ≤ 2)
  exact (add_le_add (add_le_add ht1 hmid) ht6).trans_eq (by ring)

private lemma fouvry_shell_E2_bound
    {a : ℤ} (ha : a ≠ 0) {ε B₀ c₁ X_fouv C_fouv C_l C_a : ℝ} {C_exp : ℕ}
    (hε : 0 < ε) (hε_le : ε ≤ (1 : ℝ) / 1000) (hc₁ : 0 < c₁)
    (hCfouv : 0 < C_fouv) (hCl : 0 < C_l) (hCa : 0 < C_a)
    (hfouv : ∀ (x Q R M N Δ : ℝ) (H₂ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ),
      X_fouv ≤ x → (1 : ℝ) / 2 ≤ Q → 1 ≤ R → 1 ≤ M → 16 ≤ N →
      Q ≤ x → R ≤ x → M ≤ x → N ≤ x → 1 ≤ Δ → Δ ≤ N →
      1 ≤ H₂ → (H₂ : ℝ) ≤ x ^ (4 : ℕ) →
      (a.natAbs : ℝ) ≤ x ^ ((ε / 50) / 100) →
      (H₂ : ℝ) * (a.natAbs : ℝ) * x ^ Erdos287.ClassicalDI.spectralLoss ≤ Q * R ^ 2 * N / x ^ ((1 : ℝ) / 2) →
      128 * (a.natAbs : ℝ) * (H₂ : ℝ) * (N / Q) * (4 * N ^ 2) ≤ x ^ (3 : ℕ) →
      (∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1) →
      (∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1) →
      RoughSupported (z0Param x) α →
      ‖dispersionE2 a Q R M N Δ H₂ lam α‖ ≤
        C_fouv * x ^ (ε / 50) * (N ^ 2 / Q) *
          (Real.sqrt (Q * (H₂ : ℝ) / N ^ 2) +
           (1 + (H₂ : ℝ) * Q / (N * Δ)) ^ ((1 : ℝ) / 4) *
             ((Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2) ^ ((1 : ℝ) / 4) +
              (Q * (H₂ : ℝ) ^ 2 * N / R) ^ ((1 : ℝ) / 4) +
              ((H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2) ^ ((1 : ℝ) / 4) +
              (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ ((1 : ℝ) / 4)) +
           (H₂ : ℝ) ^ 2 / (Q * R ^ 2 * N)))
    (hτ_l : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_l * (n : ℝ) ^ (ε / 100))
    (hτ_a : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ B₀ ≤ C_a * (n : ℝ) ^ (ε / 100))
    {x N M Q₁ Q₂ D Q R Δ : ℝ} {H₂ : ℕ} {α β : ℕ → ℂ}
    (hx : 16 ≤ x) (hx_fouv : X_fouv ≤ x)
    (hQ₁ : (1 : ℝ) / 2 ≤ Q₁) (hQ₂ : 1 ≤ Q₂) (hN : 16 ≤ N) (hM : 1 ≤ M)
    (hQQ_hi : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21)) (hNM_lo : c₁ * x ≤ N * M)
    (h1 : N ^ 6 * Q₁ ^ 3 * Q₂ ^ 2 < x ^ (2 - 15 * ε))
    (h2 : N ^ 3 * Q₁ ^ 3 * Q₂ ^ 3 < x ^ (2 - 15 * ε))
    (h3 : N ^ 3 * Q₁ ^ 3 * Q₂ ^ 4 < x ^ ((5 : ℝ) / 2 - 15 * ε))
    (h4 : Q₁ * Q₂ < x ^ ((1 : ℝ) / 2 - 2 * ε) * N ^ ((1 : ℝ) / 2))
    (hD : (1 : ℝ) / 2 ≤ D) (hD_y : D < y0Param x) (hx_y0 : y0Param x ≤ x ^ (ε / 100))
    (hQ : (1 : ℝ) / 2 ≤ Q) (hQ_lo : D * Q₁ ≤ Q) (hQ_hi : Q ≤ 2 * D * Q₁)
    (hR : (1 : ℝ) / 2 ≤ R) (hR_hi : R ≤ Q₂ / D)
    (hQx : Q ≤ x) (hRx : R ≤ x) (hMx : M ≤ x) (hNx : N ≤ x)
    (hΔ_eq : Δ = N / (Real.log x) ^ C_exp) (hΔ1 : 1 ≤ Δ) (hΔN : Δ ≤ N)
    (hH₂_def : H₂ = ⌊Q * R ^ 2 * x ^ (ε / 100) / M⌋₊) (hH₂_le : (H₂ : ℝ) ≤ x ^ (4 : ℕ))
    (hx_R1 : 16 / c₁ ^ 3 ≤ x ^ ((1 : ℝ) / 2))
    (hx_ax : (a.natAbs : ℝ) ≤ x ^ (ε / 5000))
    (hx_Y : (a.natAbs : ℝ) / c₁ ≤ x ^ ((1 : ℝ) / 4))
    (hx_W : 16384 * (a.natAbs : ℝ) / c₁ ≤ x)
    (hx_ME : (4 / c₁) * (Real.log x) ^ C_exp ≤ x ^ (3 * ε))
    (hα : DivisorBounded B₀ α) (hα_r : RoughSupported (z0Param x) α) :
    Q * ‖dispersionE2 a Q R M N Δ H₂ (fouvryShellLam a x M N Q₁ Q₂ D α β) α‖ / N ^ 2 ≤
      ((max 1 (C_l * 4 ^ (ε / 100))) ^ 2 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
        C_fouv *
        (Real.sqrt (4 / c₁) +
         2 * ((8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) + (8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) +
              (32 / c₁ ^ 3) ^ ((1 : ℝ) / 4) + (256 / c₁ ^ 5) ^ ((1 : ℝ) / 8)) +
         8 / c₁ ^ 2)) * x ^ (-(3 * ε / 2)) := by
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hx0 : 0 < x := by linarith only [hx]
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hR0 : 0 < R := by linarith only [hR]
  have hN0 : 0 < N := by linarith only [hN]
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hΔ0 : 0 < Δ := zero_lt_one.trans_le hΔ1
  have ha_pos : (0 : ℝ) < (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha

  by_cases hH₂_zero : H₂ = 0
  · rw [hH₂_zero, dispersionE2_eq_zero_of_H2_eq_zero, norm_zero, mul_zero, zero_div]
    have hKl : 0 < max 1 (C_l * 4 ^ (ε / 100)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hKa : 0 < max 1 (C_a * 2 ^ (ε / 100)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hH₂ : 1 ≤ H₂ := Nat.pos_of_ne_zero hH₂_zero
  obtain ⟨_, hQ12N, hQR_ub, hQ3R2N6, hQ3R3N3, hQ3R4N3, hQ3R4N6, hQR2_xN, hR2N4, hR_4x⟩ :=
    fouvry_shell_param_bounds hε hx hQ₁ hQ₂ (by linarith only [hN]) hQQ_hi h1 h2 h3 h4 hD hD_y hx_y0 hQ hQ_hi hR hR_hi
  have hH₂_ub : (H₂ : ℝ) ≤ (1 / c₁) * (Q * R ^ 2 * N / x) * x ^ (ε / 100) := by
    rw [hH₂_def]
    have hfl : ((⌊Q * R ^ 2 * x ^ (ε / 100) / M⌋₊ : ℕ) : ℝ) ≤ Q * R ^ 2 * x ^ (ε / 100) / M := Nat.floor_le (by positivity)
    have hM_lb : c₁ * x / N ≤ M := by rw [div_le_iff₀ hN0]; linarith only [hNM_lo]
    have h0 : Q * R ^ 2 * x ^ (ε / 100) / M ≤ Q * R ^ 2 * x ^ (ε / 100) / (c₁ * x / N) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hM_lb
    exact hfl.trans (h0.trans_eq (by field_simp [hc₁.ne', hx0.ne', hN0.ne']))

  have hR1 : 1 ≤ R := by
    have h1_le_frac : (1 : ℝ) ≤ Q * R ^ 2 * x ^ (ε / 100) / M := by
      have h1_fl : (1 : ℝ) ≤ ((⌊Q * R ^ 2 * x ^ (ε / 100) / M⌋₊ : ℕ) : ℝ) := by exact_mod_cast (hH₂_def ▸ hH₂)
      exact h1_fl.trans (Nat.floor_le (by positivity))
    have hM_le : M ≤ Q * R ^ 2 * x ^ (ε / 100) := by rwa [one_le_div hM0] at h1_le_frac
    have hcx_le : c₁ * x ≤ N * Q * R ^ 2 * x ^ (ε / 100) := by
      have := mul_le_mul_of_nonneg_left hM_le hN0.le
      linarith only [hNM_lo, this, show N * (Q * R ^ 2 * x ^ (ε / 100)) = N * Q * R ^ 2 * x ^ (ε / 100) by ring]
    have hcube : c₁ ^ 3 * x ^ 3 ≤ (Q ^ 3 * R ^ 4 * N ^ 3) * R ^ 2 * x ^ (3 * ε / 100) := by
      have h0 := pow_le_pow_left₀ (by positivity) hcx_le 3
      rw [mul_pow] at h0
      refine h0.trans_eq ?_
      rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_natCast (x ^ (ε / 100)) 3, ← Real.rpow_mul hx0.le]
      have he : ε / 100 * ((3 : ℕ) : ℝ) = 3 * ε / 100 := by push_cast; ring
      rw [he]; ring
    have hcomb : (Q ^ 3 * R ^ 4 * N ^ 3) * R ^ 2 * x ^ (3 * ε / 100) ≤ 16 * x ^ ((5 : ℝ) / 2) * R ^ 2 := by
      have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ3R4N3 (sq_nonneg R))
        (Real.rpow_nonneg hx0.le (3 * ε / 100))
      have hexp : x ^ ((5 : ℝ) / 2 - 15 * ε) * x ^ (3 * ε / 100) ≤ x ^ ((5 : ℝ) / 2) := by
        rw [← Real.rpow_add hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])
      have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 16)) (sq_nonneg R)
      linarith only [hm1, hm2,
        show 16 * x ^ ((5 : ℝ) / 2 - 15 * ε) * R ^ 2 * x ^ (3 * ε / 100) =
          16 * (x ^ ((5 : ℝ) / 2 - 15 * ε) * x ^ (3 * ε / 100)) * R ^ 2 by ring]
    have hx3_split : x ^ (3 : ℕ) = x ^ ((5 : ℝ) / 2) * x ^ ((1 : ℝ) / 2) := by
      rw [← Real.rpow_add hx0, show (5 : ℝ) / 2 + 1 / 2 = ((3 : ℕ) : ℝ) by push_cast; norm_num, Real.rpow_natCast]
    have hR2_ge1 : (1 : ℝ) ≤ R ^ 2 := by
      have h0 : c₁ ^ 3 * (x ^ ((5 : ℝ) / 2) * x ^ ((1 : ℝ) / 2)) ≤ 16 * x ^ ((5 : ℝ) / 2) * R ^ 2 := by
        rw [← hx3_split]; exact hcube.trans hcomb
      have h1' : c₁ ^ 3 * x ^ ((1 : ℝ) / 2) ≤ 16 * R ^ 2 := by
        have hx5 : 0 < x ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hx0 _
        exact le_of_mul_le_mul_right (by linarith only [h0]) hx5
      have h2' : (16 : ℝ) ≤ c₁ ^ 3 * x ^ ((1 : ℝ) / 2) := by
        have := (div_le_iff₀ (pow_pos hc₁ 3)).mp hx_R1; linarith only [this]
      linarith only [h1', h2']
    exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) hR0.le (by simpa using hR2_ge1)

  have ha_x : (a.natAbs : ℝ) ≤ x ^ ((ε / 50) / 100) := by
    have heq : (ε / 50) / 100 = ε / 5000 := by ring
    rwa [heq]
  have hY_cond : (H₂ : ℝ) * (a.natAbs : ℝ) * x ^ Erdos287.ClassicalDI.spectralLoss ≤
      Q * R ^ 2 * N / x ^ ((1 : ℝ) / 2) := by
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hH₂_ub ha_pos.le)
      (Real.rpow_nonneg hx0.le Erdos287.ClassicalDI.spectralLoss)
    have hre : (1 / c₁) * (Q * R ^ 2 * N / x) * x ^ (ε / 100) * (a.natAbs : ℝ) * x ^ Erdos287.ClassicalDI.spectralLoss =
        (Q * R ^ 2 * N / x ^ ((1 : ℝ) / 2)) *
          (((a.natAbs : ℝ) / c₁) * x ^ (Erdos287.ClassicalDI.spectralLoss + ε / 100 - (1 : ℝ) / 2)) := by
      have hx_eq : x ^ (Erdos287.ClassicalDI.spectralLoss + ε / 100 - (1 : ℝ) / 2) / x ^ ((1 : ℝ) / 2) =
          x ^ (ε / 100) * x ^ Erdos287.ClassicalDI.spectralLoss / x := by
        rw [← Real.rpow_sub hx0, ← Real.rpow_add hx0]
        conv_rhs => rhs; rw [← Real.rpow_one x]
        rw [← Real.rpow_sub hx0]; congr 1; ring
      calc _ = (Q * R ^ 2 * N) * ((a.natAbs : ℝ) / c₁) * (x ^ (ε / 100) * x ^ Erdos287.ClassicalDI.spectralLoss / x) := by ring
        _ = (Q * R ^ 2 * N) * ((a.natAbs : ℝ) / c₁) *
              (x ^ (Erdos287.ClassicalDI.spectralLoss + ε / 100 - (1 : ℝ) / 2) / x ^ ((1 : ℝ) / 2)) := by rw [← hx_eq]
        _ = _ := by ring
    rw [hre] at hm
    have hsp_le : Erdos287.ClassicalDI.spectralLoss ≤ (1 : ℝ) / 10 := by
      norm_num [Erdos287.ClassicalDI.spectralLoss]
    have hfac : ((a.natAbs : ℝ) / c₁) * x ^ (Erdos287.ClassicalDI.spectralLoss + ε / 100 - (1 : ℝ) / 2) ≤ 1 := by
      have hpow_le : x ^ (Erdos287.ClassicalDI.spectralLoss + ε / 100 - (1 : ℝ) / 2) ≤ x ^ (-((1 : ℝ) / 4)) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hsp_le, hε_le])
      have h0 := mul_le_mul hx_Y hpow_le (Real.rpow_nonneg hx0.le _) (Real.rpow_nonneg hx0.le _)
      refine h0.trans_eq ?_
      rw [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero]
    exact hm.trans (mul_le_of_le_one_right (by positivity) hfac)
  have hW_cap : 128 * (a.natAbs : ℝ) * (H₂ : ℝ) * (N / Q) * (4 * N ^ 2) ≤ x ^ (3 : ℕ) := by
    have hstep1 : 128 * (a.natAbs : ℝ) * (H₂ : ℝ) * (N / Q) * (4 * N ^ 2) ≤
        (512 * (a.natAbs : ℝ) / c₁) * (R ^ 2 * N ^ 4 / x) * x ^ (ε / 100) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hH₂_ub (show (0 : ℝ) ≤ 128 * (a.natAbs : ℝ) by positivity))
        (show (0 : ℝ) ≤ (N / Q) * (4 * N ^ 2) by positivity)
      refine (le_of_eq (by ring)).trans (hm.trans_eq ?_)
      field_simp [hc₁.ne', hQ0.ne', hx0.ne']; ring
    have hstep2 : R ^ 2 * N ^ 4 / x ≤ 32 * x := by
      refine (div_le_div_of_nonneg_right hR2N4 hx0.le).trans_eq ?_
      field_simp [hx0.ne']
    have hxe1 : x ^ (ε / 100) ≤ x := by
      conv_rhs => rw [← Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε_le])
    have hstep3 : (512 * (a.natAbs : ℝ) / c₁) * (R ^ 2 * N ^ 4 / x) * x ^ (ε / 100) ≤
        (16384 * (a.natAbs : ℝ) / c₁) * x ^ 2 := by
      have hm := mul_le_mul (mul_le_mul_of_nonneg_left hstep2 (by positivity : (0 : ℝ) ≤ 512 * (a.natAbs : ℝ) / c₁))
        hxe1 (Real.rpow_nonneg hx0.le _) (by positivity)
      exact hm.trans_eq (by ring)
    have hstep4 : (16384 * (a.natAbs : ℝ) / c₁) * x ^ 2 ≤ x ^ (3 : ℕ) := by
      have hm := mul_le_mul_of_nonneg_right hx_W (sq_nonneg x)
      exact hm.trans_eq (by ring)
    exact (hstep1.trans hstep3).trans hstep4

  set K_l : ℝ := max 1 (C_l * 4 ^ (ε / 100))
  set K_a : ℝ := max 1 (C_a * 2 ^ (ε / 100))
  set S_l : ℝ := K_l * x ^ (ε / 100)
  set S_a : ℝ := K_a * x ^ (ε / 100)
  have hKl_pos : 0 < K_l := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKa_pos : 0 < K_a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hSl_pos : 0 < S_l := by positivity
  have hSa_pos : 0 < S_a := by positivity
  have hlam_sc : ∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖fouvryShellLam a x M N Q₁ Q₂ D α β q r / (S_l : ℂ)‖ ≤ 1 := by
    intro q r hq hr
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hSl_pos.le, div_le_one hSl_pos]
    exact fouvryShellLam_uniform_bound hx hε hCl hD hQ₁ hQ_lo hQx hτ_l α β q r hq hr
  have hα_sc : ∀ n : ℕ, 1 ≤ n → ‖if n ∈ dyadicIoc N then α n / (S_a : ℂ) else 0‖ ≤ 1 := by
    intro n hn
    by_cases hmem : n ∈ dyadicIoc N
    · rw [ite_eq_left hmem, norm_div, Complex.norm_real, Real.norm_of_nonneg hSa_pos.le, div_le_one hSa_pos]
      have hn_le : (n : ℝ) ≤ 2 * x :=
        ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hmem).2).trans (Nat.floor_le (by positivity))).trans (by linarith only [hNx])
      have hpow : (n : ℝ) ^ (ε / 100) ≤ (2 * x) ^ (ε / 100) := Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by positivity)
      rw [Real.mul_rpow (by norm_num) hx0.le] at hpow
      calc ‖α n‖ ≤ (n.divisors.card : ℝ) ^ B₀ := hα n hn
        _ ≤ C_a * (n : ℝ) ^ (ε / 100) := hτ_a n hn
        _ ≤ C_a * (2 ^ (ε / 100) * x ^ (ε / 100)) := mul_le_mul_of_nonneg_left hpow hCa.le
        _ = (C_a * 2 ^ (ε / 100)) * x ^ (ε / 100) := by ring
        _ ≤ K_a * x ^ (ε / 100) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx0.le _)
    · rw [ite_eq_right hmem, norm_zero]; exact zero_le_one
  have hα_sc_r : RoughSupported (z0Param x) (fun n => if n ∈ dyadicIoc N then α n / (S_a : ℂ) else 0) := by
    intro n hne
    dsimp only at hne
    by_cases hmem : n ∈ dyadicIoc N
    · rw [ite_eq_left hmem] at hne
      have hαne : α n ≠ 0 := fun hz => hne (by rw [hz, zero_div])
      exact hα_r n hαne
    · rw [ite_eq_right hmem] at hne; exact absurd rfl hne
  have hE2_bd := hfouv x Q R M N Δ H₂ (fun q r => fouvryShellLam a x M N Q₁ Q₂ D α β q r / (S_l : ℂ))
    (fun n => if n ∈ dyadicIoc N then α n / (S_a : ℂ) else 0)
    hx_fouv hQ hR1 hM hN hQx hRx hMx hNx hΔ1 hΔN hH₂ hH₂_le ha_x hY_cond hW_cap hlam_sc hα_sc hα_sc_r
  rw [dispersionE2_scale_f a Q R M N Δ H₂ _ _ hSl_pos hSa_pos]

  set C6 : ℝ := Real.sqrt (4 / c₁) +
    2 * ((8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) + (8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) +
         (32 / c₁ ^ 3) ^ ((1 : ℝ) / 4) + (256 / c₁ ^ 5) ^ ((1 : ℝ) / 8)) +
    8 / c₁ ^ 2
  have hsum6 : Real.sqrt (Q * (H₂ : ℝ) / N ^ 2) +
        (1 + (H₂ : ℝ) * Q / (N * Δ)) ^ ((1 : ℝ) / 4) *
          ((Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2) ^ ((1 : ℝ) / 4) +
           (Q * (H₂ : ℝ) ^ 2 * N / R) ^ ((1 : ℝ) / 4) +
           ((H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2) ^ ((1 : ℝ) / 4) +
           (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ ((1 : ℝ) / 4)) +
        (H₂ : ℝ) ^ 2 / (Q * R ^ 2 * N) ≤
      C6 * x ^ (-(19 * ε / 10)) :=
    fouvry_shell_E2_6terms hε hε_le hc₁ hx hQ hR hN hΔ_eq hΔ1 hH₂_ub hQ12N hQR_ub
      hQ3R2N6 hQ3R3N3 hQ3R4N3 hQ3R4N6 hQR2_xN hR_4x hx_ME
  have hE2_comb : Q * (S_l ^ 2 * S_a ^ 2 * ‖dispersionE2 a Q R M N Δ H₂
        (fun q r => fouvryShellLam a x M N Q₁ Q₂ D α β q r / (S_l : ℂ))
        (fun n => if n ∈ dyadicIoc N then α n / (S_a : ℂ) else 0)‖) / N ^ 2 ≤
      S_l ^ 2 * S_a ^ 2 * (C_fouv * x ^ (ε / 50)) * (C6 * x ^ (-(19 * ε / 10))) := by
    have hm1 := mul_le_mul_of_nonneg_left hE2_bd (show (0 : ℝ) ≤ S_l ^ 2 * S_a ^ 2 by positivity)
    have hm2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 hQ0.le) (sq_nonneg N)
    have hcancel : Q * (S_l ^ 2 * S_a ^ 2 * (C_fouv * x ^ (ε / 50) * (N ^ 2 / Q) *
        (Real.sqrt (Q * (H₂ : ℝ) / N ^ 2) +
         (1 + (H₂ : ℝ) * Q / (N * Δ)) ^ ((1 : ℝ) / 4) *
           ((Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2) ^ ((1 : ℝ) / 4) +
            (Q * (H₂ : ℝ) ^ 2 * N / R) ^ ((1 : ℝ) / 4) +
            ((H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2) ^ ((1 : ℝ) / 4) +
            (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ ((1 : ℝ) / 4)) +
         (H₂ : ℝ) ^ 2 / (Q * R ^ 2 * N)))) / N ^ 2 =
        S_l ^ 2 * S_a ^ 2 * (C_fouv * x ^ (ε / 50)) *
          (Real.sqrt (Q * (H₂ : ℝ) / N ^ 2) +
           (1 + (H₂ : ℝ) * Q / (N * Δ)) ^ ((1 : ℝ) / 4) *
             ((Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2) ^ ((1 : ℝ) / 4) +
              (Q * (H₂ : ℝ) ^ 2 * N / R) ^ ((1 : ℝ) / 4) +
              ((H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2) ^ ((1 : ℝ) / 4) +
              (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ ((1 : ℝ) / 4)) +
           (H₂ : ℝ) ^ 2 / (Q * R ^ 2 * N)) := by
      field_simp [hQ0.ne', hN0.ne']
    rw [hcancel] at hm2
    exact hm2.trans (mul_le_mul_of_nonneg_left hsum6 (by positivity))
  refine hE2_comb.trans ?_
  have hS_pow : S_l ^ 2 * S_a ^ 2 * x ^ (ε / 50) * x ^ (-(19 * ε / 10)) ≤ K_l ^ 2 * K_a ^ 2 * x ^ (-(3 * ε / 2)) := by
    dsimp only [S_l, S_a]
    have hpow_eq : (K_l * x ^ (ε / 100)) ^ 2 * (K_a * x ^ (ε / 100)) ^ 2 * x ^ (ε / 50) * x ^ (-(19 * ε / 10)) =
        K_l ^ 2 * K_a ^ 2 * x ^ (-(184 * ε / 100)) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (x ^ (ε / 100)) 2, ← Real.rpow_mul hx0.le]
      calc _ = K_l ^ 2 * K_a ^ 2 * (x ^ (ε / 100 * ((2 : ℕ) : ℝ)) * x ^ (ε / 100 * ((2 : ℕ) : ℝ)) *
            x ^ (ε / 50) * x ^ (-(19 * ε / 10))) := by ring
        _ = _ := by
            rw [← Real.rpow_add hx0, ← Real.rpow_add hx0, ← Real.rpow_add hx0]
            congr 2; push_cast; ring
    rw [hpow_eq]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity)
  have hre_lhs : S_l ^ 2 * S_a ^ 2 * (C_fouv * x ^ (ε / 50)) * (C6 * x ^ (-(19 * ε / 10))) =
      (S_l ^ 2 * S_a ^ 2 * x ^ (ε / 50) * x ^ (-(19 * ε / 10))) * (C_fouv * C6) := by ring
  rw [hre_lhs]
  exact (mul_le_mul_of_nonneg_right hS_pow (by dsimp only [C6]; positivity)).trans_eq (by dsimp only [K_l, K_a, C6]; ring)



private lemma fouvry_single_shell
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ C_disp X_fouv C_fouv C_l C_a : ℝ} {C_exp : ℕ} {C_SW : ℝ → ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ (1 : ℝ) / 1000) (hB₀ : 1 ≤ B₀) (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hCdisp : 0 < C_disp) (hCfouv : 0 < C_fouv) (hCl : 0 < C_l) (hCa : 0 < C_a)
    (hgd : ∀ (x Q R M N Δ : ℝ),
      16 ≤ x → (10 : ℝ) ≤ x ^ (ε / 100) →
      (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → 16 ≤ N → 1 ≤ M →
      Q ≤ x → R ≤ x → N ≤ x → M ≤ x →
      Real.log x ≤ (2 / ε) * Real.log N →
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
    (hfouv : ∀ (x Q R M N Δ : ℝ) (H₂ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ),
      X_fouv ≤ x → (1 : ℝ) / 2 ≤ Q → 1 ≤ R → 1 ≤ M → 16 ≤ N →
      Q ≤ x → R ≤ x → M ≤ x → N ≤ x → 1 ≤ Δ → Δ ≤ N →
      1 ≤ H₂ → (H₂ : ℝ) ≤ x ^ (4 : ℕ) →
      (a.natAbs : ℝ) ≤ x ^ ((ε / 50) / 100) →
      (H₂ : ℝ) * (a.natAbs : ℝ) * x ^ Erdos287.ClassicalDI.spectralLoss ≤ Q * R ^ 2 * N / x ^ ((1 : ℝ) / 2) →
      128 * (a.natAbs : ℝ) * (H₂ : ℝ) * (N / Q) * (4 * N ^ 2) ≤ x ^ (3 : ℕ) →
      (∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1) →
      (∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1) →
      RoughSupported (z0Param x) α →
      ‖dispersionE2 a Q R M N Δ H₂ lam α‖ ≤
        C_fouv * x ^ (ε / 50) * (N ^ 2 / Q) *
          (Real.sqrt (Q * (H₂ : ℝ) / N ^ 2) +
           (1 + (H₂ : ℝ) * Q / (N * Δ)) ^ ((1 : ℝ) / 4) *
             ((Q * (H₂ : ℝ) ^ 2 * N ^ 4 / R ^ 2) ^ ((1 : ℝ) / 4) +
              (Q * (H₂ : ℝ) ^ 2 * N / R) ^ ((1 : ℝ) / 4) +
              ((H₂ : ℝ) ^ 3 * N ^ 3 / R ^ 2) ^ ((1 : ℝ) / 4) +
              (Q ^ ((1 : ℝ) / 2) * (H₂ : ℝ) ^ ((5 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) / R) ^ ((1 : ℝ) / 4)) +
           (H₂ : ℝ) ^ 2 / (Q * R ^ 2 * N)))
    (hτ_l : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_l * (n : ℝ) ^ (ε / 100))
    (hτ_a : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ^ B₀ ≤ C_a * (n : ℝ) ^ (ε / 100))
    {x N M Q₁ Q₂ D Q R : ℝ}
    (hx : 16 ≤ x) (hx_fouv : X_fouv ≤ x)
    (hQ₁ : (1 : ℝ) / 2 ≤ Q₁) (hQ₂ : 1 ≤ Q₂) (hN : 3 ≤ N) (hM : 1 ≤ M)
    (hQQ_hi : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21))
    (hNM_lo : c₁ * x ≤ N * M) (hNM_hi : N * M ≤ c₂ * x)
    (hN_lo : x ^ ε * Q₁ < N)
    (h1 : N ^ 6 * Q₁ ^ 3 * Q₂ ^ 2 < x ^ (2 - 15 * ε))
    (h2 : N ^ 3 * Q₁ ^ 3 * Q₂ ^ 3 < x ^ (2 - 15 * ε))
    (h3 : N ^ 3 * Q₁ ^ 3 * Q₂ ^ 4 < x ^ ((5 : ℝ) / 2 - 15 * ε))
    (h4 : Q₁ * Q₂ < x ^ ((1 : ℝ) / 2 - 2 * ε) * N ^ ((1 : ℝ) / 2))
    (hD : (1 : ℝ) / 2 ≤ D) (hD_y : D < y0Param x)
    (hQ : (1 : ℝ) / 2 ≤ Q) (hQ_lo : D * Q₁ ≤ Q) (hQ_hi : Q ≤ 2 * D * Q₁)
    (hR : (1 : ℝ) / 2 ≤ R) (hR_hi : R ≤ Q₂ / D)
    (hx_10 : (10 : ℝ) ≤ x ^ (ε / 100))
    (hx_16 : (16 : ℝ) ≤ x ^ (ε / 2))
    (hx_c2 : c₂ ≤ x ^ (ε / 2))
    (hx_y0 : y0Param x ≤ x ^ (ε / 100))
    (hx_a : 2 * (a.natAbs : ℝ) < c₁ * x)
    (hx_R : (4 : ℝ) ≤ x ^ ((10 : ℝ) / 21))
    (hx_QN : 2 * (Real.log x) ^ C_exp ≤ x ^ (99 * ε / 100))
    (hx_Δ : (Real.log x) ^ C_exp ≤ x ^ (ε / 2))
    (hx_M : (Real.log x) ^ C_exp ≤ (c₁ / 2) * x ^ ((2 : ℝ) / 3))
    (hx_H1 : 2 / c₁ < x ^ ((1 : ℝ) / 3))
    (hx_R1 : 16 / c₁ ^ 3 ≤ x ^ ((1 : ℝ) / 2))
    (hx_ax : (a.natAbs : ℝ) ≤ x ^ (ε / 5000))
    (hx_Y : (a.natAbs : ℝ) / c₁ ≤ x ^ ((1 : ℝ) / 4))
    (hx_W : 16384 * (a.natAbs : ℝ) / c₁ ≤ x)
    (hx_ME : (4 / c₁) * (Real.log x) ^ C_exp ≤ x ^ (3 * ε))
    (hx_fin : C_disp * c₂ * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * (Real.log x) ^ (A + 2) *
      Real.sqrt ((max 1 (C_l * 4 ^ (ε / 100))) ^ 2 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
        C_fouv *
        (Real.sqrt (4 / c₁) +
         2 * ((8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) + (8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) +
              (32 / c₁ ^ 3) ^ ((1 : ℝ) / 4) + (256 / c₁ ^ 5) ^ ((1 : ℝ) / 8)) +
         8 / c₁ ^ 2)) ≤ x ^ (3 * ε / 4))
    {α β : ℕ → ℂ} (hα : DivisorBounded B₀ α) (hβ : DivisorBounded B₀ β)
    (hα_r : RoughSupported (z0Param x) α) (hsw : SiegelWalfiszAt B₀ C_SW N α) :
    (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        if smoothPart (z0Param x) q₂ ∈ dyadicIoc D ∧
           smoothPart (z0Param x) q₂ * q₁ ∈ dyadicIoc Q ∧
           roughPart (z0Param x) q₂ ∈ dyadicIoc R ∧
           (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
        then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
      (C_disp * c₂ + 1) * x / (Real.log x) ^ (A + 2) := by
  have hx0 : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hR0 : 0 < R := by linarith only [hR]
  have hN0 : 0 < N := by linarith only [hN]
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hQ₁0 : 0 < Q₁ := by linarith only [hQ₁]
  have hlogx_gt1 : 1 < Real.log x := by
    have h1' : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1' hx)
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_gt1]
  obtain ⟨hN_ub, hQ12N, hQR_ub, _, _, _, _, _, _, hR_4x⟩ :=
    fouvry_shell_param_bounds hε hx hQ₁ hQ₂ hN hQQ_hi h1 h2 h3 h4 hD hD_y hx_y0 hQ hQ_hi hR hR_hi

  have hN_gt_xε2 : x ^ (ε / 2) < N := by
    have h2_le : (2 : ℝ) ≤ x ^ (ε / 2) := by linarith only [hx_16]
    have h1' : x ^ (ε / 2) ≤ x ^ ε * Q₁ := by
      have hm := mul_le_mul h2_le hQ₁ (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.rpow_nonneg hx0.le _)
      have hm2 := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hx0.le (ε / 2))
      have heq : x ^ (ε / 2) * (x ^ (ε / 2) * Q₁) = x ^ ε * Q₁ := by
        rw [← mul_assoc, ← Real.rpow_add hx0]; congr 2; ring
      linarith only [hm2, heq, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
    exact h1'.trans_lt hN_lo
  have hN16 : 16 ≤ N := hx_16.trans hN_gt_xε2.le
  have hNx : N ≤ x := by
    have h2_le : (2 : ℝ) ≤ x ^ ((2 : ℝ) / 3) := by
      have h3p : (2 : ℝ) ^ 3 ≤ (x ^ ((2 : ℝ) / 3)) ^ 3 := by
        rw [← Real.rpow_natCast (x ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hx0.le]
        have he : ((2 : ℝ) / 3) * ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by push_cast; norm_num
        rw [he, Real.rpow_natCast]; nlinarith only [hx]
      exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by positivity) h3p
    have hm := mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hx0.le ((1 : ℝ) / 3))
    rw [← Real.rpow_add hx0, show (2 : ℝ) / 3 + 1 / 3 = 1 by norm_num, Real.rpow_one] at hm
    exact hN_ub.trans hm
  have hMx : M ≤ x := by
    have h1' : x ^ (ε / 2) * M ≤ c₂ * x := (mul_le_mul_of_nonneg_right hN_gt_xε2.le hM0.le).trans hNM_hi
    have h2' : c₂ * x ≤ x ^ (ε / 2) * x := mul_le_mul_of_nonneg_right hx_c2 hx0.le
    exact le_of_mul_le_mul_left (h1'.trans h2') (Real.rpow_pos_of_pos hx0 (ε / 2))
  have hRx : R ≤ x := by
    have h1' := mul_le_mul_of_nonneg_right hx_R (Real.rpow_nonneg hx0.le ((11 : ℝ) / 21))
    rw [← Real.rpow_add hx0, show (10 : ℝ) / 21 + 11 / 21 = 1 by norm_num, Real.rpow_one] at h1'
    exact hR_4x.trans h1'
  have hQN_exp : Q * (Real.log x) ^ C_exp ≤ N := by
    have hDy : D ≤ x ^ (ε / 100) := hD_y.le.trans hx_y0
    have hQ_le : Q ≤ 2 * x ^ (ε / 100) * Q₁ := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDy (by norm_num : (0 : ℝ) ≤ 2)) hQ₁0.le
      linarith only [hQ_hi, this]
    calc Q * (Real.log x) ^ C_exp
        ≤ (2 * x ^ (ε / 100) * Q₁) * (Real.log x) ^ C_exp := mul_le_mul_of_nonneg_right hQ_le (by positivity)
      _ = x ^ (ε / 100) * (2 * (Real.log x) ^ C_exp) * Q₁ := by ring
      _ ≤ x ^ (ε / 100) * x ^ (99 * ε / 100) * Q₁ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_QN (Real.rpow_nonneg hx0.le _)) hQ₁0.le
      _ = x ^ ε * Q₁ := by rw [← Real.rpow_add hx0]; congr 2; ring
      _ ≤ N := hN_lo.le
  have hQN : Q ≤ N := by
    have h1' : (1 : ℝ) ≤ (Real.log x) ^ C_exp := one_le_pow₀ hlogx_gt1.le
    exact (le_mul_of_one_le_right hQ0.le h1').trans hQN_exp
  have hQx : Q ≤ x := hQN.trans hNx
  have hM_exp : (Real.log x) ^ C_exp ≤ M := by
    have hM_lb : c₁ * x / N ≤ M := by rw [div_le_iff₀ hN0]; linarith only [hNM_lo]
    have h1' : (c₁ / 2) * x ^ ((2 : ℝ) / 3) ≤ c₁ * x / N := by
      have hdiv : c₁ * x / (2 * x ^ ((1 : ℝ) / 3)) ≤ c₁ * x / N :=
        div_le_div_of_nonneg_left (by positivity) hN0 hN_ub
      refine le_trans (le_of_eq ?_) hdiv
      have hx_sub : x / x ^ ((1 : ℝ) / 3) = x ^ ((2 : ℝ) / 3) := by
        conv_lhs => lhs; rw [← Real.rpow_one x]
        rw [← Real.rpow_sub hx0]; congr 1; norm_num
      calc (c₁ / 2) * x ^ ((2 : ℝ) / 3) = (c₁ / 2) * (x / x ^ ((1 : ℝ) / 3)) := by rw [hx_sub]
        _ = c₁ * x / (2 * x ^ ((1 : ℝ) / 3)) := by ring
    exact hx_M.trans (h1'.trans hM_lb)
  have hlogN_ge : Real.log x ≤ (2 / ε) * Real.log N := by
    have h1' := Real.log_le_log (Real.rpow_pos_of_pos hx0 (ε / 2)) hN_gt_xε2.le
    rw [Real.log_rpow hx0] at h1'
    have h2' : (2 / ε) * (ε / 2 * Real.log x) ≤ (2 / ε) * Real.log N :=
      mul_le_mul_of_nonneg_left h1' (by positivity)
    have hid : (2 / ε) * (ε / 2 * Real.log x) = Real.log x := by field_simp [hε.ne']
    linarith only [h2', hid]
  set Δ : ℝ := N / (Real.log x) ^ C_exp
  have hΔ1 : 1 ≤ Δ := by
    dsimp only [Δ]
    rw [one_le_div (pow_pos hlogx_pos C_exp)]
    exact hx_Δ.trans hN_gt_xε2.le
  have hΔ0 : 0 < Δ := zero_lt_one.trans_le hΔ1
  have hΔN : Δ ≤ N := div_le_self hN0.le (one_le_pow₀ hlogx_gt1.le)

  set H₁ : ℕ := ⌊Q * R * x ^ (ε / 100) / M⌋₊
  have hH₁_zero : H₁ = 0 := by
    dsimp only [H₁]
    rw [Nat.floor_eq_zero]
    have hM_lb : c₁ * x / N ≤ M := by rw [div_le_iff₀ hN0]; linarith only [hNM_lo]
    have h0 : Q * R * x ^ (ε / 100) / M ≤ (1 / c₁) * (Q * R * N / x) * x ^ (ε / 100) := by
      have hdiv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ Q * R * x ^ (ε / 100) by positivity) (by positivity) hM_lb
      exact hdiv.trans_eq (by field_simp [hc₁.ne', hx0.ne', hN0.ne'])
    have h1' : Q * R * N / x ≤ 2 * x ^ (-((1 : ℝ) / 3) - 5 * ε) := by
      have hm : Q * R * N ≤ 2 * x ^ ((2 : ℝ) / 3 - 5 * ε) :=
        (mul_le_mul_of_nonneg_right hQR_ub hN0.le).trans
          ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hQ12N (by norm_num : (0 : ℝ) ≤ 2)))
      have hm2 := div_le_div_of_nonneg_right hm hx0.le
      refine hm2.trans_eq ?_
      rw [mul_div_assoc]
      conv_lhs => rhs; rhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_sub hx0]; congr 2; ring
    have h2' : (1 / c₁) * (Q * R * N / x) * x ^ (ε / 100) ≤ (2 / c₁) * x ^ (-((1 : ℝ) / 3)) := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1' (by positivity : (0 : ℝ) ≤ 1 / c₁))
        (Real.rpow_nonneg hx0.le (ε / 100))
      have hcomb : (1 / c₁) * (2 * x ^ (-((1 : ℝ) / 3) - 5 * ε)) * x ^ (ε / 100) =
          (2 / c₁) * x ^ (-((1 : ℝ) / 3) - 499 * ε / 100) := by
        calc _ = (2 / c₁) * (x ^ (-((1 : ℝ) / 3) - 5 * ε) * x ^ (ε / 100)) := by ring
          _ = _ := by rw [← Real.rpow_add hx0]; congr 2; ring
      have hle := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε] : -((1 : ℝ) / 3) - 499 * ε / 100 ≤ -((1 : ℝ) / 3)))
        (by positivity : (0 : ℝ) ≤ 2 / c₁)
      exact hm.trans (hcomb.trans_le hle)
    have h3' : (2 / c₁) * x ^ (-((1 : ℝ) / 3)) < 1 := by
      have hm := mul_lt_mul_of_pos_right hx_H1 (Real.rpow_pos_of_pos hx0 (-((1 : ℝ) / 3)))
      rwa [← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero] at hm
    exact (h0.trans h2').trans_lt h3'
  set H₂ : ℕ := ⌊Q * R ^ 2 * x ^ (ε / 100) / M⌋₊
  have hxe : x ^ (ε / 100) ≤ x := by
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε_le])
  have hH₂_le : (H₂ : ℝ) ≤ x ^ (4 : ℕ) := by
    have hfl : (H₂ : ℝ) ≤ Q * R ^ 2 * x ^ (ε / 100) / M := Nat.floor_le (by positivity)
    have hR2 : R ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hR0.le hRx 2
    have h1' : Q * R ^ 2 ≤ x * x ^ 2 := mul_le_mul hQx hR2 (sq_nonneg R) hx0.le
    have h2' : Q * R ^ 2 * x ^ (ε / 100) ≤ x ^ (4 : ℕ) := by
      have := mul_le_mul h1' hxe (Real.rpow_nonneg hx0.le _) (by positivity)
      linarith only [this, show x * x ^ 2 * x = x ^ (4 : ℕ) by ring]
    exact hfl.trans ((div_le_self (by positivity) hM).trans h2')
  have hγ_B : DivisorBounded B₀ (fun _ => (1 : ℂ)) := fun n hn => by
    simp only [norm_one]
    have h1' : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hn
    exact Real.one_le_rpow h1' (by linarith only [hB₀])
  set lam := fouvryShellLam a x M N Q₁ Q₂ D α β
  have hsum_nn : 0 ≤ ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        if smoothPart (z0Param x) q₂ ∈ dyadicIoc D ∧
           smoothPart (z0Param x) q₂ * q₁ ∈ dyadicIoc Q ∧
           roughPart (z0Param x) q₂ ∈ dyadicIoc R ∧
           (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
        then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  have hlhs_norm :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          if smoothPart (z0Param x) q₂ ∈ dyadicIoc D ∧
             smoothPart (z0Param x) q₂ * q₁ ∈ dyadicIoc Q ∧
             roughPart (z0Param x) q₂ ∈ dyadicIoc R ∧
             (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
          then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) =
      ‖∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ∑ r ∈ (dyadicIoc R).filter (fun r => Nat.Coprime r a.natAbs),
          lam q r * (1 : ℂ) *
            ∑ m ∈ dyadicIoc M, β m * ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)‖ := by
    have hid := fouvryShell_sum_identity a x M N Q₁ Q₂ D Q R α β
    rw [← hid, Complex.norm_real, Real.norm_of_nonneg hsum_nn]
  rw [hlhs_norm]
  have hdisp := hgd x Q R M N Δ hx hx_10 hQ hR hN16 hM hQx hRx hNx hMx hlogN_ge hQN_exp hM_exp
    hΔ0 le_rfl (by linarith only [hx_a, hNM_lo]) lam (fun _ => (1 : ℂ)) β α
    (fouvryShellLam_divisorBounded hB₀ α β) (fouvryShellLam_roughSupported a x M N Q₁ Q₂ D α β)
    hγ_B hβ hα hα_r hsw
  refine hdisp.trans ?_
  have hmain_le : C_disp * M * N / (Real.log x) ^ (A + 2) ≤ C_disp * c₂ * x / (Real.log x) ^ (A + 2) := by
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hlogx_pos.le _)
    have hm := mul_le_mul_of_nonneg_left hNM_hi hCdisp.le
    linarith only [hm]
  have hE1_zero : Real.sqrt ‖dispersionE1 a Q R M N H₁ lam α‖ = 0 := by
    rw [hH₁_zero, dispersionE1_eq_zero_of_H1_eq_zero, norm_zero, Real.sqrt_zero]
  have hE2_ratio := fouvry_shell_E2_bound (β := β) ha hε hε_le hc₁ hCfouv hCl hCa hfouv hτ_l hτ_a
    hx hx_fouv hQ₁ hQ₂ hN16 hM hQQ_hi hNM_lo h1 h2 h3 h4 hD hD_y hx_y0 hQ hQ_lo hQ_hi hR hR_hi
    hQx hRx hMx hNx rfl hΔ1 hΔN rfl hH₂_le hx_R1 hx_ax hx_Y hx_W hx_ME hα hα_r
  set B_fouv : ℝ := (max 1 (C_l * 4 ^ (ε / 100))) ^ 2 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
    C_fouv *
    (Real.sqrt (4 / c₁) +
     2 * ((8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) + (8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) +
          (32 / c₁ ^ 3) ^ ((1 : ℝ) / 4) + (256 / c₁ ^ 5) ^ ((1 : ℝ) / 8)) +
     8 / c₁ ^ 2)
  have hBfouv_nn : 0 ≤ B_fouv := by
    have hKl : 0 < max 1 (C_l * 4 ^ (ε / 100)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hKa : 0 < max 1 (C_a * 2 ^ (ε / 100)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp only [B_fouv]; positivity
  have hsqrt_E2 : Real.sqrt Q * Real.sqrt ‖dispersionE2 a Q R M N Δ H₂ lam α‖ / N ≤
      Real.sqrt B_fouv * x ^ (-(3 * ε / 4)) := by
    have h1' : Real.sqrt Q * Real.sqrt ‖dispersionE2 a Q R M N Δ H₂ lam α‖ / N =
        Real.sqrt (Q * ‖dispersionE2 a Q R M N Δ H₂ lam α‖ / N ^ 2) := by
      symm; rw [Real.sqrt_div (by positivity), Real.sqrt_mul hQ0.le, Real.sqrt_sq hN0.le]
    have h2' : Real.sqrt (B_fouv * x ^ (-(3 * ε / 2))) = Real.sqrt B_fouv * x ^ (-(3 * ε / 4)) := by
      rw [Real.sqrt_mul hBfouv_nn, Real.sqrt_eq_rpow (x ^ (-(3 * ε / 2))), ← Real.rpow_mul hx0.le]
      congr 2; ring
    rw [h1', ← h2']
    exact Real.sqrt_le_sqrt hE2_ratio
  have herr_le : C_disp * M * Real.sqrt Q * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) *
      (Real.sqrt ‖dispersionE1 a Q R M N H₁ lam α‖ + Real.sqrt ‖dispersionE2 a Q R M N Δ H₂ lam α‖) ≤
      x / (Real.log x) ^ (A + 2) := by
    rw [hE1_zero, zero_add]
    have hre : C_disp * M * Real.sqrt Q * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) *
        Real.sqrt ‖dispersionE2 a Q R M N Δ H₂ lam α‖ =
        (C_disp * (N * M) * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊))) *
          (Real.sqrt Q * Real.sqrt ‖dispersionE2 a Q R M N Δ H₂ lam α‖ / N) := by
      field_simp [hN0.ne']
    rw [hre]
    have hs1 := mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNM_hi hCdisp.le)
        (pow_nonneg hlogx_pos.le (2 ^ (2 * ⌈B₀⌉₊))))
      hsqrt_E2 (by positivity)
      (mul_nonneg (mul_nonneg hCdisp.le (mul_nonneg (lt_of_lt_of_le hc₁ hc₁₂).le hx0.le))
        (pow_nonneg hlogx_pos.le (2 ^ (2 * ⌈B₀⌉₊))))
    refine hs1.trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
    have hre2 : C_disp * (c₂ * x) * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) *
        (Real.sqrt B_fouv * x ^ (-(3 * ε / 4))) * (Real.log x) ^ (A + 2) =
        (C_disp * c₂ * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * (Real.log x) ^ (A + 2) * Real.sqrt B_fouv) *
          (x * x ^ (-(3 * ε / 4))) := by ring
    rw [hre2]
    have hm := mul_le_mul_of_nonneg_right hx_fin (by positivity : 0 ≤ x * x ^ (-(3 * ε / 4)))
    refine hm.trans_eq ?_
    rw [show x ^ (3 * ε / 4) * (x * x ^ (-(3 * ε / 4))) = x * (x ^ (3 * ε / 4) * x ^ (-(3 * ε / 4))) by ring,
      ← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero, mul_one]
  have hsum_eq : C_disp * c₂ * x / (Real.log x) ^ (A + 2) + x / (Real.log x) ^ (A + 2) =
      (C_disp * c₂ + 1) * x / (Real.log x) ^ (A + 2) := by ring
  linarith only [hmain_le, herr_le, hsum_eq]

private noncomputable def fouvryShellTerm (a : ℤ) (x M N Q₁ Q₂ : ℝ) (α β : ℕ → ℂ)
    (k : ℕ) (bQ bR : Bool) (q₁ q₂ : ℕ) : ℝ :=
  let D := fouvryShellD k
  let Q := fouvryShellQ D Q₁ bQ
  let R := fouvryShellR Q₂ D bR
  if (1 : ℝ) / 2 ≤ D ∧ D < y0Param x ∧ (1 : ℝ) / 2 ≤ Q ∧ (1 : ℝ) / 2 ≤ R then
    (if smoothPart (z0Param x) q₂ ∈ dyadicIoc D ∧
        smoothPart (z0Param x) q₂ * q₁ ∈ dyadicIoc Q ∧
        roughPart (z0Param x) q₂ ∈ dyadicIoc R ∧
        (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
     then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0)
  else 0

private lemma fouvryShellTerm_nonneg (a : ℤ) (x M N Q₁ Q₂ : ℝ) (α β : ℕ → ℂ)
    (k : ℕ) (bQ bR : Bool) (q₁ q₂ : ℕ) :
    0 ≤ fouvryShellTerm a x M N Q₁ Q₂ α β k bQ bR q₁ q₂ := by
  unfold fouvryShellTerm; dsimp only
  split_ifs <;> [exact norm_nonneg _; exact le_rfl; exact le_rfl]

private lemma fouvry_main_shell_cover
    {a : ℤ} {x M N Q₁ Q₂ : ℝ} (hx : 16 ≤ x) (hQ₁ : (1 : ℝ) / 2 ≤ Q₁) (hQ₂ : 1 ≤ Q₂)
    (α β : ℕ → ℂ) :
    let Qset₁ := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
    let Qset₂ := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
    let K_rng : Finset ℕ := Finset.range (⌊2 * Real.log x⌋₊ + 2)
    (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
      if (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
      then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
    ∑ k ∈ K_rng, ∑ bQ ∈ (Finset.univ : Finset Bool), ∑ bR ∈ (Finset.univ : Finset Bool),
      ∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, fouvryShellTerm a x M N Q₁ Q₂ α β k bQ bR q₁ q₂ := by
  dsimp only
  set Qset₁ := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  set Qset₂ := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
  set K_rng : Finset ℕ := Finset.range (⌊2 * Real.log x⌋₊ + 2)
  set B_set : Finset Bool := Finset.univ
  set f := fouvryShellTerm a x M N Q₁ Q₂ α β
  have hf_nn : ∀ k bQ bR q₁ q₂, 0 ≤ f k bQ bR q₁ q₂ := fouvryShellTerm_nonneg a x M N Q₁ Q₂ α β
  have hpoint : ∀ q₁ ∈ Qset₁, ∀ q₂ ∈ Qset₂,
      (if (smoothPart (z0Param x) q₂ : ℝ) < y0Param x then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
      ∑ k ∈ K_rng, ∑ bQ ∈ B_set, ∑ bR ∈ B_set, f k bQ bR q₁ q₂ := by
    intro q₁ hq₁ q₂ hq₂
    by_cases hy : (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
    · rw [ite_eq_left hy]
      have hq₁_dy : q₁ ∈ dyadicIoc Q₁ := (Finset.mem_filter.mp hq₁).1
      have hq₂_dy : q₂ ∈ dyadicIoc Q₂ := (Finset.mem_filter.mp hq₂).1
      have hq₂_pos : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp hq₂_dy).1; omega
      have hsm_pos : 1 ≤ smoothPart (z0Param x) q₂ := smoothPart_pos (z0Param x) (by omega)
      obtain ⟨k, hk_mem, hsm_dy, hD_y, hD_lo⟩ := dyadic_smooth_cover_f hx hsm_pos hy
      obtain ⟨bQ, hQ_ge, hQ_dy⟩ := binary_prod_cover_f hD_lo hQ₁ hsm_dy hq₁_dy
      obtain ⟨bR, hR_ge, hR_dy⟩ := binary_quot_cover_f (by linarith only [hQ₂]) hD_lo hq₂_dy hsm_dy
        (smoothPart_mul_roughPart (z0Param x) (by omega : q₂ ≠ 0))
      have hval : ‖bilinearDisc a (q₁ * q₂) M N α β‖ = f k bQ bR q₁ q₂ := by
        dsimp only [f, fouvryShellTerm]
        have hA : (1 : ℝ) / 2 ≤ fouvryShellD k ∧ fouvryShellD k < y0Param x ∧
            (1 : ℝ) / 2 ≤ fouvryShellQ (fouvryShellD k) Q₁ bQ ∧
            (1 : ℝ) / 2 ≤ fouvryShellR Q₂ (fouvryShellD k) bR := ⟨hD_lo, hD_y, hQ_ge, hR_ge⟩
        have hB : smoothPart (z0Param x) q₂ ∈ dyadicIoc (fouvryShellD k) ∧
            smoothPart (z0Param x) q₂ * q₁ ∈ dyadicIoc (fouvryShellQ (fouvryShellD k) Q₁ bQ) ∧
            roughPart (z0Param x) q₂ ∈ dyadicIoc (fouvryShellR Q₂ (fouvryShellD k) bR) ∧
            (smoothPart (z0Param x) q₂ : ℝ) < y0Param x := ⟨hsm_dy, hQ_dy, hR_dy, hy⟩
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




theorem propFouvry_proved : PropFouvryHyp := by
  intro a ha ε A B₀ c₁ c₂ C_SW hε hε_le hA hB₀ hc₁ hc₁₂
  have hc₂ : 0 < c₂ := by linarith only [hc₁, hc₁₂]
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  have ha_pos : (0 : ℝ) < (a.natAbs : ℝ) := by linarith only [ha1]
  obtain ⟨C_tail, hCtail, htail⟩ :=
    rough_moduli_bilinear_tail a ha ((10 : ℝ) / 21) A B₀ c₂ (by norm_num) hA hB₀ hc₂
  have hCN : 1 ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith only [hε_le]
  obtain ⟨C_exp, C_disp, hCdisp, hgd⟩ :=
    general_dispersion a (ε / 100) (A + 2) B₀ (2 / ε) C_SW
      (by positivity) (by positivity) hB₀ hCN
  obtain ⟨X_fouv, C_fouv, hXfouv16, hCfouv, hfouv⟩ :=
    fouvry_exponential (η := ε / 50) (by positivity) (by linarith only [hε_le])
  obtain ⟨C_l, hCl, hτ_l'⟩ := divisors_rpow_le_rpow (B := 1) (ε := ε / 100) zero_le_one (by positivity)
  have hτ_l : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_l * (n : ℝ) ^ (ε / 100) := fun n hn => by
    simpa using hτ_l' n hn
  obtain ⟨C_a, hCa, hτ_a⟩ :=
    divisors_rpow_le_rpow (B := B₀) (ε := ε / 100) (by linarith only [hB₀]) (by positivity)

  set E_exp : ℝ := (C_exp : ℝ) + 1
  have hEexp_pos : 0 < E_exp := by positivity
  set C_qn : ℝ := 2 * (E_exp / (99 * ε / 200)) ^ E_exp
  have hCqn_pos : 0 < C_qn := by positivity
  set C_Δ : ℝ := (E_exp / (ε / 4)) ^ E_exp
  have hCΔ_pos : 0 < C_Δ := by positivity
  set C_m : ℝ := (2 / c₁) * (E_exp / ((1 : ℝ) / 3)) ^ E_exp
  have hCm_pos : 0 < C_m := by positivity
  set C_me : ℝ := (4 / c₁) * (E_exp / (3 * ε / 2)) ^ E_exp
  have hCme_pos : 0 < C_me := by positivity
  set E_fin : ℝ := (2 ^ (2 * ⌈B₀⌉₊) : ℝ) + (A + 2)
  have hEfin_pos : 0 < E_fin := by positivity
  set B_fouv : ℝ := (max 1 (C_l * 4 ^ (ε / 100))) ^ 2 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
    C_fouv *
    (Real.sqrt (4 / c₁) +
     2 * ((8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) + (8 / c₁ ^ 2) ^ ((1 : ℝ) / 4) +
          (32 / c₁ ^ 3) ^ ((1 : ℝ) / 4) + (256 / c₁ ^ 5) ^ ((1 : ℝ) / 8)) +
     8 / c₁ ^ 2)
  have hBfouv_pos : 0 < B_fouv := by
    have hKl : 0 < max 1 (C_l * 4 ^ (ε / 100)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hKa : 0 < max 1 (C_a * 2 ^ (ε / 100)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    dsimp only [B_fouv]; positivity
  set K_fin : ℝ := C_disp * c₂ * Real.sqrt B_fouv
  have hKfin_pos : 0 < K_fin := by positivity
  set C_fin : ℝ := K_fin * (E_fin / (3 * ε / 8)) ^ E_fin
  have hCfin_pos : 0 < C_fin := by positivity
  set X1 : ℝ := max X_fouv ((10 : ℝ) ^ (1 / (ε / 100)))
  set X2 : ℝ := max 1 ((16 : ℝ) ^ (1 / (ε / 2)))
  set X3 : ℝ := max 1 (c₂ ^ (1 / (ε / 2)))
  set X4 : ℝ := max 16 (Real.exp (Real.exp (1 / (ε / 100))))
  set X5 : ℝ := max ((2 * (a.natAbs : ℝ) + 1) / c₁) (16384 * (a.natAbs : ℝ) / c₁)
  set X6 : ℝ := max 1 ((4 : ℝ) ^ (1 / ((10 : ℝ) / 21)))
  set X7 : ℝ := max 1 (C_qn ^ (1 / (99 * ε / 200)))
  set X8 : ℝ := max 1 (C_Δ ^ (1 / (ε / 4)))
  set X9 : ℝ := max 1 (C_m ^ (1 / ((1 : ℝ) / 3)))
  set X10 : ℝ := max 1 ((2 / c₁ + 1) ^ (1 / ((1 : ℝ) / 3)))
  set X11 : ℝ := max 1 ((16 / c₁ ^ 3) ^ (1 / ((1 : ℝ) / 2)))
  set X12 : ℝ := max 1 ((a.natAbs : ℝ) ^ (1 / (ε / 5000)))
  set X13 : ℝ := max 1 (((a.natAbs : ℝ) / c₁) ^ (1 / ((1 : ℝ) / 4)))
  set X14 : ℝ := max 1 (C_me ^ (1 / (3 * ε / 2)))
  set X15 : ℝ := max 1 (C_fin ^ (1 / (3 * ε / 8)))
  set XA : ℝ := max (max (max X1 X2) (max X3 X4)) (max (max X5 X6) (max X7 X8))
  set XB : ℝ := max (max (max X9 X10) (max X11 X12)) (max (max X13 X14) X15)
  set X₀ : ℝ := max XA XB
  have hX₀_ge_X1 : X1 ≤ X₀ := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hX₀_ge_X2 : X2 ≤ X₀ := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hX₀_ge_X3 : X3 ≤ X₀ := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hX₀_ge_X4 : X4 ≤ X₀ := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hX₀_ge_X5 : X5 ≤ X₀ := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hX₀_ge_X6 : X6 ≤ X₀ := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hX₀_ge_X7 : X7 ≤ X₀ := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hX₀_ge_X8 : X8 ≤ X₀ := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hX₀_ge_X9 : X9 ≤ X₀ := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hX₀_ge_X10 : X10 ≤ X₀ := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hX₀_ge_X11 : X11 ≤ X₀ := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hX₀_ge_X12 : X12 ≤ X₀ := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hX₀_ge_X13 : X13 ≤ X₀ := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hX₀_ge_X14 : X14 ≤ X₀ := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hX₀_ge_X15 : X15 ≤ X₀ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hX₀_ge_fouv : X_fouv ≤ X₀ := (le_max_left _ _).trans hX₀_ge_X1
  have hX₀_ge16 : 16 ≤ X₀ := hXfouv16.trans hX₀_ge_fouv
  obtain ⟨C_small, hCsmall, hsmall⟩ := bilinearDisc_small_x_bound hX₀_ge16 hA hB₀ hc₂
  set C : ℝ := max C_small (C_tail + 16 * (C_disp * c₂ + 1))
  have hC_pos : 0 < C := lt_of_lt_of_le hCsmall (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro x N M Q₁ Q₂ hx hQ₁ hQ₂ hN hM _hQQ_lo hQQ_hi hNM_lo hNM_hi hN_lo h1 h2 h3 h4 α β hα hβ hα_r hsw
  have hx0 : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hlogx_gt1 : 1 < Real.log x := by
    have h1' : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1' hx)
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_gt1]
  by_cases hx_le : x ≤ X₀
  · have hQQ_x : Q₁ * Q₂ ≤ x :=
      hQQ_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (11 : ℝ) / 21 ≤ 1)).trans_eq (Real.rpow_one x))
    have hsm := hsmall a x N M Q₁ Q₂ α β hx hx_le hQ₁ (by linarith only [hQ₂])
      (by linarith only [hN]) hM hQQ_x hNM_hi hα hβ
    refine hsm.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx0.le) (Real.rpow_nonneg hlogx_pos.le _))
  push Not at hx_le

  have hx_fouv : X_fouv ≤ x := hX₀_ge_fouv.trans hx_le.le
  have hx_10 : (10 : ℝ) ≤ x ^ (ε / 100) :=
    const_le_rpow_of_ge_f (by norm_num) (by positivity)
      (max_le hx1 ((le_max_right _ _).trans (hX₀_ge_X1.trans hx_le.le)))
  have hx_16 : (16 : ℝ) ≤ x ^ (ε / 2) := const_le_rpow_of_ge_f (by norm_num) (by positivity) (hX₀_ge_X2.trans hx_le.le)
  have hx_c2 : c₂ ≤ x ^ (ε / 2) := const_le_rpow_of_ge_f hc₂ (by positivity) (hX₀_ge_X3.trans hx_le.le)
  have hx_y0 : y0Param x ≤ x ^ (ε / 100) := y0Param_le_rpow_f (by positivity) (hX₀_ge_X4.trans hx_le.le)
  have hx_a : 2 * (a.natAbs : ℝ) < c₁ * x := by
    have h0 : (2 * (a.natAbs : ℝ) + 1) / c₁ < x := lt_of_le_of_lt ((le_max_left _ _).trans hX₀_ge_X5) hx_le
    have h1' : 2 * (a.natAbs : ℝ) + 1 < x * c₁ := (div_lt_iff₀ hc₁).mp h0
    linarith only [h1']
  have hx_W : 16384 * (a.natAbs : ℝ) / c₁ ≤ x := ((le_max_right _ _).trans hX₀_ge_X5).trans hx_le.le
  have hx_R : (4 : ℝ) ≤ x ^ ((10 : ℝ) / 21) := const_le_rpow_of_ge_f (by norm_num) (by norm_num) (hX₀_ge_X6.trans hx_le.le)
  have hlog_Cexp_le : (Real.log x) ^ C_exp ≤ (Real.log x) ^ E_exp := by
    rw [← Real.rpow_natCast (Real.log x) C_exp]
    exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by dsimp only [E_exp]; linarith)
  have hx_QN : 2 * (Real.log x) ^ C_exp ≤ x ^ (99 * ε / 100) := by
    have h1' := log_rpow_le_const_rpow_f hEexp_pos (by positivity : (0 : ℝ) < 99 * ε / 200) x hx1
    have h2' : C_qn ≤ x ^ (99 * ε / 200) := const_le_rpow_of_ge_f hCqn_pos (by positivity) (hX₀_ge_X7.trans hx_le.le)
    have h3' : 2 * (Real.log x) ^ C_exp ≤ C_qn * x ^ (99 * ε / 200) := by
      have hm := mul_le_mul_of_nonneg_left (hlog_Cexp_le.trans h1') (by norm_num : (0 : ℝ) ≤ 2)
      refine hm.trans_eq ?_; dsimp only [C_qn]; ring
    have h4' : C_qn * x ^ (99 * ε / 200) ≤ x ^ (99 * ε / 200) * x ^ (99 * ε / 200) :=
      mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg hx0.le _)
    have h5' : x ^ (99 * ε / 200) * x ^ (99 * ε / 200) = x ^ (99 * ε / 100) := by rw [← Real.rpow_add hx0]; congr 1; ring
    exact h3'.trans (h4'.trans_eq h5')
  have hx_Δ : (Real.log x) ^ C_exp ≤ x ^ (ε / 2) := by
    have h1' := log_rpow_le_const_rpow_f hEexp_pos (by positivity : (0 : ℝ) < ε / 4) x hx1
    have h2' : C_Δ ≤ x ^ (ε / 4) := const_le_rpow_of_ge_f hCΔ_pos (by positivity) (hX₀_ge_X8.trans hx_le.le)
    have h3' : (Real.log x) ^ C_exp ≤ C_Δ * x ^ (ε / 4) := hlog_Cexp_le.trans h1'
    have h4' : C_Δ * x ^ (ε / 4) ≤ x ^ (ε / 4) * x ^ (ε / 4) :=
      mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg hx0.le _)
    have h5' : x ^ (ε / 4) * x ^ (ε / 4) = x ^ (ε / 2) := by rw [← Real.rpow_add hx0]; congr 1; ring
    exact h3'.trans (h4'.trans_eq h5')
  have hx_M : (Real.log x) ^ C_exp ≤ (c₁ / 2) * x ^ ((2 : ℝ) / 3) := by
    have h1' := log_rpow_le_const_rpow_f hEexp_pos (by norm_num : (0 : ℝ) < (1 : ℝ) / 3) x hx1
    have h2' : C_m ≤ x ^ ((1 : ℝ) / 3) := const_le_rpow_of_ge_f hCm_pos (by norm_num) (hX₀_ge_X9.trans hx_le.le)
    have h3' : (2 / c₁) * (Real.log x) ^ C_exp ≤ C_m * x ^ ((1 : ℝ) / 3) := by
      have hm := mul_le_mul_of_nonneg_left (hlog_Cexp_le.trans h1') (by positivity : (0 : ℝ) ≤ 2 / c₁)
      refine hm.trans_eq ?_; dsimp only [C_m]; ring
    have h4' : C_m * x ^ ((1 : ℝ) / 3) ≤ x ^ ((2 : ℝ) / 3) := by
      have hm := mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg hx0.le ((1 : ℝ) / 3))
      rw [← Real.rpow_add hx0] at hm
      exact hm.trans_eq (by congr 1; norm_num)
    have h5' := mul_le_mul_of_nonneg_left (h3'.trans h4') (show (0 : ℝ) ≤ c₁ / 2 by positivity)
    refine le_trans (le_of_eq ?_) h5'
    field_simp [hc₁.ne']
  have hx_H1 : 2 / c₁ < x ^ ((1 : ℝ) / 3) := by
    have h0 : 2 / c₁ + 1 ≤ x ^ ((1 : ℝ) / 3) :=
      const_le_rpow_of_ge_f (by positivity) (by norm_num) (hX₀_ge_X10.trans hx_le.le)
    linarith only [h0]
  have hx_R1 : 16 / c₁ ^ 3 ≤ x ^ ((1 : ℝ) / 2) :=
    const_le_rpow_of_ge_f (by positivity) (by norm_num) (hX₀_ge_X11.trans hx_le.le)
  have hx_ax : (a.natAbs : ℝ) ≤ x ^ (ε / 5000) :=
    const_le_rpow_of_ge_f ha_pos (by positivity) (hX₀_ge_X12.trans hx_le.le)
  have hx_Y : (a.natAbs : ℝ) / c₁ ≤ x ^ ((1 : ℝ) / 4) :=
    const_le_rpow_of_ge_f (by positivity) (by norm_num) (hX₀_ge_X13.trans hx_le.le)
  have hx_ME : (4 / c₁) * (Real.log x) ^ C_exp ≤ x ^ (3 * ε) := by
    have h1' := log_rpow_le_const_rpow_f hEexp_pos (by positivity : (0 : ℝ) < 3 * ε / 2) x hx1
    have h2' : C_me ≤ x ^ (3 * ε / 2) := const_le_rpow_of_ge_f hCme_pos (by positivity) (hX₀_ge_X14.trans hx_le.le)
    have h3' : (4 / c₁) * (Real.log x) ^ C_exp ≤ C_me * x ^ (3 * ε / 2) := by
      have hm := mul_le_mul_of_nonneg_left (hlog_Cexp_le.trans h1') (by positivity : (0 : ℝ) ≤ 4 / c₁)
      refine hm.trans_eq ?_; dsimp only [C_me]; ring
    have h4' : C_me * x ^ (3 * ε / 2) ≤ x ^ (3 * ε / 2) * x ^ (3 * ε / 2) :=
      mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg hx0.le _)
    have h5' : x ^ (3 * ε / 2) * x ^ (3 * ε / 2) = x ^ (3 * ε) := by rw [← Real.rpow_add hx0]; congr 1; ring
    exact h3'.trans (h4'.trans_eq h5')
  have hx_fin : C_disp * c₂ * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * (Real.log x) ^ (A + 2) *
      Real.sqrt B_fouv ≤ x ^ (3 * ε / 4) := by
    have h1' := log_rpow_le_const_rpow_f hEfin_pos (by positivity : (0 : ℝ) < 3 * ε / 8) x hx1
    have h2' : C_fin ≤ x ^ (3 * ε / 8) := const_le_rpow_of_ge_f hCfin_pos (by positivity) (hX₀_ge_X15.trans hx_le.le)
    have hlog_comb : (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * (Real.log x) ^ (A + 2) = (Real.log x) ^ E_fin := by
      dsimp only [E_fin]
      rw [← Real.rpow_natCast (Real.log x) (2 ^ (2 * ⌈B₀⌉₊)), ← Real.rpow_add hlogx_pos]
      congr 1; push_cast; rfl
    have hlhs_eq : C_disp * c₂ * (Real.log x) ^ (2 ^ (2 * ⌈B₀⌉₊)) * (Real.log x) ^ (A + 2) * Real.sqrt B_fouv =
        K_fin * (Real.log x) ^ E_fin := by
      rw [← hlog_comb]; dsimp only [K_fin]; ring
    rw [hlhs_eq]
    have h3' : K_fin * (Real.log x) ^ E_fin ≤ C_fin * x ^ (3 * ε / 8) := by
      have hm := mul_le_mul_of_nonneg_left h1' hKfin_pos.le
      refine hm.trans_eq ?_; dsimp only [C_fin]; ring
    have h4' : C_fin * x ^ (3 * ε / 8) ≤ x ^ (3 * ε / 8) * x ^ (3 * ε / 8) :=
      mul_le_mul_of_nonneg_right h2' (Real.rpow_nonneg hx0.le _)
    have h5' : x ^ (3 * ε / 8) * x ^ (3 * ε / 8) = x ^ (3 * ε / 4) := by rw [← Real.rpow_add hx0]; congr 1; ring
    exact h3'.trans (h4'.trans_eq h5')

  set Qset₁ := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  set Qset₂ := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
  have hsplit :
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, ‖bilinearDisc a (q₁ * q₂) M N α β‖) =
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
        if y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ)
        then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) +
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
        if (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
        then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q₁ _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q₂ _
    by_cases hc : y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ)
    · rw [ite_eq_left hc, ite_eq_right (not_lt.mpr hc), add_zero]
    · rw [ite_eq_right hc, ite_eq_left (not_le.mp hc), zero_add]
  have htail_bd :
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
        if y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ)
        then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
      C_tail * x / (Real.log x) ^ A := by
    have hle_or :
        (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
          if y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ)
          then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
        ∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
          if y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ) ∨ y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ)
          then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0 := by
      refine Finset.sum_le_sum fun q₁ _ => Finset.sum_le_sum fun q₂ _ => ?_
      by_cases hc : y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ)
      · rw [ite_eq_left hc, ite_eq_left (Or.inr hc)]
      · rw [ite_eq_right hc]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]
    have hQQ_10 : Q₁ * Q₂ ≤ x ^ (1 - (10 : ℝ) / 21) := by
      have heq : (1 : ℝ) - 10 / 21 = 11 / 21 := by norm_num
      rw [heq]; exact hQQ_hi
    exact hle_or.trans (htail x N M Q₁ Q₂ hx hQ₁ (by linarith only [hQ₂])
      (by linarith only [hN]) hM hNM_hi hQQ_10 α β hα hβ)

  set K_rng : Finset ℕ := Finset.range (⌊2 * Real.log x⌋₊ + 2)
  set B_set : Finset Bool := Finset.univ
  have hmain_cover := fouvry_main_shell_cover (a := a) (M := M) (N := N) hx hQ₁ hQ₂ α β
  dsimp only at hmain_cover
  have hper_shell : ∀ k ∈ K_rng, ∀ bQ ∈ B_set, ∀ bR ∈ B_set,
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, fouvryShellTerm a x M N Q₁ Q₂ α β k bQ bR q₁ q₂) ≤
        (C_disp * c₂ + 1) * x / (Real.log x) ^ (A + 2) := by
    intro k _ bQ _ bR _
    unfold fouvryShellTerm; dsimp only
    by_cases hok : (1 : ℝ) / 2 ≤ fouvryShellD k ∧ fouvryShellD k < y0Param x ∧
        (1 : ℝ) / 2 ≤ fouvryShellQ (fouvryShellD k) Q₁ bQ ∧
        (1 : ℝ) / 2 ≤ fouvryShellR Q₂ (fouvryShellD k) bR
    · simp only [hok]
      obtain ⟨hD_ge, hD_y, hQ_ge, hR_ge⟩ := hok
      have hQ_lo : fouvryShellD k * Q₁ ≤ fouvryShellQ (fouvryShellD k) Q₁ bQ := by
        cases bQ <;> simp only [fouvryShellQ, Bool.false_eq_true, ↓reduceIte] <;> [exact le_rfl; nlinarith only [hD_ge, hQ₁]]
      have hQ_hi : fouvryShellQ (fouvryShellD k) Q₁ bQ ≤ 2 * fouvryShellD k * Q₁ := by
        cases bQ <;> simp only [fouvryShellQ, Bool.false_eq_true, ↓reduceIte] <;> [nlinarith only [hD_ge, hQ₁]; exact le_rfl]
      have hR_hi : fouvryShellR Q₂ (fouvryShellD k) bR ≤ Q₂ / fouvryShellD k := by
        cases bR <;> simp only [fouvryShellR, Bool.false_eq_true, ↓reduceIte]
        · have hpos : 0 < fouvryShellD k := by linarith only [hD_ge]
          rw [div_le_div_iff₀ (by positivity) hpos]; nlinarith only [hQ₂, hpos]
        · exact le_rfl
      exact fouvry_single_shell ha hε hε_le hB₀ hc₁ hc₁₂ hCdisp hCfouv hCl hCa hgd (hfouv a ha)
        hτ_l hτ_a hx hx_fouv hQ₁ hQ₂ hN hM hQQ_hi hNM_lo hNM_hi hN_lo h1 h2 h3 h4
        hD_ge hD_y hQ_ge hQ_lo hQ_hi hR_ge hR_hi
        hx_10 hx_16 hx_c2 hx_y0 hx_a hx_R hx_QN hx_Δ hx_M hx_H1 hx_R1 hx_ax hx_Y hx_W hx_ME hx_fin
        hα hβ hα_r hsw
    · simp only [hok, ite_false, Finset.sum_const_zero]
      positivity
  have hmain_bd :
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
        if (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
        then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
      16 * (C_disp * c₂ + 1) * x / (Real.log x) ^ A := by
    have hsum_le :
        (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
          if (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
          then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
        ((K_rng.card : ℝ) * 4) * ((C_disp * c₂ + 1) * x / (Real.log x) ^ (A + 2)) := by
      refine hmain_cover.trans ?_
      have h1' := Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun bQ hbQ => Finset.sum_le_sum fun bR hbR =>
        hper_shell k hk bQ hbQ bR hbR
      refine h1'.trans_eq ?_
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
    (mul_le_mul_of_nonneg_right hC_ge hx0.le) (Real.rpow_nonneg hlogx_pos.le _)))

end PropFouvry

end Conjectures.Goldbach.Maynard11over21
