import Conjectures.Goldbach.Chen1973BinaryGoldbachPrimePlusP2.Remainder

open scoped BigOperators Classical
open ChenModOne

/-- 在陈氏筛中取模数一，保留主项的素因子乘积，由总余项控制这一项的误差。 -/
theorem Conjectures.Goldbach.Chen1973BinaryGoldbachPrimePlusP2 : (letI := Classical.propDecidable;
∃ (c_ch : ℝ) (N₀ : ℕ),
  0 < c_ch ∧ 6 ≤ N₀ ∧
  ∀ N : ℕ, N₀ ≤ N → N % 2 = 0 →
    c_ch *
      (∏ r ∈ (Finset.Icc 3 N).filter (fun r : ℕ => r.Prime ∧ (r ∣ N)),
        (((r : ℝ) - 1) / ((r : ℝ) - 2))) *
      (N : ℝ) / ((Real.log (N : ℝ)) ^ 2) ≤
      ((((Finset.Icc 2 (N - 2)).filter
          (fun p : ℕ =>
            p.Prime ∧
            ((N - p).Prime ∨
             ∃ (q₁ q₂ : ℕ), q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = N - p))).card : ℝ))) := by
  classical
  change ∃ (c : ℝ) (T : ℕ), 0 < c ∧ 6 ≤ T ∧ _

  obtain ⟨C₁, hC₁, N₁, hDirect⟩ := SieveDirect.direct_sieve_lower_bound (1 / 200) (by norm_num)
  obtain ⟨C₂, hC₂, N₂, hSwitch⟩ := SieveEval.switched_sieve_upper_bound (1 / 200) (by norm_num)
  obtain ⟨N₃, hNonSq⟩ := SieveDirect.nonSquarefree_rough_small (1 / 200) (by norm_num)
  obtain ⟨C_tot, hCtot, N_bv, hNbv4, hRemSum⟩ := ChenModOne.total_rem_sum_bound hC₁ hC₂
  obtain ⟨I_D, hID⟩ : ∃ x : ℝ, x = BjsBridge.realDirectIntegral := ⟨_, rfl⟩
  obtain ⟨I_S, hIS⟩ : ∃ x : ℝ, x = BjsBridge.realSwitchIntegral := ⟨_, rfl⟩
  have hmargin : (41 / 1000 : ℝ) ≤ I_D - I_S := by
    rw [hID, hIS]
    exact CoarseAnalyticBridge.real_margin_ge
  let N_log := ⌈Real.exp (max 20 C_tot)⌉₊
  let T := max 6 (max (max N_bv N_log) (max (max N₁ N₂) N₃))
  refine ⟨ChenCore.twinConst/100, T, div_pos (lt_of_lt_of_le (by norm_num) ChenCore.twinConst_ge_half) (by norm_num),
    le_max_left .., ?_⟩
  intro N hN he
  rw [Finset.filter_congr_decidable (Finset.Icc 3 N) (fun r : ℕ => r.Prime ∧ r ∣ N)
      (fun _ => Classical.propDecidable _),
    Finset.filter_congr_decidable (Finset.Icc 2 (N - 2)) (fun p : ℕ => p.Prime ∧
      ((N-p).Prime ∨ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁*q₂ = N-p))
      (fun _ => Classical.propDecidable _)]
  have hEven : Even N := Nat.even_iff.mpr he
  have hNlim := (le_max_right 6 _).trans hN
  have hN_bv : N_bv ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hNlim
  have hN_log : N_log ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hNlim
  have hN₁ : N₁ ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hNlim
  have hN₂ : N₂ ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hNlim
  have hN₃ : N₃ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hNlim
  have hN4 := hNbv4.trans hN_bv
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlog : max 20 C_tot ≤ Real.log N := by
    rw [← Real.log_exp (max 20 C_tot)]
    apply Real.log_le_log (Real.exp_pos _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hN_log)
  have hlog20 := (le_max_left 20 C_tot).trans hlog
  have hlog_pos : 0 < Real.log N := by linarith
  let R := fun d => C₁*SieveDirect.directRemError N d + C₂*SieveEval.switchRemError N d
  have hrem : R 1 ≤ C_tot*(N:ℝ)/(Real.log N)^9 := by
    apply le_trans _ (hRemSum N hN_bv)
    apply Finset.single_le_sum (f := R)
    · intro d _
      exact add_nonneg (mul_nonneg hC₁.le (SieveDirect.directRemError_nonneg N d))
        (mul_nonneg hC₂.le (SieveEval.switchRemError_nonneg N d))
    · refine Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor ?_⟩
      simpa using Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N) : 1 ≤ (N:ℝ)) (by norm_num : (0:ℝ) ≤ 1/30)
  let d : ℕ := 1
  let a : ℕ := 0
  have hd1 : 1 ≤ d := le_rfl
  have hd30 : d^30 ≤ N := by simpa [d] using (by omega : 1 ≤ N)
  have ha : a < d := by decide
  have hcop1 : a.Coprime d := by simp [d]
  have hcop2 : (N-a).Coprime d := by simp [d]
  have hRle : R d ≤ (N:ℝ)/((d:ℝ)*(Real.log N)^4) := by
    dsimp only [d]
    simp only [Nat.cast_one,one_mul]
    apply hrem.trans
    have h₅ : C_tot ≤ (Real.log N)^5 :=
      ((le_max_right 20 C_tot).trans hlog).trans (le_self_pow₀ (by linarith) (by norm_num))
    calc C_tot*(N:ℝ)/(Real.log N)^9 ≤ (Real.log N)^5*(N:ℝ)/(Real.log N)^9 := by gcongr
         _ = _ := by field_simp
  have hpw := ChenCore.pointwise_chen_weight_ineq hEven hN4 hd1 hd30 ha hcop1 hcop2
  have hdir := hDirect N d a hN₁ hEven hd1 hd30 ha hcop1 hcop2
  have hsw := hSwitch N d a hN₂ hEven hd1 hd30 ha hcop1 hcop2
  have hnsq := hNonSq N d a hN₃ hd1 hd30 ha hcop1 hcop2
  rw [← hID] at hdir
  rw [← hIS] at hsw
  have hms_pos : 0 < ChenCore.mainScale N d := SieveDirect.mainScale_pos (by omega) hd1
  have hring_ms : (I_D - 1 / 200) * ChenCore.mainScale N d -
      (I_S + 1 / 200) * ChenCore.mainScale N d - (1 / 200) * ChenCore.mainScale N d =
      (I_D - I_S - 3 / 200) * ChenCore.mainScale N d := by ring
  have hcoef_ge : (26 / 1000 : ℝ) * ChenCore.mainScale N d ≤
      (I_D - I_S - 3 / 200) * ChenCore.mainScale N d :=
    mul_le_mul_of_nonneg_right (by linarith only [hmargin]) hms_pos.le
  have hring_split : (1 / 50 : ℝ) * ChenCore.mainScale N d +
      (6 / 1000 : ℝ) * ChenCore.mainScale N d = (26 / 1000 : ℝ) * ChenCore.mainScale N d := by ring
  have hgood_ge1 : (1 / 50 : ℝ) * ChenCore.mainScale N d +
      (6 / 1000 : ℝ) * ChenCore.mainScale N d - R d ≤ 2 * (ChenCore.goodCount N d a : ℝ) := by
    dsimp only [R]
    linarith only [hpw, hdir, hsw, hnsq, hring_ms, hcoef_ge, hring_split]
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hRem_le_ms : (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 4) ≤
      (6 / 1000 : ℝ) * ChenCore.mainScale N d := by
    have hlogsq : (400 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hlog20]
    have hstep1 : (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 4) ≤
        (1 / 400 : ℝ) * ((N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
      have hrew : (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 4) =
          ((N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) / (Real.log (N : ℝ)) ^ 2 := by
        field_simp [hdpos.ne', hlog_pos.ne']
      rw [hrew, div_eq_mul_inv, mul_comm _ ((Real.log (N : ℝ)) ^ 2)⁻¹]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [one_div]
      exact inv_anti₀ (by norm_num) hlogsq
    have hms_div := SieveDirect.mainScale_ge_div (by omega : 2 ≤ N) hd1
    have hstep2 : (1 / 400 : ℝ) * ((N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) ≤
        (6 / 1000 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by
      have hnn : 0 ≤ (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2) := by positivity
      have hrew : (6 / 1000 : ℝ) * ((1 / 2 : ℝ) * (N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) =
          (3 / 1000 : ℝ) * ((N : ℝ) / ((d : ℝ) * (Real.log (N : ℝ)) ^ 2)) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (by norm_num) hnn
    exact hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hms_div (by norm_num)))
  have hgood_ge2 : (1 / 50 : ℝ) * ChenCore.mainScale N d ≤ 2 * (ChenCore.goodCount N d a : ℝ) := by
    linarith only [hgood_ge1, hRle, hRem_le_ms]
  have hprod : (Finset.Icc 3 N).filter (fun p : ℕ => p.Prime ∧ p ∣ N) =
      N.primeFactors.filter (2 < ·) := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hlo,_⟩,hp,hd⟩
      exact ⟨⟨hp,hd,by omega⟩,by omega⟩
    · rintro ⟨⟨hp,hd,_⟩,hlo⟩
      exact ⟨⟨by omega,Nat.le_of_dvd (by omega) hd⟩,hp,hd⟩
  apply le_trans _ (show (ChenCore.goodCount N d a:ℝ) ≤ _ from by
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hm,hp,_,hr⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hm,hp,hr.imp_right ?_⟩
    rintro ⟨u,v,hu,hv,_,h⟩
    exact ⟨u,v,hu,hv,h.symm⟩)
  have hscale : (1/100:ℝ)*ChenCore.mainScale N d ≤ (ChenCore.goodCount N d a:ℝ) := by linarith only [hgood_ge2]
  apply le_trans _ hscale
  simp only [ChenCore.mainScale,ChenCore.singularFactor,d,mul_one,Nat.totient_one,Nat.cast_one,one_mul]
  apply le_of_eq
  rw [hprod]
  ring
