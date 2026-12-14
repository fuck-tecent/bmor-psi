import Conjectures.Goldbach.ChowlaTypicalLiouvilleCancellation
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuDivSquare
import Conjectures.Goldbach.ChowlaLiouvilleUniformShifts.CuAvoid

/- Adapted from Goldbach-Proofs contributors, Apache-2.0,
   ChowlaTypicalLiouvilleCancellation.lean, lines 14262–14974,
   revision 7753c16cdc34464a4a1f5045e19d1ca793d57175.
   Trim zero terms at the left endpoint, expand the positive shift q*m-h
   and use X as the independent endpoint in the error estimates. -/
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius BigOperators Classical
noncomputable section
namespace CU

private lemma trim_typeI {h q N₀ N₂ : ℕ} (hq : 1 ≤ q) (F : ℕ → ℝ)
    (hf : ∀ m : ℕ, q * m ≤ h → F m = 0) :
    (∑ m ∈ Ioc N₀ N₂, F m) = ∑ m ∈ Ioc (max N₀ (h / q)) N₂, F m := by
  symm
  refine Finset.sum_subset (Finset.Ioc_subset_Ioc (le_max_left _ _) le_rfl) ?_
  intro m hm hnm
  have hle : m ≤ h / q := by
    simp only [mem_Ioc] at hm hnm
    omega
  apply hf
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le hq).mp hle

set_option maxHeartbeats 1600000 in
/-- Type I cancellation over an arbitrary interval, uniformly in the shift. -/
lemma typeI_phiJ_liouville_bound (hGRH : GoldbachQuasiRh.q7f (1 / 2 : ℝ))
    {ε A_t : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hAt : 1 ≤ A_t) (k : ℕ) :
    ∃ H₀ : ℕ, 100 ≤ H₀ ∧ ∀ H X h : ℕ, H₀ ≤ H → h ∣ H → 1 ≤ h → h ≤ X → X ≤ H →
      (H : ℝ) * Real.exp (-((Real.log (H : ℝ)) ^ (3 / 5 : ℝ))) ≤ (X : ℝ) →
      let L : ℝ := Real.log (H : ℝ)
      let z : ℕ := ⌊Real.exp (L ^ (1 / 2 - ε / 16))⌋₊
      let P₁ : Finset ℕ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
      ∀ (J Avoid : Finset ℕ), J ⊆ range (ChowlaPoolTypeI.poolB ε H) → J.card = 3 * k →
        Avoid ⊆ range (ChowlaPoolTypeI.poolB ε H) →
      ∀ (q N₁ N₂ : ℕ), 1 ≤ q → q.Coprime h → (q : ℝ) ≤ (X : ℝ) ^ (3 / 50 : ℝ) →
        N₁ ≤ N₂ → q * N₂ < X →
        |∑ m ∈ Ioc N₁ N₂,
          if m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧
             ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (q * m - h)) ∧
              (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (q * m - h)))
          then (ArithmeticFunction.liouville (q * m - h) : ℝ) else 0| ≤
          ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t + (X : ℝ) ^ (85 / 100 : ℝ) := by
  obtain ⟨C_qkb, hCqkb, hqkb⟩ :=
    qkb_comp_div_sq (Θ := 1 / 2) (eps := 1 / 100) (by norm_num) (by norm_num) hGRH (by norm_num)
  obtain ⟨C_m, hCm, hmertens⟩ := ChowlaPoolTypeI.mertens_sum_le hGRH
  let C_R : ℝ := 50 * (A_t + 12)
  have hCR_pos : 0 < C_R := by dsimp [C_R]; linarith
  let B_poly : ℝ := (8000 * (2 * C_R + 4)) ^ 4
  obtain ⟨L₂, _, hL₂⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 2 * (2 : ℝ) ^ (3 * k) * (100 * C_qkb * (2 * C_R + 4))) (α := 2 * A_t + 4)
    (c := (1 / 1000 : ℝ)) (β := 1) (by positivity) (by norm_num) (by norm_num)
  obtain ⟨L_d, _, hLd⟩ := ChowlaPoolTypeI.exp_rpow_beats_poly
    (C := 10) (α := 2 * A_t + 4) (c := 1) (β := ε / 8) (by positivity) zero_lt_one (by linarith)
  let L_thr : ℝ := max (max (max L₂ L_d) (max B_poly 100))
    (max (Real.exp (2 * C_m + 10)) (Real.exp ((3 * (k : ℝ) + 12) * Real.log 2 + 10)))
  let H₀ : ℕ := max 100 (⌈Real.exp L_thr⌉₊ + 1)
  refine ⟨H₀, le_max_left _ _, fun H X h hH hhdvd hh_pos hhX _hXH hX_lo => ?_⟩
  dsimp only
  set L : ℝ := Real.log (H : ℝ)
  set z : ℕ := ⌊Real.exp (L ^ (1 / 2 - ε / 16))⌋₊
  set P₁ : Finset ℕ := (Icc 1 z).filter (fun p => p.Prime ∧ p.Coprime h)
  have hL_ge : L_thr ≤ L := by
    have h1 : (⌈Real.exp L_thr⌉₊ + 1 : ℕ) ≤ H := (le_max_right 100 _).trans hH
    have h2 : Real.exp L_thr ≤ (H : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp L_thr⌉₊ ≤ H by omega))
    calc L_thr = Real.log (Real.exp L_thr) := (Real.log_exp _).symm
      _ ≤ L := Real.log_le_log (Real.exp_pos _) h2
  have hL100 : 100 ≤ L := le_trans (le_trans (le_max_right B_poly 100) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge
  have hL_Bpoly : B_poly ≤ L := le_trans (le_trans (le_max_left B_poly 100) (le_trans (le_max_right _ _) (le_max_left _ _))) hL_ge
  have hL_L2 : L₂ ≤ L := le_trans (le_trans (le_max_left L₂ L_d) (le_trans (le_max_left _ _) (le_max_left _ _))) hL_ge
  have hL_Ld : L_d ≤ L := le_trans (le_trans (le_max_right L₂ L_d) (le_trans (le_max_left _ _) (le_max_left _ _))) hL_ge
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hlogL_ge : 2 * C_m + 10 ≤ Real.log L := by
    have h1 : Real.exp (2 * C_m + 10) ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
    calc 2 * C_m + 10 = Real.log (Real.exp (2 * C_m + 10)) := (Real.log_exp _).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) h1
  have hlogL_ge2 : (3 * (k : ℝ) + 12) * Real.log 2 + 10 ≤ Real.log L := by
    have h1 : Real.exp ((3 * (k : ℝ) + 12) * Real.log 2 + 10) ≤ L :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
    calc (3 * (k : ℝ) + 12) * Real.log 2 + 10 = Real.log (Real.exp ((3 * (k : ℝ) + 12) * Real.log 2 + 10)) := (Real.log_exp _).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos _) h1
  have hlogL_pos : 0 < Real.log L := by linarith [hCm]
  have hX_ge_Hhalf : Real.exp (L / 2) ≤ (X : ℝ) := by
    have hL35 : L ^ (3 / 5 : ℝ) ≤ L / 2 := by
      have hpow : (2 : ℝ) ≤ L ^ (2 / 5 : ℝ) := by
        have h1 : (2 : ℝ) ≤ 100 ^ (2 / 5 : ℝ) := by
          have : (2 : ℝ) ^ (5 : ℕ) ≤ 100 ^ (2 : ℕ) := by norm_num
          have h5 := Real.rpow_le_rpow (by positivity) this (show (0 : ℝ) ≤ 1 / 5 by norm_num)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h5
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h5
          norm_num at h5; exact h5
        exact h1.trans (Real.rpow_le_rpow (by norm_num) hL100 (by norm_num))
      have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hLpos.le (3 / 5 : ℝ))
      rw [← Real.rpow_add hLpos, show (3 / 5 : ℝ) + 2 / 5 = 1 by norm_num, Real.rpow_one] at hmul
      linarith
    have hH_eq : (H : ℝ) = Real.exp L := (Real.exp_log (Nat.cast_pos.mpr (by omega))).symm
    calc Real.exp (L / 2) ≤ Real.exp (L - L ^ (3 / 5 : ℝ)) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp L * Real.exp (-(L ^ (3 / 5 : ℝ))) := by rw [← Real.exp_add]; ring_nf
      _ = (H : ℝ) * Real.exp (-(L ^ (3 / 5 : ℝ))) := by rw [← hH_eq]
      _ ≤ (X : ℝ) := hX_lo
  have hX_posR : (0 : ℝ) < (X : ℝ) := Nat.cast_pos.mpr (hh_pos.trans hhX)
  have hX_ge1R : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hh_pos.trans hhX
  -- z ≥ 4 and D_sq = ⌊L^(2*A_t + 2)⌋₊
  have hz_ge4 : 4 ≤ z := by
    have h4 : (4 : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := by
      have hpow : (2 : ℝ) ≤ L ^ (1 / 2 - ε / 16) := by
        have h1 : (2 : ℝ) ≤ 100 ^ (1 / 4 : ℝ) := by
          have : (2 : ℝ) ^ (4 : ℕ) ≤ 100 := by norm_num
          have h4' := Real.rpow_le_rpow (by positivity) this (show (0 : ℝ) ≤ 1 / 4 by norm_num)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h4'
          norm_num at h4'; exact h4'
        exact (h1.trans (Real.rpow_le_rpow (by norm_num) hL100 (by norm_num))).trans
          (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith))
      calc (4 : ℝ) ≤ Real.exp 2 := by
            have h2 := Real.add_one_le_exp (1 : ℝ)
            have : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := by nlinarith
            rw [← Real.exp_nat_mul] at this; norm_num at this; linarith
        _ ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := Real.exp_le_exp.mpr hpow
    exact Nat.le_floor h4
  have hz_le_exp : (z : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := Nat.floor_le (Real.exp_nonneg _)
  set D_sq : ℕ := ⌊L ^ (2 * A_t + 2)⌋₊
  have hDsq_ge4 : 4 ≤ D_sq := by
    have h1 : (4 : ℝ) ≤ L ^ (2 * A_t + 2) :=
      (by linarith : (4 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)))
    exact Nat.le_floor h1
  have hDsq_ge_half : L ^ (2 * A_t + 2) / 2 ≤ (D_sq : ℝ) := by
    have h4 : (4 : ℝ) ≤ (D_sq : ℝ) := by exact_mod_cast hDsq_ge4
    linarith [Nat.lt_floor_add_one (L ^ (2 * A_t + 2))]
  have hDsq_le_rpow : (D_sq : ℝ) ≤ L ^ (2 * A_t + 2) := Nat.floor_le (by positivity)
  have hDsq_lt_exp : (D_sq : ℝ) < Real.exp (L ^ (ε / 8)) := by
    have h1 := hLd L hL_Ld
    rw [one_mul] at h1
    have h2 : L ^ (2 * A_t + 2) ≤ L ^ (2 * A_t + 4) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    have hnn : 0 < L ^ (2 * A_t + 4) := by positivity
    linarith
  have hpool_props : ∀ j < ChowlaPoolTypeI.poolB ε H, ∀ p ∈ ChowlaPoolTypeI.poolH ε H j,
      p.Prime ∧ p.Coprime h ∧ p ≤ z ∧ D_sq < p := fun j hj p hp => by
    have hb := ChowlaPoolTypeI.poolH_mem_bounds hε0 hε1 (by omega) hj hp
    have hcop_h : p.Coprime h := hb.2.1.coprime_dvd_right hhdvd
    have hp_le_exp : (p : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 16)) :=
      hb.2.2.2.trans (Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)))
    have hp_gt_D : (D_sq : ℝ) < (p : ℝ) := hDsq_lt_exp.trans hb.2.2.1
    exact ⟨hb.1, hcop_h, Nat.le_floor hp_le_exp, by exact_mod_cast hp_gt_D⟩
  -- Bonferroni truncation parameter R
  let R : ℕ := ⌈C_R * Real.log L⌉₊
  have h2R1_ge : 100 * (A_t + 12) * Real.log L ≤ ((2 * R + 1 : ℕ) : ℝ) := by
    have hR : C_R * Real.log L ≤ (R : ℝ) := Nat.le_ceil _
    dsimp only [C_R] at hR; push_cast; linarith
  have h2R1_le : ((2 * R + 1 : ℕ) : ℝ) ≤ (2 * C_R + 4) * Real.log L := by
    have hR : (R : ℝ) < C_R * Real.log L + 1 := Nat.ceil_lt_add_one (by positivity)
    push_cast; nlinarith [hlogL_ge]
  intro J Avoid hJsub hJcard hAvoid q N₀ N₂ hq hqH hq_le _hN₀ hboundX
  let N₁ := max N₀ (h / q)
  rw [trim_typeI (h := h) hq _ (by
    intro m hm
    simp [Nat.sub_eq_zero_of_le hm])]
  by_cases hN : N₁ ≤ N₂
  swap
  · rw [Finset.Ioc_eq_empty (not_lt_of_ge (le_of_not_ge hN)), sum_empty, abs_zero]
    positivity
  have hbound : h < q * (N₁ + 1) := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_of_le (le_max_right _ _))
  have hlen : ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t ≤ ((N₂ - N₀ : ℕ) : ℝ) / L ^ A_t :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le_sub_left (le_max_left _ _) _))
      (by positivity)
  refine le_trans ?_ (add_le_add hlen (le_refl ((X : ℝ) ^ (85 / 100 : ℝ))))
  have hqm_pos (m : ℕ) (hm : m ∈ Ioc N₁ N₂) : h < q * m :=
    hbound.trans_le (Nat.mul_le_mul_left q (mem_Ioc.mp hm).1)
  have hqm_lt (m : ℕ) (hm : m ∈ Ioc N₁ N₂) : q * m < X :=
    lt_of_le_of_lt (Nat.mul_le_mul_left q (mem_Ioc.mp hm).2) hboundX
  -- Step 1: Expand liouville (q * m - h) = ∑_{d ∈ Icc 1 X, d^2 ∣ q * m - h} moebius ((q * m - h) / d^2)
  -- and split into d ≤ D_sq (main) vs D_sq < d ≤ X (tail)
  let condM : ℕ → Prop := fun m =>
    m.Coprime h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧
      ((∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (q * m - h)) ∧
       (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (q * m - h)))
  have hsplit_d :
      (∑ m ∈ Ioc N₁ N₂, if condM m then (ArithmeticFunction.liouville (q * m - h) : ℝ) else 0) =
      (∑ d ∈ (Icc 1 D_sq).filter (fun d => d.Coprime h),
        ∑ m ∈ Ioc N₁ N₂, if condM m ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) +
      (∑ d ∈ (Ioc D_sq X).filter (fun d => d.Coprime h),
        ∑ m ∈ Ioc N₁ N₂, if condM m ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) := by
    have hexp_m : ∀ m ∈ Ioc N₁ N₂,
        (if condM m then (ArithmeticFunction.liouville (q * m - h) : ℝ) else 0) =
        ∑ d ∈ (Icc 1 X).filter (fun d => d.Coprime h),
          if condM m ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0 := fun m hm => by
      by_cases hc : condM m
      · rw [ite_eq_left hc]
        have hqm := hqm_pos m hm
        have hv1 : 1 ≤ q * m - h := by omega
        have hli := ChowlaLiouvilleTypeI.liouville_eq_moebius_sq_sum (q * m - h)
        rw [hli, Int.cast_sum]
        have hfilt : (q * m - h).divisors.filter (fun d => d ^ 2 ∣ q * m - h) =
            ((Icc 1 X).filter (fun d => d.Coprime h)).filter (fun d => d ^ 2 ∣ q * m - h) := by
          ext d; simp only [mem_filter, Nat.mem_divisors, mem_Icc]
          constructor
          · rintro ⟨⟨hdv, _⟩, hd2⟩
            have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdv hv1
            have hdh : d ≤ X := (Nat.le_of_dvd hv1 hdv).trans
              ((Nat.sub_le _ _).trans (hqm_lt m hm).le)
            have hdH : d.Coprime h := by
              rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne1
              obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
              have hpd : p ∣ d := hpg.trans (Nat.gcd_dvd_left d h)
              have hph : p ∣ h := hpg.trans (Nat.gcd_dvd_right d h)
              have hpsub : p ∣ q * m - h := dvd_trans (dvd_trans hpd (dvd_pow_self d two_ne_zero)) hd2
              have hpqm : p ∣ q * m := by
                rw [← Nat.sub_add_cancel hqm.le]
                exact dvd_add hpsub hph
              rcases hp.dvd_mul.mp hpqm with hpq | hpm
              · exact hp.ne_one (Nat.dvd_one.mp (hqH.gcd_eq_one ▸ Nat.dvd_gcd hpq hph))
              · exact hp.ne_one (Nat.dvd_one.mp (hc.1.gcd_eq_one ▸ Nat.dvd_gcd hpm hph))
            exact ⟨⟨⟨hd1, hdh⟩, hdH⟩, hd2⟩
          · rintro ⟨⟨⟨hd1, _⟩, _⟩, hd2⟩
            exact ⟨⟨(dvd_pow_self d two_ne_zero).trans hd2, by omega⟩, hd2⟩
        rw [hfilt, Finset.sum_filter]
        refine sum_congr rfl fun d _ => by by_cases hd2 : d ^ 2 ∣ q * m - h <;> simp [hc, hd2]
      · rw [ite_eq_right hc]; symm; refine sum_eq_zero fun d _ => ite_eq_right (fun h => hc h.1)
    rw [sum_congr rfl hexp_m, Finset.sum_comm]
    have hD_le_X : D_sq ≤ X := by
      have h1 : (D_sq : ℝ) ≤ (X : ℝ) := by
        calc (D_sq : ℝ) ≤ Real.exp (L ^ (ε / 8)) := hDsq_lt_exp.le
          _ ≤ Real.exp (L / 2) := Real.exp_le_exp.mpr (by
              have hL12 : L ^ (ε / 8) ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
              have hhalf : (2 : ℝ) ≤ L ^ (1 / 2 : ℝ) := by
                have : (2 : ℝ) ^ (2 : ℕ) ≤ L := by norm_num; linarith
                have h := Real.rpow_le_rpow (by positivity) this (show (0 : ℝ) ≤ 1 / 2 by norm_num)
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h; norm_num at h; exact h
              have hmul := mul_le_mul_of_nonneg_left hhalf (Real.rpow_nonneg hLpos.le (1 / 2 : ℝ))
              rw [← Real.rpow_add hLpos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hmul
              linarith)
          _ ≤ (X : ℝ) := hX_ge_Hhalf
      exact_mod_cast h1
    have hpart : (Icc 1 X).filter (fun d => d.Coprime h) =
        (Icc 1 D_sq).filter (fun d => d.Coprime h) ∪ (Ioc D_sq X).filter (fun d => d.Coprime h) := by
      ext d; simp only [mem_filter, mem_union, mem_Icc, mem_Ioc]; omega
    have hdisj : Disjoint ((Icc 1 D_sq).filter (fun d => d.Coprime h)) ((Ioc D_sq X).filter (fun d => d.Coprime h)) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      have := (mem_Icc.mp (mem_filter.mp h1).1).2
      have := (mem_Ioc.mp (mem_filter.mp h2).1).1; omega
    rw [hpart, Finset.sum_union hdisj]
  -- Step 2: Bound the large-d tail (d > D_sq) by (1/2)*(N₂ - N₁)/L^A_t + (1/2)*X^(85/100)
  have htail_d :
      |∑ d ∈ (Ioc D_sq X).filter (fun d => d.Coprime h),
        ∑ m ∈ Ioc N₁ N₂, if condM m ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0| ≤
      (1 / 2 : ℝ) * ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t + (1 / 2 : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ) := by
    set Rsq : ℕ := Nat.sqrt X
    have hsub_Rsq : ∀ d ∈ (Ioc D_sq X).filter (fun d => d.Coprime h), Rsq < d →
        (∑ m ∈ Ioc N₁ N₂, if condM m ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) = 0 := by
      intro d _ hd_gt
      refine sum_eq_zero fun m hm => ite_eq_right ?_
      rintro ⟨_, hd2⟩
      have hqm := hqm_pos m hm
      have hqmX := hqm_lt m hm
      have hle : d ^ 2 ≤ q * m - h := Nat.le_of_dvd (by omega) hd2
      have hsq : X < d ^ 2 := Nat.sqrt_lt'.mp hd_gt
      omega
    have hcut :
        (∑ d ∈ (Ioc D_sq X).filter (fun d => d.Coprime h),
          ∑ m ∈ Ioc N₁ N₂, if condM m ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) =
        ∑ d ∈ (Ioc D_sq Rsq).filter (fun d => d.Coprime h),
          ∑ m ∈ Ioc N₁ N₂, if condM m ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0 := by
      have hsub : (Ioc D_sq Rsq).filter (fun d => d.Coprime h) ⊆ (Ioc D_sq X).filter (fun d => d.Coprime h) := by
        intro d hd; rcases mem_filter.mp hd with ⟨hI, hcop⟩
        have hRle : Rsq ≤ X := Nat.sqrt_le_self X
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hI).1, (mem_Ioc.mp hI).2.trans hRle⟩, hcop⟩
      symm; refine Finset.sum_subset hsub fun d hd hnot => ?_
      have hd_gt : Rsq < d := by
        by_contra hle; push Not at hle
        exact hnot (mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hd).1).1, hle⟩, (mem_filter.mp hd).2⟩)
      exact hsub_Rsq d hd hd_gt
    rw [hcut]
    have hper_d : ∀ d ∈ (Ioc D_sq Rsq).filter (fun d => d.Coprime h),
        |∑ m ∈ Ioc N₁ N₂, if condM m ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0| ≤
        ((N₂ - N₁ : ℕ) : ℝ) / ((d : ℝ) ^ 2) + 1 := fun d hd => by
      have hd1 : 1 ≤ d := by have := (mem_Ioc.mp (mem_filter.mp hd).1).1; omega
      have hdH : d.Coprime h := (mem_filter.mp hd).2
      have htri : |∑ m ∈ Ioc N₁ N₂, if condM m ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0| ≤
          (((Ioc N₁ N₂).filter (fun m => 1 ∣ m ∧ d ^ 2 ∣ q * m - h)).card : ℝ) := by
        calc _ ≤ ∑ m ∈ Ioc N₁ N₂, |if condM m ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0| :=
              abs_sum_le_sum_abs _ _
          _ ≤ ∑ m ∈ Ioc N₁ N₂, if 1 ∣ m ∧ d ^ 2 ∣ q * m - h then (1 : ℝ) else 0 := by
              refine sum_le_sum fun m _ => ?_
              split_ifs with h1 h2 h2
              · exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := (q * m - h) / d ^ 2)
              · exact absurd ⟨one_dvd m, h1.2⟩ h2
              · rw [abs_zero]; norm_num
              · rw [abs_zero]
          _ = (((Ioc N₁ N₂).filter (fun m => 1 ∣ m ∧ d ^ 2 ∣ q * m - h)).card : ℝ) := by
              rw [Finset.sum_boole]
      refine htri.trans ?_
      have hc := card_double_cong_Ioc_liouv q 1 (d ^ 2) h N₁ N₂ hq le_rfl (Nat.one_le_pow 2 d hd1) (hdH.pow_left 2) hbound
      simpa [one_mul, Nat.cast_pow] using hc
    have hsum_tail :
        |∑ d ∈ (Ioc D_sq Rsq).filter (fun d => d.Coprime h),
          ∑ m ∈ Ioc N₁ N₂, if condM m ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0| ≤
        ((N₂ - N₁ : ℕ) : ℝ) * (∑ d ∈ Ioc D_sq Rsq, (1 : ℝ) / ((d : ℝ) ^ 2)) + (Rsq : ℝ) := by
      calc _ ≤ ∑ d ∈ (Ioc D_sq Rsq).filter (fun d => d.Coprime h), (((N₂ - N₁ : ℕ) : ℝ) / ((d : ℝ) ^ 2) + 1) :=
            (abs_sum_le_sum_abs _ _).trans (sum_le_sum hper_d)
        _ = ((N₂ - N₁ : ℕ) : ℝ) * (∑ d ∈ (Ioc D_sq Rsq).filter (fun d => d.Coprime h), (1 : ℝ) / ((d : ℝ) ^ 2)) +
              (((Ioc D_sq Rsq).filter (fun d => d.Coprime h)).card : ℝ) := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
            congr 1; refine sum_congr rfl fun d _ => by ring
        _ ≤ ((N₂ - N₁ : ℕ) : ℝ) * (∑ d ∈ Ioc D_sq Rsq, (1 : ℝ) / ((d : ℝ) ^ 2)) + (Rsq : ℝ) := by
            refine add_le_add ?_ ?_
            · exact mul_le_mul_of_nonneg_left
                (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity) (Nat.cast_nonneg _)
            · have hc : ((Ioc D_sq Rsq).filter (fun d => d.Coprime h)).card ≤ Rsq :=
                (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
              exact_mod_cast hc
    -- Telescoping bound ∑_{d ∈ Ioc D_sq Rsq} 1/d^2 ≤ 1 / D_sq
    have hinv_tail : ∑ d ∈ Ioc D_sq Rsq, (1 : ℝ) / ((d : ℝ) ^ 2) ≤ 1 / (D_sq : ℝ) := by
      by_cases hDR : D_sq ≤ Rsq
      · have hle : ∑ d ∈ Ioc D_sq Rsq, (1 : ℝ) / ((d : ℝ) ^ 2) ≤
            ∑ d ∈ Ioc D_sq Rsq, ((1 : ℝ) / ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / (d : ℝ)) := by
          refine sum_le_sum fun d hd => ?_
          have hd2 : 2 ≤ d := by have := (mem_Ioc.mp hd).1; omega
          have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
          have hsub : (1 : ℝ) / ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / (d : ℝ) = 1 / (((d - 1 : ℕ) : ℝ) * (d : ℝ)) := by
            have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_sub (by omega)
            rw [hcast]; field_simp [hd_pos.ne', (show (d : ℝ) - 1 ≠ 0 by linarith)]; ring
          rw [hsub]
          exact one_div_le_one_div_of_le (mul_pos hd1_pos hd_pos) (by
            have : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
            nlinarith)
        have htele : ∀ n : ℕ, D_sq ≤ n →
            ∑ d ∈ Ioc D_sq n, ((1 : ℝ) / ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / (d : ℝ)) =
              (1 : ℝ) / (D_sq : ℝ) - (1 : ℝ) / (n : ℝ) := by
          intro n hn
          induction n with
          | zero => omega
          | succ m ihm =>
            rcases Nat.eq_or_lt_of_le hn with heq | hlt
            · rw [← heq, Finset.Ioc_self, sum_empty, sub_self]
            · have hI : Ioc D_sq (m + 1) = insert (m + 1) (Ioc D_sq m) := by
                ext x; simp only [mem_Ioc, mem_insert]; omega
              have hnm : m + 1 ∉ Ioc D_sq m := by simp
              rw [hI, Finset.sum_insert hnm, ihm (by omega)]
              have : m + 1 - 1 = m := by omega
              rw [this]; ring
        rw [htele Rsq hDR] at hle
        have hnn : (0 : ℝ) ≤ 1 / (Rsq : ℝ) := by positivity
        linarith
      · rw [Finset.Ioc_eq_empty (by omega), sum_empty]; positivity
    have h1_part : ((N₂ - N₁ : ℕ) : ℝ) * (1 / (D_sq : ℝ)) ≤ (1 / 2 : ℝ) * ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t := by
      have hdiv : 1 / (D_sq : ℝ) ≤ (1 / 2 : ℝ) / L ^ A_t := by
        rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Real.rpow_pos_of_pos hLpos _), one_mul]
        have hL2 : (4 : ℝ) * L ^ A_t ≤ L ^ (2 * A_t + 2) := by
          have heq : L ^ (2 * A_t + 2) = L ^ (A_t + 2) * L ^ A_t := by rw [← Real.rpow_add hLpos]; congr 1; ring
          rw [heq]
          have h4 : (4 : ℝ) ≤ L ^ (A_t + 2) :=
            (by linarith : (4 : ℝ) ≤ L).trans ((Real.rpow_one L).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)))
          exact mul_le_mul_of_nonneg_right h4 (by positivity)
        linarith
      calc ((N₂ - N₁ : ℕ) : ℝ) * (1 / (D_sq : ℝ))
          ≤ ((N₂ - N₁ : ℕ) : ℝ) * ((1 / 2 : ℝ) / L ^ A_t) := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg _)
        _ = (1 / 2 : ℝ) * ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t := by ring
    have h2_part : (Rsq : ℝ) ≤ (1 / 2 : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ) := by
      have hRle : (Rsq : ℝ) ≤ (X : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr (by rw [sq]; exact_mod_cast Nat.sqrt_le X)
      have h2le : (2 : ℝ) ≤ (X : ℝ) ^ (35 / 100 : ℝ) := by
        have h1 : (2 : ℝ) ≤ Real.exp ((35 / 100 : ℝ) * (L / 2)) := by
          linarith [Real.add_one_le_exp ((35 / 100 : ℝ) * (L / 2))]
        have h2 : Real.exp ((35 / 100 : ℝ) * (L / 2)) = (Real.exp (L / 2)) ^ (35 / 100 : ℝ) := by
          rw [← Real.exp_mul]; congr 1; ring
        exact h1.trans (h2.le.trans (Real.rpow_le_rpow (Real.exp_nonneg _) hX_ge_Hhalf (by norm_num)))
      have hmul := mul_le_mul_of_nonneg_left h2le (Real.rpow_nonneg hX_posR.le (1 / 2 : ℝ))
      rw [← Real.rpow_add hX_posR, show (1 / 2 : ℝ) + 35 / 100 = 85 / 100 by norm_num] at hmul
      linarith
    calc _ ≤ ((N₂ - N₁ : ℕ) : ℝ) * (∑ d ∈ Ioc D_sq Rsq, (1 : ℝ) / ((d : ℝ) ^ 2)) + (Rsq : ℝ) := hsum_tail
      _ ≤ ((N₂ - N₁ : ℕ) : ℝ) * (1 / (D_sq : ℝ)) + (Rsq : ℝ) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hinv_tail (Nat.cast_nonneg _)) le_rfl
      _ ≤ (1 / 2 : ℝ) * ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t + (1 / 2 : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ) := by
          exact add_le_add h1_part h2_part
  -- Step 3: Per-d bound for each d ∈ Icc 1 D_sq with d.Coprime h
  have hper_d_main : ∀ d ∈ (Icc 1 D_sq).filter (fun d => d.Coprime h),
      |∑ m ∈ Ioc N₁ N₂, if condM m ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0| ≤
      ((N₂ - N₁ : ℕ) : ℝ) / ((d : ℝ) ^ 2) / (4 * L ^ A_t) +
      (1 / 2 : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ) / (D_sq : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hd_le_D : d ≤ D_sq := (mem_Icc.mp (mem_filter.mp hd).1).2
    have hdH : d.Coprime h := (mem_filter.mp hd).2
    -- Inclusion-exclusion over J' ∈ J.powerset
    have hexpand :
        (∑ m ∈ Ioc N₁ N₂, if condM m ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) =
        ∑ J' ∈ J.powerset, (-1 : ℝ) ^ J'.card *
          ∑ m ∈ Ioc N₁ N₂,
            if m.Coprime h ∧ d ^ 2 ∣ q * m - h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧
               (∀ p ∈ (J' ∪ Avoid).biUnion (ChowlaPoolTypeI.poolH ε H), ¬ p ∣ q * m - h)
            then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0 := by
      simp_rw [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun m _ => ?_
      have hphi := ChowlaPoolTypeI.phiJ_indicator_expand (ChowlaPoolTypeI.hitH ε H) J Avoid (q * m - h)
      by_cases hbase : m.Coprime h ∧ d ^ 2 ∣ q * m - h ∧ (∀ p ∈ P₁, ¬ p ∣ m)
      · have hbase_if :
            (if condM m ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0) =
            (moebius ((q * m - h) / d ^ 2) : ℝ) *
              (if (∀ j ∈ J, ChowlaPoolTypeI.hitH ε H j (q * m - h)) ∧
                  (∀ j ∈ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (q * m - h)) then (1 : ℝ) else 0) := by
          dsimp only [condM]; split_ifs with h1 h2 h2
          · ring
          · exact absurd h1.1.2.2 h2
          · exact absurd ⟨⟨hbase.1, hbase.2.2, h2⟩, hbase.2.1⟩ h1
          · ring
        rw [hbase_if, hphi, mul_sum]
        refine sum_congr rfl fun J' _ => ?_
        have hcond_iff :
            (∀ j ∈ J' ∪ Avoid, ¬ ChowlaPoolTypeI.hitH ε H j (q * m - h)) ↔
            (∀ p ∈ (J' ∪ Avoid).biUnion (ChowlaPoolTypeI.poolH ε H), ¬ p ∣ q * m - h) := by
          constructor
          · intro hall p hp hdvd
            rcases mem_biUnion.mp hp with ⟨j, hj, hpj⟩
            exact hall j hj ((ChowlaPoolTypeI.hitH_iff_exists_poolH ε H j (q * m - h)).mpr ⟨p, hpj, hdvd⟩)
          · intro hall j hj hhit
            rcases (ChowlaPoolTypeI.hitH_iff_exists_poolH ε H j (q * m - h)).mp hhit with ⟨p, hpj, hdvd⟩
            exact hall p (mem_biUnion.mpr ⟨j, hj, hpj⟩) hdvd
        split_ifs with h1 h2 h2
        · ring
        · exact absurd ⟨hbase.1, hbase.2.1, hbase.2.2, hcond_iff.mp h1⟩ h2
        · exact absurd (hcond_iff.mpr h2.2.2.2) h1
        · ring
      · have hlhs0 : ¬ (condM m ∧ d ^ 2 ∣ q * m - h) := fun h => hbase ⟨h.1.1, h.2, h.1.2.1⟩
        rw [ite_eq_right hlhs0]; symm; refine sum_eq_zero fun J' _ => ?_
        have hrhs0 : ¬ (m.Coprime h ∧ d ^ 2 ∣ q * m - h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧
            ∀ p ∈ (J' ∪ Avoid).biUnion (ChowlaPoolTypeI.poolH ε H), ¬ p ∣ q * m - h) :=
          fun h => hbase ⟨h.1, h.2.1, h.2.2.1⟩
        rw [ite_eq_right hrhs0, mul_zero]
    rw [hexpand]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hterm_le : ∀ J' ∈ J.powerset,
        |(-1 : ℝ) ^ J'.card *
          ∑ m ∈ Ioc N₁ N₂,
            if m.Coprime h ∧ d ^ 2 ∣ q * m - h ∧ (∀ p ∈ P₁, ¬ p ∣ m) ∧
               (∀ p ∈ (J' ∪ Avoid).biUnion (ChowlaPoolTypeI.poolH ε H), ¬ p ∣ q * m - h)
            then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0| ≤
        ((N₂ - N₁ : ℕ) : ℝ) / ((d : ℝ) ^ 2) / ((2 : ℝ) ^ (3 * k) * (4 * L ^ A_t)) +
        (1 / 2 : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ) / ((2 : ℝ) ^ (3 * k) * (D_sq : ℝ)) := by
      intro J' hJ'
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      set P₂ : Finset ℕ := (J' ∪ Avoid).biUnion (ChowlaPoolTypeI.poolH ε H)
      have hP₁ : ∀ p ∈ P₁, p.Prime ∧ p.Coprime h := fun p hp => (mem_filter.mp hp).2
      have hP₁_le : ∀ p ∈ P₁, p ≤ z := fun p hp => (mem_Icc.mp (mem_filter.mp hp).1).2
      have hP₂_all : ∀ p ∈ P₂, p.Prime ∧ p.Coprime h ∧ p ≤ z ∧ d < p := fun p hp => by
        rcases mem_biUnion.mp hp with ⟨j, hj, hpj⟩
        have hjB : j < ChowlaPoolTypeI.poolB ε H := by
          rcases mem_union.mp hj with hj1 | hj2
          · exact mem_range.mp (hJsub (mem_powerset.mp hJ' hj1))
          · exact mem_range.mp (hAvoid hj2)
        have hpp := hpool_props j hjB p hpj
        exact ⟨hpp.1, hpp.2.1, hpp.2.2.1, lt_of_le_of_lt hd_le_D hpp.2.2.2⟩
      have hbound_da := typeI_double_avoid_div_sq_bound hCqkb hqkb hP₁
        (fun p hp => ⟨(hP₂_all p hp).1, (hP₂_all p hp).2.1, (hP₂_all p hp).2.2.2⟩)
        hq hd1 hh_pos hqH hdH hN hbound (by omega) hP₁_le (fun p hp => (hP₂_all p hp).2.2.1) (R := R)
      dsimp only at hbound_da
      set U : Finset (Bool × ℕ) := P₁.image (fun p => (false, p)) ∪ P₂.image (fun p => (true, p))
      set T := U.powerset.filter (fun t => t.card ≤ 2 * R)
      -- Bound 1: Bonferroni tail
      have hSU_le : (∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ) ≤ 9 * Real.log L := by
        have hsub1 : P₁ ⊆ (Icc 1 z).filter Nat.Prime := fun p hp =>
          mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.1⟩
        have hsub2 : P₂ ⊆ (Icc 1 z).filter Nat.Prime := fun p hp =>
          mem_filter.mpr ⟨mem_Icc.mpr ⟨(hP₂_all p hp).1.one_le, (hP₂_all p hp).2.2.1⟩, (hP₂_all p hp).1⟩
        have hmz := hmertens z hz_ge4
        have hlogz : Real.log (z : ℝ) ≤ L := by
          calc Real.log (z : ℝ) ≤ Real.log (Real.exp (L ^ (1 / 2 - ε / 16))) :=
                Real.log_le_log (Nat.cast_pos.mpr (by omega)) hz_le_exp
            _ = L ^ (1 / 2 - ε / 16) := Real.log_exp _
            _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
            _ = L := Real.rpow_one L
        have hllz : Real.log (Real.log (z : ℝ)) ≤ Real.log L :=
          Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < z))) hlogz
        have hs1 : ∑ p ∈ P₁, (1 : ℝ) / (p : ℝ) ≤ 4 * Real.log L + C_m :=
          (sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => by positivity).trans (by linarith)
        have hs2 : ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ) ≤ 4 * Real.log L + C_m :=
          (sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ => by positivity).trans (by linarith)
        linarith [hlogL_ge]
      have htail_le :
          ((N₂ - N₁ : ℕ) : ℝ) / ((d : ℝ) ^ 2) *
            ((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ^ (2 * R + 1) /
              ((2 * R + 1).factorial : ℝ) ≤
          ((N₂ - N₁ : ℕ) : ℝ) / ((d : ℝ) ^ 2) / ((2 : ℝ) ^ (3 * k) * (4 * L ^ A_t)) := by
        have hfac := ChowlaPoolTypeI.nat_factorial_ge_div_three_pow (2 * R + 1)
        have hratio : ((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) /
            (((2 * R + 1 : ℕ) : ℝ) / 3) ≤ Real.exp (-1) := by
          have hden_pos : 0 < ((2 * R + 1 : ℕ) : ℝ) / 3 := by positivity
          rw [div_le_iff₀ hden_pos]
          have he1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
            rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
          have h3 : 81 * Real.log L ≤ ((2 * R + 1 : ℕ) : ℝ) := by nlinarith only [h2R1_ge, hAt, hlogL_pos]
          have hprod : 9 * Real.log L ≤ Real.exp (-1) * (((2 * R + 1 : ℕ) : ℝ) / 3) :=
            (by linarith only [h3] : 9 * Real.log L ≤ (1 / 3 : ℝ) * (((2 * R + 1 : ℕ) : ℝ) / 3)).trans
              (mul_le_mul_of_nonneg_right he1 hden_pos.le)
          linarith only [hSU_le, hprod]
        have hpow_le : (((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ^ (2 * R + 1)) /
            ((2 * R + 1).factorial : ℝ) ≤ ((2 : ℝ) ^ (3 * k) * (4 * L ^ A_t))⁻¹ := by
          have h1 : (((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ^ (2 * R + 1)) /
              ((2 * R + 1).factorial : ℝ) ≤ Real.exp (-((2 * R + 1 : ℕ) : ℝ)) := by
            have hdiv_pos : (0 : ℝ) < (((2 * R + 1 : ℕ) : ℝ) / 3) ^ (2 * R + 1) := by positivity
            calc _ ≤ (((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ^ (2 * R + 1)) /
                    ((((2 * R + 1 : ℕ) : ℝ) / 3) ^ (2 * R + 1)) :=
                  div_le_div_of_nonneg_left (by positivity) hdiv_pos hfac
              _ = (((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) /
                    (((2 * R + 1 : ℕ) : ℝ) / 3)) ^ (2 * R + 1) := (div_pow _ _ _).symm
              _ ≤ (Real.exp (-1)) ^ (2 * R + 1) := pow_le_pow_left₀ (by positivity) hratio _
              _ = Real.exp (-((2 * R + 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          refine h1.trans ?_
          have hlog_prod : Real.log ((2 : ℝ) ^ (3 * k) * (4 * L ^ A_t)) =
              (3 * (k : ℝ) + 2) * Real.log 2 + A_t * Real.log L := by
            have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
            rw [h4, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
              Real.log_pow, Real.log_pow, Real.log_rpow hLpos]
            push_cast; ring
          have hexp_eq : ((2 : ℝ) ^ (3 * k) * (4 * L ^ A_t))⁻¹ =
              Real.exp (-((3 * (k : ℝ) + 2) * Real.log 2 + A_t * Real.log L)) := by
            rw [Real.exp_neg, ← hlog_prod, Real.exp_log (by positivity)]
          rw [hexp_eq, Real.exp_le_exp]
          have h3k_le : (3 * (k : ℝ) + 2) * Real.log 2 ≤ Real.log L := by
            have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
            nlinarith only [hlogL_ge2, hlog2_nn]
          nlinarith only [h2R1_ge, hAt, hlogL_pos, h3k_le]
        calc ((N₂ - N₁ : ℕ) : ℝ) / ((d : ℝ) ^ 2) *
              ((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ^ (2 * R + 1) /
                ((2 * R + 1).factorial : ℝ)
            = ((N₂ - N₁ : ℕ) : ℝ) / ((d : ℝ) ^ 2) *
              (((∑ p ∈ P₁, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ^ (2 * R + 1) /
                ((2 * R + 1).factorial : ℝ)) := by ring
          _ ≤ ((N₂ - N₁ : ℕ) : ℝ) / ((d : ℝ) ^ 2) * ((2 : ℝ) ^ (3 * k) * (4 * L ^ A_t))⁻¹ :=
              mul_le_mul_of_nonneg_left hpow_le (by positivity)
          _ = ((N₂ - N₁ : ℕ) : ℝ) / ((d : ℝ) ^ 2) / ((2 : ℝ) ^ (3 * k) * (4 * L ^ A_t)) := by ring
      -- Bound 2: U.powersetCard + T.card * qkb ≤ (1/2) * X^(85/100) / (2^(3k) * D_sq)
      have hU_card : U.card ≤ 2 * z := by
        have h1 : P₁.card ≤ z := (card_le_card (filter_subset _ _)).trans (by simp)
        have h2 : P₂.card ≤ z := (card_le_card (fun p hp =>
          mem_Icc.mpr ⟨(hP₂_all p hp).1.one_le, (hP₂_all p hp).2.2.1⟩)).trans (by simp)
        calc U.card ≤ (P₁.image (fun p => (false, p))).card + (P₂.image (fun p => (true, p))).card := card_union_le _ _
          _ ≤ P₁.card + P₂.card := add_le_add card_image_le card_image_le
          _ ≤ 2 * z := by omega
      have h2z_pow : ((2 * z : ℕ) : ℝ) ^ (2 * R + 1) ≤ Real.exp (L / 1000) := by
        have h2z_le : ((2 * z : ℕ) : ℝ) ≤ Real.exp (2 * L ^ (1 / 2 - ε / 16)) := by
          have h2_le : (2 : ℝ) ≤ Real.exp (L ^ (1 / 2 - ε / 16)) := by
            have : (4 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz_ge4
            linarith [hz_le_exp]
          calc ((2 * z : ℕ) : ℝ) = 2 * (z : ℝ) := by push_cast; ring
            _ ≤ Real.exp (L ^ (1 / 2 - ε / 16)) * Real.exp (L ^ (1 / 2 - ε / 16)) :=
                mul_le_mul h2_le hz_le_exp (by positivity) (by positivity)
            _ = Real.exp (2 * L ^ (1 / 2 - ε / 16)) := by rw [← Real.exp_add]; ring_nf
        have hexp_le : ((2 * R + 1 : ℕ) : ℝ) * (2 * L ^ (1 / 2 - ε / 16)) ≤ L / 1000 := by
          have hlog_le : Real.log L ≤ 4 * L ^ (1 / 4 : ℝ) := by
            have h1 : Real.log (L ^ (1 / 4 : ℝ)) ≤ L ^ (1 / 4 : ℝ) := by
              linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos (1 / 4 : ℝ))]
            rw [Real.log_rpow hLpos] at h1; linarith
          have hhalf_le : L ^ (1 / 2 - ε / 16) ≤ L ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
          have hL14_ge : 8000 * (2 * C_R + 4) ≤ L ^ (1 / 4 : ℝ) := by
            have h1 : ((8000 * (2 * C_R + 4)) ^ 4) ^ (1 / 4 : ℝ) ≤ L ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hL_Bpoly (by norm_num)
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h1
            norm_num at h1; exact h1
          have hprod1 : ((2 * R + 1 : ℕ) : ℝ) * (2 * L ^ (1 / 2 - ε / 16)) ≤
              (8 * (2 * C_R + 4)) * L ^ (3 / 4 : ℝ) := by
            have ha := h2R1_le.trans (mul_le_mul_of_nonneg_left hlog_le (by positivity))
            have hb : 2 * L ^ (1 / 2 - ε / 16) ≤ 2 * L ^ (1 / 2 : ℝ) := by linarith
            calc _ ≤ ((2 * C_R + 4) * (4 * L ^ (1 / 4 : ℝ))) * (2 * L ^ (1 / 2 : ℝ)) :=
                  mul_le_mul ha hb (by positivity) (by positivity)
              _ = (8 * (2 * C_R + 4)) * (L ^ (1 / 4 : ℝ) * L ^ (1 / 2 : ℝ)) := by ring
              _ = (8 * (2 * C_R + 4)) * L ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hLpos]; norm_num
          have hprod2 : (8 * (2 * C_R + 4)) * L ^ (3 / 4 : ℝ) ≤ (1 / 1000 : ℝ) * (L ^ (1 / 4 : ℝ) * L ^ (3 / 4 : ℝ)) := by
            have h1 : 8 * (2 * C_R + 4) ≤ (1 / 1000 : ℝ) * L ^ (1 / 4 : ℝ) := by linarith
            calc _ ≤ ((1 / 1000 : ℝ) * L ^ (1 / 4 : ℝ)) * L ^ (3 / 4 : ℝ) :=
                  mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = _ := by ring
          rw [← Real.rpow_add hLpos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one] at hprod2
          linarith
        calc ((2 * z : ℕ) : ℝ) ^ (2 * R + 1)
            ≤ (Real.exp (2 * L ^ (1 / 2 - ε / 16))) ^ (2 * R + 1) := pow_le_pow_left₀ (by positivity) h2z_le _
          _ = Real.exp (((2 * R + 1 : ℕ) : ℝ) * (2 * L ^ (1 / 2 - ε / 16))) := by rw [← Real.exp_nat_mul]
          _ ≤ Real.exp (L / 1000) := Real.exp_le_exp.mpr hexp_le
      have hpow_card_le : ((U.powersetCard (2 * R + 1)).card : ℝ) ≤ Real.exp (L / 1000) := by
        have hnat : (U.powersetCard (2 * R + 1)).card ≤ (2 * z) ^ (2 * R + 1) := by
          rw [card_powersetCard]
          exact (Nat.choose_le_pow U.card (2 * R + 1)).trans (Nat.pow_le_pow_left hU_card _)
        exact (Nat.cast_le.mpr hnat).trans (by rw [Nat.cast_pow]; exact h2z_pow)
      have hT_card_le : (T.card : ℝ) ≤ ((2 * C_R + 4) * L) * Real.exp (L / 1000) := by
        have h2R1_L : ((2 * R + 1 : ℕ) : ℝ) ≤ (2 * C_R + 4) * L :=
          h2R1_le.trans (mul_le_mul_of_nonneg_left (by linarith only [Real.log_le_sub_one_of_pos hLpos]) (by positivity))
        rcases Nat.eq_zero_or_pos U.card with hU0 | hUpos
        · have hT1 : (T.card : ℝ) ≤ 1 := by
            exact_mod_cast (card_le_card (filter_subset _ _)).trans (by rw [card_powerset, hU0]; norm_num)
          have h1 : 1 ≤ (2 * C_R + 4) * L := by nlinarith only [hCR_pos, hL100]
          have h2 : 1 ≤ Real.exp (L / 1000) := Real.one_le_exp (by positivity)
          nlinarith only [hT1, h1, h2]
        · have hT1 := ChowlaPoolTypeI.card_powerset_le_of_le U (2 * R) hUpos
          have hU_pow : (U.card : ℝ) ^ (2 * R) ≤ ((2 * z : ℕ) : ℝ) ^ (2 * R + 1) := by
            have h1 : U.card ^ (2 * R) ≤ (2 * z) ^ (2 * R + 1) :=
              (Nat.pow_le_pow_left hU_card _).trans (Nat.pow_le_pow_right (by omega) (by omega))
            exact_mod_cast h1
          exact hT1.trans (mul_le_mul h2R1_L (hU_pow.trans h2z_pow) (by positivity) (by positivity))
      have hz2R_le : (z : ℝ) ^ (2 * R) ≤ Real.exp (L / 1000) := by
        have hnat : z ^ (2 * R) ≤ (2 * z) ^ (2 * R + 1) :=
          (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        rw [← Nat.cast_pow]; exact (Nat.cast_le.mpr hnat).trans (by rw [Nat.cast_pow]; exact h2z_pow)
      have hqkb_term :
          (T.card : ℝ) * C_qkb * ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ) *
            ((q * N₂ + h : ℕ) : ℝ) ^ (76 / 100 : ℝ) ≤
          ((2 * C_R + 4) * L * C_qkb * 2) * Real.exp (2 * L / 1000) * (X : ℝ) ^ (78 / 100 : ℝ) := by
        have hfactor1 : ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ) ≤
            Real.exp (L / 1000) * (X : ℝ) ^ (2 / 100 : ℝ) := by
          have hinner : (q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ) ≤
              (Real.exp (L / 1000)) ^ (100 : ℕ) * (X : ℝ) ^ (2 : ℝ) := by
            have hexp100 : Real.exp (L / 1000) ≤ (Real.exp (L / 1000)) ^ (100 : ℕ) :=
              le_self_pow₀ (Real.one_le_exp (by positivity)) (by norm_num)
            have hqh : (q : ℝ) * (h : ℝ) ≤ (X : ℝ) ^ (2 : ℝ) := by
              calc (q : ℝ) * (h : ℝ) ≤ (X : ℝ) ^ (3 / 50 : ℝ) * (X : ℝ) ^ (1 : ℝ) := by
                    rw [Real.rpow_one]; exact mul_le_mul hq_le (Nat.cast_le.mpr hhX) (by positivity) (by positivity)
                _ = (X : ℝ) ^ (53 / 50 : ℝ) := by rw [← Real.rpow_add hX_posR]; norm_num
                _ ≤ (X : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX_ge1R (by norm_num)
            calc (q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ) = (z : ℝ) ^ (2 * R) * ((q : ℝ) * (h : ℝ)) := by ring
              _ ≤ (Real.exp (L / 1000)) ^ (100 : ℕ) * (X : ℝ) ^ (2 : ℝ) :=
                  mul_le_mul (hz2R_le.trans hexp100) hqh (by positivity) (by positivity)
          calc ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ)
              ≤ ((Real.exp (L / 1000)) ^ (100 : ℕ) * (X : ℝ) ^ (2 : ℝ)) ^ (1 / 100 : ℝ) :=
                Real.rpow_le_rpow (by positivity) hinner (by norm_num)
            _ = ((Real.exp (L / 1000)) ^ (100 : ℕ)) ^ (1 / 100 : ℝ) * ((X : ℝ) ^ (2 : ℝ)) ^ (1 / 100 : ℝ) :=
                Real.mul_rpow (by positivity) (by positivity)
            _ = Real.exp (L / 1000) * (X : ℝ) ^ (2 / 100 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.exp_nonneg _), ← Real.rpow_mul hX_posR.le]; norm_num
        have hfactor2 : ((q * N₂ + h : ℕ) : ℝ) ^ (76 / 100 : ℝ) ≤ 2 * (X : ℝ) ^ (76 / 100 : ℝ) := by
          have hend : q * N₂ + h ≤ 2 * X := by omega
          refine (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hend)
            (by norm_num : (0 : ℝ) ≤ 76 / 100)).trans ?_
          rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hX_posR.le]
          have h2p : (2 : ℝ) ^ (76 / 100 : ℝ) ≤ 2 :=
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one 2)
          exact mul_le_mul_of_nonneg_right h2p (by positivity)
        have hCnn : 0 ≤ C_qkb := by linarith
        calc _ ≤ (((2 * C_R + 4) * L) * Real.exp (L / 1000)) * C_qkb *
              (Real.exp (L / 1000) * (X : ℝ) ^ (2 / 100 : ℝ)) * (2 * (X : ℝ) ^ (76 / 100 : ℝ)) := by gcongr
          _ = ((2 * C_R + 4) * L * C_qkb * 2) * (Real.exp (L / 1000) * Real.exp (L / 1000)) *
              ((X : ℝ) ^ (2 / 100 : ℝ) * (X : ℝ) ^ (76 / 100 : ℝ)) := by ring
          _ = _ := by
            rw [← Real.exp_add, ← Real.rpow_add hX_posR,
              show L / 1000 + L / 1000 = 2 * L / 1000 by ring,
              show (2 : ℝ) / 100 + 76 / 100 = 78 / 100 by norm_num]
      have hcomb_X85 :
          ((U.powersetCard (2 * R + 1)).card : ℝ) +
            (T.card : ℝ) * C_qkb * ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ) *
              ((q * N₂ + h : ℕ) : ℝ) ^ (76 / 100 : ℝ) ≤
          (1 / 2 : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ) / ((2 : ℝ) ^ (3 * k) * (D_sq : ℝ)) := by
        have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (3 * k) * (D_sq : ℝ) :=
          mul_pos (by positivity) (Nat.cast_pos.mpr (by omega))
        rw [le_div_iff₀ hden_pos]
        have hL2_bound := hL₂ L hL_L2
        rw [Real.rpow_one] at hL2_bound
        have hpre : 2 * ((2 : ℝ) ^ (3 * k) * (D_sq : ℝ)) * (1 + (2 * C_R + 4) * L * C_qkb * 2) ≤
            Real.exp (L / 1000) := by
          have h1 : 1 + (2 * C_R + 4) * L * C_qkb * 2 ≤ (100 * C_qkb * (2 * C_R + 4)) * L ^ (2 : ℝ) := by
            have hL2_eq : L ^ (2 : ℝ) = L * L := by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
            rw [hL2_eq]
            have hpos_coef : 4 ≤ C_qkb * (2 * C_R + 4) := by nlinarith only [hCqkb, hCR_pos]
            have hA : 1 ≤ C_qkb * (2 * C_R + 4) * L := by nlinarith only [hpos_coef, hL100]
            have hB : 3 * (C_qkb * (2 * C_R + 4) * L) ≤ 100 * (C_qkb * (2 * C_R + 4) * L) * L := by
              nlinarith only [hA, hL100]
            linarith only [hA, hB]
          have hpow_mul : L ^ (2 * A_t + 2) * L ^ (2 : ℝ) = L ^ (2 * A_t + 4) := by
            rw [← Real.rpow_add hLpos]; congr 1; ring
          calc 2 * ((2 : ℝ) ^ (3 * k) * (D_sq : ℝ)) * (1 + (2 * C_R + 4) * L * C_qkb * 2)
              ≤ 2 * ((2 : ℝ) ^ (3 * k) * L ^ (2 * A_t + 2)) * ((100 * C_qkb * (2 * C_R + 4)) * L ^ (2 : ℝ)) := by
                have h2k : 0 ≤ (2 : ℝ) ^ (3 * k) := by positivity
                have hA : 2 * ((2 : ℝ) ^ (3 * k) * (D_sq : ℝ)) ≤ 2 * ((2 : ℝ) ^ (3 * k) * L ^ (2 * A_t + 2)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hDsq_le_rpow h2k) (by norm_num)
                exact mul_le_mul hA h1 (by positivity) (by positivity)
            _ = (2 * (2 : ℝ) ^ (3 * k) * (100 * C_qkb * (2 * C_R + 4))) * (L ^ (2 * A_t + 2) * L ^ (2 : ℝ)) := by ring
            _ = (2 * (2 : ℝ) ^ (3 * k) * (100 * C_qkb * (2 * C_R + 4))) * L ^ (2 * A_t + 4) := by rw [hpow_mul]
            _ ≤ Real.exp ((1 / 1000 : ℝ) * L) := hL2_bound
            _ = Real.exp (L / 1000) := by congr 1; ring
        have hexp3_le_X07 : Real.exp (3 * L / 1000) ≤ (X : ℝ) ^ (7 / 100 : ℝ) := by
          have h1 : Real.exp (3 * L / 1000) ≤ Real.exp ((7 / 100 : ℝ) * (L / 2)) :=
            Real.exp_le_exp.mpr (by linarith)
          have h2 : Real.exp ((7 / 100 : ℝ) * (L / 2)) = (Real.exp (L / 2)) ^ (7 / 100 : ℝ) := by
            rw [← Real.exp_mul]; congr 1; ring
          exact h1.trans (h2.le.trans (Real.rpow_le_rpow (Real.exp_nonneg _) hX_ge_Hhalf (by norm_num)))
        have h1X78 : (1 : ℝ) ≤ (X : ℝ) ^ (78 / 100 : ℝ) := Real.one_le_rpow hX_ge1R (by norm_num)
        have hexp1_le_2 : Real.exp (L / 1000) ≤ Real.exp (2 * L / 1000) := Real.exp_le_exp.mpr (by linarith)
        have hsum_step :
            ((U.powersetCard (2 * R + 1)).card : ℝ) +
              (T.card : ℝ) * C_qkb * ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ) *
                ((q * N₂ + h : ℕ) : ℝ) ^ (76 / 100 : ℝ) ≤
            (1 + (2 * C_R + 4) * L * C_qkb * 2) * Real.exp (2 * L / 1000) * (X : ℝ) ^ (78 / 100 : ℝ) := by
          have hp1 : ((U.powersetCard (2 * R + 1)).card : ℝ) ≤
              1 * Real.exp (2 * L / 1000) * (X : ℝ) ^ (78 / 100 : ℝ) := by
            calc ((U.powersetCard (2 * R + 1)).card : ℝ) ≤ Real.exp (L / 1000) := hpow_card_le
              _ ≤ Real.exp (2 * L / 1000) * 1 := by linarith
              _ ≤ Real.exp (2 * L / 1000) * (X : ℝ) ^ (78 / 100 : ℝ) :=
                  mul_le_mul_of_nonneg_left h1X78 (Real.exp_nonneg _)
              _ = 1 * Real.exp (2 * L / 1000) * (X : ℝ) ^ (78 / 100 : ℝ) := by ring
          linarith only [hp1, hqkb_term]
        have h2mul :
            (((U.powersetCard (2 * R + 1)).card : ℝ) +
              (T.card : ℝ) * C_qkb * ((q : ℝ) * (z : ℝ) ^ (2 * R) * (h : ℝ)) ^ (1 / 100 : ℝ) *
                ((q * N₂ + h : ℕ) : ℝ) ^ (76 / 100 : ℝ)) * (2 * ((2 : ℝ) ^ (3 * k) * (D_sq : ℝ))) ≤
            (X : ℝ) ^ (85 / 100 : ℝ) := by
          calc _ ≤ ((1 + (2 * C_R + 4) * L * C_qkb * 2) * Real.exp (2 * L / 1000) * (X : ℝ) ^ (78 / 100 : ℝ)) *
                  (2 * ((2 : ℝ) ^ (3 * k) * (D_sq : ℝ))) :=
                mul_le_mul_of_nonneg_right hsum_step (by positivity)
            _ = (2 * ((2 : ℝ) ^ (3 * k) * (D_sq : ℝ)) * (1 + (2 * C_R + 4) * L * C_qkb * 2)) *
                  Real.exp (2 * L / 1000) * (X : ℝ) ^ (78 / 100 : ℝ) := by ring
            _ ≤ Real.exp (L / 1000) * Real.exp (2 * L / 1000) * (X : ℝ) ^ (78 / 100 : ℝ) := by gcongr
            _ = Real.exp (3 * L / 1000) * (X : ℝ) ^ (78 / 100 : ℝ) := by rw [← Real.exp_add]; congr 2; ring
            _ ≤ (X : ℝ) ^ (7 / 100 : ℝ) * (X : ℝ) ^ (78 / 100 : ℝ) :=
                mul_le_mul_of_nonneg_right hexp3_le_X07 (by positivity)
            _ = (X : ℝ) ^ (85 / 100 : ℝ) := by rw [← Real.rpow_add hX_posR]; norm_num
        linarith
      linarith only [hbound_da, htail_le, hcomb_X85]
    have hsum_le := sum_le_sum hterm_le
    rw [sum_const, card_powerset, hJcard, nsmul_eq_mul] at hsum_le
    have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (3 * k) := by positivity
    refine hsum_le.trans (le_of_eq ?_)
    push_cast
    field_simp [h2pow_pos.ne']
  -- Step 4: Sum hper_d_main over d ∈ (Icc 1 D_sq).filter (Coprime · h)
  have hmain_d :
      |∑ d ∈ (Icc 1 D_sq).filter (fun d => d.Coprime h),
        ∑ m ∈ Ioc N₁ N₂, if condM m ∧ d ^ 2 ∣ q * m - h then (moebius ((q * m - h) / d ^ 2) : ℝ) else 0| ≤
      (1 / 2 : ℝ) * ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t + (1 / 2 : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ) := by
    have hDsq_pos : (0 : ℝ) < (D_sq : ℝ) := Nat.cast_pos.mpr (by omega)
    calc _ ≤ ∑ d ∈ (Icc 1 D_sq).filter (fun d => d.Coprime h),
              (((N₂ - N₁ : ℕ) : ℝ) / ((d : ℝ) ^ 2) / (4 * L ^ A_t) +
               (1 / 2 : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ) / (D_sq : ℝ)) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum hper_d_main)
      _ = (((N₂ - N₁ : ℕ) : ℝ) / (4 * L ^ A_t)) *
            (∑ d ∈ (Icc 1 D_sq).filter (fun d => d.Coprime h), (1 : ℝ) / ((d : ℝ) ^ 2)) +
          (((Icc 1 D_sq).filter (fun d => d.Coprime h)).card : ℝ) *
            ((1 / 2 : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ) / (D_sq : ℝ)) := by
          rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_sum]
          congr 1; refine sum_congr rfl fun d _ => by ring
      _ ≤ (((N₂ - N₁ : ℕ) : ℝ) / (4 * L ^ A_t)) * 2 +
          (D_sq : ℝ) * ((1 / 2 : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ) / (D_sq : ℝ)) := by
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans
              (ChowlaLiouvilleTypeI.sum_inv_sq_Icc_le_two D_sq)
          · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc : ((Icc 1 D_sq).filter (fun d => d.Coprime h)).card ≤ D_sq :=
              (card_filter_le _ _).trans (by simp)
            exact_mod_cast hc
      _ = (1 / 2 : ℝ) * ((N₂ - N₁ : ℕ) : ℝ) / L ^ A_t + (1 / 2 : ℝ) * (X : ℝ) ^ (85 / 100 : ℝ) := by
          field_simp [hDsq_pos.ne', (Real.rpow_pos_of_pos hLpos A_t).ne']; ring
  -- Step 5: Combine main_d + tail_d!
  rw [hsplit_d]
  exact (abs_add_le _ _).trans ((add_le_add hmain_d htail_d).trans_eq (by ring))

end CU
end
